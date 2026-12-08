import ctypes
import importlib.util
import json
import os
import subprocess
import sys
import time
from datetime import datetime
from pathlib import Path

import psutil

ROOT = Path(__file__).resolve().parent.parent
AUTO_DIR = ROOT / "automation"
LOG_DIR = AUTO_DIR / "logs"
QUEUE_FILE = AUTO_DIR / "queue.json"
STATUS_FILE = AUTO_DIR / "status.json"
ALERTS_FILE = AUTO_DIR / "alerts.jsonl"
PID_FILE = AUTO_DIR / "worker.pid"

CHECK_PKGS = [
    "numba", "ortools", "z3", "pysat", "cvxpy",
    "scipy", "sympy", "networkx", "mpmath", "gmpy2", "torch"
]
ALERT_KEYWORDS = ("RECORD", "COUNTEREXAMPLE", "WITNESS", "BREAKTHROUGH", "CERTIFIED", "SOLVED", "JACKPOT")

# Windows: keep system awake while allowing display to sleep
ES_CONTINUOUS = 0x80000000
ES_SYSTEM_REQUIRED = 0x00000001


def prevent_sleep():
    try:
        ctypes.windll.kernel32.SetThreadExecutionState(ES_CONTINUOUS | ES_SYSTEM_REQUIRED)
    except Exception:
        pass


def now_iso():
    return datetime.now().strftime("%Y-%m-%d %H:%M:%S")


def atomic_write_json(path: Path, payload, retries: int = 6):
    text = json.dumps(payload, indent=2, ensure_ascii=False)
    tmp = path.with_suffix(f".{os.getpid()}.tmp")
    for attempt in range(retries):
        try:
            tmp.write_text(text, encoding="utf-8")
            tmp.replace(path)
            return
        except PermissionError:
            time.sleep(0.15 * (attempt + 1))
        except Exception:
            time.sleep(0.15 * (attempt + 1))
    # Last-resort direct write
    try:
        path.write_text(text, encoding="utf-8")
    except Exception:
        pass
    finally:
        if tmp.exists():
            try:
                tmp.unlink()
            except Exception:
                pass


def get_installed_pkgs():
    return [p for p in CHECK_PKGS if importlib.util.find_spec(p) is not None]


def load_queue():
    if not QUEUE_FILE.exists():
        return {"jobs": []}
    for attempt in range(4):
        try:
            return json.loads(QUEUE_FILE.read_text(encoding="utf-8"))
        except Exception:
            time.sleep(0.1 * (attempt + 1))
    return {"jobs": []}


def save_queue(data):
    atomic_write_json(QUEUE_FILE, data)


def append_alert(job_id, kind, message):
    entry = {"time": now_iso(), "job_id": job_id, "kind": kind, "message": str(message)[:500]}
    try:
        with ALERTS_FILE.open("a", encoding="utf-8") as f:
            f.write(json.dumps(entry, ensure_ascii=False) + "\n")
    except Exception:
        pass


def write_status(state, active_job=None, tail_lines=None, extra=None):
    vm = psutil.virtual_memory()
    payload = {
        "updated_at": now_iso(),
        "worker_pid": os.getpid(),
        "state": state,
        "cpu_percent": psutil.cpu_percent(interval=None),
        "ram_used_gb": round(vm.used / (1024 ** 3), 2),
        "ram_total_gb": round(vm.total / (1024 ** 3), 2),
        "ram_percent": vm.percent,
        "installed_pkgs": get_installed_pkgs(),
        "active_job": active_job,
        "tail": tail_lines or [],
    }
    if extra:
        payload.update(extra)
    atomic_write_json(STATUS_FILE, payload)


def tail_file(path: Path, n: int = 15):
    if not path.exists():
        return []
    try:
        size = path.stat().st_size
        # Read at most last 32 KB to stay O(1) even on huge logs
        read_from = max(0, size - 32768)
        with path.open("rb") as f:
            f.seek(read_from)
            chunk = f.read().decode("utf-8", errors="replace")
        lines = chunk.splitlines()
        return lines[-n:]
    except Exception:
        return []


def kill_proc_tree(pid):
    try:
        parent = psutil.Process(pid)
        children = parent.children(recursive=True)
        for child in children:
            try:
                child.kill()
            except Exception:
                pass
        parent.kill()
        psutil.wait_procs(children + [parent], timeout=5)
    except Exception:
        pass


def ensure_single_instance():
    if PID_FILE.exists():
        try:
            old_pid = int(PID_FILE.read_text(encoding="utf-8").strip())
            if old_pid != os.getpid() and psutil.pid_exists(old_pid):
                p = psutil.Process(old_pid)
                cmdline = " ".join(p.cmdline()).lower()
                if "worker.py" in cmdline:
                    print(f"[worker] Another worker.py is already running (PID {old_pid}). Exiting.", flush=True)
                    sys.exit(0)
        except Exception:
            pass
    PID_FILE.write_text(str(os.getpid()), encoding="utf-8")


def recover_zombie_jobs():
    """Reset any jobs left in 'running' status from a previously crashed/killed worker."""
    q = load_queue()
    recovered = []
    for j in q.get("jobs", []):
        if j.get("status") == "running":
            j["status"] = "pending"
            j["recovered_at"] = now_iso()
            recovered.append(j["id"])
    if recovered:
        save_queue(q)
        for jid in recovered:
            append_alert(jid, "RECOVERED", "Job was stuck in 'running' state after previous worker exit; reset to 'pending'.")


def run_job(job):
    job_id = job["id"]
    log_path = LOG_DIR / f"{job_id}.log"
    timeout_sec = int(job.get("timeout_sec", 3600))
    ram_limit_pct = float(job.get("ram_limit_pct", 90.0))
    cmd = job["cmd"]

    started = time.time()
    job["status"] = "running"
    job["started_at"] = now_iso()

    env = os.environ.copy()
    env["PYTHONUNBUFFERED"] = "1"
    env["PYTHONIOENCODING"] = "utf-8"

    # Track byte offset BEFORE writing header so we never re-alert on old runs
    with log_path.open("a", encoding="utf-8") as lf:
        lf.write(f"\n=== START {job_id} ({job['name']}) at {job['started_at']} ===\n")
        lf.flush()
        last_offset = lf.tell()
        proc = subprocess.Popen(
            cmd,
            cwd=str(ROOT),
            stdout=lf,
            stderr=subprocess.STDOUT,
            env=env,
        )

    exit_reason = "completed"
    remainder = ""

    while True:
        prevent_sleep()
        rc = proc.poll()
        elapsed = int(time.time() - started)

        # Incrementally scan only newly appended log bytes
        try:
            if log_path.exists():
                size = log_path.stat().st_size
                if size > last_offset:
                    with log_path.open("rb") as f:
                        f.seek(last_offset)
                        new_bytes = f.read(size - last_offset)
                    last_offset = size
                    text = remainder + new_bytes.decode("utf-8", errors="replace")
                    if text.endswith("\n"):
                        new_lines = text.splitlines()
                        remainder = ""
                    else:
                        parts = text.splitlines()
                        new_lines = parts[:-1] if len(parts) > 1 else []
                        remainder = parts[-1] if parts else ""
                    for ln in new_lines:
                        up = ln.upper()
                        if any(k in up for k in ALERT_KEYWORDS):
                            append_alert(job_id, "SIGNAL", ln)
        except Exception:
            pass

        lines = tail_file(log_path, 15)
        vm = psutil.virtual_memory()
        write_status(
            "running",
            active_job={
                "id": job_id,
                "name": job["name"],
                "pid": proc.pid,
                "elapsed_sec": elapsed,
                "timeout_sec": timeout_sec,
            },
            tail_lines=lines[-12:],
        )

        if rc is not None:
            # Flush any trailing remainder line on exit
            if remainder.strip():
                up = remainder.upper()
                if any(k in up for k in ALERT_KEYWORDS):
                    append_alert(job_id, "SIGNAL", remainder)
            break

        if elapsed >= timeout_sec:
            exit_reason = "timeout"
            kill_proc_tree(proc.pid)
            try:
                proc.wait(timeout=5)
            except Exception:
                pass
            append_alert(job_id, "TIMEOUT", f"Reached timeout {timeout_sec}s")
            rc = -9
            break

        if vm.percent >= ram_limit_pct:
            exit_reason = "ram_guard"
            kill_proc_tree(proc.pid)
            try:
                proc.wait(timeout=5)
            except Exception:
                pass
            append_alert(job_id, "RAM_GUARD", f"RAM {vm.percent}% >= {ram_limit_pct}%, terminated safely")
            rc = -8
            break

        time.sleep(5)

    job["finished_at"] = now_iso()
    job["elapsed_sec"] = int(time.time() - started)
    job["exit_code"] = rc
    if rc == 0:
        job["status"] = "done"
    elif exit_reason in ("timeout", "ram_guard"):
        job["status"] = exit_reason
    else:
        job["status"] = "failed"
        append_alert(job_id, "ERROR", f"Exit code {rc}; check {log_path.name}")
    return job


def main():
    LOG_DIR.mkdir(parents=True, exist_ok=True)
    ensure_single_instance()
    prevent_sleep()
    psutil.cpu_percent(interval=None)
    recover_zombie_jobs()
    write_status("starting")

    while True:
        try:
            prevent_sleep()
            q = load_queue()
            installed = set(get_installed_pkgs())
            jobs = q.get("jobs", [])

            next_job = None
            waiting_reqs = []
            for j in jobs:
                if j.get("status", "pending") == "pending":
                    reqs = set(j.get("requires", []))
                    missing = reqs - installed
                    if not missing:
                        next_job = j
                        break
                    else:
                        waiting_reqs.append({"id": j["id"], "missing": sorted(missing)})

            if next_job is None:
                summary = {
                    "pending_waiting_deps": waiting_reqs,
                    "counts": {
                        s: sum(1 for j in jobs if j.get("status", "pending") == s)
                        for s in ("pending", "running", "done", "failed", "timeout", "ram_guard")
                    },
                }
                write_status("idle", active_job=None, extra=summary)
                time.sleep(15)
                continue

            next_job["status"] = "running"
            save_queue(q)

            updated = run_job(next_job)

            q2 = load_queue()
            for idx, j in enumerate(q2.get("jobs", [])):
                if j["id"] == updated["id"]:
                    q2["jobs"][idx] = updated
                    break
            save_queue(q2)
            time.sleep(3)
        except Exception as exc:
            append_alert("worker", "WORKER_EXCEPTION", repr(exc))
            time.sleep(5)


if __name__ == "__main__":
    main()
