r"""
Erdos #151 (Clique-Transversal Conjecture: tau(G) <= n - H(n)) — 12-Core Overnight SA Hunt.
Targets Ramsey jump thresholds:
  - n=14 (H(14)=5, bound=9, target tau >= 10)
  - n=18 (H(18)=6, bound=12, target tau >= 13)
Uses exact Bron-Kerbosch maximal cliques + exact bitmask branch-and-bound hitting set.
"""
import json
import math
import os
import random
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from experiments.erdos151_sa_hunter import exact_tau, maximal_cliques_bitmask

OUT_DIR = Path(__file__).resolve().parent / "results"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def sa_worker(args):
    n, H_n, seed, restarts, steps, k4_free = args
    rng = random.Random(seed)
    target = n - H_n + 1
    best_tau = 0
    best_adj = None

    for _ in range(restarts):
        adj = [0] * n
        p = rng.uniform(0.35, 0.72)
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < p:
                    if k4_free:
                        cn = adj[u] & adj[v]
                        has_edge = False
                        tmp = cn
                        while tmp:
                            lsb = tmp & -tmp
                            w = lsb.bit_length() - 1
                            if adj[w] & cn:
                                has_edge = True
                                break
                            tmp ^= lsb
                        if has_edge:
                            continue
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)

        clq = maximal_cliques_bitmask(adj, n)
        cur_tau = exact_tau(clq, n)
        cur_score = cur_tau * 1000 + min(len(clq), 999)
        T = 80.0

        for _ in range(steps):
            u = rng.randrange(n)
            v = rng.randrange(n)
            if u == v:
                continue
            had_edge = bool(adj[u] & (1 << v))
            if not had_edge and k4_free:
                cn = adj[u] & adj[v]
                has_edge = False
                tmp = cn
                while tmp:
                    lsb = tmp & -tmp
                    w = lsb.bit_length() - 1
                    if adj[w] & cn:
                        has_edge = True
                        break
                    tmp ^= lsb
                if has_edge:
                    continue

            adj[u] ^= (1 << v)
            adj[v] ^= (1 << u)
            new_clq = maximal_cliques_bitmask(adj, n)
            new_tau = exact_tau(new_clq, n)
            new_score = new_tau * 1000 + min(len(new_clq), 999)

            if new_score >= cur_score or rng.random() < math.exp((new_score - cur_score) / max(T, 1.0)):
                cur_tau = new_tau
                cur_score = new_score
                if cur_tau > best_tau:
                    best_tau = cur_tau
                    best_adj = list(adj)
                    if best_tau >= target:
                        return n, H_n, k4_free, best_tau, best_adj
            else:
                adj[u] ^= (1 << v)
                adj[v] ^= (1 << u)
            T *= 0.997

    return n, H_n, k4_free, best_tau, best_adj


def run_phase(n, H_n, duration_sec, workers, steps_per_restart):
    t0 = time.time()
    target = n - H_n + 1
    best_tau = 0
    best_adj = None
    batch = 0
    print(f"[#151] Phase n={n} (H={H_n}, bound={n-H_n}, target>={target}) for {duration_sec}s on {workers} cores", flush=True)

    with ProcessPoolExecutor(max_workers=workers) as ex:
        while time.time() - t0 < duration_sec:
            batch += 1
            tasks = [
                (n, H_n, 200000 + batch * 100 + w, 4, steps_per_restart, (w % 2 == 0))
                for w in range(workers)
            ]
            futs = [ex.submit(sa_worker, t) for t in tasks]
            for f in as_completed(futs):
                _, _, k4f, tau, adj = f.result()
                if tau > best_tau:
                    best_tau = tau
                    best_adj = adj
                    print(f"  [#151 n={n}] new best tau={best_tau} (gap={best_tau-(n-H_n):+d}, k4_free={k4f}, {time.time()-t0:.1f}s)", flush=True)
                    if best_tau >= target:
                        out = OUT_DIR / f"erdos151_COUNTEREXAMPLE_n{n}.json"
                        out.write_text(json.dumps({
                            "problem": 151, "n": n, "H_n": H_n, "tau": best_tau, "adj": best_adj
                        }, indent=2), encoding="utf-8")
                        print(f"[COUNTEREXAMPLE] Erdos #151 n={n} tau={best_tau} > {n-H_n} FOUND! Saved {out.name}", flush=True)
                        return best_tau, best_adj
            if batch % 5 == 0:
                print(f"  [#151 n={n}] batch={batch} best_tau={best_tau}/{target} elapsed={time.time()-t0:.1f}s/{duration_sec}s", flush=True)

    return best_tau, best_adj


def main():
    workers = min(8, os.cpu_count() or 8)
    # Quick calibration on K_5 (tau=1, n=5)
    adj5 = [((1 << 5) - 1) ^ (1 << i) for i in range(5)]
    assert exact_tau(maximal_cliques_bitmask(adj5, 5), 5) == 1
    print("[CALIBRATION OK] Erdos #151 exact Bron-Kerbosch + branch-and-bound verified", flush=True)

    summary = {}
    t14, _ = run_phase(14, 5, duration_sec=3300, workers=workers, steps_per_restart=1200)
    summary["n14"] = {"H": 5, "bound": 9, "best_tau": t14}
    t18, _ = run_phase(18, 6, duration_sec=3300, workers=workers, steps_per_restart=600)
    summary["n18"] = {"H": 6, "bound": 12, "best_tau": t18}

    out = OUT_DIR / "erdos151_summary.json"
    out.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"[#151] Overnight complete: {summary}", flush=True)


if __name__ == "__main__":
    main()
