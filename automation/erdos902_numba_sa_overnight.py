"""
Erdos #902 (Schutte 4-paradoxical tournament f(4) < 67)
Multi-core Numba JIT (nogil) Iterated Local Search + Simulated Annealing + Greedy Polish.
Self-calibrates on Paley(67) -> 0 and verifies delta evaluator exactness before hunting.
"""
import json
import math
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np
from numba import njit

OUT_DIR = Path(__file__).resolve().parent / "results"
OUT_DIR.mkdir(parents=True, exist_ok=True)


@njit(nogil=True)
def build_paley(p):
    qr = np.zeros(p, dtype=np.uint8)
    for x in range(1, p):
        qr[(x * x) % p] = 1
    in_lo = np.zeros(p, dtype=np.uint64)
    in_hi = np.zeros(p, dtype=np.uint64)
    for u in range(p):
        for v in range(p):
            if v != u and qr[(u - v) % p] == 1:
                if v < 64:
                    in_lo[u] |= (np.uint64(1) << np.uint64(v))
                else:
                    in_hi[u] |= (np.uint64(1) << np.uint64(v - 64))
    return in_lo, in_hi


@njit(nogil=True)
def count_undominated_4(in_lo, in_hi, n):
    bad = 0
    for a in range(n - 3):
        la = in_lo[a]
        ha = in_hi[a]
        for b in range(a + 1, n - 2):
            lab = la & in_lo[b]
            hab = ha & in_hi[b]
            if (lab | hab) == np.uint64(0):
                rem = n - 1 - b
                bad += (rem * (rem - 1)) // 2
                continue
            for c in range(b + 1, n - 1):
                labc = lab & in_lo[c]
                habc = hab & in_hi[c]
                if (labc | habc) == np.uint64(0):
                    bad += (n - 1 - c)
                    continue
                for d in range(c + 1, n):
                    if ((labc & in_lo[d]) | (habc & in_hi[d])) == np.uint64(0):
                        bad += 1
    return bad


@njit(nogil=True)
def count_affected_4(in_lo, in_hi, n, u, v):
    """Exact count of undominated 4-tuples containing u or v, with early-exit pruning."""
    bad = 0
    lu = in_lo[u]
    hu = in_hi[u]
    for a in range(n - 2):
        if a == u:
            continue
        lua = lu & in_lo[a]
        hua = hu & in_hi[a]
        if (lua | hua) == np.uint64(0):
            rem = (n - 1 - a) - (1 if u > a else 0)
            bad += (rem * (rem - 1)) // 2
            continue
        for b in range(a + 1, n - 1):
            if b == u:
                continue
            luab = lua & in_lo[b]
            huab = hua & in_hi[b]
            if (luab | huab) == np.uint64(0):
                bad += (n - 1 - b) - (1 if u > b else 0)
                continue
            for c in range(b + 1, n):
                if c == u:
                    continue
                if ((luab & in_lo[c]) | (huab & in_hi[c])) == np.uint64(0):
                    bad += 1

    lv = in_lo[v]
    hv = in_hi[v]
    for a in range(n - 2):
        if a == u or a == v:
            continue
        lva = lv & in_lo[a]
        hva = hv & in_hi[a]
        if (lva | hva) == np.uint64(0):
            rem = (n - 1 - a) - (1 if u > a else 0) - (1 if v > a else 0)
            bad += (rem * (rem - 1)) // 2
            continue
        for b in range(a + 1, n - 1):
            if b == u or b == v:
                continue
            lvab = lva & in_lo[b]
            hvab = hva & in_hi[b]
            if (lvab | hvab) == np.uint64(0):
                bad += (n - 1 - b) - (1 if u > b else 0) - (1 if v > b else 0)
                continue
            for c in range(b + 1, n):
                if c == u or c == v:
                    continue
                if ((lvab & in_lo[c]) | (hvab & in_hi[c])) == np.uint64(0):
                    bad += 1
    return bad


@njit(nogil=True)
def flip_edge(in_lo, in_hi, u, v):
    if v < 64:
        in_lo[u] ^= (np.uint64(1) << np.uint64(v))
    else:
        in_hi[u] ^= (np.uint64(1) << np.uint64(v - 64))
    if u < 64:
        in_lo[v] ^= (np.uint64(1) << np.uint64(u))
    else:
        in_hi[v] ^= (np.uint64(1) << np.uint64(u - 64))


@njit(nogil=True)
def greedy_polish(in_lo, in_hi, n, max_passes=6):
    """Deterministic 1-edge steepest/first-improvement descent to a true local minimum."""
    cur = count_undominated_4(in_lo, in_hi, n)
    for _ in range(max_passes):
        improved = False
        for u in range(n):
            for v in range(u + 1, n):
                before = count_affected_4(in_lo, in_hi, n, u, v)
                flip_edge(in_lo, in_hi, u, v)
                after = count_affected_4(in_lo, in_hi, n, u, v)
                delta = after - before
                if delta < 0:
                    cur += delta
                    improved = True
                    if cur == 0:
                        return 0
                else:
                    flip_edge(in_lo, in_hi, u, v)
        if not improved:
            break
    return cur


@njit(nogil=True)
def sa_run(in_lo, in_hi, n, steps, t_start, t_end, seed):
    np.random.seed(seed)
    cur = count_undominated_4(in_lo, in_hi, n)
    best = cur
    best_lo = in_lo.copy()
    best_hi = in_hi.copy()

    log_ratio = math.log(t_end / t_start)
    for s in range(steps):
        u = np.random.randint(0, n)
        v = np.random.randint(0, n - 1)
        if v >= u:
            v += 1

        before = count_affected_4(in_lo, in_hi, n, u, v)
        flip_edge(in_lo, in_hi, u, v)
        after = count_affected_4(in_lo, in_hi, n, u, v)
        delta = after - before

        if delta <= 0:
            cur += delta
            if cur < best:
                best = cur
                best_lo[:] = in_lo
                best_hi[:] = in_hi
                if best == 0:
                    return 0, best_lo, best_hi
        else:
            temp = t_start * math.exp(log_ratio * (s / steps))
            if np.random.random() < math.exp(-delta / temp):
                cur += delta
            else:
                flip_edge(in_lo, in_hi, u, v)

    # Polish the best solution found during SA to a true local minimum
    polished = greedy_polish(best_lo, best_hi, n, 4)
    if polished < best:
        best = polished
    return best, best_lo, best_hi


def worker_task(args):
    restart_id, elite_lo, elite_hi, p66_lo, p66_hi, n, steps = args
    rng = np.random.default_rng(10000 + restart_id)
    mode = restart_id % 3
    if mode == 0:
        # Mode 0: Iterated Local Search around current global best (gentle kick + cool SA)
        in_lo = elite_lo.copy()
        in_hi = elite_hi.copy()
        k_flips = int(rng.integers(2, 14))
        t_start = 8.0
    elif mode == 1:
        # Mode 1: Medium kick around current global best to jump basins
        in_lo = elite_lo.copy()
        in_hi = elite_hi.copy()
        k_flips = int(rng.integers(14, 38))
        t_start = 18.0
    else:
        # Mode 2: Fresh gentle Paley(67)-{66} surgery
        in_lo = p66_lo.copy()
        in_hi = p66_hi.copy()
        k_flips = int(rng.integers(3, 25))
        t_start = 12.0

    for _ in range(k_flips):
        u = int(rng.integers(0, n))
        v = int(rng.integers(0, n - 1))
        if v >= u:
            v += 1
        flip_edge(in_lo, in_hi, u, v)

    best, b_lo, b_hi = sa_run(in_lo, in_hi, n, steps, t_start, 0.05, 30000 + restart_id)
    verified = count_undominated_4(b_lo, b_hi, n)
    assert verified == best, f"Delta mismatch on restart {restart_id}: {best} vs {verified}"
    return restart_id, int(verified), b_lo, b_hi


def main():
    p_lo, p_hi = build_paley(67)
    c67 = count_undominated_4(p_lo, p_hi, 67)
    assert c67 == 0, f"Calibration failed: Paley(67) gave {c67} undominated 4-tuples"

    p66_lo = p_lo[:66].copy()
    p66_hi = p_hi[:66].copy()
    mask_hi = np.uint64((1 << (66 - 64)) - 1)
    p66_hi &= mask_hi
    c66 = count_undominated_4(p66_lo, p66_hi, 66)

    # Verify delta pruning on 20 random flips
    t_lo, t_hi = p66_lo.copy(), p66_hi.copy()
    rng_test = np.random.default_rng(42)
    for _ in range(20):
        u = int(rng_test.integers(0, 66))
        v = int(rng_test.integers(0, 65))
        if v >= u:
            v += 1
        ex_before = count_undominated_4(t_lo, t_hi, 66)
        af_before = count_affected_4(t_lo, t_hi, 66, u, v)
        flip_edge(t_lo, t_hi, u, v)
        ex_after = count_undominated_4(t_lo, t_hi, 66)
        af_after = count_affected_4(t_lo, t_hi, 66, u, v)
        assert (ex_after - ex_before) == (af_after - af_before), "Delta pruning mismatch!"

    # Initial greedy polish on Paley(67)-{66} itself
    elite_lo = p66_lo.copy()
    elite_hi = p66_hi.copy()
    global_best = int(greedy_polish(elite_lo, elite_hi, 66, 10))
    print(
        f"[CALIBRATION OK] Paley(67)={c67}, Paley(67)-{{66}}={c66}, "
        f"initial_greedy_polish={global_best}, delta pruning verified.",
        flush=True,
    )

    t0 = time.time()
    max_duration = 5400  # 90 minutes
    workers = 12
    steps_per_restart = 150_000
    restart_counter = 0

    with ThreadPoolExecutor(max_workers=workers) as ex:
        while time.time() - t0 < max_duration:
            batch = []
            for _ in range(workers):
                restart_counter += 1
                batch.append((restart_counter, elite_lo, elite_hi, p66_lo, p66_hi, 66, steps_per_restart))

            results = list(ex.map(worker_task, batch))
            results.sort(key=lambda r: r[1])
            best_rid, best_val, b_lo, b_hi = results[0]

            if best_val < global_best:
                global_best = best_val
                elite_lo = b_lo.copy()
                elite_hi = b_hi.copy()
                out = {
                    "problem": 902,
                    "n": 66,
                    "undominated_4": int(best_val),
                    "restart": best_rid,
                    "elapsed_sec": round(time.time() - t0, 1),
                    "in_lo": [int(x) for x in b_lo],
                    "in_hi": [int(x) for x in b_hi],
                }
                (OUT_DIR / "erdos902_n66_best.json").write_text(
                    json.dumps(out, indent=2), encoding="utf-8"
                )
                tag = "BREAKTHROUGH RECORD" if best_val == 0 else "RECORD"
                print(
                    f"[{tag}] Erdos #902 n=66 undominated_4={best_val} "
                    f"(restart={best_rid}, {out['elapsed_sec']}s)",
                    flush=True,
                )
                if best_val == 0:
                    break
            else:
                print(
                    f"[#902] restarts={restart_counter} batch_best={best_val} "
                    f"global_best={global_best} ({time.time()-t0:.1f}s)",
                    flush=True,
                )


if __name__ == "__main__":
    main()
