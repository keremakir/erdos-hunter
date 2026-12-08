r"""
Erdos #902 (Schutte 4-paradoxical tournament f(4) < 67) — Non-Paley Basin Hunter.
Explores n=65 (circulant + random regular tournaments) and n=66 (non-Paley regular starts)
using 12-thread Numba nogil SA + Greedy Polish, avoiding the Paley(67)-{66} (330) trap.
"""
import argparse
import json
import math
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np
from numba import njit

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from automation.erdos902_numba_sa_overnight import (
    OUT_DIR,
    build_paley,
    count_affected_4,
    count_undominated_4,
)


@njit(nogil=True)
def flip_edge(in_lo, in_hi, u, v):
    """Flip directed edge between u and v in bitmask tournament."""
    if v < 64:
        mask_v = np.uint64(1) << np.uint64(v)
        has_v_to_u = (in_lo[u] & mask_v) != np.uint64(0)
        if has_v_to_u:
            in_lo[u] ^= mask_v
        else:
            in_lo[u] |= mask_v
    else:
        mask_v = np.uint64(1) << np.uint64(v - 64)
        has_v_to_u = (in_hi[u] & mask_v) != np.uint64(0)
        if has_v_to_u:
            in_hi[u] ^= mask_v
        else:
            in_hi[u] |= mask_v

    if u < 64:
        mask_u = np.uint64(1) << np.uint64(u)
        if has_v_to_u:
            in_lo[v] |= mask_u
        else:
            in_lo[v] ^= mask_u
    else:
        mask_u = np.uint64(1) << np.uint64(u - 64)
        if has_v_to_u:
            in_hi[v] |= mask_u
        else:
            in_hi[v] ^= mask_u


@njit(nogil=True)
def init_random_tournament(n, seed):
    rng_state = np.uint64(seed) | np.uint64(1)
    in_lo = np.zeros(n, dtype=np.uint64)
    in_hi = np.zeros(n, dtype=np.uint64)
    for u in range(n):
        for v in range(u + 1, n):
            rng_state ^= rng_state << np.uint64(13)
            rng_state ^= rng_state >> np.uint64(7)
            rng_state ^= rng_state << np.uint64(17)
            if (rng_state & np.uint64(1)) == np.uint64(0):
                # u -> v (u is in-neighbor of v)
                if u < 64:
                    in_lo[v] |= (np.uint64(1) << np.uint64(u))
                else:
                    in_hi[v] |= (np.uint64(1) << np.uint64(u - 64))
            else:
                # v -> u (v is in-neighbor of u)
                if v < 64:
                    in_lo[u] |= (np.uint64(1) << np.uint64(v))
                else:
                    in_hi[u] |= (np.uint64(1) << np.uint64(v - 64))
    return in_lo, in_hi


@njit(nogil=True)
def init_circulant_tournament(n, seed):
    """For odd n, build a random regular circulant tournament."""
    rng_state = np.uint64(seed) | np.uint64(1)
    half = (n - 1) // 2
    s_set = np.zeros(n, dtype=np.uint8)
    for d in range(1, half + 1):
        rng_state ^= rng_state << np.uint64(13)
        rng_state ^= rng_state >> np.uint64(7)
        rng_state ^= rng_state << np.uint64(17)
        if (rng_state & np.uint64(1)) == np.uint64(0):
            s_set[d] = 1
        else:
            s_set[n - d] = 1
    in_lo = np.zeros(n, dtype=np.uint64)
    in_hi = np.zeros(n, dtype=np.uint64)
    for u in range(n):
        for v in range(n):
            if v != u and s_set[(u - v) % n] == 1:
                if v < 64:
                    in_lo[u] |= (np.uint64(1) << np.uint64(v))
                else:
                    in_hi[u] |= (np.uint64(1) << np.uint64(v - 64))
    return in_lo, in_hi


@njit(nogil=True)
def run_sa_chain(n, seed, steps, t_start, t_end, use_circulant):
    if use_circulant and (n % 2 == 1):
        in_lo, in_hi = init_circulant_tournament(n, seed)
    else:
        in_lo, in_hi = init_random_tournament(n, seed)

    cur = count_undominated_4(in_lo, in_hi, n)
    best = cur
    best_lo = in_lo.copy()
    best_hi = in_hi.copy()

    rng = np.uint64(seed ^ 0x9E3779B97F4A7C15) | np.uint64(1)
    log_ratio = math.log(t_end / t_start)

    for step in range(steps):
        if best == 0:
            break
        rng ^= rng << np.uint64(13)
        rng ^= rng >> np.uint64(7)
        rng ^= rng << np.uint64(17)
        u = int(rng % np.uint64(n))
        rng ^= rng << np.uint64(13)
        rng ^= rng >> np.uint64(7)
        rng ^= rng << np.uint64(17)
        v = int(rng % np.uint64(n - 1))
        if v >= u:
            v += 1

        before = count_affected_4(in_lo, in_hi, n, u, v)
        flip_edge(in_lo, in_hi, u, v)
        after = count_affected_4(in_lo, in_hi, n, u, v)
        delta = after - before

        accept = False
        if delta <= 0:
            accept = True
        else:
            temp = t_start * math.exp(log_ratio * (step / steps))
            rng ^= rng << np.uint64(13)
            rng ^= rng >> np.uint64(7)
            rng ^= rng << np.uint64(17)
            u01 = (rng >> np.uint64(11)) * (1.0 / 9007199254740992.0)
            if u01 < math.exp(-delta / temp):
                accept = True

        if accept:
            cur += delta
            if cur < best:
                best = cur
                best_lo = in_lo.copy()
                best_hi = in_hi.copy()
        else:
            flip_edge(in_lo, in_hi, u, v)

    # Greedy polish pass on best
    in_lo = best_lo.copy()
    in_hi = best_hi.copy()
    improved = True
    while improved and best > 0:
        improved = False
        for u in range(n):
            for v in range(u + 1, n):
                before = count_affected_4(in_lo, in_hi, n, u, v)
                flip_edge(in_lo, in_hi, u, v)
                after = count_affected_4(in_lo, in_hi, n, u, v)
                if after < before:
                    best += (after - before)
                    best_lo = in_lo.copy()
                    best_hi = in_hi.copy()
                    improved = True
                    if best == 0:
                        return best, best_lo, best_hi
                else:
                    flip_edge(in_lo, in_hi, u, v)

    return best, best_lo, best_hi


def run_hunt(n_list, duration_sec, workers=12, steps=120000, seed_base=None):
    # Calibrate on Paley(67)
    plo, phi = build_paley(67)
    c67 = count_undominated_4(plo, phi, 67)
    assert c67 == 0, f"Paley(67) calibration failed: {c67}"
    print(f"[CALIBRATION OK] Paley(67) undominated 4-tuples = {c67}", flush=True)

    if seed_base is None:
        seed_base = int(time.time() * 1000) & 0x7FFFFFFF

    t0 = time.time()
    per_n = max(60, duration_sec // max(1, len(n_list)))

    for idx_n, n in enumerate(n_list):
        nt0 = time.time()
        global_best = 10**9
        round_idx = 0
        out_path = OUT_DIR / f"erdos902_nonpaley_n{n}.json"
        print(f"[#902] Hunting n={n} (non-Paley basins, {workers} threads, {per_n}s)...", flush=True)

        with ThreadPoolExecutor(max_workers=workers) as ex:
            while time.time() - nt0 < per_n:
                round_idx += 1
                futs = []
                for w in range(workers):
                    seed = (seed_base + idx_n * 1000003 + round_idx * 1009 + w * 37) & 0x7FFFFFFF
                    use_circ = (n % 2 == 1) and (w % 2 == 0)
                    t_start = 25.0 + (w % 4) * 15.0
                    futs.append(ex.submit(run_sa_chain, n, seed, steps, t_start, 0.3, use_circ))
                round_best = 10**9
                for f in futs:
                    b, blo, bhi = f.result()
                    if b < round_best:
                        round_best = b
                    if b < global_best:
                        global_best = int(b)
                        out_path.write_text(json.dumps({
                            "problem": 902,
                            "n": n,
                            "undominated_4": global_best,
                            "elapsed_sec": round(time.time() - t0, 1),
                            "round": round_idx,
                            "in_lo": [int(x) for x in blo],
                            "in_hi": [int(x) for x in bhi],
                        }, indent=2), encoding="utf-8")
                        print(f"  [IMPROVED] #902 n={n} undominated_4={global_best} (round={round_idx}, elapsed={time.time()-nt0:.1f}s)", flush=True)
                        if global_best == 0:
                            print(f"[BREAKTHROUGH RECORD] Erdos #902 f(4) <= {n} < 67 FOUND!", flush=True)
                            return True
                if round_idx % 2 == 0:
                    print(f"[#902] n={n} round={round_idx} global_best={global_best} round_best={round_best} elapsed={time.time()-nt0:.1f}s/{per_n}s", flush=True)
        print(f"[#902] Finished n={n}: global_best={global_best} in {time.time()-nt0:.1f}s", flush=True)
    return False


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, nargs="+", default=[65, 66])
    ap.add_argument("--duration", type=int, default=7200)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--steps", type=int, default=120000)
    args = ap.parse_args()
    run_hunt(args.n, args.duration, args.workers, args.steps)


if __name__ == "__main__":
    main()
