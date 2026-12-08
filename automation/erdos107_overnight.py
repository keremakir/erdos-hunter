r"""
Erdos #107 ($500 PRIZE) — Happy Ending f(7) =?= 33 Multi-Core Overnight SA Hunt.
12-process parallel Iterated Local Search / Multi-Scale SA over 33-point configurations
seeded from exact 32-point Erdős–Szekeres E(7) + 1 point and randomized parabolic/disk starts.
"""
import json
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from erdos107_happy_ending_hunter import count_convex_kgons, erdos_szekeres_exact

OUT_DIR = Path(__file__).resolve().parent / "results"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def run_worker_batch(args):
    worker_id, seed, base_pts, steps, mode = args
    rng = np.random.default_rng(seed)
    P = base_pts.copy()

    if mode == "elite_shake":
        P += rng.normal(0.0, rng.uniform(0.005, 0.06), size=P.shape)
    elif mode == "e7_insert":
        # Pick a fresh 33rd point near parabola or cluster
        if rng.random() < 0.5:
            x = rng.uniform(-0.5, 5.5)
            y = x * x + rng.normal(0.0, rng.uniform(0.02, 2.0))
        else:
            j = int(rng.integers(32))
            x, y = P[j] + rng.normal(0.0, rng.uniform(0.01, 0.25), size=2)
        P[32] = [x, y]
    else:
        x = rng.uniform(-2.0, 2.0, size=33)
        y = x * x + rng.normal(0.0, 0.6, size=33) if rng.random() < 0.7 else rng.uniform(-2.0, 2.0, size=33)
        P = np.column_stack([x, y])

    cnt, mc = count_convex_kgons(P, 7)
    if mc < 1e-12:
        P += rng.normal(0.0, 1e-4, size=P.shape)
        cnt, mc = count_convex_kgons(P, 7)

    best_cnt = cnt
    best_P = P.copy()
    t_start = rng.uniform(1.5, 4.5)

    for step in range(steps):
        if best_cnt == 0:
            break
        idx = int(rng.integers(33))
        old_pt = P[idx].copy()
        u = rng.random()
        frac = step / steps
        if u < 0.60:
            scale = 0.06 * (0.015 ** frac)
            P[idx] += rng.normal(0.0, scale, size=2)
        elif u < 0.88:
            P[idx] += rng.normal(0.0, 0.28 * (1.0 - 0.5 * frac), size=2)
        else:
            j = int(rng.integers(33))
            P[idx] = P[j] + rng.normal(0.0, 0.04, size=2)

        ncnt, nmc = count_convex_kgons(P, 7)
        if nmc < 1e-12:
            P[idx] = old_pt
            continue

        temp = max(0.04, t_start * (1.0 - frac))
        if ncnt <= cnt or rng.random() < math.exp(-(ncnt - cnt) / temp):
            cnt = ncnt
            if cnt < best_cnt:
                best_cnt = cnt
                best_P = P.copy()
        else:
            P[idx] = old_pt

    return worker_id, int(best_cnt), best_P.tolist(), mode


def main():
    t0 = time.time()
    max_sec = int(os.environ.get("ERDOS107_DURATION", "8400"))  # ~2h20m default
    workers = min(8, os.cpu_count() or 8)
    steps_per_task = 2000

    # Calibration: exact 32-point E(7) must have 0 convex 7-gons
    P32 = erdos_szekeres_exact(7)
    c32, mc32 = count_convex_kgons(P32, 7)
    assert len(P32) == 32 and c32 == 0 and mc32 > 1e-12, f"Calibration failed: c32={c32}, mc32={mc32}"
    print(f"[CALIBRATION OK] E(7): 32 points, 0 convex 7-gons (min_cross={mc32:.2e})", flush=True)

    # Initial best: scan 300 quick insertions into E(7)
    rng = np.random.default_rng(20261205)
    best_cnt = 10**9
    best_P = None
    for i in range(300):
        x = rng.uniform(-0.5, 5.5)
        y = x * x + rng.normal(0.0, rng.uniform(0.05, 2.5))
        cand = np.vstack([P32, [x, y]])
        c, mc = count_convex_kgons(cand, 7)
        if mc > 1e-12 and c < best_cnt:
            best_cnt = c
            best_P = cand.copy()
    print(f"[#107] Initial best E(7)+1 insertion: {best_cnt} convex 7-gons | Launching {workers} workers for {max_sec}s", flush=True)

    out_path = OUT_DIR / "erdos107_best.json"
    round_idx = 0
    total_evals = 0

    with ProcessPoolExecutor(max_workers=workers) as ex:
        while time.time() - t0 < max_sec:
            round_idx += 1
            tasks = []
            for w in range(workers):
                seed = 100000 + round_idx * 100 + w
                if w < workers // 2:
                    mode = "elite_shake"
                    base = best_P
                elif w < (workers * 3) // 4:
                    mode = "e7_insert"
                    base = np.vstack([P32, [0.0, 0.0]])
                else:
                    mode = "random"
                    base = best_P
                tasks.append((w, seed, base, steps_per_task, mode))

            futs = [ex.submit(run_worker_batch, t) for t in tasks]
            round_best = best_cnt
            for f in as_completed(futs):
                _, cnt, pts_list, mode = f.result()
                total_evals += steps_per_task
                if cnt < round_best:
                    round_best = cnt
                if cnt < best_cnt:
                    best_cnt = cnt
                    best_P = np.array(pts_list, dtype=np.float64)
                    out_path.write_text(json.dumps({
                        "problem": 107,
                        "n": 33,
                        "k": 7,
                        "convex_7gons": best_cnt,
                        "elapsed_sec": round(time.time() - t0, 1),
                        "total_evals": total_evals,
                        "mode": mode,
                        "points": pts_list,
                    }, indent=2), encoding="utf-8")
                    print(f"  [IMPROVED] round={round_idx} best_7gons={best_cnt} (mode={mode}, elapsed={time.time()-t0:.1f}s)", flush=True)
                    if best_cnt == 0:
                        print("[COUNTEREXAMPLE] Erdos #107 ($500) 33 points with 0 convex 7-gons FOUND!", flush=True)
                        return

            if round_idx % 3 == 0:
                print(
                    f"[#107] round={round_idx} global_best={best_cnt} round_best={round_best} "
                    f"evals={total_evals:,} elapsed={time.time()-t0:.1f}s/{max_sec}s",
                    flush=True,
                )

    print(f"[#107] Finished: global_best={best_cnt} convex 7-gons in {time.time()-t0:.1f}s ({total_evals:,} steps)", flush=True)


if __name__ == "__main__":
    main()
