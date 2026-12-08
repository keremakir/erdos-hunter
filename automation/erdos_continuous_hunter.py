r"""
Continuous Multi-Target ERDOS Hunter (Runs indefinitely until stopped by user).
Zero overlap with Kaggle (which runs Erdos #64).
Alternates 30-minute fresh-entropy bursts across:
  1. Erdos #107 ($500 PRIZE) — Happy Ending f(7) =?= 33 (resumes from best 1-7gon config + 2-point moves + fresh starts)
  2. Erdos #902 — Schutte 4-paradoxical tournament f(4) < 67 (n=65 & n=66 non-Paley Numba SA)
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

from automation.erdos902_nonpaley_sa import run_hunt as run_902_hunt
from erdos107_happy_ending_hunter import count_convex_kgons, erdos_szekeres_exact

OUT_DIR = Path(__file__).resolve().parent / "results"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def erdos107_worker(args):
    seed, base_pts, steps, mode = args
    rng = np.random.default_rng(seed)
    P = base_pts.copy()

    if mode == "polish":
        P += rng.normal(0.0, rng.uniform(0.001, 0.025), size=P.shape)
    elif mode == "two_pt_shake":
        for _ in range(rng.integers(2, 5)):
            j = int(rng.integers(33))
            P[j] += rng.normal(0.0, rng.uniform(0.02, 0.20), size=2)
    elif mode == "e7_fresh":
        j = int(rng.integers(32))
        P[32] = P[j] + rng.normal(0.0, rng.uniform(0.005, 0.35), size=2)
    else:
        x = rng.uniform(-2.5, 2.5, size=33)
        y = x * x + rng.normal(0.0, rng.uniform(0.2, 1.0), size=33)
        P = np.column_stack([x, y])

    cnt, mc = count_convex_kgons(P, 7)
    if mc < 1e-12:
        P += rng.normal(0.0, 1e-4, size=P.shape)
        cnt, mc = count_convex_kgons(P, 7)

    best_cnt = cnt
    best_P = P.copy()
    t_start = rng.uniform(0.8, 3.5)

    for step in range(steps):
        if best_cnt == 0:
            break
        frac = step / steps
        u = rng.random()
        if u < 0.25:
            # 2-point simultaneous move to escape single-point local minima
            i1, i2 = rng.choice(33, size=2, replace=False)
            old1, old2 = P[i1].copy(), P[i2].copy()
            scale = 0.05 * (0.02 ** frac)
            P[i1] += rng.normal(0.0, scale, size=2)
            P[i2] += rng.normal(0.0, scale, size=2)
            ncnt, nmc = count_convex_kgons(P, 7)
            if nmc < 1e-12:
                P[i1], P[i2] = old1, old2
                continue
            temp = max(0.03, t_start * (1.0 - frac))
            if ncnt <= cnt or rng.random() < math.exp(-(ncnt - cnt) / temp):
                cnt = ncnt
                if cnt < best_cnt:
                    best_cnt = cnt
                    best_P = P.copy()
            else:
                P[i1], P[i2] = old1, old2
        else:
            idx = int(rng.integers(33))
            old_pt = P[idx].copy()
            scale = (0.04 * (0.01 ** frac)) if u < 0.75 else (0.25 * (1.0 - 0.5 * frac))
            P[idx] += rng.normal(0.0, scale, size=2)
            ncnt, nmc = count_convex_kgons(P, 7)
            if nmc < 1e-12:
                P[idx] = old_pt
                continue
            temp = max(0.03, t_start * (1.0 - frac))
            if ncnt <= cnt or rng.random() < math.exp(-(ncnt - cnt) / temp):
                cnt = ncnt
                if cnt < best_cnt:
                    best_cnt = cnt
                    best_P = P.copy()
            else:
                P[idx] = old_pt

    return int(best_cnt), best_P.tolist(), mode


def run_107_burst(duration_sec=1800, workers=8, cycle_num=1):
    P32 = erdos_szekeres_exact(7)
    out_path = OUT_DIR / "erdos107_best.json"
    best_cnt = 10**9
    best_P = np.vstack([P32, [0.5, 0.25]])

    if out_path.exists():
        try:
            saved = json.loads(out_path.read_text(encoding="utf-8"))
            pts = np.array(saved["points"], dtype=np.float64)
            c, mc = count_convex_kgons(pts, 7)
            if len(pts) == 33 and mc > 1e-12:
                best_cnt = int(c)
                best_P = pts
        except Exception:
            pass

    print(f"[CONT cycle={cycle_num}] Starting #107 ($500) burst ({duration_sec}s, start_best={best_cnt}, {workers} workers)", flush=True)
    t0 = time.time()
    round_idx = 0
    seed_base = int(time.time() * 1000) & 0x7FFFFFFF

    with ProcessPoolExecutor(max_workers=workers) as ex:
        while time.time() - t0 < duration_sec:
            round_idx += 1
            tasks = []
            for w in range(workers):
                seed = (seed_base + round_idx * 997 + w * 31) & 0x7FFFFFFF
                if w < 3:
                    mode, base = "polish", best_P
                elif w < 6:
                    mode, base = "two_pt_shake", best_P
                elif w == 6:
                    mode, base = "e7_fresh", np.vstack([P32, [0.0, 0.0]])
                else:
                    mode, base = "random", best_P
                tasks.append((seed, base, 2000, mode))

            futs = [ex.submit(erdos107_worker, t) for t in tasks]
            for f in as_completed(futs):
                cnt, pts_list, mode = f.result()
                if cnt < best_cnt:
                    best_cnt = cnt
                    best_P = np.array(pts_list, dtype=np.float64)
                    out_path.write_text(json.dumps({
                        "problem": 107,
                        "n": 33,
                        "k": 7,
                        "convex_7gons": best_cnt,
                        "cycle": cycle_num,
                        "mode": mode,
                        "points": pts_list,
                    }, indent=2), encoding="utf-8")
                    print(f"  [IMPROVED] #107 best_7gons={best_cnt} (cycle={cycle_num}, mode={mode})", flush=True)
                    if best_cnt == 0:
                        print("[COUNTEREXAMPLE] Erdos #107 ($500) 33 points with 0 convex 7-gons FOUND!", flush=True)
                        return True
            if round_idx % 4 == 0:
                print(f"[CONT #107] cycle={cycle_num} round={round_idx} best={best_cnt} elapsed={time.time()-t0:.0f}s/{duration_sec}s", flush=True)
    return False


def main():
    workers = min(8, os.cpu_count() or 8)
    cycle = 0
    print("[CONTINUOUS HUNTER] Started. Zero overlap with Kaggle (#64). Runs until stopped.", flush=True)
    while True:
        cycle += 1
        if run_107_burst(duration_sec=1800, workers=workers, cycle_num=cycle):
            break
        if run_902_hunt([65, 66], duration_sec=1800, workers=min(12, os.cpu_count() or 12), steps=120000):
            break


if __name__ == "__main__":
    main()
