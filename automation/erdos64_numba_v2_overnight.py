"""
Erdos #64 ($1,000 PRIZE) — Numba JIT 12-Thread Cubic Hunter v2 (Real C16 Gradient!)
Fixes the flat C16=200 plateau in v1 by using an adaptive high cap (up to 50,000)
so SA sees a true downward gradient on C16 all the way from ~10,000 -> 0!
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

OUT_DIR = Path(__file__).resolve().parent / "results"
OUT_DIR.mkdir(parents=True, exist_ok=True)


@njit(nogil=True)
def count_c4_c8(adj, n):
    c4 = 0
    c8 = 0
    for u in range(n):
        for v in range(u + 1, n):
            common = 0
            for i in range(3):
                w = adj[u, i]
                for j in range(3):
                    if adj[v, j] == w:
                        common += 1
            if common >= 2:
                c4 += (common * (common - 1)) // 2
    c4 //= 2

    stack_v = np.empty(10, dtype=np.int32)
    stack_i = np.empty(10, dtype=np.int32)
    vis = np.zeros(n, dtype=np.uint8)
    for s in range(n - 7):
        vis[:] = 0
        vis[s] = 1
        stack_v[0] = s
        stack_i[0] = 0
        depth = 0
        while depth >= 0:
            u = stack_v[depth]
            idx = stack_i[depth]
            if idx == 3:
                vis[u] = 0
                depth -= 1
                continue
            stack_i[depth] = idx + 1
            nb = adj[u, idx]
            if depth == 7:
                if nb == s and stack_v[1] < u:
                    c8 += 1
                continue
            if nb > s and vis[nb] == 0:
                vis[nb] = 1
                depth += 1
                stack_v[depth] = nb
                stack_i[depth] = 0
    return c4, c8


@njit(nogil=True)
def count_c16_capped(adj, n, cap):
    c16 = 0
    stack_v = np.empty(18, dtype=np.int32)
    stack_i = np.empty(18, dtype=np.int32)
    vis = np.zeros(n, dtype=np.uint8)
    for s in range(n - 15):
        vis[:] = 0
        vis[s] = 1
        stack_v[0] = s
        stack_i[0] = 0
        depth = 0
        while depth >= 0:
            u = stack_v[depth]
            idx = stack_i[depth]
            if idx == 3:
                vis[u] = 0
                depth -= 1
                continue
            stack_i[depth] = idx + 1
            nb = adj[u, idx]
            if depth == 15:
                if nb == s and stack_v[1] < u:
                    c16 += 1
                    if c16 >= cap:
                        return c16
                continue
            if nb > s and vis[nb] == 0:
                vis[nb] = 1
                depth += 1
                stack_v[depth] = nb
                stack_i[depth] = 0
    return c16


@njit(nogil=True)
def has_edge(adj, u, v):
    return adj[u, 0] == v or adj[u, 1] == v or adj[u, 2] == v


@njit(nogil=True)
def replace_nb(adj, u, old_v, new_v):
    for i in range(3):
        if adj[u, i] == old_v:
            adj[u, i] = new_v
            return


@njit(nogil=True)
def sa_worker_v2(n, steps, seed):
    np.random.seed(seed)
    adj = np.full((n, 3), -1, dtype=np.int32)
    stubs = np.empty(3 * n, dtype=np.int32)
    for _ in range(500):
        for i in range(n):
            stubs[3 * i] = i
            stubs[3 * i + 1] = i
            stubs[3 * i + 2] = i
        for i in range(3 * n - 1, 0, -1):
            j = np.random.randint(0, i + 1)
            tmp = stubs[i]
            stubs[i] = stubs[j]
            stubs[j] = tmp
        deg = np.zeros(n, dtype=np.int32)
        ok = True
        for k in range(0, 3 * n, 2):
            u = stubs[k]
            v = stubs[k + 1]
            if u == v:
                ok = False
                break
            for j in range(deg[u]):
                if adj[u, j] == v:
                    ok = False
                    break
            if not ok:
                break
            adj[u, deg[u]] = v
            deg[u] += 1
            adj[v, deg[v]] = u
            deg[v] += 1
        if ok:
            break

    m = (3 * n) // 2
    eu = np.empty(m, dtype=np.int32)
    ev = np.empty(m, dtype=np.int32)
    idx = 0
    for u in range(n):
        for j in range(3):
            v = adj[u, j]
            if u < v:
                eu[idx] = u
                ev[idx] = v
                idx += 1

    MAX_CAP = 50000
    c4, c8 = count_c4_c8(adj, n)
    c16 = count_c16_capped(adj, n, MAX_CAP) if (c4 == 0 and c8 == 0) else MAX_CAP
    score = c4 * 500000 + c8 * 50000 + c16

    best_score = score
    best_c4 = c4
    best_c8 = c8
    best_c16 = c16
    best_adj = adj.copy()

    t_start = 150.0
    t_end = 0.5

    for step in range(steps):
        if best_score == 0:
            break
        phase = (step % (steps // 4 + 1)) / (steps // 4 + 1)
        temp = t_start * ((t_end / t_start) ** phase)

        i1 = np.random.randint(0, m)
        i2 = np.random.randint(0, m)
        if i1 == i2:
            continue
        u = eu[i1]
        v = ev[i1]
        x = eu[i2]
        y = ev[i2]
        if u == x or u == y or v == x or v == y:
            continue
        if np.random.randint(0, 2) == 0:
            if has_edge(adj, u, x) or has_edge(adj, v, y):
                continue
            replace_nb(adj, u, v, x)
            replace_nb(adj, x, y, u)
            replace_nb(adj, v, u, y)
            replace_nb(adj, y, x, v)
            na1, nb1, na2, nb2 = u, x, v, y
            swapped_mode = 0
        else:
            if has_edge(adj, u, y) or has_edge(adj, v, x):
                continue
            replace_nb(adj, u, v, y)
            replace_nb(adj, y, x, u)
            replace_nb(adj, v, u, x)
            replace_nb(adj, x, y, v)
            na1, nb1, na2, nb2 = u, y, v, x
            swapped_mode = 1

        nc4, nc8 = count_c4_c8(adj, n)
        if nc4 == 0 and nc8 == 0:
            # Adaptive early-abort cap: exact when improving or mildly worse, aborts fast on terrible moves
            cap = c16 + 400
            if cap < 600:
                cap = 600
            if cap > MAX_CAP:
                cap = MAX_CAP
            nc16 = count_c16_capped(adj, n, cap)
        else:
            nc16 = MAX_CAP

        nscore = nc4 * 500000 + nc8 * 50000 + nc16
        delta = nscore - score
        if delta <= 0 or (temp > 1e-6 and np.random.random() < math.exp(-delta / temp)):
            score = nscore
            c4, c8, c16 = nc4, nc8, nc16
            eu[i1], ev[i1] = (na1, nb1) if na1 < nb1 else (nb1, na1)
            eu[i2], ev[i2] = (na2, nb2) if na2 < nb2 else (nb2, na2)
            if score < best_score:
                best_score = score
                best_c4, best_c8, best_c16 = c4, c8, c16
                best_adj = adj.copy()
        else:
            if swapped_mode == 0:
                replace_nb(adj, u, x, v)
                replace_nb(adj, x, u, y)
                replace_nb(adj, v, y, u)
                replace_nb(adj, y, v, x)
            else:
                replace_nb(adj, u, y, v)
                replace_nb(adj, y, u, x)
                replace_nb(adj, v, x, u)
                replace_nb(adj, x, v, y)

    return best_score, best_c4, best_c8, best_c16, best_adj


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, nargs="+", default=[32, 34, 36, 38, 40, 42])
    ap.add_argument("--steps", type=int, default=8000)
    ap.add_argument("--rounds", type=int, default=8)
    ap.add_argument("--workers", type=int, default=12)
    args = ap.parse_args()

    from erdos64_sat_hunter import verify_exact_all_pow2

    print("=== ERDOS #64 ($1,000 PRIZE) — NUMBA V2 ADAPTIVE-C16 GRADIENT HUNTER ===", flush=True)
    t0 = time.perf_counter()
    sa_worker_v2(32, 50, 1)
    print(f"[CALIBRATION OK] Numba v2 JIT compiled in {time.perf_counter() - t0:.2f}s", flush=True)

    summary = {}
    for n in args.n:
        best_overall = (10**12, 0, 0, 0, None)
        t_n = time.perf_counter()
        for r in range(args.rounds):
            seeds = [100000 * n + 1000 * r + w for w in range(args.workers)]
            with ThreadPoolExecutor(max_workers=args.workers) as ex:
                results = list(ex.map(lambda s: sa_worker_v2(n, args.steps, s), seeds))
            results.sort(key=lambda x: x[0])
            if results[0][0] < best_overall[0]:
                best_overall = results[0]
            b_sc, b_c4, b_c8, b_c16, b_adj = best_overall
            print(
                f"  n={n:2d} round={r+1}/{args.rounds} | best: C4={b_c4}, C8={b_c8}, C16={b_c16} "
                f"({time.perf_counter() - t_n:.1f}s)",
                flush=True,
            )
            if b_sc == 0:
                adj_list = [[int(b_adj[u, j]) for j in range(3)] for u in range(n)]
                ok, msg = verify_exact_all_pow2(adj_list)
                tag = "BREAKTHROUGH COUNTEREXAMPLE" if ok else "RECORD"
                print(f"[{tag}] Erdos #64 n={n} C4=C8=C16=0! All-2^k check: {ok} ({msg})", flush=True)
                (OUT_DIR / f"erdos64_v2_hit_n{n}.json").write_text(
                    json.dumps({"n": n, "ok": ok, "msg": msg, "adj": adj_list}, indent=2),
                    encoding="utf-8",
                )
                if ok:
                    return
        summary[str(n)] = {
            "C4": int(best_overall[1]),
            "C8": int(best_overall[2]),
            "C16": int(best_overall[3]),
            "elapsed_sec": round(time.perf_counter() - t_n, 1),
        }
        (OUT_DIR / "erdos64_v2_summary.json").write_text(
            json.dumps(summary, indent=2), encoding="utf-8"
        )


if __name__ == "__main__":
    main()
