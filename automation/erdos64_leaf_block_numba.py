"""
Erdos #64 ($1,000) — 12-Thread Numba SA Leaf-Block Hunter (m = 13..31, odd m)

Searches for a finite graph B on odd m <= 31 vertices with:
  - deg(0) = 2 (single bridge port)
  - deg(v) = 3 for all v in 1..m-1
  - C4 = C8 = C16 = 0.

Any hit with C4 = C8 = C16 = 0 immediately yields a complete 3-regular
counterexample to the Erdos-Gyarfas conjecture by bridging two copies B1 -- B2!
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

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from erdos64_sat_hunter import verify_exact_all_pow2

OUT_DIR = ROOT / "results"
OUT_DIR.mkdir(parents=True, exist_ok=True)


@njit(nogil=True)
def count_c4_c8_leaf(adj, deg, m):
    c4 = 0
    c8 = 0
    for u in range(m):
        du = deg[u]
        for v in range(u + 1, m):
            dv = deg[v]
            common = 0
            for i in range(du):
                w = adj[u, i]
                for j in range(dv):
                    if adj[v, j] == w:
                        common += 1
            if common >= 2:
                c4 += (common * (common - 1)) // 2
    c4 //= 2

    stack_v = np.empty(10, dtype=np.int32)
    stack_i = np.empty(10, dtype=np.int32)
    vis = np.zeros(m, dtype=np.uint8)
    for s in range(m - 7):
        vis[:] = 0
        vis[s] = 1
        stack_v[0] = s
        stack_i[0] = 0
        depth = 0
        while depth >= 0:
            u = stack_v[depth]
            idx = stack_i[depth]
            if idx == deg[u]:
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
def count_c16_capped_leaf(adj, deg, m, cap):
    if m < 16:
        return 0
    c16 = 0
    stack_v = np.empty(18, dtype=np.int32)
    stack_i = np.empty(18, dtype=np.int32)
    vis = np.zeros(m, dtype=np.uint8)
    for s in range(m - 15):
        vis[:] = 0
        vis[s] = 1
        stack_v[0] = s
        stack_i[0] = 0
        depth = 0
        while depth >= 0:
            u = stack_v[depth]
            idx = stack_i[depth]
            if idx == deg[u]:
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
def has_edge_leaf(adj, deg, u, v):
    for i in range(deg[u]):
        if adj[u, i] == v:
            return True
    return False


@njit(nogil=True)
def replace_nb_leaf(adj, deg, u, old_v, new_v):
    for i in range(deg[u]):
        if adj[u, i] == old_v:
            adj[u, i] = new_v
            return


@njit(nogil=True)
def sa_leaf_worker(m, steps, seed):
    np.random.seed(seed)
    deg = np.full(m, 3, dtype=np.int32)
    deg[0] = 2

    # Build a simple graph with deg(0)=2, deg(1..m-1)=3 via configuration model
    num_stubs = 3 * m - 1
    num_edges = num_stubs // 2
    stubs = np.empty(num_stubs, dtype=np.int32)
    pos = 0
    for u in range(m):
        for _ in range(deg[u]):
            stubs[pos] = u
            pos += 1

    adj = np.full((m, 3), -1, dtype=np.int32)
    eu = np.empty(num_edges, dtype=np.int32)
    ev = np.empty(num_edges, dtype=np.int32)

    for _attempt in range(2000):
        # Fisher-Yates shuffle
        for i in range(num_stubs - 1, 0, -1):
            j = np.random.randint(0, i + 1)
            tmp = stubs[i]
            stubs[i] = stubs[j]
            stubs[j] = tmp

        adj[:, :] = -1
        cnt = np.zeros(m, dtype=np.int32)
        ok = True
        for e in range(num_edges):
            a = stubs[2 * e]
            b = stubs[2 * e + 1]
            if a == b:
                ok = False
                break
            dup = False
            for k in range(cnt[a]):
                if adj[a, k] == b:
                    dup = True
                    break
            if dup:
                ok = False
                break
            adj[a, cnt[a]] = b
            cnt[a] += 1
            adj[b, cnt[b]] = a
            cnt[b] += 1
            if a < b:
                eu[e] = a
                ev[e] = b
            else:
                eu[e] = b
                ev[e] = a
        if ok:
            break

    MAX_CAP = 50000
    c4, c8 = count_c4_c8_leaf(adj, deg, m)
    c16 = count_c16_capped_leaf(adj, deg, m, MAX_CAP) if (c4 == 0 and c8 == 0) else MAX_CAP
    score = c4 * 500000 + c8 * 50000 + c16

    best_score = score
    best_c4, best_c8, best_c16 = c4, c8, c16
    best_adj = adj.copy()

    t_start = 40.0
    t_end = 0.05

    for step in range(steps):
        if best_score == 0:
            break
        frac = step / float(steps)
        temp = t_start * ((t_end / t_start) ** frac)

        i1 = np.random.randint(0, num_edges)
        i2 = np.random.randint(0, num_edges - 1)
        if i2 >= i1:
            i2 += 1
        u, v = eu[i1], ev[i1]
        x, y = eu[i2], ev[i2]
        if u == x or u == y or v == x or v == y:
            continue

        if np.random.randint(0, 2) == 0:
            if has_edge_leaf(adj, deg, u, x) or has_edge_leaf(adj, deg, v, y):
                continue
            replace_nb_leaf(adj, deg, u, v, x)
            replace_nb_leaf(adj, deg, x, y, u)
            replace_nb_leaf(adj, deg, v, u, y)
            replace_nb_leaf(adj, deg, y, x, v)
            na1, nb1, na2, nb2 = u, x, v, y
            swapped_mode = 0
        else:
            if has_edge_leaf(adj, deg, u, y) or has_edge_leaf(adj, deg, v, x):
                continue
            replace_nb_leaf(adj, deg, u, v, y)
            replace_nb_leaf(adj, deg, y, x, u)
            replace_nb_leaf(adj, deg, v, u, x)
            replace_nb_leaf(adj, deg, x, y, v)
            na1, nb1, na2, nb2 = u, y, v, x
            swapped_mode = 1

        nc4, nc8 = count_c4_c8_leaf(adj, deg, m)
        if nc4 == 0 and nc8 == 0:
            cap = c16 + 400
            if cap < 600:
                cap = 600
            if cap > MAX_CAP:
                cap = MAX_CAP
            nc16 = count_c16_capped_leaf(adj, deg, m, cap)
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
                replace_nb_leaf(adj, deg, u, x, v)
                replace_nb_leaf(adj, deg, x, u, y)
                replace_nb_leaf(adj, deg, v, y, u)
                replace_nb_leaf(adj, deg, y, v, x)
            else:
                replace_nb_leaf(adj, deg, u, y, v)
                replace_nb_leaf(adj, deg, y, u, x)
                replace_nb_leaf(adj, deg, v, x, u)
                replace_nb_leaf(adj, deg, x, v, y)

    return best_score, best_c4, best_c8, best_c16, best_adj


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--m", type=int, nargs="+", default=[13, 15, 17, 19, 21, 23, 25, 27, 29, 31])
    ap.add_argument("--steps", type=int, default=200000)
    ap.add_argument("--rounds", type=int, default=8)
    ap.add_argument("--workers", type=int, default=12)
    args = ap.parse_args()

    print("=== ERDOS #64 ($1,000) — NUMBA SA LEAF-BLOCK HUNTER (m <= 31, odd m) ===", flush=True)
    t0 = time.perf_counter()
    sa_leaf_worker(13, 50, 1)
    print(f"[CALIBRATION OK] JIT compiled in {time.perf_counter() - t0:.2f}s", flush=True)

    summary = {}
    for m in args.m:
        best_overall = (10**12, 0, 0, 0, None)
        t_m = time.perf_counter()
        for r in range(args.rounds):
            seeds = [100000 * m + 1000 * r + w for w in range(args.workers)]
            with ThreadPoolExecutor(max_workers=args.workers) as ex:
                results = list(ex.map(lambda s: sa_leaf_worker(m, args.steps, s), seeds))
            results.sort(key=lambda x: x[0])
            if results[0][0] < best_overall[0]:
                best_overall = results[0]
            b_sc, b_c4, b_c8, b_c16, b_adj = best_overall
            print(
                f"  m={m:2d} round={r+1}/{args.rounds} | best: C4={b_c4}, C8={b_c8}, C16={b_c16} "
                f"({time.perf_counter() - t_m:.1f}s)",
                flush=True,
            )
            if b_sc == 0:
                adj_list = [[int(b_adj[u, j]) for j in range(2 if u == 0 else 3)] for u in range(m)]
                full_adj = [list(nbrs) for nbrs in adj_list] + [[x + m for x in nbrs] for nbrs in adj_list]
                full_adj[0].append(m)
                full_adj[m].append(0)
                ok, msg = verify_exact_all_pow2(full_adj)
                print(
                    f"[BREAKTHROUGH] m={m} LEAF-BLOCK C4=C8=C16=0! Full 2m={2*m} cubic check: {ok} ({msg})",
                    flush=True,
                )
                (OUT_DIR / f"erdos64_leaf_block_HIT_m{m}.json").write_text(
                    json.dumps(
                        {"m": m, "n_full": 2 * m, "ok": ok, "msg": msg, "block_adj": adj_list, "full_cubic_adj": full_adj},
                        indent=2,
                    ),
                    encoding="utf-8",
                )
                if ok:
                    return
        summary[str(m)] = {
            "C4": int(best_overall[1]),
            "C8": int(best_overall[2]),
            "C16": int(best_overall[3]),
            "elapsed_sec": round(time.perf_counter() - t_m, 1),
        }
        (OUT_DIR / "erdos64_leaf_block_numba_summary.json").write_text(
            json.dumps(summary, indent=2), encoding="utf-8"
        )


if __name__ == "__main__":
    main()
