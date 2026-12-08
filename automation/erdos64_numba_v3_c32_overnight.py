"""
Erdos #64 ($1,000 PRIZE) — Numba JIT 12-Thread Cubic Hunter v3 (C32 + C64 Penalized!)
Starts from C4=C8=C16=0 seed graphs (e.g. n=86 record) and minimizes C32 (and C64)
using exact C4/C8/C16 + fast uniform-vertex self-avoiding walk (SAW) C32/C64 estimator,
while allowing controlled C16 tunneling (c16 <= 3) to escape local minima.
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
def sample_c32_c64_saw(adj, n, walks_per_v, rng_state):
    """
    Uniform-vertex Self-Avoiding Walk (SAW) estimator for C32 and C64.
    Runs `walks_per_v` walks starting at every vertex u in 0..n-1.
    Returns (c32_hits, c64_hits, new_rng_state).
    """
    c32_hits = 0
    c64_hits = 0
    vis = np.zeros(n, dtype=np.int32)
    stamp = 0
    state = rng_state
    do_c64 = n >= 64

    for start in range(n):
        for _ in range(walks_per_v):
            stamp += 1
            if stamp > 2000000000:
                vis[:] = 0
                stamp = 1
            vis[start] = stamp
            # First step: pick one of 3 neighbors
            state = (state * np.uint64(6364136223846793005) + np.uint64(1442695040888963407))
            curr = adj[start, int((state >> np.uint64(33)) % np.uint64(3))]
            vis[curr] = stamp
            alive = True
            for step in range(2, 32):
                # Find unvisited neighbors (at most 2 in a cubic graph)
                c0 = -1
                c1 = -1
                cnt = 0
                for j in range(3):
                    nb = adj[curr, j]
                    if vis[nb] != stamp:
                        if cnt == 0:
                            c0 = nb
                        else:
                            c1 = nb
                        cnt += 1
                if cnt == 0:
                    alive = False
                    break
                elif cnt == 1:
                    curr = c0
                else:
                    state = (state * np.uint64(6364136223846793005) + np.uint64(1442695040888963407))
                    curr = c0 if ((state >> np.uint64(33)) & np.uint64(1)) == 0 else c1
                vis[curr] = stamp

            if not alive:
                continue

            # Now we have a simple path of 32 vertices (start -> ... -> curr)
            if has_edge(adj, curr, start):
                c32_hits += 1
                continue

            if do_c64:
                for step in range(32, 64):
                    c0 = -1
                    c1 = -1
                    cnt = 0
                    for j in range(3):
                        nb = adj[curr, j]
                        if vis[nb] != stamp:
                            if cnt == 0:
                                c0 = nb
                            else:
                                c1 = nb
                            cnt += 1
                    if cnt == 0:
                        alive = False
                        break
                    elif cnt == 1:
                        curr = c0
                    else:
                        state = (state * np.uint64(6364136223846793005) + np.uint64(1442695040888963407))
                        curr = c0 if ((state >> np.uint64(33)) & np.uint64(1)) == 0 else c1
                    vis[curr] = stamp
                if alive and has_edge(adj, curr, start):
                    c64_hits += 1

    return c32_hits, c64_hits, state


@njit(nogil=True)
def sa_worker_v3(init_adj, steps, seed, walks_per_v, perturb_swaps):
    n = init_adj.shape[0]
    np.random.seed(seed)
    rng_state = np.uint64(seed * 2654435761 + 123456789)
    adj = init_adj.copy()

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

    # Optional initial perturbation to diversify workers
    for _ in range(perturb_swaps):
        i1 = np.random.randint(0, m)
        i2 = np.random.randint(0, m)
        if i1 == i2:
            continue
        u, v = eu[i1], ev[i1]
        x, y = eu[i2], ev[i2]
        if u == x or u == y or v == x or v == y:
            continue
        if np.random.randint(0, 2) == 0:
            if has_edge(adj, u, x) or has_edge(adj, v, y):
                continue
            replace_nb(adj, u, v, x)
            replace_nb(adj, x, y, u)
            replace_nb(adj, v, u, y)
            replace_nb(adj, y, x, v)
            eu[i1], ev[i1] = (u, x) if u < x else (x, u)
            eu[i2], ev[i2] = (v, y) if v < y else (y, v)
        else:
            if has_edge(adj, u, y) or has_edge(adj, v, x):
                continue
            replace_nb(adj, u, v, y)
            replace_nb(adj, y, x, u)
            replace_nb(adj, v, u, x)
            replace_nb(adj, x, y, v)
            eu[i1], ev[i1] = (u, y) if u < y else (y, u)
            eu[i2], ev[i2] = (v, x) if v < x else (x, v)

    MAX_C16 = 200
    c4, c8 = count_c4_c8(adj, n)
    if c4 == 0 and c8 == 0:
        c16 = count_c16_capped(adj, n, MAX_C16)
    else:
        c16 = MAX_C16

    if c4 == 0 and c8 == 0 and c16 <= 3:
        c32, c64, rng_state = sample_c32_c64_saw(adj, n, walks_per_v, rng_state)
    else:
        c32 = n * walks_per_v
        c64 = n * walks_per_v

    score = c4 * 10000000 + c8 * 1000000 + c16 * 5000 + c32 * 10 + c64

    best_score = score
    best_c4 = c4
    best_c8 = c8
    best_c16 = c16
    best_c32 = c32
    best_c64 = c64
    best_adj = adj.copy()

    t_start = 400.0
    t_end = 1.0
    period = steps // 4 + 1

    for step in range(steps):
        if best_c4 == 0 and best_c8 == 0 and best_c16 == 0 and best_c32 == 0 and best_c64 == 0:
            break
        phase = (step % period) / period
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
            cap = c16 + 15
            if cap < 20:
                cap = 20
            if cap > MAX_C16:
                cap = MAX_C16
            nc16 = count_c16_capped(adj, n, cap)
            if nc16 <= 3:
                nc32, nc64, rng_state = sample_c32_c64_saw(adj, n, walks_per_v, rng_state)
            else:
                nc32 = n * walks_per_v
                nc64 = n * walks_per_v
        else:
            nc16 = MAX_C16
            nc32 = n * walks_per_v
            nc64 = n * walks_per_v

        nscore = nc4 * 10000000 + nc8 * 1000000 + nc16 * 5000 + nc32 * 10 + nc64
        delta = nscore - score
        if delta <= 0 or (temp > 1e-6 and np.random.random() < math.exp(-delta / temp)):
            score = nscore
            c4, c8, c16, c32, c64 = nc4, nc8, nc16, nc32, nc64
            eu[i1], ev[i1] = (na1, nb1) if na1 < nb1 else (nb1, na1)
            eu[i2], ev[i2] = (na2, nb2) if na2 < nb2 else (nb2, na2)
            if score < best_score:
                best_score = score
                best_c4, best_c8, best_c16 = c4, c8, c16
                best_c32, best_c64 = c32, c64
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

    return best_score, best_c4, best_c8, best_c16, best_c32, best_c64, best_adj


def load_seed_adj(seed_path: Path):
    data = json.loads(seed_path.read_text(encoding="utf-8"))
    adj_list = data["adj"]
    n = len(adj_list)
    arr = np.array(adj_list, dtype=np.int32)
    assert arr.shape == (n, 3), f"Expected ({n}, 3), got {arr.shape}"
    return n, arr


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=str, default="automation/results/erdos64_v2_hit_n86.json")
    ap.add_argument("--steps", type=int, default=200000)
    ap.add_argument("--rounds", type=int, default=24)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--walks-per-v", type=int, default=16)
    ap.add_argument("--eval-walks-per-v", type=int, default=200)
    args = ap.parse_args()

    from erdos64_sat_hunter import verify_exact_all_pow2

    seed_path = Path(args.seed)
    if not seed_path.is_absolute():
        seed_path = ROOT / seed_path
    n, seed_adj = load_seed_adj(seed_path)

    print("=== ERDOS #64 ($1,000 PRIZE) — NUMBA V3 C32/C64 SAW-GRADIENT HUNTER ===", flush=True)
    t0 = time.perf_counter()
    sa_worker_v3(seed_adj, 20, 1, 4, 0)
    print(f"[CALIBRATION OK] Numba v3 JIT compiled in {time.perf_counter() - t0:.2f}s", flush=True)

    # Baseline evaluation on seed
    b_c4, b_c8 = count_c4_c8(seed_adj, n)
    b_c16 = count_c16_capped(seed_adj, n, 1000)
    base_c32, base_c64, _ = sample_c32_c64_saw(seed_adj, n, args.eval_walks_per_v, np.uint64(42))
    total_eval_walks = n * args.eval_walks_per_v
    print(
        f"[SEED n={n}] C4={b_c4}, C8={b_c8}, C16={b_c16} | "
        f"Eval({total_eval_walks} walks): C32_hits={base_c32} ({100.0*base_c32/total_eval_walks:.3f}%), "
        f"C64_hits={base_c64} ({100.0*base_c64/total_eval_walks:.3f}%)",
        flush=True,
    )

    best_adj = seed_adj.copy()
    best_eval_c32 = int(base_c32)
    best_eval_c64 = int(base_c64)
    best_c16 = int(b_c16)
    t_start = time.perf_counter()

    summary = {
        "n": n,
        "seed": str(args.seed),
        "total_eval_walks": total_eval_walks,
        "baseline_c32_hits": best_eval_c32,
        "baseline_c64_hits": best_eval_c64,
        "rounds": [],
    }

    for r in range(args.rounds):
        tasks = []
        for w in range(args.workers):
            w_seed = 900000 * n + 1000 * r + w + 7
            # Half continue from best_adj (some unperturbed, some lightly perturbed),
            # half restart from seed_adj with light perturbation for diversity
            if w < args.workers // 2:
                init_g = best_adj
                perturb = 0 if w < 3 else (w - 2) * 2
            else:
                init_g = seed_adj if (w % 2 == 0) else best_adj
                perturb = (w - args.workers // 2 + 1) * 3
            tasks.append((init_g, args.steps, w_seed, args.walks_per_v, perturb))

        with ThreadPoolExecutor(max_workers=args.workers) as ex:
            results = list(ex.map(lambda t: sa_worker_v3(*t), tasks))

        # High-precision re-evaluation of all C4=C8=C16=0 candidates
        improved = False
        round_best_c16 = 999
        round_best_c32 = total_eval_walks
        round_best_c64 = total_eval_walks

        for sc, c4, c8, c16, c32_s, c64_s, cand_adj in results:
            if c4 == 0 and c8 == 0 and c16 < round_best_c16:
                round_best_c16 = int(c16)
            if c4 == 0 and c8 == 0 and c16 == 0:
                ec32, ec64, _ = sample_c32_c64_saw(cand_adj, n, args.eval_walks_per_v, np.uint64(42))
                if ec32 < round_best_c32 or (ec32 == round_best_c32 and ec64 < round_best_c64):
                    round_best_c32 = int(ec32)
                    round_best_c64 = int(ec64)
                if ec32 < best_eval_c32 or (ec32 == best_eval_c32 and ec64 < best_eval_c64):
                    best_eval_c32 = int(ec32)
                    best_eval_c64 = int(ec64)
                    best_c16 = 0
                    best_adj = cand_adj.copy()
                    improved = True

                if ec32 == 0:
                    adj_list = [[int(cand_adj[u, j]) for j in range(3)] for u in range(n)]
                    ok, msg = verify_exact_all_pow2(adj_list)
                    tag = "BREAKTHROUGH COUNTEREXAMPLE" if ok else "C32_ZERO_CANDIDATE"
                    print(f"[{tag}] Erdos #64 n={n}! All-2^k check: {ok} ({msg})", flush=True)
                    (OUT_DIR / f"erdos64_v3_hit_n{n}.json").write_text(
                        json.dumps({"n": n, "ok": ok, "msg": msg, "adj": adj_list}, indent=2),
                        encoding="utf-8",
                    )
                    if ok:
                        return

        elapsed = time.perf_counter() - t_start
        print(
            f"  n={n} round={r+1:2d}/{args.rounds} | "
            f"best(eval {total_eval_walks}): C4=0, C8=0, C16={best_c16}, "
            f"C32_hits={best_eval_c32} ({100.0*best_eval_c32/total_eval_walks:.3f}%), "
            f"C64_hits={best_eval_c64} | round_best_c32={round_best_c32} "
            f"{'[IMPROVED!]' if improved else ''} ({elapsed:.1f}s)",
            flush=True,
        )

        if improved:
            adj_list = [[int(best_adj[u, j]) for j in range(3)] for u in range(n)]
            (OUT_DIR / f"erdos64_v3_best_n{n}.json").write_text(
                json.dumps(
                    {
                        "n": n,
                        "c4": 0,
                        "c8": 0,
                        "c16": 0,
                        "eval_walks": total_eval_walks,
                        "eval_c32_hits": best_eval_c32,
                        "eval_c64_hits": best_eval_c64,
                        "adj": adj_list,
                    },
                    indent=2,
                ),
                encoding="utf-8",
            )

        summary["rounds"].append(
            {
                "round": r + 1,
                "best_eval_c32": best_eval_c32,
                "best_eval_c64": best_eval_c64,
                "round_best_c32": round_best_c32,
                "elapsed_sec": round(elapsed, 1),
            }
        )
        summary["best_eval_c32"] = best_eval_c32
        summary["best_eval_c64"] = best_eval_c64
        (OUT_DIR / f"erdos64_v3_summary_n{n}.json").write_text(
            json.dumps(summary, indent=2), encoding="utf-8"
        )


if __name__ == "__main__":
    main()
