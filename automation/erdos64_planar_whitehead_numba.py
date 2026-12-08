"""
Erdős Problem #64 — Planar Cubic Graph Hunter via Whitehead (I-H) Edge-Flips (Numba).
Explores 3-regular PLANAR graphs (non-expanders, O(sqrt(n)) separators, inspired by
Markström's 24-vertex planar C4=C8=0 graph).

Maintains a planar rotation system (cyclic clockwise neighbor order at each vertex)
and applies O(1) Whitehead I-H flips that preserve planarity, simplicity, and 3-regularity.
Optimizes exact C4, C8, C16 + SAW-estimated C32/C64 simultaneously!
"""
import argparse
import json
import os
import time
import numpy as np
from numba import njit, prange

def build_planar_prism_ladder(n):
    """
    Build a valid 3-regular planar graph with clockwise rotation system on even n >= 6.
    Uses the circular prism Y_{n/2}: two cycles 0..k-1 (outer, CW) and k..2k-1 (inner, CCW)
    connected by spokes i -- (k + i).
    """
    assert n >= 6 and n % 2 == 0
    k = n // 2
    adj = np.zeros((n, 3), dtype=np.int32)
    for i in range(k):
        nxt = (i + 1) % k
        prv = (i - 1) % k
        # Outer ring i: spoke goes inward (k+i), CW goes to nxt, CCW goes to prv
        # Clockwise around outer vertex i: (nxt, k+i, prv)
        adj[i, 0] = nxt
        adj[i, 1] = k + i
        adj[i, 2] = prv
        # Inner ring k+i: spoke goes outward (i), CW around inner vertex is (i, k+nxt, k+prv)?
        # Check face: outer edge i->nxt, then spoke nxt->k+nxt, then inner edge k+nxt->k+i, then spoke k+i->i.
        # At i: coming from k+i, turning right (CW) goes to nxt -> matches (nxt, k+i, prv) where next CW after prv is nxt?
        # Let's make sure the dual face count = n/2 + 2 (Euler's formula V - E + F = 2 => F = n/2 + 2).
        adj[k + i, 0] = i
        adj[k + i, 1] = k + prv
        adj[k + i, 2] = k + nxt
    # Verify Euler's formula F = n/2 + 2
    f = count_faces(adj)
    if f != n // 2 + 2:
        # Flip inner orientation
        for i in range(k):
            adj[k + i, 1], adj[k + i, 2] = adj[k + i, 2], adj[k + i, 1]
        f = count_faces(adj)
    assert f == n // 2 + 2, f"Planar embedding check failed: F={f}, expected {n//2+2}"
    return adj

def count_faces(adj):
    """Count faces in the combinatorial rotation system (verify genus 0: V - E + F = 2)."""
    n = adj.shape[0]
    visited = set()
    faces = 0
    for u in range(n):
        for slot in range(3):
            v = int(adj[u, slot])
            if (u, v) in visited:
                continue
            faces += 1
            cu, cv = u, v
            while (cu, cv) not in visited:
                visited.add((cu, cv))
                # Find cu in adj[cv], take next clockwise neighbor
                row = adj[cv]
                if row[0] == cu:
                    nxt = int(row[1])
                elif row[1] == cu:
                    nxt = int(row[2])
                else:
                    nxt = int(row[0])
                cu, cv = cv, nxt
    return faces

@njit(inline="always")
def find_slot(adj, u, target):
    if adj[u, 0] == target:
        return 0
    if adj[u, 1] == target:
        return 1
    return 2

@njit(inline="always")
def whitehead_flip(adj, u, slot_v):
    """
    Attempt Whitehead I-H flip on directed edge (u, v) where v = adj[u, slot_v].
    Around u (CW): (v, a, b)
    Around v (CW): (u, c, d)
    After flip:
      Around u (CW): (v, b, c)
      Around v (CW): (u, d, a)
      At a: replace u -> v
      At c: replace v -> u
    Returns (ok, v, a, b, c, d, slot_u_in_v, slot_u_in_a, slot_v_in_c).
    """
    v = adj[u, slot_v]
    a = adj[u, (slot_v + 1) % 3]
    b = adj[u, (slot_v + 2) % 3]

    su = find_slot(adj, v, u)
    c = adj[v, (su + 1) % 3]
    d = adj[v, (su + 2) % 3]

    # Simplicity check: u and v must share no common neighbor
    if a == c or a == d or b == c or b == d:
        return False, v, a, b, c, d, su, 0, 0

    # Also check a != v, b != v, c != u, d != u (already guaranteed for simple graph)
    sa = find_slot(adj, a, u)
    sc = find_slot(adj, c, v)

    # Apply flip
    adj[u, 0] = v; adj[u, 1] = b; adj[u, 2] = c
    adj[v, 0] = u; adj[v, 1] = d; adj[v, 2] = a
    adj[a, sa] = v
    adj[c, sc] = u
    return True, v, a, b, c, d, su, sa, sc

@njit(inline="always")
def undo_whitehead_flip(adj, u, slot_v, v, a, b, c, d, su, sa, sc):
    adj[u, slot_v] = v
    adj[u, (slot_v + 1) % 3] = a
    adj[u, (slot_v + 2) % 3] = b
    adj[v, su] = u
    adj[v, (su + 1) % 3] = c
    adj[v, (su + 2) % 3] = d
    adj[a, sa] = u
    adj[c, sc] = v

@njit
def count_c4_c8_c16_exact(adj):
    """Exact count of simple C4, C8, C16 in a 3-regular graph (fast DFS for n <= 200)."""
    n = adj.shape[0]
    c4 = 0
    c8 = 0
    c16 = 0
    # Use vertex ordering s < v to count each cycle twice (2 orientations), then divide by 2.
    # For C4 and C8, simple bounded DFS; for C16, exact DFS with distance-to-start pruning!
    dist = np.empty(n, dtype=np.int16)
    q = np.empty(n, dtype=np.int32)
    vis = np.zeros(n, dtype=np.uint8)
    stack_u = np.empty(18, dtype=np.int32)
    stack_i = np.empty(18, dtype=np.int8)

    for s in range(n - 3):
        # BFS up to depth 8 within vertices >= s
        for i in range(s, n):
            dist[i] = -1
        dist[s] = 0
        qh = 0; qt = 1
        q[0] = s
        while qh < qt:
            u = q[qh]; qh += 1
            du = dist[u]
            if du == 8:
                continue
            for k in range(3):
                w = adj[u, k]
                if w > s and dist[w] == -1:
                    dist[w] = du + 1
                    q[qt] = w
                    qt += 1

        # Neighbors of s with > s
        sn0 = adj[s, 0]; sn1 = adj[s, 1]; sn2 = adj[s, 2]
        vis[s] = 1
        for k0 in range(3):
            first = adj[s, k0]
            if first <= s:
                continue
            vis[first] = 1
            depth = 1
            stack_u[1] = first
            stack_i[1] = 0
            while depth >= 1:
                u = stack_u[depth]
                idx = stack_i[depth]
                if idx == 3:
                    vis[u] = 0
                    depth -= 1
                    continue
                w = adj[u, idx]
                stack_i[depth] = idx + 1
                if w <= s:
                    continue
                if vis[w]:
                    continue
                nd = depth + 1
                # Check if w is neighbor of s -> closes cycle of length nd + 1
                if w == sn0 or w == sn1 or w == sn2:
                    cyc_len = nd + 1
                    if cyc_len == 4:
                        c4 += 1
                    elif cyc_len == 8:
                        c8 += 1
                    elif cyc_len == 16:
                        c16 += 1
                if nd < 15:
                    # Prune if cannot reach s within 16 - nd steps
                    rem = 16 - nd
                    if rem <= 8:
                        dw = dist[w]
                        if dw == -1 or dw > rem:
                            continue
                    vis[w] = 1
                    depth = nd
                    stack_u[depth] = w
                    stack_i[depth] = 0
            vis[first] = 0
        vis[s] = 0

    return c4 // 2, c8 // 2, c16 // 2

@njit
def saw_c32_hits(adj, walks_per_v, seed):
    """Fast uniform-vertex Self-Avoiding Walk estimator for C32 and C64."""
    n = adj.shape[0]
    vis = np.zeros(n, dtype=np.int32)
    c32 = 0
    c64 = 0
    st = np.uint64(seed)
    stamp = 0
    for s in range(n):
        sn0 = adj[s, 0]; sn1 = adj[s, 1]; sn2 = adj[s, 2]
        for _ in range(walks_per_v):
            stamp += 1
            vis[s] = stamp
            u = s
            for step in range(1, 64):
                # Pick random unvisited neighbor
                c0 = adj[u, 0]; c1 = adj[u, 1]; c2 = adj[u, 2]
                m0 = 1 if vis[c0] != stamp else 0
                m1 = 1 if vis[c1] != stamp else 0
                m2 = 1 if vis[c2] != stamp else 0
                tot = m0 + m1 + m2
                if tot == 0:
                    break
                st ^= st >> np.uint64(12)
                st ^= st << np.uint64(25)
                st ^= st >> np.uint64(27)
                r = int((st * np.uint64(2685821657736338717)) >> np.uint64(60)) % tot
                if m0:
                    if r == 0:
                        w = c0
                    else:
                        r -= 1
                        w = c1 if (m1 and r == 0) else c2
                elif m1:
                    w = c1 if r == 0 else c2
                else:
                    w = c2
                vis[w] = stamp
                u = w
                if step == 31:
                    if u == sn0 or u == sn1 or u == sn2:
                        c32 += 1
                elif step == 63:
                    if u == sn0 or u == sn1 or u == sn2:
                        c64 += 1
    return c32, c64

@njit(parallel=True)
def run_planar_sa_round(init_adjs, steps, t_start, t_end, w_c32, base_seed):
    n_threads = init_adjs.shape[0]
    n = init_adjs.shape[1]
    out_adjs = init_adjs.copy()
    best_adjs = init_adjs.copy()
    best_stats = np.zeros((n_threads, 5), dtype=np.int64)  # [score, c4, c8, c16, c32]

    for tid in prange(n_threads):
        adj = out_adjs[tid]
        st = np.uint64(base_seed + tid * 999983 + 17)

        c4, c8, c16 = count_c4_c8_c16_exact(adj)
        c32 = 0
        if w_c32 > 0.0 and c4 == 0 and c8 == 0 and c16 <= 3:
            c32, _ = saw_c32_hits(adj, 24, st ^ np.uint64(12345))
        cur_e = c4 * 100.0 + c8 * 35.0 + c16 * 8.0 + c32 * w_c32

        best_e = cur_e
        best_c4 = c4; best_c8 = c8; best_c16 = c16; best_c32 = c32
        best_adjs[tid] = adj.copy()

        for step in range(steps):
            st ^= st >> np.uint64(12)
            st ^= st << np.uint64(25)
            st ^= st >> np.uint64(27)
            r = (st * np.uint64(2685821657736338717)) >> np.uint64(33)
            u = int(r % np.uint64(n))
            sv = int((r >> np.uint64(16)) % np.uint64(3))

            ok, v, a, b, c, d, su, sa, sc = whitehead_flip(adj, u, sv)
            if not ok:
                continue

            nc4, nc8, nc16 = count_c4_c8_c16_exact(adj)
            nc32 = 0
            if w_c32 > 0.0 and nc4 == 0 and nc8 == 0 and nc16 <= 3:
                nc32, _ = saw_c32_hits(adj, 24, st ^ np.uint64(step + 7))
            new_e = nc4 * 100.0 + nc8 * 35.0 + nc16 * 8.0 + nc32 * w_c32

            de = new_e - cur_e
            accept = False
            if de <= 0.0:
                accept = True
            else:
                frac = step / float(steps)
                temp = t_start * ((t_end / t_start) ** frac)
                st ^= st >> np.uint64(12)
                st ^= st << np.uint64(25)
                st ^= st >> np.uint64(27)
                u01 = float((st * np.uint64(2685821657736338717)) >> np.uint64(11)) * (1.0 / 9007199254740992.0)
                if u01 < np.exp(-de / temp):
                    accept = True

            if accept:
                cur_e = new_e
                c4 = nc4; c8 = nc8; c16 = nc16; c32 = nc32
                if cur_e < best_e:
                    best_e = cur_e
                    best_c4 = c4; best_c8 = c8; best_c16 = c16; best_c32 = c32
                    best_adjs[tid] = adj.copy()
            else:
                undo_whitehead_flip(adj, u, sv, v, a, b, c, d, su, sa, sc)

        best_stats[tid, 0] = int(best_e * 100)
        best_stats[tid, 1] = best_c4
        best_stats[tid, 2] = best_c8
        best_stats[tid, 3] = best_c16
        best_stats[tid, 4] = best_c32

    return best_adjs, best_stats

def is_connected_simple_cubic(adj):
    n = adj.shape[0]
    for u in range(n):
        nbs = set(int(x) for x in adj[u])
        if len(nbs) != 3 or u in nbs:
            return False
        for v in nbs:
            if u not in adj[v]:
                return False
    vis = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            iv = int(v)
            if iv not in vis:
                vis.add(iv)
                stack.append(iv)
    return len(vis) == n

@njit
def has_exact_cycle_len(adj, target_len, node_limit):
    """Exact DFS with BFS-distance pruning to test if simple cycle of length target_len exists."""
    n = adj.shape[0]
    half = target_len // 2
    dist = np.empty(n, dtype=np.int16)
    q = np.empty(n, dtype=np.int32)
    vis = np.zeros(n, dtype=np.uint8)
    stack_u = np.empty(target_len + 2, dtype=np.int32)
    stack_i = np.empty(target_len + 2, dtype=np.int8)
    nodes = 0
    for s in range(n - target_len + 1):
        for i in range(s, n):
            dist[i] = -1
        dist[s] = 0
        qh = 0; qt = 1
        q[0] = s
        while qh < qt:
            u = q[qh]; qh += 1
            du = dist[u]
            if du == half:
                continue
            for k in range(3):
                w = adj[u, k]
                if w > s and dist[w] == -1:
                    dist[w] = du + 1
                    q[qt] = w
                    qt += 1
        sn0 = adj[s, 0]; sn1 = adj[s, 1]; sn2 = adj[s, 2]
        vis[s] = 1
        for k0 in range(3):
            first = adj[s, k0]
            if first <= s:
                continue
            vis[first] = 1
            depth = 1
            stack_u[1] = first
            stack_i[1] = 0
            while depth >= 1:
                u = stack_u[depth]
                idx = stack_i[depth]
                if idx == 3:
                    vis[u] = 0
                    depth -= 1
                    continue
                w = adj[u, idx]
                stack_i[depth] = idx + 1
                if w <= s or vis[w]:
                    continue
                nd = depth + 1
                if nd == target_len - 1:
                    if w == sn0 or w == sn1 or w == sn2:
                        vis[first] = 0
                        vis[s] = 0
                        return 1
                    continue
                rem = target_len - nd
                if rem <= half:
                    dw = dist[w]
                    if dw == -1 or dw > rem:
                        continue
                nodes += 1
                if nodes > node_limit:
                    return -1
                vis[w] = 1
                depth = nd
                stack_u[depth] = w
                stack_i[depth] = 0
            vis[first] = 0
        vis[s] = 0
    return 0

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--ns", type=str, default="60,70,80,90")
    ap.add_argument("--threads", type=int, default=4)
    ap.add_argument("--steps", type=int, default=20000)
    ap.add_argument("--rounds", type=int, default=6)
    ap.add_argument("--w-c32", type=float, default=0.5)
    ap.add_argument("--t-start", type=float, default=30.0)
    ap.add_argument("--t-end", type=float, default=0.25)
    ap.add_argument("--out-dir", type=str, default="automation/results")
    args = ap.parse_args()

    os.makedirs(args.out_dir, exist_ok=True)
    ns = [int(x) for x in args.ns.split(",")]
    print("=== Erdős #64 Planar Cubic Whitehead-Flip Hunter ===", flush=True)

    # Warmup compile
    t0 = time.time()
    w_adj = np.stack([build_planar_prism_ladder(24) for _ in range(args.threads)], axis=0)
    run_planar_sa_round(w_adj, 100, 10.0, 0.5, 0.0, 1)
    print(f"Compiled in {time.time()-t0:.2f}s\n", flush=True)

    summary = []
    for n in ns:
        t_n = time.time()
        base = build_planar_prism_ladder(n)
        pool = np.stack([base.copy() for _ in range(args.threads)], axis=0)
        rng = np.random.default_rng(42 + n)
        for tid in range(args.threads):
            for _ in range(n * 20):
                u = int(rng.integers(0, n))
                sv = int(rng.integers(0, 3))
                whitehead_flip(pool[tid], u, sv)

        best_n_score = 10**18
        best_n_rec = None
        for r in range(1, args.rounds + 1):
            best_adjs, stats = run_planar_sa_round(pool, args.steps, args.t_start, args.t_end, args.w_c32, 1000 * n + r * 31)
            order = np.argsort(stats[:, 0])
            bidx = int(order[0])
            sc, c4, c8, c16, c32 = [int(x) for x in stats[bidx]]
            eval32, eval64 = saw_c32_hits(best_adjs[bidx], 200, 9999 + r)
            faces = count_faces(best_adjs[bidx])
            conn = is_connected_simple_cubic(best_adjs[bidx])
            print(f"[n={n:3d} R{r:2d}/{args.rounds}] best: C4={c4} C8={c8} C16={c16} | SAW(200/v) C32={eval32} C64={eval64} | F={faces} conn={conn} | {time.time()-t_n:.1f}s", flush=True)

            if conn and sc < best_n_score:
                best_n_score = sc
                best_n_rec = {"n": n, "round": r, "faces": faces, "c4": c4, "c8": c8, "c16": c16,
                              "saw200_c32": int(eval32), "saw200_c64": int(eval64),
                              "elapsed_s": round(time.time() - t_n, 1)}

            # Diversity-preserving reseed: top half keep elite, bottom half kick with random flips
            half = max(1, args.threads // 2)
            for tid in range(args.threads):
                if tid < half:
                    pool[tid] = best_adjs[int(order[tid % min(2, args.threads)])].copy()
                else:
                    pool[tid] = best_adjs[int(order[0])].copy()
                    for _ in range(n * 2):
                        u = int(rng.integers(0, n))
                        sv = int(rng.integers(0, 3))
                        whitehead_flip(pool[tid], u, sv)

            if c4 == 0 and c8 == 0 and c16 == 0 and conn:
                ex32 = int(has_exact_cycle_len(best_adjs[bidx], 32, 8000000))
                ex64 = int(has_exact_cycle_len(best_adjs[bidx], 64, 8000000)) if (ex32 == 0 and n >= 64) else (0 if n < 64 else -2)
                out_path = os.path.join(args.out_dir, f"erdos64_planar_hit_n{n}.json")
                with open(out_path, "w", encoding="utf-8") as f:
                    json.dump({"n": n, "faces": faces, "conn": conn, "c4": c4, "c8": c8, "c16": c16,
                               "saw200_c32": int(eval32), "saw200_c64": int(eval64),
                               "exact_c32": ex32, "exact_c64": ex64,
                               "adj": best_adjs[bidx].tolist()}, f)
                print(f"  [!!! SAVED PLANAR C4=C8=C16=0 HIT !!!] exact_c32={ex32} exact_c64={ex64} -> {out_path}", flush=True)
                if ex32 == 0 and ex64 == 0:
                    print(f"  [*** POTENTIAL ERDOS #64 COUNTEREXAMPLE AT n={n} ***]", flush=True)

        if best_n_rec is not None:
            summary.append(best_n_rec)
            sum_path = os.path.join(args.out_dir, "erdos64_planar_summary.json")
            with open(sum_path, "w", encoding="utf-8") as f:
                json.dump(summary, f, indent=2)
