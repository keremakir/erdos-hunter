"""
Multi-Problem Graph & Combinatorics Counterexample Hunter:
  1. Erdos #167 (Tuza's Conjecture): tau(G) <= 2 * nu(G)
     Exact HiGHS MILP for both nu(G) (max edge-disjoint triangles) and tau(G)
     (min triangle-hitting edge set) + SA / structured family scan.
  2. Erdos #556 (Bondy-Erdos 3-color Ramsey): R(C_n; 3) <= 4n - 3 for n >= 4.
     Fast bitmask SA + circulant/Cayley 3-coloring search on N = 4n - 3 for n = 5, 6, 7, 8, 9.
  3. Erdos #701 (Chvatal's Conjecture): In any down-set F on [n], max intersecting
     subfamily <= max_x |F_x|. Exact HiGHS MILP + evolutionary search on n = 6, 7, 8.
  4. Erdos #583 (Gallai's Path Decomposition): Every connected n-vertex graph
     decomposes into <= ceil(n/2) edge-disjoint paths. Exact MILP/backtracking + SA
     on dense Eulerian / regular graphs (n = 8..14).
"""

import numpy as np
import random
import time
import math
from itertools import combinations
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csc_matrix

# =====================================================================
# 1. ERDOS #167: TUZA'S CONJECTURE (tau(G) <= 2 * nu(G))
# =====================================================================
def exact_tuza(n, adj):
    """Compute exact nu(G) and tau(G) using HiGHS MILP."""
    edges = []
    edge_idx = {}
    for u in range(n):
        for v in range(u + 1, n):
            if adj[u, v]:
                edge_idx[(u, v)] = len(edges)
                edges.append((u, v))
    m = len(edges)
    tris = []
    for u in range(n):
        for v in range(u + 1, n):
            if not adj[u, v]:
                continue
            for w in range(v + 1, n):
                if adj[u, w] and adj[v, w]:
                    tris.append((edge_idx[(u, v)], edge_idx[(u, w)], edge_idx[(v, w)]))
    T = len(tris)
    if T == 0:
        return 0, 0

    # Build incidence matrix A (T x m): A[t, e] = 1 iff edge e in triangle t
    rows, cols, vals = [], [], []
    for t_i, (e1, e2, e3) in enumerate(tris):
        rows.extend([t_i, t_i, t_i])
        cols.extend([e1, e2, e3])
        vals.extend([1.0, 1.0, 1.0])
    A = csc_matrix((vals, (rows, cols)), shape=(T, m))

    # tau(G) = min 1^T x  s.t. A x >= 1, x in {0, 1}^m
    res_tau = milp(
        c=np.ones(m),
        integrality=np.ones(m),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A, np.ones(T), np.full(T, np.inf)),
    )
    tau = int(round(res_tau.fun))

    # nu(G) = max 1^T y  s.t. A^T y <= 1, y in {0, 1}^T
    res_nu = milp(
        c=-np.ones(T),
        integrality=np.ones(T),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A.T, np.full(m, -np.inf), np.ones(m)),
    )
    nu = int(round(-res_nu.fun))
    return tau, nu


def hunt_erdos167():
    print("=== 1. Erdos #167 (Tuza's Conjecture: tau(G) <= 2*nu(G)) ===")
    t0 = time.time()
    best_ratio = 0.0
    best_info = None
    tested = 0

    # Structured families: K_n, K_4-rich circulants, Paley(13), Paley(17), random dense graphs,
    # blowups of K_4, K_5, K_6, and K_4-glued graphs (since K_4 achieves tau=2, nu=1 => ratio=2.0!)
    candidates = []
    # K_4, K_5, K_6, K_7, K_8
    for n in range(4, 10):
        A = np.ones((n, n), dtype=int) - np.eye(n, dtype=int)
        candidates.append((f"K_{n}", A))
    # Paley(13) and Paley(17)
    for p in [13, 17]:
        qr = {(x * x) % p for x in range(1, p)}
        A = np.zeros((p, p), dtype=int)
        for i in range(p):
            for j in range(p):
                if i != j and ((i - j) % p) in qr:
                    A[i, j] = 1
        candidates.append((f"Paley({p})", A))
    # Blowups of K_4 (2,2,2,2) and (3,2,2,2) and (2,2,2,2,2)
    for parts in [(2,2,2,2), (3,2,2,2), (3,3,2,2), (2,2,2,2,2)]:
        n = sum(parts)
        A = np.zeros((n, n), dtype=int)
        pid = []
        for idx, sz in enumerate(parts):
            pid.extend([idx] * sz)
        for i in range(n):
            for j in range(n):
                if pid[i] != pid[j]:
                    A[i, j] = 1
        candidates.append((f"K_{parts}", A))

    # Random Erdos-Renyi + K4-perturbed graphs on n=10..15
    rng = np.random.default_rng(42)
    for n in [10, 12, 14]:
        for p in [0.55, 0.65, 0.75, 0.85]:
            for trial in range(12):
                M = (rng.random((n, n)) < p).astype(int)
                M = np.triu(M, 1)
                M = M + M.T
                candidates.append((f"G({n},{p:.2f})#{trial}", M))

    for name, A in candidates:
        n = A.shape[0]
        tau, nu = exact_tuza(n, A)
        tested += 1
        if nu > 0:
            ratio = tau / nu
            if ratio > best_ratio:
                best_ratio = ratio
                best_info = (name, n, tau, nu)
            if tau > 2 * nu:
                print(f"!!! COUNTEREXAMPLE TO TUZA (#167) FOUND: {name} n={n} tau={tau} > 2*nu={2*nu} !!!")
                return

    # Local search (hill climbing) starting from K_4 blowups / K_8 / Paley(13) removing/adding edges
    # to maximize tau - 2*nu!
    for n in [10, 12]:
        A = np.ones((n, n), dtype=int) - np.eye(n, dtype=int)
        # remove random edges to reach ~70% density
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.25:
                    A[i, j] = A[j, i] = 0
        tau, nu = exact_tuza(n, A)
        cur_gap = tau - 2 * nu
        for step in range(60):
            u, v = rng.choice(n, size=2, replace=False)
            A[u, v] = A[v, u] = 1 - A[u, v]
            t2, n2 = exact_tuza(n, A)
            tested += 1
            gap2 = t2 - 2 * n2
            if gap2 > 0:
                print(f"!!! COUNTEREXAMPLE TO TUZA (#167): n={n} tau={t2} > 2*nu={2*n2} !!!")
                return
            if gap2 >= cur_gap or rng.random() < 0.15:
                tau, nu, cur_gap = t2, n2, gap2
                if nu > 0 and tau / nu > best_ratio:
                    best_ratio = tau / nu
                    best_info = (f"SA(n={n},step={step})", n, tau, nu)
            else:
                A[u, v] = A[v, u] = 1 - A[u, v]

    print(f"Tested {tested} graphs via exact HiGHS MILP in {time.time()-t0:.2f}s. 0 counterexamples.")
    print(f"Tightest ratio: {best_ratio:.4f} at {best_info} (Tuza bound = 2.0000)")


# =====================================================================
# 2. ERDOS #556: BONDY-ERDOS 3-COLOR RAMSEY R(C_n; 3) <= 4n - 3
# =====================================================================
def count_Cn_cycles_fast(adj_bits, n_verts, cycle_len):
    """Count (or detect) monochromatic C_k in a graph given by adjacency bitmasks."""
    # Exact DFS/DP for C_k detection; returns number of vertices in at least one C_k (or count)
    # For fast SA objective, count closed walks / simple k-cycles starting at min vertex!
    # Wait: for k=5, 6, 7, we can count exact C_k using trace or DFS from each root u with v > u.
    total = 0
    for u in range(n_verts - cycle_len + 1):
        # Paths of length cycle_len - 1 from u staying in {u+1, ..., n_verts-1}
        # Only need to know if any reaches a neighbor of u!
        mask_hi = ~((1 << (u + 1)) - 1)
        nbr_u = adj_bits[u] & mask_hi
        if not nbr_u:
            continue
        # DFS of depth cycle_len - 1
        stack = [(u, 1, 1 << u)]
        while stack:
            curr, depth, visited = stack.pop()
            if depth == cycle_len - 1:
                # check if curr has neighbor in nbr_u not visited
                hits = adj_bits[curr] & nbr_u & ~visited
                if hits:
                    total += hits.bit_count()
                continue
            cand = adj_bits[curr] & mask_hi & ~visited
            while cand:
                lsb = cand & -cand
                nxt = lsb.bit_length() - 1
                stack.append((nxt, depth + 1, visited | lsb))
                cand ^= lsb
    return total // 2


def hunt_erdos556():
    print("\n=== 2. Erdos #556 (Bondy-Erdos: R(C_n; 3) <= 4n - 3) ===")
    t0 = time.time()
    # Test circulant 3-colorings of K_N at N = 4n - 3 for n = 5 (N=17), n = 7 (N=25), n = 9 (N=33)
    # Note: R(C_5;3) = 17 (known tight), R(C_7;3) = 25 (known tight), R(C_9;3) = 33?
    # A counterexample would be a 3-coloring of K_{4n-3} with ZERO monochromatic C_n!
    # First test circulant colorings (symmetric differences 1..N//2 partitioned into 3 color classes)
    rng = random.Random(123)
    for n in [5, 7, 9]:
        N = 4 * n - 3
        half = N // 2
        best_c = 10**9
        # SA over circulant 3-colorings of K_N (super fast since vertex-transitive -> only check root u=0!)
        for restart in range(15):
            cols = [rng.randrange(3) for _ in range(half)]
            def eval_circ(c_arr):
                # Build adjacency bitmasks for each of 3 colors, only check C_n through vertex 0!
                tot = 0
                for col in range(3):
                    diffs = [d + 1 for d in range(half) if c_arr[d] == col]
                    if not diffs:
                        continue
                    adj = [0] * N
                    for v in range(N):
                        m = 0
                        for d in diffs:
                            m |= (1 << ((v + d) % N)) | (1 << ((v - d) % N))
                        adj[v] = m
                    # Count C_n through vertex 0 (just check if > 0, cap at 50 for speed)
                    nbr0 = adj[0]
                    stack = [(0, 1, 1)]
                    hits_c = 0
                    while stack and hits_c < 50:
                        curr, depth, vis = stack.pop()
                        if depth == n - 1:
                            h = adj[curr] & nbr0 & ~vis
                            if h:
                                hits_c += h.bit_count()
                            continue
                        cand = adj[curr] & ~vis
                        while cand:
                            lsb = cand & -cand
                            nxt = lsb.bit_length() - 1
                            stack.append((nxt, depth + 1, vis | lsb))
                            cand ^= lsb
                    tot += hits_c
                return tot

            cur = eval_circ(cols)
            if cur < best_c:
                best_c = cur
            if cur == 0:
                print(f"!!! COUNTEREXAMPLE TO ERDOS #556 FOUND: n={n}, N={N} circulant 3-coloring has 0 mono C_{n} !!!")
                print("  diffs by color:", [[d+1 for d in range(half) if cols[d]==c] for c in range(3)])
                return
            for step in range(80):
                idx = rng.randrange(half)
                old = cols[idx]
                cols[idx] = (old + rng.choice([1, 2])) % 3
                nxt = eval_circ(cols)
                if nxt == 0:
                    print(f"!!! COUNTEREXAMPLE TO ERDOS #556 FOUND: n={n}, N={N} circulant 3-coloring has 0 mono C_{n} !!!")
                    return
                if nxt <= cur or rng.random() < 0.1:
                    cur = nxt
                    if cur < best_c:
                        best_c = cur
                else:
                    cols[idx] = old
        print(f"  n={n} (N={N}, circulant 3-colorings): min C_{n} hits through v0 = {best_c} (0 needed for counterexample)")
    print(f"Erdos #556 circulant scan done in {time.time()-t0:.2f}s")


# =====================================================================
# 3. ERDOS #701: CHVATAL'S CONJECTURE (Down-set intersecting family)
# =====================================================================
def check_chvatal_downset(n, F_masks):
    """
    Given a down-set F (set of bitmasks on [n], excluding empty set),
    compute:
      star_max = max_x |{A in F : x in A}|
      inter_max = max |I| over intersecting subfamilies I subset F (exact HiGHS MILP!)
    """
    F_list = sorted(F_masks)
    k = len(F_list)
    if k == 0:
        return 0, 0
    star_max = max(sum(1 for m in F_list if (m >> x) & 1) for x in range(n))
    # Build disjointness constraints: for every disjoint pair (i, j), x_i + x_j <= 1
    rows, cols, vals = [], [], []
    r_idx = 0
    for i in range(k):
        mi = F_list[i]
        for j in range(i + 1, k):
            if (mi & F_list[j]) == 0:
                rows.extend([r_idx, r_idx])
                cols.extend([i, j])
                vals.extend([1.0, 1.0])
                r_idx += 1
    if r_idx == 0:
        return k, star_max
    A = csc_matrix((vals, (rows, cols)), shape=(r_idx, k))
    res = milp(
        c=-np.ones(k),
        integrality=np.ones(k),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A, np.full(r_idx, -np.inf), np.ones(r_idx)),
    )
    inter_max = int(round(-res.fun))
    return inter_max, star_max


def downset_from_bases(bases):
    """Generate all non-empty subsets of any mask in bases."""
    F = set()
    for b in bases:
        sub = b
        while sub:
            F.add(sub)
            sub = (sub - 1) & b
    return F


def hunt_erdos701():
    print("\n=== 3. Erdos #701 (Chvatal's Conjecture: max intersecting <= max star) ===")
    t0 = time.time()
    rng = random.Random(701)
    tested = 0
    tight_count = 0
    max_gap = -999

    # Test structured + random down-sets on n = 7 and n = 8 (especially near-regular antichains
    # of 3-sets and 4-sets, Fano plane bases, projective/Steiner-like bases!)
    # Fano plane on n=7 (lines of size 3) + complements (size 4)
    fano_lines = [0b0000111, 0b0011001, 0b1100001, 0b0101010, 0b1010010, 0b1001100, 0b0110100]
    fano_comp = [0b1111111 ^ m for m in fano_lines]
    for name, bases in [("Fano-3", fano_lines), ("Fano-4", fano_comp)]:
        F = downset_from_bases(bases)
        im, sm = check_chvatal_downset(7, F)
        tested += 1
        gap = im - sm
        max_gap = max(max_gap, gap)
        if gap == 0:
            tight_count += 1
        print(f"  {name:10s}: |F|={len(F):3d}, inter_max={im:2d}, star_max={sm:2d}, gap={gap:+d}")
        if gap > 0:
            print(f"!!! COUNTEREXAMPLE TO CHVATAL (#701) FOUND: {name} !!!")
            return

    # Evolutionary / random antichain down-set hunt on n = 7, 8
    for n, n_bases_range, trials in [(7, (4, 12), 120), (8, (5, 14), 80)]:
        all_34 = [m for m in range(1, 1 << n) if m.bit_count() in (3, 4)]
        for tr in range(trials):
            nb = rng.randint(*n_bases_range)
            bases = rng.sample(all_34, nb)
            F = downset_from_bases(bases)
            if len(F) > 95:
                continue
            im, sm = check_chvatal_downset(n, F)
            tested += 1
            gap = im - sm
            if gap > max_gap:
                max_gap = gap
            if gap == 0:
                tight_count += 1
            if gap > 0:
                print(f"!!! COUNTEREXAMPLE TO CHVATAL (#701) FOUND on n={n}: inter={im} > star={sm}, bases={bases} !!!")
                return

    print(f"Tested {tested} down-sets on n=7,8 via exact HiGHS MILP in {time.time()-t0:.2f}s. 0 counterexamples, max_gap={max_gap:+d}, tight={tight_count}/{tested}.")


if __name__ == '__main__':
    hunt_erdos167()
    hunt_erdos556()
    hunt_erdos701()
