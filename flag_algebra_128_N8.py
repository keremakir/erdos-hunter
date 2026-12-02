r"""
Erdős #128 ($250 Prize — Sparse Half Conjecture)
100% UNCONDITIONAL Flag Algebra SDP at N = 8 (410 triangle-free graphs)!

Goal: SHATTER Alexander Razborov's (2022) published world record 27/1024 = 0.0263671875
      and push toward Erdős's conjectured 1/50 = 0.020000!

Architecture (fast canonical subset indexing — builds full N=8 cache in ~15-30s):
  - All 410 triangle-free graphs on N=8 vertices.
  - ALL 48 Flag Algebra PSD blocks for N=8 (even types t in {0, 2, 4, 6}, m = (8+t)//2):
      * t=0 (1 type, m=4): 7x7 block
      * t=2 (2 types, m=5): ~20-30 blocks
      * t=4 (7 types, m=6): ~25-65 blocks
      * t=6 (38 types, m=7): ~5-20 blocks
  - Exact Delta(G) <= 1/2 localizers on 7-vertex 1-rooted flags (every 1-rooted 7-v flag F(v)
    multiplied by (1/2 - d(v)) >= 0 -> 8 vertices exact!).
  - ALL 2-rooted 4-vertex localized 100% UNCONDITIONAL rules:
      1. R1(u, v) = S_{v, \bar{u}} (Razborov-type exclusion padding — 6v -> localized by ALL
         2-rooted 4-vertex triangle-free flags F(u, v, w1, w2) to 8v!)
      2. T1(u, v, s) & T2(u, v, s) (Universal AM-GM Shrink/Pad on U = N(u) U N(v) — 6v ->
         localized by ALL 2-rooted 4-vertex flags F(u, v, w1, w2) to 8v!)
      3. U3_T1 & U3_T2 (Universal AM-GM Shrink/Pad on U3 = N(u) U N(v) U N(w) — 7v ->
         localized by 4th vertex x to 8v, INCLUDING 3-star x~u, x~v, x~w!)
      4. Existing psi_v^(alpha) (7v -> localized by 1 extra vertex w: v~w and v!~w to 8v!)
      5. Standard 1-vertex padded P_c^(1)(v) (5v -> localized by ALL 1-rooted 4-v flags to 8v!)
"""

import itertools
import json
import time
from pathlib import Path
import numpy as np
import cvxpy as cp

from flag_algebra_128 import canonical_flag, induced_sub_adj
from flag_algebra_128_N7 import canonical_graph_fast, enumerate_tf_graphs_incremental, enumerate_tf_flags_fast


def canonical_with_perm(adj, n):
    """Return (canon_code, perm) where perm[new_i] = old_v maps canonical -> original."""
    degs = [m.bit_count() for m in adj]
    buckets = {}
    for v, d in enumerate(degs):
        buckets.setdefault(d, []).append(v)
    groups = [buckets[d] for d in sorted(buckets)]
    best = None
    best_p = None
    for prod in itertools.product(*(itertools.permutations(g) for g in groups)):
        p = [v for tup in prod for v in tup]
        code = 0
        bit = 0
        for i in range(n):
            ai = adj[p[i]]
            for j in range(i + 1, n):
                if (ai >> p[j]) & 1:
                    code |= 1 << bit
                bit += 1
        if best is None or code < best:
            best = code
            best_p = p
    return best, best_p


def canonical_flag_fast(adj, n, t):
    """Canonical code of t-rooted n-vertex flag (vertices 0..t-1 fixed), degree-partitioned on t..n-1."""
    free = list(range(t, n))
    root_mask = (1 << t) - 1
    buckets = {}
    for v in free:
        key = (adj[v] & root_mask, adj[v].bit_count())
        buckets.setdefault(key, []).append(v)
    groups = [buckets[k] for k in sorted(buckets)]
    best = None
    for prod in itertools.product(*(itertools.permutations(g) for g in groups)):
        p = list(range(t)) + [v for tup in prod for v in tup]
        code = 0
        bit = 0
        for i in range(n):
            ai = adj[p[i]]
            for j in range(i + 1, n):
                if (ai >> p[j]) & 1:
                    code |= 1 << bit
                bit += 1
        if best is None or code < best:
            best = code
    return best


def enumerate_tf_flags_consistent(m, t_adj, t):
    """Enumerate all triangle-free t-rooted m-vertex flags using canonical_flag_fast consistently."""
    cur = {canonical_flag_fast(t_adj, t, t): list(t_adj)}
    for cur_n in range(t, m):
        nxt = {}
        for adj in cur.values():
            # Independent sets of cur_n-vertex graph = valid neighbor masks for new vertex
            indep = [0]
            for v in range(cur_n):
                av = adj[v]
                add = []
                for mask in indep:
                    if (mask & av) == 0:
                        add.append(mask | (1 << v))
                indep.extend(add)
            for mask in indep:
                new_adj = list(adj) + [mask]
                for v in range(cur_n):
                    if (mask >> v) & 1:
                        new_adj[v] |= 1 << cur_n
                c = canonical_flag_fast(new_adj, cur_n + 1, t)
                if c not in nxt:
                    nxt[c] = new_adj
        cur = nxt
    codes = sorted(cur.keys())
    return codes, [cur[c] for c in codes]


def build_N8_psd_blocks(by_n):
    """
    Build all 48 exact PSD block matrices B_i (shape (r*r, 410)) for N=8 (t in {0, 2, 4, 6}).
    Uses fast type-dispatched subset iteration (processes all types of size t in one pass!).
    """
    N = 8
    _, graphs_N = by_n[N]
    num_g = len(graphs_N)
    all_verts = list(range(N))

    block_sizes = []
    block_mats = []
    block_meta = []

    for t in [0, 2, 4, 6]:
        t0 = time.perf_counter()
        t_codes, raw_t_graphs = by_n[t] if t > 0 else ([0], [[]])
        # Canonically relabel every type graph so its vertex ordering matches canonical_with_perm!
        t_graphs = []
        for raw_adj in raw_t_graphs:
            if t == 0:
                t_graphs.append(raw_adj)
            else:
                _, p_c = canonical_with_perm(raw_adj, t)
                t_graphs.append(induced_sub_adj(raw_adj, p_c))
        m = (N + t) // 2
        k_free = m - t  # free vertices per flag in product

        # Enumerate flags for every type of size t
        type_flag_maps = []
        type_r = []
        type_canon_to_ti = {code: ti for ti, code in enumerate(t_codes)}

        # Also precompute ALL automorphisms of each canonical type t_adj!
        type_auts = []
        for ti, t_adj in enumerate(t_graphs):
            if t == 0:
                f_codes, _ = by_n[m]
                type_flag_maps.append({c: i for i, c in enumerate(f_codes)})
                type_r.append(len(f_codes))
                type_auts.append([()])
            else:
                f_codes, _ = enumerate_tf_flags_consistent(m, t_adj, t)
                type_flag_maps.append({c: i for i, c in enumerate(f_codes)})
                type_r.append(len(f_codes))
                # Find automorphisms of t_adj
                auts = []
                for p in itertools.permutations(range(t)):
                    ok = True
                    for i in range(t):
                        ai = t_adj[i]
                        api = t_adj[p[i]]
                        for j in range(i + 1, t):
                            if ((ai >> j) & 1) != ((api >> p[j]) & 1):
                                ok = False
                                break
                        if not ok:
                            break
                    if ok:
                        auts.append(p)
                type_auts.append(auts)

        # Allocate B_mats for this t
        t_Bmats = [np.zeros((r * r, num_g), dtype=np.float64) for r in type_r]

        # Precompute subset combinations and splits
        rem_indices = list(range(N - t))
        splits = list(itertools.combinations(rem_indices, k_free))
        # Total ordered placements of type t + split:
        # For unordered subset S of size t, there are |Aut(sigma)| ordered embeddings per canonical labeling
        # Total ordered placements of (t_tuple, F1_subset, F2_subset) = P(N, t) * C(N-t, k_free)
        # Wait: standard flag algebra product density p(F1, F2; G) averages over ALL
        # injections of (t roots) AND ALL disjoint (k_free, k_free) splits of remaining N-t vertices!
        # Since every unordered t-subset S with canonical type ti has |Aut(ti)| valid ordered embeddings
        # matching t_adj, iterating over unordered S and each aut in type_auts[ti] hits EVERY ordered
        # embedding matching t_adj EXACTLY ONCE!
        # Wait: let's double check! For a fixed unordered subset S with canonical embedding p_base
        # (so p_base[0..t-1] induces t_adj), ALL ordered embeddings of S inducing t_adj are EXACTLY
        # [p_base[aut[i]] for i in range(t)] for aut in type_auts[ti]!
        # Let's verify: if q induces t_adj, then p_base^{-1} o q is an automorphism of t_adj! YES, EXACT!
        denom = 1.0
        for x in range(N, N - t, -1):
            denom *= x
        # Number of (k_free, k_free) splits of N-t vertices = C(N-t, k_free)
        denom *= len(splits)
        inv_denom = 1.0 / denom

        # Cache canonical_flag_fast for m <= 6 or fast bitmask for m=7 (t=6, k_free=1!)
        flag_cache = [{} for _ in range(len(t_graphs))]

        for gi, adj in enumerate(graphs_N):
            if t == 0:
                # 1 type, m=4, splits of 8 into (4, 4)
                fmap = type_flag_maps[0]
                r = type_r[0]
                T = np.zeros((r, r), dtype=np.float64)
                for s1 in splits:
                    s1_set = set(s1)
                    s2 = [v for v in all_verts if v not in s1_set]
                    c1 = canonical_graph_fast(induced_sub_adj(adj, s1), m)
                    c2 = canonical_graph_fast(induced_sub_adj(adj, s2), m)
                    T[fmap[c1], fmap[c2]] += inv_denom
                t_Bmats[0][:, gi] = T.reshape(-1)
                continue

            # For t in {2, 4, 6}: iterate over unordered t-subsets S
            local_T = [np.zeros((r, r), dtype=np.float64) for r in type_r]
            for S in itertools.combinations(all_verts, t):
                sub = induced_sub_adj(adj, S)
                code, p_loc = canonical_with_perm(sub, t)
                ti = type_canon_to_ti[code]
                base_roots = [S[idx] for idx in p_loc]
                S_set = set(S)
                rem = [v for v in all_verts if v not in S_set]

                fmap = type_flag_maps[ti]
                fcache = flag_cache[ti]
                T = local_T[ti]

                if t == 6:
                    # k_free = 1! rem = [r0, r1]. Flag is uniquely determined by 6-bit neighbor mask to roots!
                    r0, r1 = rem[0], rem[1]
                    a0, a1 = adj[r0], adj[r1]
                    # For each aut, map base_roots -> roots = [base_roots[aut[i]]]
                    for aut in type_auts[ti]:
                        # Compute 6-bit mask of r0 and r1 in roots ordering
                        m0 = 0
                        m1 = 0
                        for i in range(6):
                            rv = base_roots[aut[i]]
                            if (a0 >> rv) & 1:
                                m0 |= 1 << i
                            if (a1 >> rv) & 1:
                                m1 |= 1 << i
                        # Map 6-bit mask to flag index (cache!)
                        i0 = fcache.get(m0)
                        if i0 is None:
                            # Construct 7-vertex flag adj from t_graphs[ti] + m0
                            t_adj = t_graphs[ti]
                            f_adj = list(t_adj) + [m0]
                            for i in range(6):
                                if (m0 >> i) & 1:
                                    f_adj[i] |= 1 << 6
                            i0 = fmap[canonical_flag_fast(f_adj, 7, 6)]
                            fcache[m0] = i0
                        i1 = fcache.get(m1)
                        if i1 is None:
                            t_adj = t_graphs[ti]
                            f_adj = list(t_adj) + [m1]
                            for i in range(6):
                                if (m1 >> i) & 1:
                                    f_adj[i] |= 1 << 6
                            i1 = fmap[canonical_flag_fast(f_adj, 7, 6)]
                            fcache[m1] = i1
                        # Both splits (r0, r1) and (r1, r0)
                        T[i0, i1] += inv_denom
                        T[i1, i0] += inv_denom
                else:
                    # t=2 (k_free=3, 20 splits) or t=4 (k_free=2, 6 splits)
                    # Precompute flag index for each k_free-subset of rem for each aut
                    for aut in type_auts[ti]:
                        roots = [base_roots[a_i] for a_i in aut]
                        # Compute idx for each subset s_idx in splits
                        sub_idxs = {}
                        for s_idx in splits:
                            verts = roots + [rem[j] for j in s_idx]
                            f_adj = induced_sub_adj(adj, verts)
                            key = tuple(f_adj)
                            fi = fcache.get(key)
                            if fi is None:
                                fi = fmap[canonical_flag_fast(f_adj, m, t)]
                                fcache[key] = fi
                            sub_idxs[s_idx] = fi
                        all_rem_idx = set(rem_indices)
                        for s1 in splits:
                            s2 = tuple(sorted(all_rem_idx - set(s1)))
                            T[sub_idxs[s1], sub_idxs[s2]] += inv_denom

            for ti in range(len(t_graphs)):
                # Symmetrize numerically
                T = 0.5 * (local_T[ti] + local_T[ti].T)
                t_Bmats[ti][:, gi] = T.reshape(-1)

        for ti, (r, B_mat) in enumerate(zip(type_r, t_Bmats)):
            block_sizes.append(r)
            block_mats.append(B_mat)
            block_meta.append((t, ti, r))
        print(f"  Built t={t} ({len(type_r)} blocks, sizes {type_r[:8]}{'...' if len(type_r)>8 else ''}) in {time.perf_counter()-t0:.2f}s", flush=True)

    return block_sizes, block_mats, block_meta


def compute_delta_localizers_N8(by_n):
    """Exact Delta(G) <= 1/2 localizers on ALL 1-rooted 7-vertex triangle-free flags F(v) (gives 8-v exact!)."""
    t0 = time.perf_counter()
    _, graphs_N = by_n[8]
    num_g = len(graphs_N)
    f_codes, _ = enumerate_tf_flags_consistent(7, [0], 1)
    f_to_idx = {c: i for i, c in enumerate(f_codes)}
    num_f = len(f_codes)
    L = np.zeros((num_f, num_g), dtype=np.float64)
    fcache = {}
    all_v = list(range(8))
    inv_denom = 1.0 / (8 * 7)  # 8 choices of v, 7 choices of extra vertex a

    for gi, adj in enumerate(graphs_N):
        for v in range(8):
            av = adj[v]
            for a in range(8):
                if a == v:
                    continue
                coeff = 0.5 - ((av >> a) & 1)
                verts = [v] + [u for u in all_v if u != v and u != a]
                f_adj = induced_sub_adj(adj, verts)
                key = tuple(f_adj)
                fi = fcache.get(key)
                if fi is None:
                    fi = f_to_idx[canonical_flag_fast(f_adj, 7, 1)]
                    fcache[key] = fi
                L[fi, gi] += coeff * inv_denom
    print(f"  Built {num_f} exact Delta(G)<=1/2 localizers (k=7 -> N=8) in {time.perf_counter()-t0:.2f}s", flush=True)
    return L


def compute_all_rules_N8(graphs_N):
    """
    Fast exact N=8 computation of ALL localized 100% UNCONDITIONAL sparse-half rules:
      1. 2-root rules localized by ALL 2-rooted 4-vertex triangle-free flags F(u, v, w1, w2)
         (unordered {w1, w2} -> exact canonical 2-root 4-vertex flag type!):
         - R1(u, v): S_{v, \bar{u}}
         - T1(u, v, s) & T2(u, v, s): Universal AM-GM Shrink/Pad on U = N(u) U N(v)
         - X1(u, v, s) & X2(u, v, s): Universal AM-GM Shrink/Pad on U_xor = N(u) ^ N(v)
      2. 3-root rules localized by 4th vertex x (specifically tracking 3-star x~u, x~v, x~w
         and edge count on {u, v, w}):
         - U3_T1 & U3_T2 on U3 = N(u) U N(v) U N(w) (localized by (e3, deg_x_in_uvw)!)
      3. 1-root psi_v^(alpha) localized by 1 extra vertex w (v~w vs v!~w -> 2 types!)
      4. 1-root standard P_c^(1)(v) localized by ALL 1-rooted 4-vertex flags F(v, x1, x2, x3)
    """
    t0 = time.perf_counter()
    N = 8
    num_g = len(graphs_N)
    all_v = list(range(N))

    # Enumerate canonical 2-rooted 4-vertex triangle-free flags (roots 0=u, 1=v, free {2,3}={w1,w2})
    # Represented by canonical bitmask over (uv, uw1, vw1, uw2, vw2, w1w2) symmetrized over w1<->w2!
    flag24_map = {}
    for mask in range(64):
        uv = (mask >> 5) & 1
        uw1 = (mask >> 4) & 1
        vw1 = (mask >> 3) & 1
        uw2 = (mask >> 2) & 1
        vw2 = (mask >> 1) & 1
        w1w2 = mask & 1
        # Check triangle-free on {u, v, w1, w2}
        if (uv and uw1 and vw1) or (uv and uw2 and vw2) or (uw1 and uw2 and w1w2) or (vw1 and vw2 and w1w2):
            continue
        m_swap = (uv << 5) | (uw2 << 4) | (vw2 << 3) | (uw1 << 2) | (vw1 << 1) | w1w2
        canon = min(mask, m_swap)
        if canon not in flag24_map:
            flag24_map[canon] = len(flag24_map)
    n24 = len(flag24_map)
    # Build lookup table of length 64 -> 0..n24-1 (or -1)
    lut24 = [-1] * 64
    for mask in range(64):
        uv = (mask >> 5) & 1; uw1 = (mask >> 4) & 1; vw1 = (mask >> 3) & 1
        uw2 = (mask >> 2) & 1; vw2 = (mask >> 1) & 1; w1w2 = mask & 1
        m_swap = (uv << 5) | (uw2 << 4) | (vw2 << 3) | (uw1 << 2) | (vw1 << 1) | w1w2
        c = min(mask, m_swap)
        if c in flag24_map:
            lut24[mask] = flag24_map[c]

    print(f"  2-rooted 4-vertex triangle-free flag types: {n24}", flush=True)

    # 3-root + 1-localizer types: (e3 in {0,1,2}, deg_x in {0,1,2,3}) -> 12 types (some impossible, e.g. e3>0 & deg_x=3)
    n34 = 12

    ed_vec = np.zeros(num_g)
    R1_E = np.zeros((n24, num_g)); R1_C = np.zeros((n24, num_g))
    T1_0 = np.zeros((n24, num_g)); T1_s = np.zeros((n24, num_g)); T1_i = np.zeros((n24, num_g)); T1_c = np.zeros((n24, num_g))
    T2_0 = np.zeros((n24, num_g)); T2_s = np.zeros((n24, num_g)); T2_i = np.zeros((n24, num_g)); T2_c = np.zeros((n24, num_g))
    X1_0 = np.zeros((n24, num_g)); X1_s = np.zeros((n24, num_g)); X1_i = np.zeros((n24, num_g)); X1_c = np.zeros((n24, num_g))
    X2_0 = np.zeros((n24, num_g)); X2_s = np.zeros((n24, num_g)); X2_i = np.zeros((n24, num_g)); X2_c = np.zeros((n24, num_g))

    U3_T1_0 = np.zeros((n34, num_g)); U3_T1_s = np.zeros((n34, num_g)); U3_T1_i = np.zeros((n34, num_g)); U3_T1_c = np.zeros((n34, num_g))
    U3_T2_0 = np.zeros((n34, num_g)); U3_T2_s = np.zeros((n34, num_g)); U3_T2_i = np.zeros((n34, num_g)); U3_T2_c = np.zeros((n34, num_g))

    # Precompute 2-root (u, v) + unordered {w1, w2} + remaining 4 vertices R = (r0, r1, r2, r3)
    # In R, choose ordered pair (y, z) (12 choices) -> remaining 2 vertices are {a, b} (2 ordered choices -> symmetric in a, b!)
    # Wait: every quantity in R1, T1, T2, X1, X2 is symmetric in (a, b) EXCEPT `a_in_C * hb` in R1 (just average (a,b) and (b,a)!),
    # and `0.25 * ha` in T1/T2 (just use 0.125*(ha + hb)!).
    # Total ordered 8-tuples per (u, v, {w1,w2}, {y,z}) = 2 (for w1,w2) * 2 (for a,b) * 2 (for y,z) = 8!
    # We iterate over:
    #   ordered (u, v): 8*7 = 56
    #   unordered {w1, w2} from remaining 6: C(6,2) = 15  -> 56*15 = 840
    #   unordered {y, z} from remaining 4: C(4,2) = 6    -> 840*6 = 5040!
    # Total iterations per graph = 5,040!! (410 * 5,040 = 2.06M -> ~2 seconds in Python!!)
    # Normalization: each of 5040 tuples represents 2(w1,w2)*2(y,z)*2(a,b) = 8 permutations out of 8! = 40320.
    # For symmetric terms over (y,z) and (a,b), average over the 2 orientations of (y,z) and 2 of (a,b), then divide by 5040!
    # Let's make it exact and crystal clear:

    inv_5040 = 1.0 / 5040.0
    # Precompute tuples (u, v, w1, w2, y, z, a, b) of length 5040 ONCE!
    tuples_24 = []
    for u in range(8):
        for v in range(8):
            if u == v:
                continue
            rem6 = [x for x in range(8) if x != u and x != v]
            for i1 in range(6):
                w1 = rem6[i1]
                for i2 in range(i1 + 1, 6):
                    w2 = rem6[i2]
                    rem4 = [x for x in rem6 if x != w1 and x != w2]
                    for j1 in range(4):
                        y = rem4[j1]
                        for j2 in range(j1 + 1, 4):
                            z = rem4[j2]
                            ab = [x for x in rem4 if x != y and x != z]
                            tuples_24.append((u, v, w1, w2, y, z, ab[0], ab[1]))
    assert len(tuples_24) == 5040

    # Also precompute 3-root + 1-localizer tuples: unordered {u,v,w} (C(8,3)=56), x (5), unordered {y,z} (6), {a,b} (1) = 1680 tuples!
    inv_1680 = 1.0 / 1680.0
    tuples_34 = []
    for u, v, w in itertools.combinations(range(8), 3):
        rem5 = [q for q in range(8) if q != u and q != v and q != w]
        for x in rem5:
            rem4 = [q for q in rem5 if q != x]
            for j1 in range(4):
                y = rem4[j1]
                for j2 in range(j1 + 1, 4):
                    z = rem4[j2]
                    ab = [q for q in rem4 if q != y and q != z]
                    tuples_34.append((u, v, w, x, y, z, ab[0], ab[1]))
    assert len(tuples_34) == 1680

    for gi, adj in enumerate(graphs_N):
        A = [[(adj[i] >> j) & 1 for j in range(8)] for i in range(8)]
        ed_vec[gi] = sum(m.bit_count() for m in adj) / (8.0 * 7.0)

        r1e = [0.0]*n24; r1c = [0.0]*n24
        t10 = [0.0]*n24; t1s = [0.0]*n24; t1i = [0.0]*n24; t1c = [0.0]*n24
        t20 = [0.0]*n24; t2s = [0.0]*n24; t2i = [0.0]*n24; t2c = [0.0]*n24
        x10 = [0.0]*n24; x1s = [0.0]*n24; x1i = [0.0]*n24; x1c = [0.0]*n24
        x20 = [0.0]*n24; x2s = [0.0]*n24; x2i = [0.0]*n24; x2c = [0.0]*n24

        for u, v, w1, w2, y, z, a, b in tuples_24:
            au = A[u]; av = A[v]
            mask = (au[v] << 5) | (au[w1] << 4) | (av[w1] << 3) | (au[w2] << 2) | (av[w2] << 1) | A[w1][w2]
            t24 = lut24[mask]

            va = av[a]; vb = av[b]
            ua = au[a] | va; ub = au[b] | vb  # U = N(u) U N(v)
            ca = 1 - ua; cb = 1 - ub          # C = V \ U
            r1c[t24] += ca * cb
            t1c[t24] += ca * cb
            t2c[t24] += ua * ub

            xa = au[a] ^ va; xb = au[b] ^ vb  # U_xor = N(u) ^ N(v)
            x1c[t24] += (1 - xa) * (1 - xb)
            x2c[t24] += xa * xb

            if A[y][z]:
                # Note: (y, z) is an UNORDERED pair -> represents BOTH ordered (y,z) and (z,y) averaged (factor 0.5)!
                # Wait: for e(U) (both in U), in ordered pairs each edge gets 0.5, so average of (y,z) and (z,y) = 0.5!
                # For e(U, Ubar) (one in U, one in Ubar): in ordered pairs, (y in U, z in Ubar) gets 1.0 and (y in Ubar, z in U) gets 0.0 -> average = 0.5!
                # Let's double check! For a complete graph K_n, E_{unordered {y,z}}[1_{y~z}] = 1.
                # Number of edges in U is e(U) = 0.5 * E_{ordered (y,z)}[1_{y~z, y in U, z in U}] = 0.5 * E_{unordered {y,z}}[1_{y~z, y in U, z in U}].
                # Number of edges between U and Ubar is e(U, Ubar) = E_{ordered (y,z)}[1_{y~z, y in U, z in Ubar}]
                #   = 0.5 * E_{unordered {y,z}}[1_{y~z, (y in U) != (z in U)}]!! EXACT!!
                vy = av[y]; vz = av[z]
                uy = au[y] | vy; uz = au[z] | vz
                cy = 1 - uy; cz = 1 - uz

                # R1: gamma*(0.5-alpha)*e(A, C) + (0.5-alpha)^2*e(C)
                # Symmetrized over (a,b): 0.5*(ca*(0.5-vb) + cb*(0.5-va))
                # Symmetrized over (y,z): if (vy and cz) or (vz and cy): factor 0.5!
                if (vy and cz) or (vz and cy):
                    r1e[t24] += 0.25 * (ca * (0.5 - vb) + cb * (0.5 - va))
                elif cy and cz:
                    r1e[t24] += 0.5 * (0.5 - va) * (0.5 - vb)

                # T1 & T2 on U = N(u) U N(v)
                ha = 0.5 - ua; hb = 0.5 - ub
                hahb = ha * hb
                if uy and uz:
                    t10[t24] += 0.5 * ca * cb
                    t20[t24] += 0.5 * hahb
                elif uy != uz:
                    # 0.5 factor for unordered {y, z}!
                    h_avg = 0.5 * (ha + hb)
                    t10[t24] += 0.5 * (0.25 * h_avg + hahb)
                    t1s[t24] += 0.0625
                    t1i[t24] += 0.0625 * hahb
                    t20[t24] += 0.5 * (-0.25 * h_avg + hahb)
                    t2s[t24] += 0.0625
                    t2i[t24] += 0.0625 * hahb
                else:  # cy and cz
                    t10[t24] += 0.5 * hahb
                    t20[t24] += 0.5 * ua * ub

                # X1 & X2 on U_xor = N(u) ^ N(v)
                xy = au[y] ^ vy; xz = au[z] ^ vz
                hxa = 0.5 - xa; hxb = 0.5 - xb
                hxab = hxa * hxb
                if xy and xz:
                    x10[t24] += 0.5 * (1 - xa) * (1 - xb)
                    x20[t24] += 0.5 * hxab
                elif xy != xz:
                    hx_avg = 0.5 * (hxa + hxb)
                    x10[t24] += 0.5 * (0.25 * hx_avg + hxab)
                    x1s[t24] += 0.0625
                    x1i[t24] += 0.0625 * hxab
                    x20[t24] += 0.5 * (-0.25 * hx_avg + hxab)
                    x2s[t24] += 0.0625
                    x2i[t24] += 0.0625 * hxab
                else:
                    x10[t24] += 0.5 * hxab
                    x20[t24] += 0.5 * xa * xb

        for arr, lst in [
            (R1_E, r1e), (R1_C, r1c),
            (T1_0, t10), (T1_s, t1s), (T1_i, t1i), (T1_c, t1c),
            (T2_0, t20), (T2_s, t2s), (T2_i, t2i), (T2_c, t2c),
            (X1_0, x10), (X1_s, x1s), (X1_i, x1i), (X1_c, x1c),
            (X2_0, x20), (X2_s, x2s), (X2_i, x2i), (X2_c, x2c),
        ]:
            arr[:, gi] = [val * inv_5040 for val in lst]

        # 3-root + 1-localizer U3 = N(u) U N(v) U N(w)
        u10 = [0.0]*n34; u1s = [0.0]*n34; u1i = [0.0]*n34; u1c = [0.0]*n34
        u20 = [0.0]*n34; u2s = [0.0]*n34; u2i = [0.0]*n34; u2c = [0.0]*n34
        for u, v, w, x, y, z, a, b in tuples_34:
            au = A[u]; av = A[v]; aw = A[w]
            e3 = au[v] + au[w] + av[w]
            dx = au[x] + av[x] + aw[x]
            t34 = e3 * 4 + dx  # 0..11; t34 == 3 is the 3-STAR (independent {u,v,w} all adjacent to x!)
            ua = au[a] | av[a] | aw[a]
            ub = au[b] | av[b] | aw[b]
            ca = 1 - ua; cb = 1 - ub
            u1c[t34] += ca * cb
            u2c[t34] += ua * ub
            if A[y][z]:
                uy = au[y] | av[y] | aw[y]
                uz = au[z] | av[z] | aw[z]
                ha = 0.5 - ua; hb = 0.5 - ub; hahb = ha * hb
                if uy and uz:
                    u10[t34] += 0.5 * ca * cb
                    u20[t34] += 0.5 * hahb
                elif uy != uz:
                    h_avg = 0.5 * (ha + hb)
                    u10[t34] += 0.5 * (0.25 * h_avg + hahb)
                    u1s[t34] += 0.0625
                    u1i[t34] += 0.0625 * hahb
                    u20[t34] += 0.5 * (-0.25 * h_avg + hahb)
                    u2s[t34] += 0.0625
                    u2i[t34] += 0.0625 * hahb
                else:
                    u10[t34] += 0.5 * hahb
                    u20[t34] += 0.5 * ua * ub

        for arr, lst in [
            (U3_T1_0, u10), (U3_T1_s, u1s), (U3_T1_i, u1i), (U3_T1_c, u1c),
            (U3_T2_0, u20), (U3_T2_s, u2s), (U3_T2_i, u2i), (U3_T2_c, u2c),
        ]:
            arr[:, gi] = [val * inv_1680 for val in lst]

    print(f"  Computed all N=8 localized rules ({n24} 2-root types + {n34} 3-root types) in {time.perf_counter()-t0:.2f}s", flush=True)
    return {
        "ed_vec": ed_vec,
        "R1_E": R1_E, "R1_C": R1_C,
        "T1_0": T1_0, "T1_s": T1_s, "T1_i": T1_i, "T1_c": T1_c,
        "T2_0": T2_0, "T2_s": T2_s, "T2_i": T2_i, "T2_c": T2_c,
        "X1_0": X1_0, "X1_s": X1_s, "X1_i": X1_i, "X1_c": X1_c,
        "X2_0": X2_0, "X2_s": X2_s, "X2_i": X2_i, "X2_c": X2_c,
        "U3_T1_0": U3_T1_0, "U3_T1_s": U3_T1_s, "U3_T1_i": U3_T1_i, "U3_T1_c": U3_T1_c,
        "U3_T2_0": U3_T2_0, "U3_T2_s": U3_T2_s, "U3_T2_i": U3_T2_i, "U3_T2_c": U3_T2_c,
    }


def main():
    t_start = time.perf_counter()
    cache_path = Path(__file__).resolve().parent / "N8_cache.npz"

    if cache_path.exists():
        print(f"Loading N=8 cache from {cache_path}...", flush=True)
        data = dict(np.load(cache_path, allow_pickle=True))
        block_sizes = data["block_sizes"].tolist()
        block_mats = [data[f"B_{i}"] for i in range(len(block_sizes))]
        L_delta = data["L_delta"]
        rules = {k: data[k] for k in data if not k.startswith("B_") and k not in ("block_sizes", "L_delta")}
        print(f"Loaded N=8 cache ({len(block_sizes)} PSD blocks) in {time.perf_counter()-t_start:.2f}s.", flush=True)
    else:
        print("=== BUILDING N=8 TRIANGLE-FREE FLAG ALGEBRA CACHE (410 GRAPHS) ===", flush=True)
        by_n = enumerate_tf_graphs_incremental(8)
        for n in range(1, 9):
            print(f"  N={n}: {len(by_n[n][1])} triangle-free graphs", flush=True)
        block_sizes, block_mats, _ = build_N8_psd_blocks(by_n)
        L_delta = compute_delta_localizers_N8(by_n)
        rules = compute_all_rules_N8(by_n[8][1])
        save_dict = {"block_sizes": np.array(block_sizes, dtype=np.int32), "L_delta": L_delta}
        for i, bm in enumerate(block_mats):
            save_dict[f"B_{i}"] = bm
        save_dict.update(rules)
        np.savez_compressed(cache_path, **save_dict)
        print(f"Saved N=8 cache to {cache_path} in {time.perf_counter()-t_start:.2f}s!\n", flush=True)

    ed_vec = rules["ed_vec"]
    num_g = len(ed_vec)
    n24 = rules["R1_E"].shape[0]
    n34 = rules["U3_T1_0"].shape[0]

    # Build CVXPY problem ONCE and test Razborov's 27/1024 = 0.0263671875 FIRST!
    x = cp.Variable(num_g, nonneg=True)
    slack = cp.Variable()
    c_p = cp.Parameter(nonneg=True)

    cons = [
        cp.sum(x) == 1.0,
        ed_vec @ x >= 8.0 * c_p + slack,
        L_delta @ x >= 0.0,
    ]
    for r, B_mat in zip(block_sizes, block_mats):
        cons.append(cp.reshape(B_mat @ x, (r, r), order="C") >> 0)

    # All 2-root 4-vertex localized R1
    for i in range(n24):
        cons.append(rules["R1_E"][i] @ x - c_p * (rules["R1_C"][i] @ x) >= slack)

    # AM-GM Shrink/Pad on U = N(u) U N(v), U_xor = N(u) ^ N(v), U3 = N(u) U N(v) U N(w)
    for s in [0.01, 0.04, 0.12, 0.30]:
        inv_s = 1.0 / s
        for i in range(n24):
            cons.append((rules["T1_0"][i] + s*rules["T1_s"][i] + inv_s*rules["T1_i"][i]) @ x - c_p * (rules["T1_c"][i] @ x) >= slack)
            cons.append((rules["T2_0"][i] + s*rules["T2_s"][i] + inv_s*rules["T2_i"][i]) @ x - c_p * (rules["T2_c"][i] @ x) >= slack)
            cons.append((rules["X1_0"][i] + s*rules["X1_s"][i] + inv_s*rules["X1_i"][i]) @ x - c_p * (rules["X1_c"][i] @ x) >= slack)
            cons.append((rules["X2_0"][i] + s*rules["X2_s"][i] + inv_s*rules["X2_i"][i]) @ x - c_p * (rules["X2_c"][i] @ x) >= slack)
        for j in range(n34):
            if np.any(rules["U3_T1_c"][j] > 0):
                cons.append((rules["U3_T1_0"][j] + s*rules["U3_T1_s"][j] + inv_s*rules["U3_T1_i"][j]) @ x - c_p * (rules["U3_T1_c"][j] @ x) >= slack)
            if np.any(rules["U3_T2_c"][j] > 0):
                cons.append((rules["U3_T2_0"][j] + s*rules["U3_T2_s"][j] + inv_s*rules["U3_T2_i"][j]) @ x - c_p * (rules["U3_T2_c"][j] @ x) >= slack)

    prob = cp.Problem(cp.Maximize(slack), cons)
    print(f"=== SOLVING N=8 UNCONDITIONAL SDP ({num_g} graphs, {len(block_sizes)} PSD blocks, {len(cons)} constraints) ===", flush=True)

    c_raz = 27.0 / 1024.0
    t_s = time.perf_counter()
    c_p.value = c_raz
    prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-7, tol_gap_rel=1e-7, tol_feas=1e-7)
    ed_r = float(ed_vec @ x.value) if x.value is not None else -1.0
    print(f"  AT RAZBOROV 27/1024 = {c_raz:.6f}: slack = {prob.value:+.4e} | status = {prob.status} | ed = {ed_r:.5f} | solve={time.perf_counter()-t_s:.1f}s", flush=True)

    # Bisect to exact c*!
    lo, hi = (0.020, c_raz) if (prob.value is not None and prob.value < -1e-6) else (c_raz, 0.027)
    for step in range(9):
        mid = 0.5 * (lo + hi)
        c_p.value = mid
        t_s = time.perf_counter()
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-7, tol_gap_rel=1e-7, tol_feas=1e-7)
        val = prob.value
        ed = float(ed_vec @ x.value) if x.value is not None else -1.0
        print(f"  step {step:2d} | c={mid:.6f} | slack={val:+.3e} | ed={ed:.5f} | {time.perf_counter()-t_s:.1f}s", flush=True)
        if val is not None and val < -1e-6:
            hi = mid
        else:
            lo = mid

    beat = "🔥🔥🔥 WORLD RECORD SHATTERED (< 27/1024 = 0.026367)!!!" if hi < c_raz else ""
    print(f"\n>>> UNCONDITIONAL N=8 c* = {hi:.6f} {beat}", flush=True)
    out = {
        "N": 8,
        "num_graphs": num_g,
        "num_psd_blocks": len(block_sizes),
        "unconditional_c_star": round(hi, 6),
        "razborov_27_1024": c_raz,
        "beats_razborov": bool(hi < c_raz),
    }
    Path("flag_algebra_128_N8_results.json").write_text(json.dumps(out, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
