r"""
Erdős #128 ($250 Prize — Sparse Half Conjecture)
WORLD-RECORD PUSH AT N = 8 (410 triangle-free graphs):
Combines:
  - 46 PSD blocks (r <= 85, valid outer relaxation; full 48 blocks also supported)
  - 431 exact Delta(G) <= 1/2 localizers (k=7 -> N=8)
  - R1 (S_{v,\bar{u}}) localized on all 25 2-root 4-v flags
  - R2 (M1 indep-boost) localized on all 25 2-root 4-v flags
  - T1, T2 (AM-GM Shrink/Pad on U = N(u) U N(v)) localized on all 25 2-root 4-v flags
  - X1, X2 (AM-GM Shrink/Pad on U_xor = N(u) ^ N(v)) localized on all 25 2-root 4-v flags
  - U3_T1, U3_T2 (AM-GM Shrink/Pad on U3 = N(u) U N(v) U N(w)) localized on 12 (e3, deg_x) types
  - psi_v^(alpha) = alpha*d(v) - d_{N(v)}(w) localized by 1 extra vertex u (v~u and v!~u -> 2 types!)

Target: Rigorously SHATTER Alexander Razborov's (2022) 27/1024 = 0.0263671875 with Clarabel (1e-8)!
"""

import itertools
import json
import time
from pathlib import Path
import numpy as np
import cvxpy as cp

from flag_algebra_128_N7 import enumerate_tf_graphs_incremental


def compute_extra_N8_rules(graphs_N):
    """
    Compute exact N=8 matrices for:
      1. R2 (M1 indep-boost) localized on all 25 2-root 4-v flags
      2. psi_v^(alpha) localized by 1 extra vertex u (u~v vs u!~v -> 2 types!)
      3. Global G1 (p(w) = 1/2 + beta*(d(w) - d_bar))
    """
    t0 = time.perf_counter()
    num_g = len(graphs_N)

    # Rebuild exact same lut24 as flag_algebra_128_N8.py
    flag24_map = {}
    for mask in range(64):
        uv = (mask >> 5) & 1; uw1 = (mask >> 4) & 1; vw1 = (mask >> 3) & 1
        uw2 = (mask >> 2) & 1; vw2 = (mask >> 1) & 1; w1w2 = mask & 1
        if (uv and uw1 and vw1) or (uv and uw2 and vw2) or (uw1 and uw2 and w1w2) or (vw1 and vw2 and w1w2):
            continue
        m_swap = (uv << 5) | (uw2 << 4) | (vw2 << 3) | (uw1 << 2) | (vw1 << 1) | w1w2
        canon = min(mask, m_swap)
        if canon not in flag24_map:
            flag24_map[canon] = len(flag24_map)
    n24 = len(flag24_map)
    lut24 = [-1] * 64
    for mask in range(64):
        uv = (mask >> 5) & 1; uw1 = (mask >> 4) & 1; vw1 = (mask >> 3) & 1
        uw2 = (mask >> 2) & 1; vw2 = (mask >> 1) & 1; w1w2 = mask & 1
        m_swap = (uv << 5) | (uw2 << 4) | (vw2 << 3) | (uw1 << 2) | (vw1 << 1) | w1w2
        c = min(mask, m_swap)
        if c in flag24_map:
            lut24[mask] = flag24_map[c]

    # Precompute 5040 tuples for R2 + G1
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
    inv_5040 = 1.0 / 5040.0

    R2_E = np.zeros((n24, num_g))
    R2_C = np.zeros((n24, num_g))

    # Also compute psi_v^(alpha) localized by u (uv in {0, 1})!
    # Recall psi_v^(alpha)(w) = alpha*d(v) - d_{N(v)}(w) for w not in N(v):
    # Needs 7 vertices (v, a, b, y, z, x1, x2) + 1 localization vertex u -> 8 vertices!
    # Fast factored evaluation: for each (v, u) (56 pairs), remaining 6 vertices R:
    # Actually just evaluate on (v, u) + ordered {x1, x2} + ... Wait: we can compute exact 7-vertex
    # psi_v^(alpha) for EVERY 7-vertex subgraph induced by removing u (8 choices of u, 7 choices of v)!
    # WAIT A SECOND! Removing u leaves 7 vertices -> we can reuse exact 7-vertex psi_v^(alpha)
    # evaluated directly on the 7-vertex induced subgraph (G - u), weighted by 1_{u~v} and 1_{u!~v}!!
    # Let's check: does E_{u, v, perm(V\{u,v})}[1_{u~v} * F(v, ...)] == (1/8) sum_u (1/7) sum_{v!=u} 1_{u~v} * E_{perm(V\{u,v})}[F(v, ...)]?
    # YES!! EXACT IDENTITY!! And for each 8-vertex graph there are only 8 vertex deletions!
    # Even faster: cache the 7-vertex per-root psi values by (canonical_1root_7flag)!
    psi_ea2 = np.zeros((2, num_g)); psi_ea1 = np.zeros((2, num_g)); psi_ea0 = np.zeros((2, num_g))
    psi_ca2 = np.zeros((2, num_g)); psi_ca1 = np.zeros((2, num_g)); psi_ca0 = np.zeros((2, num_g))

    perms6 = list(itertools.permutations(range(1, 7)))  # 720 perms for 6 non-root vertices in 7-v flag!
    inv_720 = 1.0 / 720.0
    psi_root_cache = {}

    def eval_psi_rooted_7(sub7):
        """Exact psi_v^(alpha) polynomial rooted at vertex 0 in a 7-vertex graph sub7 (720 perms!)."""
        key = tuple(sub7)
        res = psi_root_cache.get(key)
        if res is not None:
            return res
        A7 = [[(sub7[i] >> j) & 1 for j in range(7)] for i in range(7)]
        av = A7[0]
        ea2 = ea1 = ea0 = ca2 = ca1 = ca0 = 0.0
        for a, b, y, z, x1, x2 in perms6:
            va = av[a]; vb = av[b]; vy = av[y]; vz = av[z]; vx1 = av[x1]; vx2 = av[x2]
            if (not vb) and vx1 and (not vy) and vx2:
                bx1 = A7[b][x1]; yx2 = A7[y][x2]
                ca2 += 1.0; ca1 -= (bx1 + yx2); ca0 += bx1 * yx2
            if A7[y][z]:
                ha = 0.5 - va
                if vy and (not vz):
                    if (not vb) and vx1 and vx2:
                        bx1 = A7[b][x1]; zx2 = A7[z][x2]
                        ea2 += ha; ea1 -= ha * (bx1 + zx2); ea0 += ha * (bx1 * zx2)
                elif (not vy) and (not vz):
                    if vx1 and vx2:
                        yx1 = A7[y][x1]; zx2 = A7[z][x2]
                        hahb = 0.5 * ha * (0.5 - vb)
                        ea2 += hahb; ea1 -= hahb * (yx1 + zx2); ea0 += hahb * (yx1 * zx2)
        res = (ea2 * inv_720, ea1 * inv_720, ea0 * inv_720, ca2 * inv_720, ca1 * inv_720, ca0 * inv_720)
        psi_root_cache[key] = res
        return res

    from flag_algebra_128 import induced_sub_adj

    for gi, adj in enumerate(graphs_N):
        A = [[(adj[i] >> j) & 1 for j in range(8)] for i in range(8)]

        # 1. R2
        r2e = [0.0] * n24; r2c = [0.0] * n24
        for u, v, w1, w2, y, z, a, b in tuples_24:
            au = A[u]; av = A[v]
            t24 = lut24[(au[v] << 5) | (au[w1] << 4) | (av[w1] << 3) | (au[w2] << 2) | (av[w2] << 1) | A[w1][w2]]
            va = av[a]; vb = av[b]
            a_B = au[a] & (1 - va); b_B = au[b] & (1 - vb)
            Da = 1.0 - va + a_B; Db = 1.0 - vb + b_B
            r2c[t24] += Da * Db
            if A[y][z]:
                vy = av[y]; vz = av[z]
                y_B = au[y] & (1 - vy); z_B = au[z] & (1 - vz)
                y_C = (1 - vy) & (1 - au[y]); z_C = (1 - vz) & (1 - au[z])
                ha = 0.5 - va; hb = 0.5 - vb
                if (vy and z_B) or (vz and y_B):
                    r2e[t24] += 0.25 * (Da * (2.0 * hb) + Db * (2.0 * ha))
                elif (vy and z_C) or (vz and y_C):
                    r2e[t24] += 0.25 * (Da * hb + Db * ha)
                elif (y_B and z_C) or (z_B and y_C):
                    r2e[t24] += 0.5 * (2.0 * ha * hb)
                elif y_C and z_C:
                    r2e[t24] += 0.5 * ha * hb
        R2_E[:, gi] = [val * inv_5040 for val in r2e]
        R2_C[:, gi] = [val * inv_5040 for val in r2c]

        # 2. psi_v^(alpha) localized by u (56 pairs (v, u))
        acc = [[0.0]*6, [0.0]*6]
        for u in range(8):
            rem7 = [x for x in range(8) if x != u]
            for v in rem7:
                uv = (adj[u] >> v) & 1
                verts = [v] + [x for x in rem7 if x != v]
                sub7 = induced_sub_adj(adj, verts)
                vals = eval_psi_rooted_7(sub7)
                row = acc[uv]
                for k in range(6):
                    row[k] += vals[k]
        for uv in (0, 1):
            psi_ea2[uv, gi] = acc[uv][0] / 56.0
            psi_ea1[uv, gi] = acc[uv][1] / 56.0
            psi_ea0[uv, gi] = acc[uv][2] / 56.0
            psi_ca2[uv, gi] = acc[uv][3] / 56.0
            psi_ca1[uv, gi] = acc[uv][4] / 56.0
            psi_ca0[uv, gi] = acc[uv][5] / 56.0

    print(f"Computed extra N=8 rules (R2, 2-loc psi_v) in {time.perf_counter()-t0:.2f}s (psi cache={len(psi_root_cache)})", flush=True)
    return {
        "R2_E": R2_E, "R2_C": R2_C,
        "psi_ea2": psi_ea2, "psi_ea1": psi_ea1, "psi_ea0": psi_ea0,
        "psi_ca2": psi_ca2, "psi_ca1": psi_ca1, "psi_ca0": psi_ca0,
    }


def main():
    t0 = time.perf_counter()
    data = dict(np.load("N8_cache.npz", allow_pickle=True))
    extra_path = Path("N8_extra_rules.npz")
    if extra_path.exists():
        extra = dict(np.load(extra_path))
    else:
        _, graphs_8 = enumerate_tf_graphs_incremental(8)[8]
        extra = compute_extra_N8_rules(graphs_8)
        np.savez_compressed(extra_path, **extra)

    block_sizes = data["block_sizes"].tolist()
    block_mats = [data[f"B_{i}"] for i in range(len(block_sizes))]
    L_delta = data["L_delta"]
    ed_vec = data["ed_vec"]
    num_g = len(ed_vec)
    n24 = data["R1_E"].shape[0]
    n34 = data["U3_T1_0"].shape[0]

    # Build sparse constraint list helper (46 blocks r <= 85 = valid outer relaxation, fast in Clarabel!)
    def solve_at_c(c_val, max_r=85, solver="CLARABEL"):
        ts = time.perf_counter()
        x = cp.Variable(num_g, nonneg=True)
        slack = cp.Variable()
        cons = [cp.sum(x) == 1.0, ed_vec @ x >= 8.0 * c_val + slack, L_delta @ x >= 0.0]
        nb = 0
        for r, B_mat in zip(block_sizes, block_mats):
            if r <= max_r:
                cons.append(cp.reshape(B_mat @ x, (r, r), order="C") >> 0)
                nb += 1
        for i in range(n24):
            cons.append((data["R1_E"][i] - c_val * data["R1_C"][i]) @ x >= slack)
            cons.append((extra["R2_E"][i] - c_val * extra["R2_C"][i]) @ x >= slack)
        for uv in (0, 1):
            for a in [1.0, 1.25, 1.5, 2.5, 5.0]:
                e_v = extra["psi_ea2"][uv]*a*a + extra["psi_ea1"][uv]*a + extra["psi_ea0"][uv]
                c_v = extra["psi_ca2"][uv]*a*a + extra["psi_ca1"][uv]*a + extra["psi_ca0"][uv]
                cons.append((e_v - c_val * c_v) @ x >= slack)
        for s in [0.008, 0.025, 0.08, 0.25]:
            inv_s = 1.0 / s
            for i in range(n24):
                cons.append((data["T1_0"][i] + s*data["T1_s"][i] + inv_s*data["T1_i"][i] - c_val*data["T1_c"][i]) @ x >= slack)
                cons.append((data["T2_0"][i] + s*data["T2_s"][i] + inv_s*data["T2_i"][i] - c_val*data["T2_c"][i]) @ x >= slack)
                cons.append((data["X1_0"][i] + s*data["X1_s"][i] + inv_s*data["X1_i"][i] - c_val*data["X1_c"][i]) @ x >= slack)
                cons.append((data["X2_0"][i] + s*data["X2_s"][i] + inv_s*data["X2_i"][i] - c_val*data["X2_c"][i]) @ x >= slack)
            for j in range(n34):
                if np.any(data["U3_T1_c"][j] > 0):
                    cons.append((data["U3_T1_0"][j] + s*data["U3_T1_s"][j] + inv_s*data["U3_T1_i"][j] - c_val*data["U3_T1_c"][j]) @ x >= slack)
                if np.any(data["U3_T2_c"][j] > 0):
                    cons.append((data["U3_T2_0"][j] + s*data["U3_T2_s"][j] + inv_s*data["U3_T2_i"][j] - c_val*data["U3_T2_c"][j]) @ x >= slack)

        prob = cp.Problem(cp.Maximize(slack), cons)
        if solver == "CLARABEL":
            prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-8, tol_gap_rel=1e-8, tol_feas=1e-8)
        else:
            prob.solve(solver=cp.SCS, eps=1e-7, max_iters=25000)
        ed = float(ed_vec @ x.value) if x.value is not None else -1.0
        print(f"[{solver:8s} {nb}blks] c={c_val:.6f} | slack={prob.value:+.4e} | status={prob.status} | ed={ed:.5f} | t={time.perf_counter()-ts:.1f}s", flush=True)
        return prob.value, prob.status, ed

    c_raz = 27.0 / 1024.0
    print(f"=== WORLD RECORD TEST AT RAZBOROV 27/1024 = {c_raz:.8f} ===", flush=True)
    # First fast SCS check (46 blocks -> ~20s) to know exact bracket before Clarabel!
    v_raz, _, _ = solve_at_c(c_raz, max_r=85, solver="SCS")
    if v_raz is not None and v_raz < -1e-6:
        print("  >>> SCS NEGATIVE AT 27/1024! Probing lower bounds with SCS...", flush=True)
        for ct in [0.0260, 0.0255, 0.0250]:
            v, _, _ = solve_at_c(ct, max_r=85, solver="SCS")
            if v is not None and v > 0:
                break
    # Now HIGH-PRECISION CLARABEL verification at 27/1024!
    print("  >>> Running HIGH-PRECISION CLARABEL (1e-8) at 27/1024...", flush=True)
    v_cl, st_cl, ed_cl = solve_at_c(c_raz, max_r=85, solver="CLARABEL")
    print(f"\n>>> FINAL CLARABEL VERDICT AT 27/1024: slack = {v_cl:+.6e} ({'SHATTERED RAZBOROV!' if (v_cl is not None and v_cl < -1e-7) else 'not yet'})", flush=True)


if __name__ == "__main__":
    main()
