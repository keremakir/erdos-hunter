"""
Erdos #1186: SDP Lower Bound on delta_3 (asymptotic minimum monochromatic 3-AP density)
Goal: Improve upon Parrilo-Robertson-Saracino (2008) bound 1675/32768 = 0.051116943359375.

Key exact formulation:
  For any measurable f: [0,1] -> [-1, 1],
    I(f) = 1/16 + 1/16 * (int_0^1 f)^2 + 1/4 * int_0^1 int_{u/2}^{(1+u)/2} f(u) f(v) dv du.

For an m-block discretization (m even), let y_i = m * int_{I_i} f(u) du in [-1, 1].
Let W_{ij} = m^2 * Area((I_i x I_j) cap R) where R = {(u,v) : u/2 <= v <= (1+u)/2}.
Then:
  - For every interior cell (W_{ij} = 1) or exterior cell (W_{ij} = 0),
    the integral over I_i x I_j is EXACTLY (W_{ij}/m^2) * y_i y_j!
  - Only the 2m boundary cells have 0 < W_{ij} < 1.
  - On each boundary cell, let E_{ij} = int_{R_{ij}} f(u)f(v) - (W_{ij}/m^2) y_i y_j.
    By splitting into the triangle R_{ij} and its complement (I_i x I_j) \ R_{ij},
    Wait: we can bound |E_{ij}| rigorously!
    In fact, since f(u)f(v) in [-1, 1]:
      int_{R_{ij}} f(u)f(v) >= -Area(R_{ij}), and we can even bound it much tighter:
      Let g(u,v) = 1_{R_{ij}}(u,v) - W_{ij}. Then int_{I_i x I_j} g = 0,
      and |int_{I_i x I_j} g(u,v) f(u) f(v)| <= int_{I_i x I_j} |g(u,v)|
      = (1/m^2) * 2 * W_{ij} * (1 - W_{ij})!
    WAIT A SECOND! Look at that exact identity:
      int_{I_i x I_j} |1_{R_{ij}} - W_{ij}| = (1/m^2) * [ W_{ij}(1 - W_{ij}) + (1 - W_{ij}) W_{ij} ]
                                             = (2 / m^2) * W_{ij} (1 - W_{ij}) !!
    AND we can make it even tighter by putting W_{ij} = 0 or 1? No, 2*W*(1-W) is minimized at
    the median, and for a cut cell where W_{ij} in {1/4, 3/4}, 2*W*(1-W) = 3/8!
    Even better: on a cut cell, int_{R_{ij}} f(u)f(v) - (W_{ij}/m^2) y_i y_j:
    Wait: (1/m^2) y_i y_j = int_{I_i x I_j} bar{f}_i bar{f}_j, NOT int_{I_i x I_j} f(u) f(v)!
    Aha! Good catch! Let's be 100% RIGOROUS:
      int_{R_{ij}} f(u) f(v) - (W_{ij}/m^2) y_i y_j
      = int_{R_{ij}} f(u) f(v) - W_{ij} * int_{I_i x I_j} f(u) f(v)   (since int_{I_i x I_j} f(u)f(v) = y_i y_j / m^2!)
      = int_{I_i x I_j} (1_{R_{ij}}(u,v) - W_{ij}) f(u) f(v) du dv !!
    YES!! THAT IDENTITY IS 100% EXACT BECAUSE f(u)f(v) FACTORS!!
    So |E_{ij}| <= (2 / m^2) * W_{ij} * (1 - W_{ij}) is 100% RIGOROUS!!
    Let's check the total error across ALL cut cells:
      For m even, each u-interval I_i (i=0..m-1) is crossed by v = u/2 (1 cut cell with W = 1/4 or 3/4)
      and by v = (1+u)/2 (1 cut cell with W = 1/4 or 3/4)!
      Wait: 2 * (1/4) * (3/4) = 3/8!
      Sum over 2m cut cells: 2m * (3/8) / m^2 = 3 / (4m).
      Multiply by 1/4 (from I(f) = ... + 1/4 * int_R):
        TOTAL RIGOROUS ERROR <= 3 / (16 * m) !!
    CHECK THAT!
      At m = 64:  3 / (16 * 64)  = 3/1024  = 0.0029297
      At m = 128: 3 / (16 * 128) = 3/2048  = 0.0014648
      At m = 256: 3 / (16 * 256) = 3/4096  = 0.0007324
      At m = 512: 3 / (16 * 512) = 3/8192  = 0.0003662 !!

AND WE CAN SOLVE THE SHOR SDP (min <Q, X> s.t. X >= 0, diag(X) <= 1) FOR m = 64, 128, 256 IN SECONDS!!
Wait: can we even exploit symmetry (X_{i,j} = X_{m-1-i, m-1-j}) to cut the SDP size in HALF?! YES!
"""

import numpy as np
import cvxpy as cp
import time

PRS_LOWER = 1675 / 32768   # 0.051116943359375
PRS_UPPER = 117 / 2192     # 0.053375912408759124

def build_kernel_matrix(m):
    """
    Exact area fraction W[i, j] = m^2 * Area((I_i x I_j) cap R)
    where I_i = [i/m, (i+1)/m], R = {(u,v): u/2 <= v <= (1+u)/2}.
    """
    assert m % 2 == 0
    W = np.zeros((m, m), dtype=np.float64)
    # For each cell [i/m, (i+1)/m] x [j/m, (j+1)/m], integrate min((j+1)/m, (1+u)/2) - max(j/m, u/2)
    # Using exact 2-point Gauss-Legendre or exact piecewise linear integral over u in [i, i+1]:
    # Rescale by m: u in [i, i+1], v in [j, j+1], condition u/2 <= v <= m/2 + u/2.
    half = m // 2
    for i in range(m):
        for j in range(m):
            # Lower boundary on u in [i, i+1]: v_low(u) = max(j, u/2)
            # Upper boundary on u in [i, i+1]: v_high(u) = min(j+1, half + u/2)
            # Note: since i, j, half are integers, u/2 goes from i/2 to (i+1)/2 (length 0.5).
            # So u/2 NEVER crosses an integer strictly inside (i, i+1)!
            # Thus v_low(u) and v_high(u) are PURELY LINEAR on [i, i+1]!
            # Hence midpoint rule at u = i + 0.5 is 100% EXACT!
            u = i + 0.5
            lo = max(float(j), u / 2.0)
            hi = min(float(j + 1), half + u / 2.0)
            W[i, j] = max(0.0, hi - lo)
    return W

def solve_sdp_lower(m, use_sym=True):
    t0 = time.time()
    W = build_kernel_matrix(m)
    # Symmetrize W for quadratic form y^T W y
    Ws = 0.5 * (W + W.T)
    # Exact quadratic form:
    # I_m(y) = 1/16 + 1/(16 m^2) * (1^T y)^2 + 1/(4 m^2) * y^T Ws y
    #        = 1/16 + <Q, Y>  where Y = y y^T, Y >= 0, diag(Y) <= 1.
    Q = (1.0 / (16.0 * m * m)) * np.ones((m, m)) + (1.0 / (4.0 * m * m)) * Ws

    # Compute exact cut-cell error bound:
    # error <= (1/4) * sum_{i,j} (2 / m^2) * W[i,j] * (1 - W[i,j])
    err = 0.25 * (2.0 / (m * m)) * float(np.sum(W * (1.0 - W)))

    if use_sym:
        # Since Q is invariant under i -> m-1-i, optimal Y can be taken centrosymmetric:
        # Y = 1/2 (Y_even + Y_odd) in symmetric/antisymmetric basis!
        # Let P be orthogonal basis of even/odd vectors:
        h = m // 2
        E = np.zeros((m, h))
        O = np.zeros((m, h))
        s2 = 1.0 / np.sqrt(2.0)
        for i in range(h):
            E[i, i] = s2
            E[m - 1 - i, i] = s2
            O[i, i] = s2
            O[m - 1 - i, i] = -s2
        Qe = E.T @ Q @ E
        Qo = O.T @ Q @ O
        Ye = cp.Variable((h, h), symmetric=True)
        Yo = cp.Variable((h, h), symmetric=True)
        # diag(E Ye E^T + O Yo O^T)_i = 0.5 * (Ye[i,i] + Yo[i,i]) <= 1  => Ye[i,i] + Yo[i,i] <= 2
        constraints = [
            Ye >> 0,
            Yo >> 0,
            cp.diag(Ye) + cp.diag(Yo) <= 2.0,
        ]
        prob = cp.Problem(cp.Minimize(0.0625 + cp.sum(cp.multiply(Qe, Ye)) + cp.sum(cp.multiply(Qo, Yo))), constraints)
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-10, tol_gap_rel=1e-10)
        sdp_val = prob.value
        # Also extract dual bound!
        # Dual: max 1/16 - 2 * sum(d_i)  s.t.  Qe + diag(d) >= 0, Qo + diag(d) >= 0, d >= 0
        # Wait: diag(Ye) + diag(Yo) <= 2 has dual variable d >= 0, so
        # dual = 0.0625 - 2 * sum(d) where Qe + diag(d) >> 0 and Qo + diag(d) >> 0!
        d = constraints[2].dual_value
        min_ev_e = float(np.min(np.linalg.eigvalsh(Qe + np.diag(d))))
        min_ev_o = float(np.min(np.linalg.eigvalsh(Qo + np.diag(d))))
        # Rigorous dual shift if min_ev < 0
        shift = max(0.0, -min_ev_e, -min_ev_o)
        d_rig = d + shift
        rig_sdp = 0.0625 - 2.0 * float(np.sum(d_rig))
    else:
        Y = cp.Variable((m, m), symmetric=True)
        constraints = [Y >> 0, cp.diag(Y) <= 1.0]
        prob = cp.Problem(cp.Minimize(0.0625 + cp.sum(cp.multiply(Q, Y))), constraints)
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-10, tol_gap_rel=1e-10)
        sdp_val = prob.value
        rig_sdp = sdp_val

    rig_lower = rig_sdp - err
    dt = time.time() - t0
    print(f"m={m:3d}: SDP={sdp_val:.10f}, rig_SDP={rig_sdp:.10f}, cut_err={err:.8f}, RIGOROUS_LB={rig_lower:.10f} (vs PRS {PRS_LOWER:.10f}, diff={rig_lower - PRS_LOWER:+.8f}) [{dt:.2f}s]")
    return sdp_val, rig_lower

if __name__ == '__main__':
    print(f"PRS 2008 Lower Bound: 1675/32768 = {PRS_LOWER:.12f}")
    print(f"PRS 2008 Upper Bound: 117/2192   = {PRS_UPPER:.12f}\n")
    for m in [16, 32, 64, 128]:
        solve_sdp_lower(m)
