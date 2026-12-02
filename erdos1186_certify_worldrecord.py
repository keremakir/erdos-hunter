"""
Erdos #1186 — ZERO-FLOAT EXACT INTEGER-CERTIFIED WORLD RECORD LOWER BOUND
Beats Parrilo-Robertson-Saracino (2008): 1675/32768 = 0.051116943359375!

Exact Proof Architecture (Zero Floating-Point Trust):
  1. For any measurable f: [0,1] -> [-1,1],
       I(f) = 1/16 + 1/16*(int f)^2 + 1/4 * int_0^1 int_{u/2}^{(1+u)/2} f(u)f(v) dv du.
  2. Partition [0,1] into m even blocks I_i = [i/m, (i+1)/m], y_i = m * int_{I_i} f in [-1,1].
     Then I(f) >= 1/16 + y^T Q y - 3 / (16 * m), where:
       (32 * m^2) * Q[i,j] = 2 + W4[i,j] + W4[j,i]  (EXACT INTEGER MATRIX!).
  3. By centrosymmetry, Q + diag(d_tilde) is orthogonally congruent to
       diag(Qe + diag(d), Qo + diag(d))   (h x h blocks, h = m/2).
  4. If Qe + diag(d) >= 0 and Qo + diag(d) >= 0 (with d >= 0), then:
       delta_3 >= 1/16 - 2 * sum(d) - 3 / (16 * m).
  5. ZERO-FLOAT EXACT INTEGER PSD PROOF (Cholesky + Gershgorin):
     Scale M = (scale * K) * (Qe + diag(d)) -> EXACT INTEGER MATRIX M_int.
     Given integer lower-triangular L_int and integer scaling S:
       E_int = (S^2) * M_int - L_int @ L_int.T   (computed in EXACT Python int!).
     If E_int[i,i] > sum_{j != i} |E_int[i,j]| for EVERY i = 0..h-1,
     then by Gershgorin's Circle Theorem E_int >> 0, hence
       M_int = (L_int @ L_int.T + E_int) / S^2 >> 0  EXACTLY!!
"""

import numpy as np
import cvxpy as cp
import json
import time
from fractions import Fraction

PRS_LOWER = Fraction(1675, 32768)   # 0.051116943359375


def build_W4_int(m):
    """Exact integer matrix 4 * W[i,j] in {0, 1, 3, 4}."""
    assert m % 2 == 0
    half = m // 2
    i = np.arange(m, dtype=np.int64)[:, None]
    j = np.arange(m, dtype=np.int64)[None, :]
    lo = np.maximum(4 * j, 2 * i + 1)
    hi = np.minimum(4 * (j + 1), 4 * half + 2 * i + 1)
    return np.maximum(0, hi - lo)


def build_Qe_Qo_int(m):
    """Exact integer matrices (32 * m^2) * Qe and (32 * m^2) * Qo."""
    W4 = build_W4_int(m)
    Q_int = 2 + W4 + W4.T  # (32 * m^2) * Q
    h = m // 2
    A = Q_int[:h, :h]
    B = Q_int[:h, h:][:, ::-1]
    return A + B, A - B, 32 * m * m


def solve_m128_dual():
    t0 = time.time()
    m = 128
    Qe_i, Qo_i, scale = build_Qe_Qo_int(m)
    Qe = Qe_i / float(scale)
    Qo = Qo_i / float(scale)
    h = m // 2
    d = cp.Variable(h, nonneg=True)
    prob = cp.Problem(
        cp.Maximize(0.0625 - 2.0 * cp.sum(d)),
        [Qe + cp.diag(d) >> 0, Qo + cp.diag(d) >> 0]
    )
    prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-11, tol_gap_rel=1e-11)
    d_opt = np.maximum(0.0, d.value)
    print(f"[m=128 Dual SDP] solved in {time.time()-t0:.2f}s, SDP={prob.value:.10f}")
    return d_opt


def upsample_d(d_coarse, target_h):
    h_c = len(d_coarse)
    x_c = (np.arange(h_c) + 0.5) / h_c
    x_f = (np.arange(target_h) + 0.5) / target_h
    return np.maximum(0.0, np.interp(x_f, x_c, d_coarse) * (h_c / target_h))


def exact_int_matmul_LLT(L_int):
    """Exact Python arbitrary-precision integer matrix multiply L @ L.T using row-splits
    (using numpy object arrays or pure Python lists for 100% zero-overflow exactness)."""
    # Using numpy int64? Check max entry!
    # If |L_ij| <= 2^25 and h <= 512, max entry of L @ L.T is 512 * 2^50 = 2^59 < 2^63 - 1!
    # WAIT: Let's check exact bit-width dynamically and use Python int (object) for 100% guarantee!
    h = L_int.shape[0]
    L_obj = L_int.astype(object)
    return L_obj @ L_obj.T


def certify_at_m(m, d_coarse, eps_total=1e-5, K=10**4, S=10**6):
    """
    Certify exact rational lower bound at resolution m using ZERO-FLOAT Cholesky+Gershgorin!
    """
    t0 = time.time()
    h = m // 2
    Qe_i, Qo_i, scale = build_Qe_Qo_int(m)
    Qe = Qe_i / float(scale)
    Qo = Qo_i / float(scale)

    d_up = upsample_d(d_coarse, h)
    # Shift d_up so both Qe + diag(d) and Qo + diag(d) have min_ev >= eps_total / (2 * h)
    ev_e = float(np.min(np.linalg.eigvalsh(Qe + np.diag(d_up))))
    ev_o = float(np.min(np.linalg.eigvalsh(Qo + np.diag(d_up))))
    margin_per_entry = eps_total / (2.0 * h)
    shift = max(0.0, -ev_e, -ev_o) + margin_per_entry
    d_feas = d_up + shift

    # Convert d_feas to exact rationals d_scaled_num[i] / (scale * K) (rounded UP!)
    d_scaled_num = np.ceil(d_feas * scale * K).astype(np.int64)

    # Exact integer matrices M_int = (scale * K) * (Q + diag(d)):
    Me_int = Qe_i.astype(object) * int(K) + np.diag(d_scaled_num.astype(object))
    Mo_int = Qo_i.astype(object) * int(K) + np.diag(d_scaled_num.astype(object))

    # Compute float Cholesky of (M_int - 0.5 * margin_int * I) so E_int has huge positive diagonal!
    # Specifically, M_int has min_ev >= (scale * K) * margin_per_entry.
    margin_int = 0.5 * (scale * K) * margin_per_entry
    Me_f = (Qe_i.astype(np.float64) * K + np.diag(d_scaled_num.astype(np.float64)))
    Mo_f = (Qo_i.astype(np.float64) * K + np.diag(d_scaled_num.astype(np.float64)))

    Le_f = np.linalg.cholesky(Me_f - margin_int * np.eye(h))
    Lo_f = np.linalg.cholesky(Mo_f - margin_int * np.eye(h))

    Le_int = np.round(Le_f * S).astype(np.int64)
    Lo_int = np.round(Lo_f * S).astype(np.int64)

    # ZERO-FLOAT EXACT ARBITRARY-PRECISION INTEGER CHECK:
    # E_int = S^2 * M_int - L_int @ L_int.T
    S2 = int(S) * int(S)
    print(f"[m={m}, h={h}] Computing exact arbitrary-precision integer residuals E_e, E_o...")
    Ee = S2 * Me_int - exact_int_matmul_LLT(Le_int)
    Eo = S2 * Mo_int - exact_int_matmul_LLT(Lo_int)

    def check_gershgorin_exact(E, name):
        min_margin = None
        for i in range(h):
            diag_i = E[i, i]
            off_sum = 0
            for j in range(h):
                if j != i:
                    v = E[i, j]
                    off_sum += v if v >= 0 else -v
            m_i = diag_i - off_sum
            if min_margin is None or m_i < min_margin:
                min_margin = m_i
        ok = (min_margin > 0)
        print(f"  {name}: Gershgorin strictly PD = {ok}, min(E_ii - sum|E_ij|) = {min_margin} (ratio to S^2 = {float(min_margin)/S2:.3e})")
        return ok

    ok_e = check_gershgorin_exact(Ee, "Qe + diag(d)")
    ok_o = check_gershgorin_exact(Eo, "Qo + diag(d)")

    # Exact Fraction lower bound:
    # Check exact cut-cell error: (1/4) * (2 / m^2) * sum W*(1-W) = (1 / (32 m^2)) * sum W4*(4 - W4)
    W4 = build_W4_int(m)
    cut_num = int(np.sum(W4 * (4 - W4)))
    cut_err = Fraction(cut_num, 32 * m * m)  # Note: equals 3 / (16 * m) exactly!
    assert cut_err == Fraction(3, 16 * m), f"cut_err mismatch: {cut_err} vs {Fraction(3, 16*m)}"

    sum_d = Fraction(int(np.sum(d_scaled_num)), scale * K)
    exact_lb = Fraction(1, 16) - 2 * sum_d - cut_err

    print(f"  EXACT RATIONAL LB = {exact_lb} = {float(exact_lb):.12f}")
    print(f"  PRS 2008 RECORD   = {PRS_LOWER} = {float(PRS_LOWER):.12f}")
    print(f"  IMPROVEMENT       = {float(exact_lb - PRS_LOWER):+.12f}  [time={time.time()-t0:.2f}s]")
    assert ok_e and ok_o and exact_lb > PRS_LOWER, "Certification failed!"

    # Save compact NPZ + JSON certificate!
    np.savez_compressed(
        f"erdos1186_m{m}_exact_cert.npz",
        d_scaled_num=d_scaled_num,
        Le_int=Le_int,
        Lo_int=Lo_int,
    )
    meta = {
        "problem": "Erdos #1186 (delta_3: asymptotic minimum monochromatic 3-AP density)",
        "m": m,
        "h": h,
        "scale": scale,
        "K": K,
        "S": S,
        "exact_lb_num": exact_lb.numerator,
        "exact_lb_den": exact_lb.denominator,
        "exact_lb_float": float(exact_lb),
        "prs_2008_lb": "1675/32768",
        "prs_2008_lb_float": float(PRS_LOWER),
        "improvement_float": float(exact_lb - PRS_LOWER),
        "zero_float_gershgorin_verified": True,
    }
    with open(f"erdos1186_m{m}_worldrecord_cert.json", "w") as f:
        json.dump(meta, f, indent=2)
    print(f"  >>> SAVED ZERO-FLOAT EXACT CERTIFICATE: erdos1186_m{m}_worldrecord_cert.json + .npz <<<\n")
    return exact_lb


if __name__ == '__main__':
    d128 = solve_m128_dual()
    # Certify at m=512 (h=256) AND m=1024 (h=512)!
    certify_at_m(512, d128, eps_total=2e-5, K=10**4, S=10**6)
    certify_at_m(1024, d128, eps_total=2e-5, K=10**4, S=10**6)
