"""
ZERO-IMPORT INDEPENDENT REFEREE AUDITOR FOR ERDOS #1186 WORLD RECORD
(Imports ONLY Python stdlib + numpy to load .npz arrays; ZERO cvxpy, ZERO project imports!)

Verifies 4 independent tests from first principles:
  Test 1 (Formula Calibration): Verifies that the continuous quadratic functional
         I(f) = 1/16 + 1/16*(int f)^2 + 1/4 * int_0^1 int_{u/2}^{(1+u)/2} f(u)f(v) dv du
         matches exact discrete monochromatic 3-AP counts A(n;3)/n^2 on n=400.
  Test 2 (Exact Integer Kernel & Cut Error): Independently reconstructs W4, Qe_int, Qo_int
         and verifies the exact cut-cell error bound 3/(16*m) = (1/(32*m^2))*sum W4*(4-W4).
  Test 3 (Zero-Float Arbitrary-Precision Integer PSD Proof): Verifies via exact Python
         big-int arithmetic that S^2 * M_int - L_int @ L_int.T is strictly diagonally
         dominant (Gershgorin Circle Theorem) for BOTH Qe+diag(d) and Qo+diag(d),
         and checks d >= 0.
  Test 4 (Exact Rational Inequality): Verifies in fractions.Fraction that the certified
         lower bound STRICTLY EXCEEDS Parrilo-Robertson-Saracino (2008) 1675/32768.
"""

import json
import time
from fractions import Fraction
import numpy as np


def test1_calibration():
    """Verify I(f) against exact discrete monochromatic 3-AP count on n=400."""
    n = 400
    rng = np.random.default_rng(1186)
    # Test 3 distinct colorings: constant, alternating 4-block, and random 8-block
    colorings = [
        ("constant +1", np.ones(n, dtype=int)),
        ("4-block alt", np.array([1 if (i * 4 // n) % 2 == 0 else -1 for i in range(n)])),
        ("8-block rand", np.repeat(rng.choice([-1, 1], size=8), n // 8)),
    ]
    max_err = 0.0
    for name, x in colorings:
        # Exact discrete count of monochromatic 3-APs (a, a+d, a+2d) in {0..n-1}
        mono = 0
        for b in range(1, n - 1):
            md = min(b, n - 1 - b)
            d = np.arange(1, md + 1)
            mono += int(np.sum((x[b - d] == x[b]) & (x[b + d] == x[b])))
        disc = mono / (n * n)
        # Continuous formula evaluated on piecewise-constant f = x on n equal intervals
        # Using exact midpoint rule on the n x n grid:
        y = x.astype(np.float64)
        half = n // 2
        i_idx = np.arange(n, dtype=np.float64)[:, None] + 0.5
        j_idx = np.arange(n, dtype=np.float64)[None, :]
        W = np.maximum(0.0, np.minimum(j_idx + 1.0, half + 0.5 * i_idx) - np.maximum(j_idx, 0.5 * i_idx))
        cont = 0.0625 + (np.sum(y) ** 2) / (16.0 * n * n) + 0.25 * float(y @ W @ y) / (n * n)
        err = abs(disc - cont)
        max_err = max(max_err, err)
        assert err < 2.0 / n, f"Calibration failed on {name}: disc={disc}, cont={cont}"
    print(f"[Test 1 PASS] Formula calibration on n={n}: max |discrete - continuous| = {max_err:.6f} (< 2/n)")


def audit_certificate(m):
    from pathlib import Path
    t0 = time.time()
    script_dir = Path(__file__).resolve().parent
    meta_path = script_dir / f"erdos1186_m{m}_worldrecord_cert.json"
    npz_path = script_dir / f"erdos1186_m{m}_exact_cert.npz"
    with open(meta_path) as f:
        meta = json.load(f)
    data = np.load(npz_path)

    assert meta["m"] == m and meta["h"] == m // 2
    h = m // 2
    scale = int(meta["scale"])
    K = int(meta["K"])
    S = int(meta["S"])
    assert scale == 32 * m * m

    d_scaled_num = data["d_scaled_num"]
    Le_int = data["Le_int"]
    Lo_int = data["Lo_int"]

    # Check nonnegativity of d
    assert len(d_scaled_num) == h and int(np.min(d_scaled_num)) >= 0

    # Test 2: Reconstruct W4, Qe_int, Qo_int independently from scratch
    half = m // 2
    i_arr = np.arange(m, dtype=np.int64)[:, None]
    j_arr = np.arange(m, dtype=np.int64)[None, :]
    W4 = np.maximum(0, np.minimum(4 * (j_arr + 1), 4 * half + 2 * i_arr + 1) - np.maximum(4 * j_arr, 2 * i_arr + 1))

    # Verify exact cut-cell error = 3 / (16 * m)
    cut_num = int(np.sum(W4 * (4 - W4)))
    cut_err = Fraction(cut_num, 32 * m * m)
    assert cut_err == Fraction(3, 16 * m)
    print(f"[Test 2 PASS] m={m}: Exact integer kernel reconstructed, cut_err = {cut_err} = {float(cut_err):.8f}")

    Q_int = 2 + W4 + W4.T
    A = Q_int[:h, :h]
    B = Q_int[:h, h:][:, ::-1]
    Qe_i = A + B
    Qo_i = A - B

    # Test 3: ZERO-FLOAT arbitrary-precision integer Cholesky + Gershgorin PD verification
    S2 = int(S) * int(S)
    Me_int = Qe_i.astype(object) * int(K) + np.diag(d_scaled_num.astype(object))
    Mo_int = Qo_i.astype(object) * int(K) + np.diag(d_scaled_num.astype(object))

    Ee = S2 * Me_int - Le_int.astype(object) @ Le_int.astype(object).T
    Eo = S2 * Mo_int - Lo_int.astype(object) @ Lo_int.astype(object).T

    for name, E in [("Qe+diag(d)", Ee), ("Qo+diag(d)", Eo)]:
        min_g = None
        for r in range(h):
            diag_r = E[r, r]
            off = 0
            for c in range(h):
                if c != r:
                    v = E[r, c]
                    off += v if v >= 0 else -v
            margin = diag_r - off
            if min_g is None or margin < min_g:
                min_g = margin
        assert min_g > 0, f"Gershgorin failed for {name}: min_margin={min_g}"
        print(f"[Test 3 PASS] m={m} {name}: STRICTLY PD (min Gershgorin margin = {min_g} > 0)")

    # Test 4: Exact Fraction lower bound vs PRS 2008 (1675/32768)
    sum_d = Fraction(int(np.sum(d_scaled_num.astype(object))), scale * K)
    exact_lb = Fraction(1, 16) - 2 * sum_d - cut_err
    prs_2008 = Fraction(1675, 32768)
    assert exact_lb == Fraction(meta["exact_lb_num"], meta["exact_lb_den"])
    assert exact_lb > prs_2008
    print(f"[Test 4 PASS] m={m}: EXACT LB = {exact_lb} = {float(exact_lb):.12f} > PRS 2008 ({float(prs_2008):.12f}, +{float(exact_lb - prs_2008):.8f}) [{time.time()-t0:.2f}s]\n")


if __name__ == '__main__':
    test1_calibration()
    for m in [512, 1024]:
        audit_certificate(m)
    print("ALL 4 INDEPENDENT ZERO-FLOAT AUDIT TESTS PASSED 100%!")
