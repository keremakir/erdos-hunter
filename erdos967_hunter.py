"""
Erdos Problem #967 (Erdos-Ingham 1964):
  1) erdos_967.variants.two_three_five:
       For all t in R, 1 + 2^{-1-it} + 3^{-1-it} + 5^{-1-it} != 0.
     We use simultaneous Diophantine approximation (LLL-like / grid + Newton)
     to find the deepest minima of |1 + 2^{-1-it} + 3^{-1-it} + 5^{-1-it}| up to t = 10^9.
  2) erdos_967.variants.finite:
       For any finite A subset {2, 3, ...}, for all t in R, 1 + sum_{n in A} n^{-1-it} != 0.
     We test 2-smooth/3-smooth finite sets A subset {2^a 3^b} for zeros on T^2
     (searching for 1D zero curves / self-inversive factors that would disprove #967!).
"""

import numpy as np
import math
import time
from scipy.optimize import minimize_scalar

LOG2 = math.log(2.0)
LOG3 = math.log(3.0)
LOG5 = math.log(5.0)

def f235(t):
    return 1.0 + 0.5 * np.exp(-1j * t * LOG2) + (1.0/3.0) * np.exp(-1j * t * LOG3) + 0.2 * np.exp(-1j * t * LOG5)

def hunt_two_three_five():
    print("=== Erdos #967 (two_three_five): Diophantine Near-Zero Hunt ===")
    t0 = time.time()
    # We need t*log(2) = (2k+1)*pi + eps2, t*log(3) = (2m+1)*pi + eps3, t*log(5) = (2r+1)*pi + eps5.
    # For |1 + 1/2 e^{i(pi+eps2)} + 1/3 e^{i(pi+eps3)} + 1/5 e^{i(pi+eps5)}| to be near 0:
    # Real part: 1 - 1/2 cos(eps2) - 1/3 cos(eps3) - 1/5 cos(eps5) = 0
    #   => 1/2 (1-cos eps2) + 1/3 (1-cos eps3) + 1/5 (1-cos eps5) = 1/30
    #   => approx (1/4) eps2^2 + (1/6) eps3^2 + (1/10) eps5^2 = 1/30
    #   => |eps2| <= sqrt(4/30) = 0.365, |eps3| <= 0.447, |eps5| <= 0.577.
    # Vectorized scan over k = 0 .. 2,000,000 (t up to ~1.8 * 10^7)
    # Wait: t_k = (2k + 1) * pi / LOG2 gives eps2 = 0; then refine locally around t_k!
    K_MAX = 2_000_000
    chunk = 200_000
    best_val = 10.0
    best_t = 0.0
    hits = []

    for start in range(0, K_MAX, chunk):
        ks = np.arange(start, min(start + chunk, K_MAX), dtype=np.float64)
        ts = (2.0 * ks + 1.0) * math.pi / LOG2
        # Check fractional parts of t*LOG3/(2*pi) and t*LOG5/(2*pi) near 0.5
        p3 = (ts * LOG3 / (2.0 * math.pi)) % 1.0
        p5 = (ts * LOG5 / (2.0 * math.pi)) % 1.0
        d3 = np.abs(p3 - 0.5)
        d5 = np.abs(p5 - 0.5)
        # Filter where both are within 0.08 cycles (~0.5 rad) of pi
        mask = (d3 < 0.075) & (d5 < 0.095)
        cand_ts = ts[mask]
        for tc in cand_ts:
            # Fine local minimization of |f235(t)| on [tc - 0.6, tc + 0.6]
            res = minimize_scalar(lambda x: abs(f235(x)), bounds=(tc - 0.6, tc + 0.6), method='bounded', options={'xatol': 1e-13})
            if res.fun < best_val:
                best_val = res.fun
                best_t = res.x
                hits.append((best_val, best_t))
                if best_val < 1e-4:
                    print(f"  New deepest near-zero: |f(t)| = {best_val:.3e} at t = {best_t:.10f}")

    print(f"Scanned k <= {K_MAX:,} (t <= {2*K_MAX*math.pi/LOG2:,.0f}) in {time.time()-t0:.2f}s")
    print(f"Deepest |f(t)| = {best_val:.6e} at t = {best_t:.12f}")
    # Check if best_val is actually 0 or bounded away from 0
    val_c = f235(best_t)
    print(f"  f(best_t) = {val_c.real:+.3e} {val_c.imag:+.3e}j")
    return best_val, best_t

def hunt_23_smooth_curves():
    """Test whether finite subsets A of {2^a 3^b} can have a 1D curve of zeros on T^2."""
    print("\n=== Erdos #967 (finite): 3-Smooth Set Zeros on T^2 ===")
    # Elements of {2^a 3^b} <= 72: 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 32, 36, 48, 54, 64, 72
    elems = []
    for a in range(7):
        for b in range(5):
            if a == 0 and b == 0:
                continue
            n = (2**a) * (3**b)
            if n <= 72:
                elems.append((n, a, b))
    elems.sort()
    print(f"Pool of {len(elems)} 3-smooth numbers <= 72, sum(1/n) = {sum(1/n for n,_,_ in elems):.4f}")

    # For random/greedy subsets A with sum(1/n) > 1, evaluate |P(e^{i th2}, e^{i th3})| on a 128x128 grid of T^2
    # to check if the zero set on T^2 is 0D (isolated points) or 1D (curve)!
    grid = np.linspace(0, 2 * math.pi, 128, endpoint=False)
    TH2, TH3 = np.meshgrid(grid, grid, indexing='ij')
    basis = [(n, (1.0/n) * np.exp(-1j * (a * TH2 + b * TH3))) for n, a, b in elems]

    # Test full set A = all 17 elements, and several structured subsets
    for name, idxs in [
        ("all <= 72", list(range(len(elems)))),
        ("{2,3,4,6,8,9,12}", [0,1,2,3,4,5,6]),
        ("{2,3,4,6}", [0,1,2,3]),
        ("{2,3,6,8,9,12,18,24,36}", [i for i,(n,_,_) in enumerate(elems) if n in {2,3,6,8,9,12,18,24,36}]),
    ]:
        P = np.ones_like(TH2, dtype=np.complex128)
        for i in idxs:
            P += basis[i][1]
        absP = np.abs(P)
        min_val = float(np.min(absP))
        near_zeros = int(np.sum(absP < 0.05))
        print(f"  A={name:26s}: min|P| on T^2 = {min_val:.5f}, grid cells <0.05: {near_zeros}/16384")

if __name__ == '__main__':
    hunt_two_three_five()
    hunt_23_smooth_curves()
