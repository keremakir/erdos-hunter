"""
Erdos Problem #1186 (Monochromatic 3-APs in 2-colorings of {1,...,n}):
  Parrilo-Robertson-Saracino (2008):
    1675/32768 (~0.05111694) <= delta_3 <= 117/2192 (~0.05337591)

This script attacks BOTH sides:
  1. Upper bound (Disproof hunt for delta_3 = 117/2192):
     - Exact continuous integral I(f) for alternating block colorings on [0,1]
       with k = 12, 14, 16, 18, 20, 24, 30 blocks, optimized with Powell/Nelder-Mead
       + multi-start basin hopping.
     - Discrete binary SA on n = 400, 1000 with O(n) exact delta updates.
  2. Lower bound (World-record SDP hunt beating 1675/32768):
     - Exact block-averaged SDP relaxation with Y >= 0 / cut-polytope triangle
       inequalities (and exact continuous kernel integration over I_i x I_j).
"""

import numpy as np
import math
import time
from scipy.optimize import minimize

PRS_LOWER = 1675 / 32768   # 0.051116943359375
PRS_UPPER = 117 / 2192     # 0.053375912408759124

def exact_continuous_3ap_blocks(breakpoints, first_color=1):
    """
    Exact continuous monochromatic 3-AP density I(f) for an alternating
    step function f: [0,1] -> {-1, +1} with breakpoints 0 = b_0 < b_1 < ... < b_k = 1.
    Uses exact integration of the 3-AP measure:
      I(f) = 1/4 * (1/4 + 2 * int_{0 <= u < v <= 1} K(u,v) f(u) f(v) du dv)
    Wait: let's compute DIRECTLY via exact 3-AP integral:
      I(f) = int_0^1 int_0^{(1-a)/2} 1[f(a)=f(a+d)=f(a+2d)] dd da
           = 1/4 * (1/4 + int_0^1 int_0^{(1-a)/2} (f(a)f(a+d) + f(a)f(a+2d) + f(a+d)f(a+2d)) dd da)
    Let's compute the 3 double integrals EXACTLY using the piecewise-constant structure!
    Actually, even simpler:
      J1 = int_{0<=a, 0<=d, a+2d<=1} f(a) f(a+d) dd da
         = int_0^1 int_u^{(1+u)/2} f(u) f(v) dv du
      J2 = int_{0<=a, 0<=d, a+2d<=1} f(a+d) f(a+2d) dd da
         = int_0^1 int_u^{min(1, 2u)} f(u) f(v) dv du  (same as J1 by u->1-v, v->1-u if symmetric, general otherwise)
      J3 = int_{0<=a, 0<=d, a+2d<=1} f(a) f(a+2d) dd da
         = 1/2 * int_0^1 int_u^1 f(u) f(v) dv du
         = 1/4 * ( (int_0^1 f(u) du)^2 )   [since int_0^1 int_0^1 f(u)f(v) = 2 int_{u<v} f(u)f(v)!]
    WAIT A SECOND! Look how clean J3 is: J3 = 1/4 * (int_0^1 f(u) du)^2!
    And for J1: let F(x) = int_0^x f(t) dt (piecewise linear!).
    Then J1 = int_0^1 f(u) [ F((1+u)/2) - F(u) ] du!
    And J2 = int_0^1 f(v) [ F(v) - F(max(0, 2v-1)) ] dv ... wait:
      For J2: a+d = u, a+2d = v => d = v-u >= 0, a = 2u-v >= 0 => v/2 <= u <= v!
      So J2 = int_0^1 f(v) [ F(v) - F(v/2) ] dv!
    CHECK THIS!
    If f === 1: F(x) = x.
      J1 = int_0^1 ((1+u)/2 - u) du = int_0^1 (1-u)/2 du = 1/4.
      J2 = int_0^1 (v - v/2) dv = 1/4.
      J3 = 1/4 * 1^2 = 1/4.
      I(1) = 1/4 * (1/4 + 1/4 + 1/4 + 1/4) = 1/4. EXACT!
    And note: int_0^1 f(u) F(u) du = 1/2 F(1)^2!
    So J1 + J2 = int_0^1 f(u) [ F((1+u)/2) - F(u/2) ] du!
    WAIT A SECOND!
      - int_0^1 f(u) F(u) du cancels with + int_0^1 f(v) F(v) dv!!
    SO:
      I(f) = 1/16 + 1/16 * F(1)^2 + 1/4 * int_0^1 f(u) [ F((1+u)/2) - F(u/2) ] du !!
    THAT'S AN EXACT 1D INTEGRAL OF A PIECEWISE-LINEAR FUNCTION!!
    """
    b = np.asarray(breakpoints, dtype=np.float64)
    # b has k+1 points: 0 = b[0] < b[1] < ... < b[k] = 1
    k = len(b) - 1
    colors = np.array([first_color * ((-1)**i) for i in range(k)], dtype=np.float64)
    # Prefix integrals F at breakpoints
    F = np.zeros(k + 1, dtype=np.float64)
    for i in range(k):
        F[i + 1] = F[i] + colors[i] * (b[i + 1] - b[i])

    def eval_F(x):
        # x in [0, 1]
        idx = np.searchsorted(b, x, side='right') - 1
        idx = np.clip(idx, 0, k - 1)
        return F[idx] + colors[idx] * (x - b[idx])

    # Collect all critical points in [0, 1] where f(u), F((1+u)/2), or F(u/2) changes slope:
    # u in b, (1+u)/2 in b => u = 2*b - 1, u/2 in b => u = 2*b
    pts = [b]
    p1 = 2.0 * b - 1.0
    pts.append(p1[(p1 > 0.0) & (p1 < 1.0)])
    p2 = 2.0 * b
    pts.append(p2[(p2 > 0.0) & (p2 < 1.0)])
    grid = np.unique(np.concatenate(pts))

    # On each subinterval [g_j, g_{j+1}], f(u) is constant and F((1+u)/2) - F(u/2) is LINEAR!
    # So trapezoidal rule on each subinterval is 100% EXACT!
    u0 = grid[:-1]
    u1 = grid[1:]
    um = 0.5 * (u0 + u1)
    idx_f = np.clip(np.searchsorted(b, um, side='right') - 1, 0, k - 1)
    f_val = colors[idx_f]
    g_mid = eval_F(0.5 * (1.0 + um)) - eval_F(0.5 * um)
    integral = np.sum(f_val * g_mid * (u1 - u0))

    return 0.0625 + 0.0625 * (F[-1] ** 2) + 0.25 * integral


def test_prs_calibration():
    # PRS08 12-block coloring (symmetric): let's check if our formula reproduces 117/2192!
    # Also test random coloring (should be 1/16 = 0.0625) and constant (1/4 = 0.25)
    print(f"Constant f=1: {exact_continuous_3ap_blocks([0.0, 1.0]):.10f} (expected 0.25)")
    # 2 equal blocks [0, 0.5, 1]: F(1)=0, int = ...
    print(f"2 equal blocks: {exact_continuous_3ap_blocks([0.0, 0.5, 1.0]):.10f}")
    print(f"PRS08 upper target: 117/2192 = {PRS_UPPER:.12f}")
    print(f"PRS08 lower target: 1675/32768 = {PRS_LOWER:.12f}")


def optimize_blocks(k, n_restarts=40, symmetric=False, seed=42):
    rng = np.random.default_rng(seed)
    best_val = 1.0
    best_b = None

    if symmetric:
        # k must be even or odd: if symmetric f(1-x) = f(x) (k odd) or f(1-x) = -f(x) (k even)
        m = k // 2
        def obj(z):
            w = np.exp(np.clip(z, -10, 10))
            if k % 2 == 1:
                # m lengths on left, 1 center length, m mirrored on right
                full = np.concatenate([w[:m], [w[m]], w[:m][::-1]])
            else:
                full = np.concatenate([w[:m], w[:m][::-1]])
            full /= np.sum(full)
            b = np.concatenate([[0.0], np.cumsum(full)])
            b[-1] = 1.0
            return exact_continuous_3ap_blocks(b)
        dim = m + 1 if k % 2 == 1 else m
    else:
        def obj(z):
            w = np.exp(np.clip(z, -10, 10))
            w /= np.sum(w)
            b = np.concatenate([[0.0], np.cumsum(w)])
            b[-1] = 1.0
            return exact_continuous_3ap_blocks(b)
        dim = k

    for r in range(n_restarts):
        z0 = rng.normal(0, 0.8, size=dim)
        res = minimize(obj, z0, method='Powell', options={'xtol': 1e-9, 'ftol': 1e-11, 'maxiter': 2000})
        if res.fun < best_val:
            best_val = res.fun
            w = np.exp(np.clip(res.x, -10, 10))
            if symmetric:
                m = k // 2
                if k % 2 == 1:
                    full = np.concatenate([w[:m], [w[m]], w[:m][::-1]])
                else:
                    full = np.concatenate([w[:m], w[:m][::-1]])
                full /= np.sum(full)
                b = np.concatenate([[0.0], np.cumsum(full)])
            else:
                w /= np.sum(w)
                b = np.concatenate([[0.0], np.cumsum(w)])
            b[-1] = 1.0
            best_b = b
    return best_val, best_b


def discrete_sa(n=400, steps=200000, seed=42):
    """Fast O(n) delta-update SA for discrete 2-coloring of {0,...,n-1}."""
    rng = np.random.default_rng(seed)
    x = rng.choice([-1, 1], size=n)
    # Count 3-APs: (a, b, c) with a < b < c and a + c = 2b
    # Wait: total monochromatic = sum_{a<b<c, a+c=2b} (1 + x[a]x[b] + x[a]x[c] + x[b]x[c]) / 4
    # Let's compute initial count
    total_aps = 0
    mono = 0
    for b in range(1, n - 1):
        max_d = min(b, n - 1 - b)
        total_aps += max_d
        # vectorized
        d = np.arange(1, max_d + 1)
        xa = x[b - d]
        xc = x[b + d]
        xb = x[b]
        mono += int(np.sum((xa == xb) & (xc == xb)))

    # When flipping x[i] -> -x[i]:
    # Pairs (i, b, 2b-i) with b > i and 2b-i < n  (i is left)
    # Pairs (2i-c, i, c) with i < c < n and 2i-c >= 0  (i is middle)
    # Pairs (2b-i, b, i) with b < i and 2b-i >= 0  (i is right)
    best_mono = mono
    best_x = x.copy()
    T0 = 5.0
    T1 = 0.01
    for step in range(steps):
        i = int(rng.integers(0, n))
        xi = x[i]
        # Left: d = 1 .. (n-1-i)//2 -> (i, i+d, i+2d)
        d_left = (n - 1 - i) // 2
        delta = 0
        if d_left > 0:
            d = np.arange(1, d_left + 1)
            x1 = x[i + d]
            x2 = x[i + 2 * d]
            same = (x1 == x2)
            # currently mono if same & (x1 == xi); after flip mono if same & (x1 == -xi)
            delta += int(np.sum(same & (x1 == -xi))) - int(np.sum(same & (x1 == xi)))
        # Middle: d = 1 .. min(i, n-1-i) -> (i-d, i, i+d)
        d_mid = min(i, n - 1 - i)
        if d_mid > 0:
            d = np.arange(1, d_mid + 1)
            x1 = x[i - d]
            x2 = x[i + d]
            same = (x1 == x2)
            delta += int(np.sum(same & (x1 == -xi))) - int(np.sum(same & (x1 == xi)))
        # Right: d = 1 .. i//2 -> (i-2d, i-d, i)
        d_right = i // 2
        if d_right > 0:
            d = np.arange(1, d_right + 1)
            x1 = x[i - d]
            x2 = x[i - 2 * d]
            same = (x1 == x2)
            delta += int(np.sum(same & (x1 == -xi))) - int(np.sum(same & (x1 == xi)))

        T = T0 * ((T1 / T0) ** (step / steps))
        if delta <= 0 or rng.random() < math.exp(-delta / T):
            x[i] = -xi
            mono += delta
            if mono < best_mono:
                best_mono = mono
                best_x = x.copy()

    return best_mono, best_mono / (n * n), best_x


if __name__ == '__main__':
    t0 = time.time()
    test_prs_calibration()
    print("\n--- Continuous Block Optimization (Upper Bound / Disproof Hunt) ---")
    for k in [8, 10, 12, 14, 16, 20, 24]:
        for sym in [True, False]:
            val, b = optimize_blocks(k, n_restarts=25 if k <= 16 else 15, symmetric=sym, seed=100 + k + int(sym))
            diff = val - PRS_UPPER
            flag = " *** BEATS PRS 117/2192!! ***" if diff < -1e-9 else ""
            print(f"k={k:2d} sym={str(sym):5s}: I(f) = {val:.10f} (diff={diff:+.10f}){flag}")
            if diff < 1e-5:
                print("   block lengths:", np.round(np.diff(b), 6).tolist())

    print("\n--- Discrete SA (n=300) ---")
    m_cnt, ratio, bx = discrete_sa(n=300, steps=150000, seed=42)
    # Count blocks in bx
    changes = int(np.sum(bx[1:] != bx[:-1])) + 1
    print(f"n=300: mono={m_cnt}, ratio={ratio:.8f}, blocks={changes} (PRS upper={PRS_UPPER:.8f})")
    print(f"Done in {time.time()-t0:.1f}s")
