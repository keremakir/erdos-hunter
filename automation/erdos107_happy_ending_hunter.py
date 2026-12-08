r"""
ERDŐS #107 ($500 CASH PRIZE) — HAPPY ENDING PROBLEM: f(7) =?= 33 HUNTER!
Conjecture (Erdős–Szekeres 1935): Every set of f(k) = 2^(k-2) + 1 points in general position
in R^2 contains a convex k-gon.
  - Known: f(3)=3, f(4)=5, f(5)=9, f(6)=17 (Szekeres–Peters 2006).
  - SMALLEST OPEN CASE: f(7) =?= 33 (Erdős–Szekeres 1961 gives 32 points with 0 convex 7-gons).
  - Finding ANY 33-point set in general position in R^2 with ZERO convex 7-gons wins $500!

Engine:
  1. Exact recursive Erdős–Szekeres (1961) construction E(k) of 2^(k-2) points avoiding convex k-gons
     (calibrated on k=5 -> 8 pts, k=6 -> 16 pts, k=7 -> 32 pts with EXACT 0 convex k-gons!).
  2. Exact O(n^3) vectorized convex k-gon counter (exact count of ALL convex k-gons via bottom-most
     vertex polar sort + NumPy matrix-multiply DP over left-turn triples!).
  3. 33-point counterexample hunter:
     - Strategic 33rd-point insertion into the exact 32-point E(7) configuration,
     - Multi-scale continuous coordinate SA + cluster-perturbation + teleport moves minimizing
       exact convex 7-gon count while maintaining strict general position!
"""

import json
import math
import time
from pathlib import Path
import numpy as np


# =============================================================================
# 1. EXACT VECTORIZED O(n^3) CONVEX k-GON COUNTER
# =============================================================================

def count_convex_kgons(pts, k):
    """
    Exact count of ALL convex k-gons in point set `pts` (shape (n, 2), float64).
    Also returns `collinear` flag (True if any 3 points are nearly collinear).
    Algorithm:
      Fix bottom-most vertex p0 (smallest y, tie-break smallest x).
      Sort remaining points above p0 counter-clockwise by polar angle around p0.
      A convex k-gon with bottom-most vertex p0 corresponds 1-to-1 with a strictly
      left-turning chain p0 -> q_{i1} -> q_{i2} -> ... -> q_{i_{k-1}} (i1 < ... < i_{k-1})!
      Vectorized NumPy DP: dp[edge_idx] is matrix (m, m) where dp[u, v] = #chains ending u->v.
    """
    pts = np.asarray(pts, dtype=np.float64)
    n = len(pts)
    # Sort points by (y, x)
    order = np.lexsort((pts[:, 0], pts[:, 1]))
    P = pts[order]

    total = 0
    min_abs_cross = 1e30

    for i0 in range(n - k + 1):
        p0 = P[i0]
        Q = P[i0 + 1:] - p0  # all points strictly above (or same y, right of) p0
        m = len(Q)
        if m < k - 1:
            break
        # Sort Q counter-clockwise by angle atan2(y, x) in [0, pi)
        angles = np.arctan2(Q[:, 1], Q[:, 0])
        ang_ord = np.argsort(angles)
        Q = Q[ang_ord]

        # Precompute orientation tensor L[a, b, c] = 1 iff (Q[b]-Q[a]) x (Q[c]-Q[b]) > 0 for a < b < c
        # Vectorized: dx[a,b] = Q[b,0] - Q[a,0], dy[a,b] = Q[b,1] - Q[a,1]
        dx = Q[None, :, 0] - Q[:, None, 0]  # (m, m): entry [a, b] = Q[b].x - Q[a].x
        dy = Q[None, :, 1] - Q[:, None, 1]

        # Check collinearity with p0 (adjacent angles)
        cross_p0 = Q[:-1, 0] * Q[1:, 1] - Q[:-1, 1] * Q[1:, 0]
        if len(cross_p0):
            mc = float(np.min(np.abs(cross_p0)))
            if mc < min_abs_cross:
                min_abs_cross = mc

        # Build DP:
        # Step 1 (chains of 2 points after p0: p0 -> a -> b, a < b):
        # Always valid since Q is sorted CCW around p0 (so p0 -> a -> b is always a left turn?
        # Wait: p0 -> Q[a] -> Q[b] is left turn iff Q[a] x Q[b] > 0, which holds for all a < b
        # as long as angle(b) > angle(a) and angle(b) - angle(a) < pi, ALWAYS true since angles in [0, pi)!)
        # Actually verify Q[a] x Q[b] > 0 directly!
        cross0 = Q[:, 0:1] * Q[None, :, 1] - Q[:, 1:2] * Q[None, :, 0]
        dp = np.triu(cross0 > 0, k=1).astype(np.int64)  # dp[a, b] = 1 for valid (p0, a, b)

        # Advance k - 3 times to reach length k-1 after p0 (total k vertices!)
        # Transition: new_dp[b, c] = sum_{a < b: turn(a,b,c) > 0} dp[a, b]
        # Note: for fixed b, turn(a, b, c) = dx[a,b]*dy[b,c] - dy[a,b]*dx[b,c] > 0!
        # Vectorized over all (a, b, c) using (m, m, m) broadcast (for m<=32: 32^3 = 32,768 -> 0.05ms in NumPy!!):
        turn = dx[:, :, None] * dy[None, :, :] - dy[:, :, None] * dx[None, :, :]  # [a, b, c]
        # Mask strictly a < b < c
        idx = np.arange(m)
        valid_abc = (idx[:, None, None] < idx[None, :, None]) & (idx[None, :, None] < idx[None, None, :])
        L = (turn > 0) & valid_abc  # boolean (m, m, m)

        # Also track min_abs_cross for general position check
        if m >= 3:
            t_abs = np.abs(turn[valid_abc])
            if len(t_abs):
                mc2 = float(np.min(t_abs))
                if mc2 < min_abs_cross:
                    min_abs_cross = mc2

        L_int = L.astype(np.int64)
        for _ in range(k - 3):
            # new_dp[b, c] = sum_a dp[a, b] * L_int[a, b, c]
            dp = np.einsum("ab,abc->bc", dp, L_int)
            if not np.any(dp):
                break
        total += int(np.sum(dp))

    return total, min_abs_cross


# =============================================================================
# 2. EXACT RECURSIVE ERDŐS–SZEKERES (1961) CONSTRUCTION E(k) (2^(k-2) POINTS)
# =============================================================================

def erdos_szekeres_cup_cap(a, b, scale_eps=0.02):
    """
    Construct exact Erdős–Szekeres set of C(a+b-4, a-2) points in [0, 1] x [0, 1]
    with NO a-cup (a points with increasing slopes) and NO b-cap (b points with decreasing slopes).
    """
    if a == 2 or b == 2:
        return np.array([[0.0, 0.0]], dtype=np.float64)
    left = erdos_szekeres_cup_cap(a - 1, b, scale_eps)
    right = erdos_szekeres_cup_cap(a, b - 1, scale_eps)
    # Place `left` near (0, 0) and `right` near (1, 1) with internal slopes flattened by scale_eps
    # so every line between left and right has slope ~1, strictly steeper than all internal slopes
    # (which are bounded in [-scale_eps, +scale_eps])!
    # Wait: check! In ES cup-cap:
    #   If slope(left -> right) > all internal slopes of left AND right:
    #   - A cup using points in left + right can take at most (a-2) from left (no (a-1)-cup) + 1 from right = a-1 < a!
    #   - A cap using points in left + right can take at most 1 from left + (b-2) from right (no (b-1)-cap) = b-1 < b!
    #   Wait: normalize both `left` and `right` into [-0.5, 0.5] x [-0.5, 0.5], squash y by scale_eps!
    def squash(P, cx, cy, sx, sy):
        if len(P) == 1:
            return np.array([[cx, cy]], dtype=np.float64)
        Q = P.copy()
        Q[:, 0] = (Q[:, 0] - Q[:, 0].min()) / max(1e-12, Q[:, 0].max() - Q[:, 0].min()) - 0.5
        Q[:, 1] = (Q[:, 1] - Q[:, 1].min()) / max(1e-12, Q[:, 1].max() - Q[:, 1].min()) - 0.5
        Q[:, 0] = cx + sx * Q[:, 0]
        Q[:, 1] = cy + sy * Q[:, 1]
        return Q

    # All internal slopes of left and right will have |slope| <= (sy/sx) * max_raw_slope;
    # better: just compute actual max internal slope directly so separation is 100% EXACT!
    def flatten_to_box(P, cx, cy, box_w, max_slope):
        if len(P) == 1:
            return np.array([[cx, cy]], dtype=np.float64)
        Q = P.copy()
        span_x = max(1e-12, Q[:, 0].max() - Q[:, 0].min())
        Q[:, 0] = (Q[:, 0] - Q[:, 0].mean()) * (box_w / span_x)
        # Compute max internal slope of Q
        dx = Q[:, None, 0] - Q[None, :, 0]
        dy = Q[:, None, 1] - Q[None, :, 1]
        mask = np.abs(dx) > 1e-15
        cur_max = float(np.max(np.abs(dy[mask] / dx[mask]))) if np.any(mask) else 1.0
        if cur_max > 0:
            Q[:, 1] = (Q[:, 1] - Q[:, 1].mean()) * (max_slope / cur_max)
        Q[:, 0] += cx
        Q[:, 1] += cy
        return Q

    L = flatten_to_box(left, 0.0, 0.0, 0.2, 0.1)
    R = flatten_to_box(right, 1.0, 1.0, 0.2, 0.1)
    return np.vstack([L, R])


def erdos_szekeres_exact(k):
    """
    Construct exact 2^(k-2) points in R^2 with ZERO convex k-gons (Erdős–Szekeres 1961):
    Place clusters T_i = E(k - i, i + 2) for i = 0 .. k-2 along a convex parabola y = x^2
    so that slopes between T_i and T_j are strictly increasing, and each T_i is squashed
    so all internal slopes of T_i lie strictly between slope(T_{i-1}, T_i) and slope(T_i, T_{i+1})!
    """
    clusters = []
    m = k - 2
    # Centers along parabola (x_i, x_i^2) for x_i = 1, 2, ..., m+1 (all inter-cluster slopes >= 3!).
    # Keep ALL internal slopes of T_i = E(i+2, k-i) strictly within [-0.01, +0.01] (NO shear!).
    # Proof: any convex polygon spanning leftmost T_i to rightmost T_j (i < j) takes:
    #   - at most a cup from T_i (<= i+1 pts, since E(i+2, k-i) has no (i+2)-cup),
    #   - at most 1 pt from each intermediate T_r (i < r < j, since slope drops from >=3 to ~0!),
    #   - at most a cap from T_j (<= k-j-1 pts, since E(j+2, k-j) has no (k-j)-cap),
    #   total <= (i+1) + (j-i-1) + (k-j-1) = k - 1 < k!
    for i in range(m + 1):
        T = erdos_szekeres_cup_cap(i + 2, k - i)
        cx, cy = float(i + 1), float((i + 1) ** 2)
        if len(T) == 1:
            clusters.append(np.array([[cx, cy]], dtype=np.float64))
            continue
        Q = T.copy()
        span_x = max(1e-12, Q[:, 0].max() - Q[:, 0].min())
        Q[:, 0] = (Q[:, 0] - Q[:, 0].mean()) * (0.04 / span_x)
        dx = Q[:, None, 0] - Q[None, :, 0]
        dy = Q[:, None, 1] - Q[None, :, 1]
        mask = np.abs(dx) > 1e-15
        cur_max = float(np.max(np.abs(dy[mask] / dx[mask]))) if np.any(mask) else 1.0
        Q[:, 1] = (Q[:, 1] - Q[:, 1].mean()) * (0.01 / max(1e-12, cur_max))
        Q[:, 0] += cx
        Q[:, 1] += cy
        clusters.append(Q)
    return np.vstack(clusters)


# =============================================================================
# 3. 33-POINT COUNTEREXAMPLE HUNTER FOR f(7) =?= 33 ($500 PRIZE)
# =============================================================================

def hunt_f7_33(seed=42, steps=1500, restarts=6):
    t0 = time.perf_counter()
    rng = np.random.default_rng(seed)

    # Calibration check on k=5 (8 pts), k=6 (16 pts), k=7 (32 pts)!
    for k in (5, 6, 7):
        P = erdos_szekeres_exact(k)
        cnt, mc = count_convex_kgons(P, k)
        print(f"  [Calibration] E({k}): {len(P):2d} points -> convex {k}-gons = {cnt} (min|cross|={mc:.2e})", flush=True)
        assert cnt == 0, f"Calibration failed for k={k}: cnt={cnt}"

    # Build exact 32-point E(7) seed
    P32 = erdos_szekeres_exact(7)

    # Phase A: Test 300 strategic 33rd-point insertions around E(7) clusters & gaps
    print("\n--- Phase A: Testing 300 strategic 33rd-point insertions into E(7) (32 pts) ---", flush=True)
    best_ins = (10**9, None)
    for trial in range(300):
        if trial < 150:
            # Perturb near one of the 32 existing points
            base = P32[rng.integers(32)]
            scale = 10.0 ** rng.uniform(-3.0, 0.0)
            p33 = base + rng.normal(0, scale, size=2)
        else:
            # Sample along or near the parabola y = x^2 for x in [-0.5, 5.5]
            x = rng.uniform(-0.5, 5.5)
            y = x * x + rng.normal(0, rng.uniform(0.05, 3.0))
            p33 = np.array([x, y])
        P33 = np.vstack([P32, p33])
        cnt, mc = count_convex_kgons(P33, 7)
        if mc > 1e-12 and cnt < best_ins[0]:
            best_ins = (cnt, P33.copy())
            if cnt == 0:
                break
    print(f"  Best single insertion into E(7): {best_ins[0]} convex 7-gons ({time.perf_counter()-t0:.1f}s)", flush=True)

    # Phase B: Multi-scale coordinate SA on 33 points (both E(7)+1 and random-initialized!)
    print(f"\n--- Phase B: Multi-scale SA on 33 points ({restarts} restarts x {steps} steps) ---", flush=True)
    best_global = best_ins

    for r in range(restarts):
        tr = time.perf_counter()
        if r < restarts // 2:
            P = best_ins[1].copy()
            # Mild initial shake on restarts > 0
            if r > 0:
                P += rng.normal(0, 0.02 * r, size=P.shape)
            tag = f"E7+1_r{r}"
        else:
            # Random 2D points in [-1, 1]^2 (uniform / disk / parabola)
            x = rng.uniform(-2.0, 2.0, size=33)
            y = x * x + rng.normal(0, 0.8, size=33) if r % 2 == 0 else rng.uniform(-2.0, 2.0, size=33)
            P = np.column_stack([x, y])
            tag = f"Rand_r{r}"

        cnt, mc = count_convex_kgons(P, 7)
        best_r = (cnt, P.copy())

        for step in range(steps):
            if cnt == 0:
                break
            idx = int(rng.integers(33))
            old_pt = P[idx].copy()
            # Multi-scale move: local fine-tune OR medium shift OR rare teleport
            u = rng.random()
            if u < 0.65:
                scale = 0.05 * (0.02 ** (step / steps))
                P[idx] += rng.normal(0, scale, size=2)
            elif u < 0.92:
                P[idx] += rng.normal(0, 0.3, size=2)
            else:
                # Teleport near another point
                j = int(rng.integers(33))
                P[idx] = P[j] + rng.normal(0, 0.05, size=2)

            ncnt, nmc = count_convex_kgons(P, 7)
            if nmc < 1e-12:
                P[idx] = old_pt
                continue
            temp = max(0.05, 3.0 * (1.0 - step / steps))
            if ncnt <= cnt or rng.random() < math.exp(-(ncnt - cnt) / temp):
                cnt = ncnt
                if cnt < best_r[0]:
                    best_r = (cnt, P.copy())
            else:
                P[idx] = old_pt

        print(f"  [{tag:10s}] best convex 7-gons = {best_r[0]:4d} ({time.perf_counter()-tr:.1f}s)", flush=True)
        if best_r[0] < best_global[0]:
            best_global = best_r
        if best_global[0] == 0:
            print("\n  🏆🏆🏆 $500 ERDŐS #107 COUNTEREXAMPLE FOUND: 33 POINTS WITH 0 CONVEX 7-GONS!! 🏆🏆🏆", flush=True)
            Path("erdos107_33pts_COUNTEREXAMPLE.json").write_text(json.dumps({
                "n": 33, "k": 7, "convex_7gons": 0, "points": best_global[1].tolist()
            }, indent=2))
            return True

    print(f"\n  Best 33-point configuration found: {best_global[0]} convex 7-gons (total {time.perf_counter()-t0:.1f}s)", flush=True)
    return False


if __name__ == "__main__":
    print("=" * 78)
    print("ERDŐS #107 ($500 PRIZE) — HAPPY ENDING PROBLEM f(7) =?= 33 HUNTER")
    print("=" * 78, flush=True)
    hunt_f7_33(seed=42, steps=1200, restarts=6)
