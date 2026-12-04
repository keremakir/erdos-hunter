"""
Erdős #629 World-Record Hunter (Exact HiGHS MILP Set-Cover Reduction):
A complete bipartite graph K_{a,b} is NOT k-choosable iff there exist families A (size a) and B (size b)
of k-subsets of a color universe U such that NO subset S <= U simultaneously:
  - intersects every e in A  (i.e. S is NOT disjoint from e), AND
  - avoids containing every f in B  (i.e. f is NOT a subset of S).
Equivalently, every S in 2^U is "killed" by at least one e in A (e cap S = empty) OR f in B (f <= S).
Minimizing |A| + |B| over a fixed universe U of size u is an EXACT 0-1 Set Cover MILP!

Known exact values / world records:
  n(2) = 6   (ERT80)
  n(3) = 14  (HMT96)
  n(4) <= 40 (HMT96: 4*n(2) + 16 = 40; also check if smaller is known!)
"""
import numpy as np
from itertools import combinations
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csc_matrix
import time
import json


def solve_erdos_629_milp(k, u, time_limit=30.0):
    t0 = time.time()
    ksets = list(combinations(range(u), k))
    m = len(ksets)
    n_states = 1 << u

    # Bitmasks for each k-set
    masks = np.array([sum(1 << x for x in s) for s in ksets], dtype=np.int32)
    states = np.arange(n_states, dtype=np.int32)

    # Variable j in 0..m-1: x_j = 1 iff ksets[j] in A (kills S iff (S & mask) == 0)
    # Variable m + j:       y_j = 1 iff ksets[j] in B (kills S iff (S & mask) == mask)
    # Build sparse constraint matrix of shape (n_states, 2*m)
    rows = []
    cols = []
    for j, mask in enumerate(masks):
        # A-kill: (states & mask) == 0
        killed_a = np.nonzero((states & mask) == 0)[0]
        rows.append(killed_a)
        cols.append(np.full(len(killed_a), j, dtype=np.int32))
        # B-kill: (states & mask) == mask
        killed_b = np.nonzero((states & mask) == mask)[0]
        rows.append(killed_b)
        cols.append(np.full(len(killed_b), m + j, dtype=np.int32))

    rows = np.concatenate(rows)
    cols = np.concatenate(cols)
    data = np.ones(len(rows), dtype=np.float64)
    A_mat = csc_matrix((data, (rows, cols)), shape=(n_states, 2 * m))

    c = np.ones(2 * m, dtype=np.float64)
    integrality = np.ones(2 * m, dtype=np.int32)
    bounds = Bounds(lb=0.0, ub=1.0)
    constraints = LinearConstraint(A_mat, lb=1.0, ub=np.inf)

    res = milp(
        c=c,
        integrality=integrality,
        bounds=bounds,
        constraints=constraints,
        options={"time_limit": time_limit, "disp": False},
    )
    dt = time.time() - t0
    if res.x is not None:
        sol = np.round(res.x).astype(int)
        A_sets = [ksets[j] for j in range(m) if sol[j] == 1]
        B_sets = [ksets[j] for j in range(m) if sol[m + j] == 1]
        total = len(A_sets) + len(B_sets)
        # Independent exact verification!
        covered = np.zeros(n_states, dtype=bool)
        for s in A_sets:
            mk = sum(1 << x for x in s)
            covered |= ((states & mk) == 0)
        for s in B_sets:
            mk = sum(1 << x for x in s)
            covered |= ((states & mk) == mk)
        ok = bool(np.all(covered))
        status_str = "OPTIMAL" if res.status == 0 else f"STATUS={res.status} (best_bound={getattr(res, 'mip_dual_bound', '?')})"
        print(f"  k={k}, |U|={u:2d} (vars={2*m:4d}, states={n_states:4d}): |A|+|B| = {len(A_sets)}+{len(B_sets)} = {total} | verified={ok} | {status_str} [{dt:.2f}s]", flush=True)
        return total, A_sets, B_sets, ok
    else:
        print(f"  k={k}, |U|={u:2d}: no solution ({res.message}) [{dt:.2f}s]", flush=True)
        return None, None, None, False


def main():
    print("=== CALIBRATION: k=2 (n(2)=6) and k=3 (n(3)=14) ===", flush=True)
    solve_erdos_629_milp(2, 4, time_limit=5.0)
    solve_erdos_629_milp(3, 6, time_limit=10.0)
    solve_erdos_629_milp(3, 7, time_limit=15.0)

    print("\n=== TARGET: k=4 (beat n(4) <= 40!) ===", flush=True)
    best = 999
    for u, tl in [(7, 5.0), (8, 15.0), (9, 25.0), (10, 35.0)]:
        tot, A_s, B_s, ok = solve_erdos_629_milp(4, u, time_limit=tl)
        if ok and tot is not None and tot < best:
            best = tot
            if tot < 40:
                print(f"  !!! BREAKTHROUGH ERDŐS #629: n(4) <= {tot} < 40 ON |U|={u} !!!", flush=True)
                with open(f"C:/Users/Kerem/Desktop/ERDOS/erdos629_k4_u{u}_n{tot}.json", "w") as f:
                    json.dump({"k": 4, "u": u, "a": len(A_s), "b": len(B_s), "n": tot, "A": A_s, "B": B_s}, f, indent=2)


if __name__ == "__main__":
    main()
