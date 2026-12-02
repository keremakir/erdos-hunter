"""
Erdős #542 (`erdos_542.variants.only_two`) Counterexample Hunter via HiGHS MILP:
Conjecture (Erdős-Schinzel-Szekeres): The ONLY IsLcmFree(n, A) sets with sum_{a in A} 1/a > 1
are A = {2, 3, 5} (sum = 31/30 = 1.03333) and A = {3, 4, 5, 7, 11} (sum = 4691/4620 = 1.01537).

For any fixed n, maximizing sum_{a=1}^n (1/a) * x_a subject to:
  x_a + x_b <= 1  for all 1 <= a < b <= n with lcm(a, b) <= n
is an EXACT Maximum Weight Independent Set MILP!
Note: taking a = 1 gives sum = 1.0 exactly (since lcm(1, b) = b <= n blocks all b > 1), so we exclude a = 1.
Also note: any prime p > n/2 has lcm(p, a) > n for all a != p (since a <= n and p does not divide a),
so ALL primes p in (n/2, n] (and in fact any a with 2*a > n and no divisor/multiple conflict? No, lcm(a, b) = a*b/gcd(a,b)!)
Let's solve the exact MILP for n = 5..150 and track top sums!
"""
import math
import time
import numpy as np
from fractions import Fraction
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csc_matrix


def solve_542(n):
    # Variables x_2, ..., x_n (indices 0 .. n-2 correspond to a = 2 .. n)
    m = n - 1
    c = np.array([-1.0 / a for a in range(2, n + 1)], dtype=np.float64)

    # Edges: (a, b) with 2 <= a < b <= n and lcm(a, b) <= n
    rows = []
    cols = []
    edge_idx = 0
    for a in range(2, n + 1):
        # Quick bound: if a > n // 2, can lcm(a, b) <= n? Only if lcm(a,b) <= n,
        # which requires a*b/gcd(a,b) <= n. Since b > a > n/2, b cannot be a multiple of a,
        # and even if gcd(a,b) = d, lcm(a,b) = (a/d)*b >= 2*b > n!
        # So NO element > n/2 has any conflict with any element > a!
        if a > n // 2:
            break
        for b in range(a + 1, n + 1):
            if math.lcm(a, b) <= n:
                rows.append(edge_idx)
                cols.append(a - 2)
                rows.append(edge_idx)
                cols.append(b - 2)
                edge_idx += 1

    if edge_idx == 0:
        A = list(range(2, n + 1))
    else:
        A_mat = csc_matrix((np.ones(len(rows)), (rows, cols)), shape=(edge_idx, m))
        res = milp(
            c=c,
            integrality=np.ones(m, dtype=np.int32),
            bounds=Bounds(0, 1),
            constraints=LinearConstraint(A_mat, -np.inf, 1.0),
            options={"disp": False},
        )
        sol = np.round(res.x).astype(int)
        A = [a + 2 for a in range(m) if sol[a] == 1]

    exact_sum = sum(Fraction(1, a) for a in A)
    return exact_sum, A


def main():
    t0 = time.time()
    print("=== ERDŐS #542 (only_two) EXACT MILP SCAN ===", flush=True)
    best_other = Fraction(0)
    best_other_info = None
    for n in range(5, 160):
        s, A = solve_542(n)
        if s > 1:
            is_known = (A == [2, 3, 5]) or (A == [3, 4, 5, 7, 11])
            tag = "KNOWN" if is_known else "!!! COUNTEREXAMPLE !!!"
            print(f"  n={n:3d}: sum = {float(s):.6f} ({s}) | {tag} | A = {A}", flush=True)
            if not is_known:
                print("  *** DISPROVED erdos_542.variants.only_two ***", flush=True)
                return
        else:
            if s > best_other:
                best_other = s
                best_other_info = (n, A)
                if float(s) > 0.97:
                    print(f"  n={n:3d}: new runner-up sum = {float(s):.6f} (|A|={len(A)})", flush=True)
    print(f"Scanned n=5..159 in {time.time()-t0:.2f}s. Best non-known sum = {float(best_other):.6f} at n={best_other_info[0]}", flush=True)


if __name__ == "__main__":
    main()
