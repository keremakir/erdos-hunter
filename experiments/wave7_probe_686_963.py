"""
Wave 7 Fast Probe:
1) Erdős #686: Search for N = prod_{i=1}^k (m+i) / prod_{i=1}^k (n+i) with m >= n+k
   for N = 4 (k >= 4) and N = 25 (k >= 2).
2) Erdős #963: Search for 8 positive integers (or reals) with NO dissociated 4-subset
   (would disprove erdos_963.parts.ii: f(n) >= floor(log2 n)).
"""
import math
import random
import time

def probe_erdos_686():
    print("=== ERDŐS #686 PROBE (N=4, N=25, plus small squares) ===")
    t0 = time.time()
    # For fixed N and k, we want prod_{i=1}^k (m+i) = N * prod_{i=1}^k (n+i).
    # Note: (m + (k+1)/2)^k approx N * (n + (k+1)/2)^k
    # More precisely, for fixed n, f(m) = prod_{i=1}^k (m+i) is strictly increasing in m.
    # Its k-th root is very close to m + (k+1)/2.
    # Specifically, by AM-GM: (m+1)*...*(m+k) < (m + (k+1)/2)^k for k >= 2.
    # And (m+1)*...*(m+k) > (m + 1) ... actually m_est = round(N^(1/k) * (n + (k+1)/2) - (k+1)/2).
    # Checking m in [m_est - 2, m_est + 2] is exact!

    for N in [4, 25, 16, 36, 49]:
        found = []
        # Fast float-guided search for k = 2..40, n up to bound
        for k in range(2, 35):
            if N == 4 and k <= 3:
                continue
            r = N ** (1.0 / k)
            half = 0.5 * (k + 1)
            # Search n up to 50000 for small k, less for large k
            n_max = 80000 if k <= 6 else (20000 if k <= 12 else 5000)
            for n in range(0, n_max + 1):
                m_est = int(round(r * (n + half) - half))
                if m_est < n + k:
                    m_est = n + k
                # Quick float check first using lgamma
                # Actually for small k, direct integer multiplication is super fast!
                if k <= 8:
                    rhs = N
                    for i in range(1, k + 1):
                        rhs *= (n + i)
                    for m in (m_est - 1, m_est, m_est + 1):
                        if m < n + k:
                            continue
                        lhs = 1
                        for i in range(1, k + 1):
                            lhs *= (m + i)
                        if lhs == rhs:
                            found.append((k, n, m))
                            print(f"  [HIT!] N={N}: k={k}, n={n}, m={m}")
                else:
                    # Use log check first to avoid big-int mul
                    log_rhs = math.log(N) + math.lgamma(n + k + 1) - math.lgamma(n + 1)
                    for m in (m_est - 1, m_est, m_est + 1):
                        if m < n + k:
                            continue
                        log_lhs = math.lgamma(m + k + 1) - math.lgamma(m + 1)
                        if abs(log_lhs - log_rhs) < 1e-9:
                            # Exact integer check
                            rhs = N
                            lhs = 1
                            for i in range(1, k + 1):
                                rhs *= (n + i)
                                lhs *= (m + i)
                            if lhs == rhs:
                                found.append((k, n, m))
                                print(f"  [HIT!] N={N}: k={k}, n={n}, m={m}")
        if not found:
            print(f"  N={N}: no solution in scanned range.")
    print(f"Erdős #686 scan finished in {time.time()-t0:.2f}s\n")


def is_dissociated_4(a, b, c, d):
    # Assumes 0 < a < b < c < d.
    # Non-dissociated iff some nonempty disjoint subsets have equal sum.
    # For 4 positive sorted elements, all possible equalities of disjoint subset sums:
    # 1 vs 2: c = a+b, d = a+b, d = a+c, d = b+c
    # 1 vs 3: d = a+b+c
    # 2 vs 2: a+d = b+c
    if a + b == c or a + b == d or a + c == d or b + c == d:
        return False
    if a + b + c == d:
        return False
    if a + d == b + c:
        return False
    return True


def count_dissociated_4(A):
    """Count number of dissociated 4-subsets in sorted positive list A."""
    m = len(A)
    cnt = 0
    for i in range(m):
        ai = A[i]
        for j in range(i + 1, m):
            aj = A[j]
            sij = ai + aj
            for k in range(j + 1, m):
                ak = A[k]
                if sij == ak:
                    continue
                sik = ai + ak
                sjk = aj + ak
                sijk = sij + ak
                for l in range(k + 1, m):
                    al = A[l]
                    if al == sij or al == sik or al == sjk or al == sijk or ai + al == sjk:
                        continue
                    cnt += 1
    return cnt


def probe_erdos_963():
    print("=== ERDŐS #963 PROBE (m=8 positive integers, minimize dissociated 4-subsets) ===")
    t0 = time.time()
    rng = random.Random(42)

    # First, exhaustive check for small universe {1..24} would be C(24,8)=735471, super fast?
    # Let's do Simulated Annealing on {1..M} for various M!
    best_global = 999
    best_set = None
    for M in [15, 25, 50, 120, 500]:
        for restart in range(25):
            A = sorted(rng.sample(range(1, M + 1), 8))
            cur = count_dissociated_4(A)
            best_local = cur
            T = 3.0
            for step in range(4000):
                idx = rng.randrange(8)
                new_val = rng.randint(1, M)
                if new_val in A:
                    continue
                B = sorted(A[:idx] + [new_val] + A[idx+1:])
                val = count_dissociated_4(B)
                if val <= cur or rng.random() < math.exp((cur - val) / T):
                    A = B
                    cur = val
                    if cur < best_local:
                        best_local = cur
                    if cur < best_global:
                        best_global = cur
                        best_set = list(A)
                        print(f"  [NEW MIN] M={M}, dissociated 4-subsets = {cur}, A = {A}")
                        if cur == 0:
                            print("  !!! COUNTEREXAMPLE TO ERDŐS #963 FOUND !!!")
                            return
                T *= 0.9992
    print(f"SA best for m=8: min dissociated 4-subsets = {best_global}, A = {best_set} ({time.time()-t0:.2f}s)")

    # Also test m=8 with structured families: {1,2,3,4,5,6,7,8}, Fibonacci, powers+sums, etc.
    for A in [
        [1, 2, 3, 4, 5, 6, 7, 8],
        [1, 2, 3, 4, 5, 6, 8, 9],
        [1, 2, 3, 5, 8, 13, 21, 34],
        [1, 2, 3, 4, 5, 7, 8, 9],
        [2, 3, 4, 5, 6, 7, 8, 9],
    ]:
        print(f"  Test A={A} -> {count_dissociated_4(A)} dissociated 4-subsets")

if __name__ == "__main__":
    probe_erdos_686()
    probe_erdos_963()
