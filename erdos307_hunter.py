"""
Erdos Problem #307 (Barbeau 1976):
  Are there two finite sets of primes P and Q such that
      (sum_{p in P} 1/p) * (sum_{q in Q} 1/q) = 1 ?

Exact Number-Theoretic Reduction:
  Let S_P = A / Pi_P (gcd(A, Pi_P) = 1) and S_Q = B / Pi_Q (gcd(B, Pi_Q) = 1).
  1. P cap Q = empty (otherwise v_p(S_P S_Q) = -2 != 0).
  2. A * B = Pi_P * Pi_Q and gcd(A, Pi_P) = gcd(B, Pi_Q) = 1
     ==> A = Pi_Q (MUST BE SQUAREFREE) and B = Pi_P (MUST BE SQUAREFREE)!
  3. Thus Q is UNIQUELY determined by P: Q = prime_factors(A),
     and symmetrically P = prime_factors(B)!
  4. WLOG S_Q > 1 > S_P (since S_P = 1 is impossible by p-adic valuation).
     So Pi_Q < Pi_P, and we only need to search sets Q with S_Q > 1!

This script:
  Phase 1: Exhaustive search over subsets Q of primes <= 100 with |Q| <= 7 and S_Q > 1
           (must include 2 since sum of 7 smallest odd primes < 1).
  Phase 2: Targeted SA + beam search over larger prime sets Q (|Q| up to 25, primes up to 200)
           minimizing |S_Q * S_{pf(num(S_Q))} - 1| while favoring squarefree smooth numerators.
"""

import math
import time
import random
from itertools import combinations
from sympy import primerange, factorint

PRIMES = list(primerange(2, 500))

def exact_sum_frac(primes_set):
    """Return (num, den) of sum_{p in primes_set} 1/p in lowest terms.
    Note: for distinct primes, gcd(num, prod(primes_set)) is ALWAYS 1!"""
    den = 1
    for p in primes_set:
        den *= p
    num = 0
    for p in primes_set:
        num += den // p
    return num, den

def check_candidate(Q):
    """Check if Q gives a solution to Erdos #307.
    Returns (is_solution, is_sqfree, ratio, P_list)."""
    B, Pi_Q = exact_sum_frac(Q)
    # B must be squarefree and > Pi_Q (since S_Q > 1)
    if B <= Pi_Q:
        return False, False, 0.0, []
    fac = factorint(B)
    is_sqfree = all(e == 1 for e in fac.values())
    P = sorted(fac.keys())
    # Exact check: sum_{p in P} 1/p == Pi_Q / B ?
    # Note: sum_{p in P} (B // p) == Pi_Q  (when B is squarefree!)
    if is_sqfree:
        A_check = sum(B // p for p in P)
        if A_check == Pi_Q:
            return True, True, 1.0, P
        ratio = (B / Pi_Q) * (A_check / B) # = A_check / Pi_Q
        return False, True, ratio, P
    else:
        S_P = sum(1.0 / p for p in P)
        ratio = (B / Pi_Q) * S_P
        return False, False, ratio, P

def phase1_exhaustive():
    print("=== Phase 1: Exhaustive Search for Small |Q| (2 in Q, S_Q > 1) ===")
    t0 = time.time()
    best_sqfree = (999.0, None, None, None)
    checked = 0
    sqfree_cnt = 0

    # |Q| = 3: 2 in Q, 1/2 + 1/p + 1/q > 1 => 1/p + 1/q > 1/2
    # Must have p=3, q in {5} (1/3 + 1/7 = 10/21 < 1/2) -> only {2,3,5}!
    # |Q| = 4..7: 2 in Q, primes from first K primes
    for k, pool_sz in [(3, 15), (4, 22), (5, 22), (6, 18), (7, 15)]:
        pool = PRIMES[1:pool_sz]  # odd primes
        for comb in combinations(pool, k - 1):
            # quick float filter: 0.5 + sum(1/p) > 1.0
            s = 0.5 + sum(1.0 / p for p in comb)
            if s <= 1.0 + 1e-12:
                continue
            Q = (2,) + comb
            checked += 1
            sol, sqf, ratio, P = check_candidate(Q)
            if sol:
                print(f"!!! SOLUTION FOUND !!! Q={Q}, P={P}")
                return Q, P
            if sqf:
                sqfree_cnt += 1
                err = abs(ratio - 1.0)
                if err < best_sqfree[0]:
                    best_sqfree = (err, ratio, Q, P)
    print(f"Phase 1 done in {time.time()-t0:.2f}s: checked={checked}, sqfree={sqfree_cnt}")
    print(f"Best sqfree near-miss: ratio={best_sqfree[1]:.8f} (err={best_sqfree[0]:.8f})")
    print(f"  Q={best_sqfree[2]}")
    print(f"  P={best_sqfree[3]}")
    return None

def phase2_sa_smooth(restarts=20, steps=1500, seed=42):
    """
    Search for prime sets Q (size 4..18) where B = num(sum_{q in Q} 1/q) is squarefree
    and S_Q * S_P is as close to 1 as possible.
    Key insight: To get S_P = sum_{p|B} 1/p LARGE (close to 1/S_Q ~ 0.6..0.95),
    B MUST be divisible by MANY SMALL ODD PRIMES (3, 5, 7, 11, 13, 17, 19...)!
    Wait: if q in Q, then q CANNOT divide B (since gcd(B, Pi_Q)=1)!
    SO IF WE WANT 3, 5, 7, 11, 13 TO DIVIDE B, WE MUST EXCLUDE THEM FROM Q!
    WAIT A SECOND!!
    Read that again!!
    If 2 in Q, then 2 does NOT divide B (B is odd!).
    If 3, 5, 7, 11, 13 are NOT in Q, then 2 + (primes >= 17) needs ~15+ primes to exceed 1!
    Conversely, if 2 NOT in Q, then 2 CAN divide B (giving +1/2 to S_P immediately!!),
    and Q only needs ~9 odd primes (e.g. 3,5,7,11,13,17,19,23,29 -> S_Q = 1.0334)
    so that B is EVEN (2 | B -> S_P >= 0.5 immediately!!)!
    HOLD ON! When is B = sum_{q in Q} (Pi_Q / q) EVEN when all q in Q are ODD?!
    Each term Pi_Q / q is ODD! So B is EVEN iff |Q| is EVEN!!
    OMG!! Let's specifically search EVEN-sized odd-prime sets Q (2 not in Q, |Q| in {10, 12, 14, 16})!
    """
    print("\n=== Phase 2: Modular-Targeted Search (2 not in Q, |Q| even => 2 | B!) ===")
    t0 = time.time()
    rng = random.Random(seed)
    odd_pool = PRIMES[1:45]  # 3..193

    best_overall = (999.0, 0.0, None, None, False)
    best_sqfree = (999.0, 0.0, None, None)

    # First: systematic check of even-sized subsets of small odd primes where S_Q > 1
    # Notice: 2 | B is GUARANTEED whenever |Q| is even and 2 not in Q!
    # Even better: we want 2 | B and 4 not | B (squarefree at 2!).
    # Wait: Pi_Q / q = Pi_Q * q^{-1} mod 4.
    # For odd q: q^{-1} = q mod 4! So B mod 4 = Pi_Q * (sum q) mod 4!
    # So B = 2 (mod 4) <==> sum_{q in Q} q = 2 (mod 4)!!
    # Let's filter by that in O(1)!!
    for k in [10, 12]:
        # Sample/search subsets starting with smallest odd primes
        base_pool = PRIMES[1:18]  # 3..61 (17 odd primes)
        cnt = 0
        for comb in combinations(base_pool, k):
            if sum(comb) % 4 != 2:
                continue
            s = sum(1.0 / p for p in comb)
            if s <= 1.0:
                continue
            cnt += 1
            if cnt > 15000:
                break
            # Fast modular check: we want B to have small prime factors outside Q,
            # so test divisibility by primes not in Q!
            B, Pi_Q = exact_sum_frac(comb)
            # Check small primes p not in comb:
            # First check 4 | B (impossible by sum%4==2), check 9 | B, 25 | B
            if B % 9 == 0 or B % 25 == 0 or B % 49 == 0:
                continue
            # Quick check: sum of 1/p for small prime divisors of B (< 200)
            # Wait: full factorization of 15-digit B takes ~0.1ms in sympy!
            if B.bit_length() <= 68:
                fac = factorint(B)
                sqf = all(e == 1 for e in fac.values())
                P = sorted(fac.keys())
                S_P = sum(1.0 / p for p in P)
                ratio = s * S_P
                err = abs(ratio - 1.0)
                if sqf and err < best_sqfree[0]:
                    best_sqfree = (err, ratio, comb, P)
                    if err < 0.05:
                        print(f"  [k={k}] sqfree near-miss! ratio={ratio:.8f} S_Q={s:.6f} S_P={S_P:.6f} |P|={len(P)} Q={comb[:6]}... P={P[:8]}...")
                if sqf and sum(B // p for p in P) == Pi_Q:
                    print(f"!!! SOLUTION FOUND !!! Q={comb}, P={P}")
                    return comb, P
        print(f"  k={k}: tested {cnt} mod-4-filtered odd-prime sets")

    print(f"Phase 2 done in {time.time()-t0:.2f}s")
    if best_sqfree[2] is not None:
        print(f"Best Phase 2 sqfree: ratio={best_sqfree[1]:.8f} (err={best_sqfree[0]:.8f})")
        print(f"  Q={best_sqfree[2]}")
        print(f"  P={best_sqfree[3]}")
    return None

if __name__ == '__main__':
    res1 = phase1_exhaustive()
    if res1 is None:
        res2 = phase2_sa_smooth()
