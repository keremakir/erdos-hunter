"""
Bounded Combinatorial Search Script (#902, #963, #151):
1) Erdős #902 (Schütte Tournament S_4): Known upper bound is f(4) <= 67 (Paley-67).
   Fast NumPy uint64/uint128 circulant tournament SA search for m = 65, 63, 61, 59.
2) Erdős #963 (Dissociated subsets): SA search for m = 16 positive integers with NO dissociated 5-subset.
3) Erdős #151 (Clique transversal): SA search at Ramsey threshold n = 9 (H(9)=4, target tau > 5) and n = 14 (H(14)=5, target tau > 9).
"""
import numpy as np
import math
import random
import time
from itertools import combinations


# ============================================================
# 1. ERDŐS #902: SCHÜTTE TOURNAMENT S_4 (m < 67)
# ============================================================
def test_circulant_s4(m, out_steps, triples_a, triples_b, triples_c):
    """
    Count undominated 4-subsets {0, a, b, c} in circulant tournament on Z_m.
    out_steps: set/list of out-neighbors of 0 (size (m-1)//2).
    x dominates y iff (y - x) mod m in out_steps, so in-neighbors of y are (y - d) mod m for d in out_steps.
    """
    # Use two uint64 arrays (lo for bits 0..63, hi for bits 64..127)
    in_lo = np.zeros(m, dtype=np.uint64)
    in_hi = np.zeros(m, dtype=np.uint64)
    for y in range(m):
        lo = 0
        hi = 0
        for d in out_steps:
            x = (y - d) % m
            if x < 64:
                lo |= (1 << x)
            else:
                hi |= (1 << (x - 64))
        in_lo[y] = np.uint64(lo)
        in_hi[y] = np.uint64(hi)

    # Common in-neighbors of {0, a, b, c}:
    # Note: a vertex x cannot dominate itself (irreflexive), so x in in(0) & in(a) & in(b) & in(c)
    # is automatically outside {0, a, b, c}!
    m0_lo = in_lo[0]
    m0_hi = in_hi[0]
    c_lo = m0_lo & in_lo[triples_a] & in_lo[triples_b] & in_lo[triples_c]
    if m > 64:
        c_hi = m0_hi & in_hi[triples_a] & in_hi[triples_b] & in_hi[triples_c]
        undom = int(np.count_nonzero((c_lo == 0) & (c_hi == 0)))
    else:
        undom = int(np.count_nonzero(c_lo == 0))
    return undom


def run_erdos_902():
    print("=== ERDŐS #902: SCHÜTTE TOURNAMENT S_4 SEARCH (Target: m < 67) ===")
    t0 = time.time()
    rng = random.Random(12345)

    # First verify Paley-67 gives 0 undominated 4-subsets!
    for m in [67, 65, 63, 61, 59]:
        # Precompute triples 1 <= a < b < c < m
        triples = np.array(list(combinations(range(1, m), 3)), dtype=np.int32)
        ta, tb, tc = triples[:, 0], triples[:, 1], triples[:, 2]

        if m == 67:
            qr = set((x * x) % 67 for x in range(1, 67))
            u = test_circulant_s4(67, qr, ta, tb, tc)
            print(f"  [CALIBRATION] Paley(67): undominated 4-sets = {u} (expected 0)")
            continue

        half = (m - 1) // 2
        best_u = 10**9
        best_steps = None

        # Check QR-like / random starts + Simulated Annealing
        n_restarts = 6 if m == 65 else 4
        n_steps = 800 if m == 65 else 500
        for r in range(n_restarts):
            # Each pair {d, m-d} chooses one direction
            choices = [rng.choice([d, m - d]) for d in range(1, half + 1)]
            cur_u = test_circulant_s4(m, choices, ta, tb, tc)
            T = 40.0
            for step in range(n_steps):
                idx = rng.randrange(half)
                old_d = choices[idx]
                choices[idx] = m - old_d
                new_u = test_circulant_s4(m, choices, ta, tb, tc)
                if new_u <= cur_u or rng.random() < math.exp((cur_u - new_u) / max(T, 0.1)):
                    cur_u = new_u
                    if cur_u < best_u:
                        best_u = cur_u
                        best_steps = list(choices)
                        if cur_u == 0:
                            print(f"  Found S_4 tournament for Erdős #902 on m={m}")
                            print(f"  out_steps = {sorted(best_steps)}")
                            return
                else:
                    choices[idx] = old_d
                T *= 0.993
        print(f"  m={m}: best undominated 4-sets = {best_u} (out of {len(triples)})")
    print(f"Erdős #902 scan finished in {time.time()-t0:.2f}s\n")


# ============================================================
# 2. ERDŐS #963: m=16 POSITIVE INTEGERS (NO DISSOCIATED 5-SUBSET?)
# ============================================================
def is_dissociated_5(vals):
    # Check if 5 positive integers have all 32 subset sums distinct
    # Fast bitset/set check
    sums = [0]
    seen = {0}
    for v in vals:
        new_sums = []
        for s in sums:
            ns = s + v
            if ns in seen:
                return False
            seen.add(ns)
            new_sums.append(ns)
        sums.extend(new_sums)
    return True


def count_dissociated_5(A, limit=None):
    cnt = 0
    for comb in combinations(A, 5):
        if is_dissociated_5(comb):
            cnt += 1
            if limit is not None and cnt >= limit:
                return cnt
    return cnt


def run_erdos_963_m16():
    print("=== ERDŐS #963: m=16 POSITIVE INTEGERS (MINIMIZE DISSOCIATED 5-SUBSETS) ===")
    t0 = time.time()
    rng = random.Random(77)
    # Test {1..16} first
    A0 = list(range(1, 17))
    print(f"  A = [1..16] -> {count_dissociated_5(A0)} dissociated 5-subsets (out of 4368)")

    # SA on universe {1..24} and {1..32}
    best_global = 999999
    best_A = None
    for M in [22, 30]:
        for restart in range(6):
            A = sorted(rng.sample(range(1, M + 1), 16))
            cur = count_dissociated_5(A)
            T = 15.0
            for step in range(400):
                idx = rng.randrange(16)
                nv = rng.randint(1, M)
                if nv in A:
                    continue
                B = sorted(A[:idx] + [nv] + A[idx+1:])
                val = count_dissociated_5(B)
                if val <= cur or rng.random() < math.exp((cur - val) / max(T, 0.2)):
                    A = B
                    cur = val
                    if cur < best_global:
                        best_global = cur
                        best_A = list(A)
                        print(f"  [NEW MIN] M={M}, dissociated 5-subsets = {cur}, A = {A}")
                        if cur == 0:
                            print("  !!! COUNTEREXAMPLE TO ERDŐS #963 (m=16) FOUND !!!")
                            return
                T *= 0.99
    print(f"Erdős #963 (m=16) best = {best_global}, A = {best_A} ({time.time()-t0:.2f}s)\n")


if __name__ == "__main__":
    run_erdos_902()
    run_erdos_963_m16()
