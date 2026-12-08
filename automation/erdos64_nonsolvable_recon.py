"""
Test non-solvable groups (A_5, PSL(2,7), PSL(2,11)) and permutational S_k lifts
for Erdős #64 — checking whether non-solvability breaks the C16 barrier!
"""
import random
import time
from collections import deque
from erdos64_algebraic_recon import (
    base_theta, base_k4, base_petersen, base_heawood,
    spanning_tree_edges, build_lift, has_cycle_of_len_from_roots
)

def group_psl2(p):
    """Build PSL(2, p) as explicit multiplication table."""
    # Matrices [[a,b],[c,d]] mod p with det = 1, modulo {+I, -I}
    elems = []
    idx_map = {}
    for a in range(p):
        for b in range(p):
            for c in range(p):
                for d in range(p):
                    if (a * d - b * c) % p == 1:
                        m1 = (a, b, c, d)
                        m2 = ((-a) % p, (-b) % p, (-c) % p, (-d) % p)
                        canon = m1 if m1 < m2 else m2
                        if canon not in idx_map:
                            idx_map[canon] = len(elems)
                            elems.append(canon)
    # Put identity at index 0
    ident = (1, 0, 0, 1)
    i0 = idx_map[ident]
    if i0 != 0:
        elems[0], elems[i0] = elems[i0], elems[0]
        idx_map = {e: i for i, e in enumerate(elems)}

    m = len(elems)
    mul = [[0] * m for _ in range(m)]
    inv = [0] * m
    for i, (a1, b1, c1, d1) in enumerate(elems):
        # inverse of [[a,b],[c,d]] with det 1 is [[d,-b],[-c,a]]
        im1 = (d1, (-b1) % p, (-c1) % p, a1)
        im2 = ((-d1) % p, b1, c1, (-a1) % p)
        inv[i] = idx_map[im1 if im1 < im2 else im2]
        for j, (a2, b2, c2, d2) in enumerate(elems):
            a3 = (a1 * a2 + b1 * c2) % p
            b3 = (a1 * b2 + b1 * d2) % p
            c3 = (c1 * a2 + d1 * c2) % p
            d3 = (c1 * b2 + d1 * d2) % p
            m1 = (a3, b3, c3, d3)
            m2 = ((-a3) % p, (-b3) % p, (-c3) % p, (-d3) % p)
            mul[i][j] = idx_map[m1 if m1 < m2 else m2]
    return m, mul, inv

def test_psl(name, base_fn, p, samples=1000, seed=123):
    t0 = time.time()
    m, mul, inv = group_psl2(p)
    b, edges = base_fn()
    n = b * m
    tree = spanning_tree_edges(b, edges)
    free_idx = [i for i in range(len(edges)) if i not in tree]
    roots = [u * m for u in range(b)]
    rng = random.Random(seed)

    valid = no4 = no8 = no16 = no32 = 0
    for _ in range(samples):
        volts = [0] * len(edges)
        for i in free_idx:
            volts[i] = rng.randrange(m)
        adj = build_lift(b, edges, m, mul, inv, volts)
        if adj is None:
            continue
        valid += 1
        if has_cycle_of_len_from_roots(adj, roots, 4):
            continue
        no4 += 1
        if has_cycle_of_len_from_roots(adj, roots, 8):
            continue
        no8 += 1
        if has_cycle_of_len_from_roots(adj, roots, 16):
            continue
        no16 += 1
        res32 = has_cycle_of_len_from_roots(adj, roots, 32, node_limit=500000)
        if res32 is False:
            no32 += 1
            print(f"  [!!! JACKPOT C4=C8=C16=C32=0 !!!] {name} n={n} volts={volts}")
        elif res32 is None:
            print(f"  [TIMEOUT C32] {name} n={n} volts={volts}")

    print(f"{name:32s} | n={n:4d} | valid={valid:4d} | no4={no4:4d} | no8={no8:4d} | no16={no16:3d} | no32={no32:2d} | {time.time()-t0:.1f}s")

def test_cayley_psl2(p, samples=2000, seed=77):
    """Test 3-regular Cayley graphs on PSL(2, p): either 3 involutions or {a, a^-1, b} with b^2=1."""
    t0 = time.time()
    m, mul, inv = group_psl2(p)
    invols = [g for g in range(1, m) if inv[g] == g]
    non_invols = [g for g in range(1, m) if inv[g] != g]
    rng = random.Random(seed)
    roots = [0]  # Vertex-transitive! Only 1 root!

    for mode in ("3-invols", "pair+invol"):
        valid = no4 = no8 = no16 = no32 = 0
        for _ in range(samples):
            if mode == "3-invols":
                S = rng.sample(invols, 3)
            else:
                a = rng.choice(non_invols)
                b = rng.choice(invols)
                S = [a, inv[a], b]
            # Build adj
            adj = [[mul[g][s] for s in S] for g in range(m)]
            valid += 1
            if has_cycle_of_len_from_roots(adj, roots, 4):
                continue
            no4 += 1
            if has_cycle_of_len_from_roots(adj, roots, 8):
                continue
            no8 += 1
            if has_cycle_of_len_from_roots(adj, roots, 16):
                continue
            no16 += 1
            res32 = has_cycle_of_len_from_roots(adj, roots, 32, node_limit=500000)
            if res32 is False:
                no32 += 1
                print(f"  [!!! JACKPOT CAYLEY C4=C8=C16=C32=0 !!!] PSL(2,{p}) {mode} S={S}")
            elif res32 is None:
                print(f"  [TIMEOUT C32] PSL(2,{p}) {mode} S={S}")
        print(f"Cayley PSL(2,{p:2d}) {mode:14s} | n={m:4d} | valid={valid:4d} | no4={no4:4d} | no8={no8:4d} | no16={no16:3d} | no32={no32:2d} | {time.time()-t0:.1f}s")

if __name__ == "__main__":
    print("=== Non-Solvable PSL(2, p) Voltage Lifts & Cayley Graphs ===")
    test_psl("Theta x PSL(2,5) [A5]", base_theta, 5, samples=1000)
    test_psl("K4 x PSL(2,5) [A5]", base_k4, 5, samples=1000)
    test_psl("Petersen x PSL(2,5)", base_petersen, 5, samples=500)
    test_psl("Theta x PSL(2,7)", base_theta, 7, samples=1000)
    test_psl("K4 x PSL(2,7)", base_k4, 7, samples=600)
    test_cayley_psl2(5, samples=1500)
    test_cayley_psl2(7, samples=1500)
    test_cayley_psl2(11, samples=1000)
