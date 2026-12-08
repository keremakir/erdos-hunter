"""
Erdős Problem #64 — Algebraic Non-Solvable Cayley Graph Hunter on PSL(2, p).
Uses exact 2x2 matrix arithmetic mod p in Numba + Meet-In-The-Middle (MITM)
to screen cubic Cayley graphs Cay(PSL(2, p), {a, a^-1, b}) with b^2 = I
for C4 = C8 = C16 = C32 = 0 at massive speed (no O(n^2) group table needed!).

Symmetry reduction:
  Every involution b in PSL(2, p) is conjugate in PGL(2, p) to a single canonical
  involution b0 (trace 0, det 1 mod p):
    - If p % 4 == 1 or p % 4 == 3, b0 = [[0, -1], [1, 0]] always has det = 1, trace = 0, b0^2 = -I == I in PSL(2, p)!
  So we fix b = [[0, p-1], [1, 0]] without loss of generality, and search over a in PSL(2, p)!
"""
import argparse
import json
import os
import time
import numpy as np
from numba import njit, prange

@njit(inline="always")
def canon_pack(a, b, c, d, p):
    """Canonicalize [[a,b],[c,d]] mod {+I, -I} and pack into int64."""
    # Canonical sign: first nonzero entry in (a, b, c, d) is in 1..(p-1)//2?
    # Simpler: compare (a,b,c,d) lexicographically with (-a,-b,-c,-d) mod p, pick smaller.
    na = (p - a) if a != 0 else 0
    nb = (p - b) if b != 0 else 0
    nc = (p - c) if c != 0 else 0
    nd = (p - d) if d != 0 else 0
    use_neg = False
    if na != a:
        use_neg = na < a
    elif nb != b:
        use_neg = nb < b
    elif nc != c:
        use_neg = nc < c
    elif nd != d:
        use_neg = nd < d
    if use_neg:
        a, b, c, d = na, nb, nc, nd
    return ((np.int64(a) * p + b) * p + c) * p + d

@njit(inline="always")
def mat_mul_pack(m1_a, m1_b, m1_c, m1_d, m2_a, m2_b, m2_c, m2_d, p):
    a = (m1_a * m2_a + m1_b * m2_c) % p
    b = (m1_a * m2_b + m1_b * m2_d) % p
    c = (m1_c * m2_a + m1_d * m2_c) % p
    d = (m1_c * m2_b + m1_d * m2_d) % p
    return a, b, c, d

@njit
def check_cayley_exact_c4_c8_c16_c32(a0, a1, a2, a3, p):
    """
    Check Cay(PSL(2, p), S) where:
      gen 0 = a = [[a0, a1], [a2, a3]]
      gen 1 = a^-1 = [[a3, -a1], [-a2, a0]]
      gen 2 = b = [[0, -1], [1, 0]] (involution in PSL(2,p))
    Returns:
      0 if C4 exists
      1 if C4=0, C8 exists
      2 if C4=C8=0, C16 exists
      3 if C4=C8=C16=0, C32 exists
      4 if C4=C8=C16=C32=0 (JACKPOT!)
    Uses exact non-backtracking tree enumeration to depth 8 (for C4, C8, C16)
    and depth 16 (MITM for C32).
    """
    # Generators: 3 matrices (4 ints each)
    ga = np.empty((3, 4), dtype=np.int64)
    ga[0, 0] = a0; ga[0, 1] = a1; ga[0, 2] = a2; ga[0, 3] = a3
    ga[1, 0] = a3; ga[1, 1] = (p - a1) % p; ga[1, 2] = (p - a2) % p; ga[1, 3] = a0
    ga[2, 0] = 0;  ga[2, 1] = p - 1;        ga[2, 2] = 1;            ga[2, 3] = 0

    inv_gen = np.array([1, 0, 2], dtype=np.int64)
    ident_key = canon_pack(1, 0, 0, 1, p)

    # Check generators are distinct and not identity
    k0 = canon_pack(ga[0, 0], ga[0, 1], ga[0, 2], ga[0, 3], p)
    k1 = canon_pack(ga[1, 0], ga[1, 1], ga[1, 2], ga[1, 3], p)
    k2 = canon_pack(ga[2, 0], ga[2, 1], ga[2, 2], ga[2, 3], p)
    if k0 == ident_key or k0 == k1 or k0 == k2 or k1 == k2:
        return -1  # degenerate

    # BFS/tree of non-backtracking walks from identity up to depth 8 (size <= 1 + 3*(2^8 - 1) = 766)
    # Wait: for C4, C8, C16, we can do exact DFS up to depth 16? No, MITM up to depth 8 checks C4, C8, C16 in microseconds!
    # Wait: a simple cycle of length 2d exists iff two walks of length d from identity end at the same vertex
    # AND share no intermediate vertex (except identity and endpoint).
    # Note: for d=2 (C4), d=4 (C8), d=8 (C16), d=16 (C32):
    # Let's store the full non-backtracking tree up to depth 8 first (only 766 nodes!).
    max_d8 = 768
    mat_a = np.empty(max_d8, dtype=np.int64)
    mat_b = np.empty(max_d8, dtype=np.int64)
    mat_c = np.empty(max_d8, dtype=np.int64)
    mat_d = np.empty(max_d8, dtype=np.int64)
    keys = np.empty(max_d8, dtype=np.int64)
    parent = np.empty(max_d8, dtype=np.int32)
    last_g = np.empty(max_d8, dtype=np.int8)
    depth_start = np.empty(10, dtype=np.int32)

    mat_a[0] = 1; mat_b[0] = 0; mat_c[0] = 0; mat_d[0] = 1
    keys[0] = ident_key
    parent[0] = -1
    last_g[0] = -1
    depth_start[0] = 0
    depth_start[1] = 1
    cur = 1

    for dep in range(1, 9):
        s0 = depth_start[dep - 1]
        s1 = depth_start[dep]
        for idx in range(s0, s1):
            pa = mat_a[idx]; pb = mat_b[idx]; pc = mat_c[idx]; pd = mat_d[idx]
            lg = last_g[idx]
            for g in range(3):
                if lg != -1 and g == inv_gen[lg]:
                    continue
                na, nb, nc, nd = mat_mul_pack(pa, pb, pc, pd, ga[g, 0], ga[g, 1], ga[g, 2], ga[g, 3], p)
                nk = canon_pack(na, nb, nc, nd, p)
                # Ensure path itself is simple (no repeated vertex on path to root)
                ok = True
                anc = idx
                while anc != -1:
                    if keys[anc] == nk:
                        ok = False
                        break
                    anc = parent[anc]
                if not ok:
                    continue
                mat_a[cur] = na; mat_b[cur] = nb; mat_c[cur] = nc; mat_d[cur] = nd
                keys[cur] = nk
                parent[cur] = idx
                last_g[cur] = g
                cur += 1
        depth_start[dep + 1] = cur

        # Check simple cycles of length 2*dep for dep in (2, 4, 8)
        if dep == 2 or dep == 4 or dep == 8:
            lo = depth_start[dep]
            hi = depth_start[dep + 1]
            # Sort keys[lo:hi] with indices to find collisions in O(M log M)
            cnt = hi - lo
            if cnt > 1:
                order = np.argsort(keys[lo:hi])
                for ii in range(cnt - 1):
                    u_idx = lo + order[ii]
                    ku = keys[u_idx]
                    jj = ii + 1
                    while jj < cnt and keys[lo + order[jj]] == ku:
                        v_idx = lo + order[jj]
                        # Check if paths u_idx -> root and v_idx -> root are internally vertex-disjoint
                        disjoint = True
                        au = parent[u_idx]
                        while au > 0:
                            ku_anc = keys[au]
                            av = parent[v_idx]
                            while av > 0:
                                if keys[av] == ku_anc:
                                    disjoint = False
                                    break
                                av = parent[av]
                            if not disjoint:
                                break
                            au = parent[au]
                        if disjoint:
                            if dep == 2:
                                return 0
                            elif dep == 4:
                                return 1
                            else:
                                return 2
                        jj += 1

    # C4 = C8 = C16 = 0! Now check C32 via MITM at depth 16!
    # Total simple walks at depth 16 <= 3 * 2^15 = 98,304.
    # Grow tree from depth 8 to depth 16!
    max_d16 = 197000
    ma = np.empty(max_d16, dtype=np.int64)
    mb = np.empty(max_d16, dtype=np.int64)
    mc = np.empty(max_d16, dtype=np.int64)
    md = np.empty(max_d16, dtype=np.int64)
    ks = np.empty(max_d16, dtype=np.int64)
    par = np.empty(max_d16, dtype=np.int32)
    lg_arr = np.empty(max_d16, dtype=np.int8)
    ds = np.empty(18, dtype=np.int32)

    for i in range(cur):
        ma[i] = mat_a[i]; mb[i] = mat_b[i]; mc[i] = mat_c[i]; md[i] = mat_d[i]
        ks[i] = keys[i]; par[i] = parent[i]; lg_arr[i] = last_g[i]
    for i in range(10):
        ds[i] = depth_start[i]

    for dep in range(9, 17):
        s0 = ds[dep - 1]
        s1 = ds[dep]
        for idx in range(s0, s1):
            pa = ma[idx]; pb = mb[idx]; pc = mc[idx]; pd = md[idx]
            lg = lg_arr[idx]
            for g in range(3):
                if g == inv_gen[lg]:
                    continue
                na, nb, nc, nd = mat_mul_pack(pa, pb, pc, pd, ga[g, 0], ga[g, 1], ga[g, 2], ga[g, 3], p)
                nk = canon_pack(na, nb, nc, nd, p)
                ok = True
                anc = idx
                while anc != -1:
                    if ks[anc] == nk:
                        ok = False
                        break
                    anc = par[anc]
                if not ok:
                    continue
                ma[cur] = na; mb[cur] = nb; mc[cur] = nc; md[cur] = nd
                ks[cur] = nk
                par[cur] = idx
                lg_arr[cur] = g
                cur += 1
        ds[dep + 1] = cur

    lo = ds[16]
    hi = ds[17]
    cnt = hi - lo
    if cnt > 1:
        order = np.argsort(ks[lo:hi])
        # Check collisions for internally disjoint paths of length 16
        path_u = np.empty(15, dtype=np.int64)
        for ii in range(cnt - 1):
            u_idx = lo + order[ii]
            ku = ks[u_idx]
            if ks[lo + order[ii + 1]] != ku:
                continue
            # Extract u's internal vertices
            au = par[u_idx]
            for t in range(15):
                path_u[t] = ks[au]
                au = par[au]
            jj = ii + 1
            while jj < cnt and ks[lo + order[jj]] == ku:
                v_idx = lo + order[jj]
                disjoint = True
                av = par[v_idx]
                for _ in range(15):
                    kv = ks[av]
                    for t in range(15):
                        if path_u[t] == kv:
                            disjoint = False
                            break
                    if not disjoint:
                        break
                    av = par[av]
                if disjoint:
                    return 3  # C32 found
                jj += 1

    return 4  # C4=C8=C16=C32=0 JACKPOT!

@njit(parallel=True)
def scan_psl2_batch(p, n_samples, base_seed):
    """Sample n_samples random elements a in PSL(2, p) and test Cay(PSL(2,p), {a, a^-1, b0})."""
    counts = np.zeros(6, dtype=np.int64)  # [degenerate, c4, c8, c16, c32, jackpot]
    jackpots = np.zeros((64, 4), dtype=np.int64)
    jp_count = np.zeros(1, dtype=np.int64)

    # Precompute modular inverses mod p
    modinv = np.zeros(p, dtype=np.int64)
    for x in range(1, p):
        # Fermat's little theorem: x^(p-2) mod p
        res = 1
        base = x
        exp = p - 2
        while exp > 0:
            if exp & 1:
                res = (res * base) % p
            base = (base * base) % p
            exp >>= 1
        modinv[x] = res

    n_threads = 4
    per_t = (n_samples + n_threads - 1) // n_threads
    t_counts = np.zeros((n_threads, 6), dtype=np.int64)

    for tid in prange(n_threads):
        st = np.uint64(base_seed + tid * 1000003 + 7)
        for _ in range(per_t):
            # xorshift64*
            st ^= st >> np.uint64(12)
            st ^= st << np.uint64(25)
            st ^= st >> np.uint64(27)
            r1 = np.int64((st * np.uint64(2685821657736338717)) >> np.uint64(33)) % p
            st ^= st >> np.uint64(12)
            st ^= st << np.uint64(25)
            st ^= st >> np.uint64(27)
            r2 = np.int64((st * np.uint64(2685821657736338717)) >> np.uint64(33)) % p
            st ^= st >> np.uint64(12)
            st ^= st << np.uint64(25)
            st ^= st >> np.uint64(27)
            r3 = np.int64((st * np.uint64(2685821657736338717)) >> np.uint64(33)) % p

            # Construct random SL(2, p) matrix [[a,b],[c,d]] with ad - bc = 1
            if r1 != 0:
                a0 = r1
                a1 = r2
                a2 = r3
                a3 = ((1 + a1 * a2) % p) * modinv[a0] % p
            else:
                # a0 = 0 => -bc = 1 => b != 0, c = -b^-1
                a0 = 0
                a1 = (r2 % (p - 1)) + 1
                a2 = (p - modinv[a1]) % p
                a3 = r3

            res = check_cayley_exact_c4_c8_c16_c32(a0, a1, a2, a3, p)
            t_counts[tid, res + 1] += 1
            if res == 4:
                # Record jackpot (benign race on rare event)
                slot = jp_count[0]
                if slot < 64:
                    jackpots[slot, 0] = a0
                    jackpots[slot, 1] = a1
                    jackpots[slot, 2] = a2
                    jackpots[slot, 3] = a3
                    jp_count[0] = slot + 1

    for tid in range(n_threads):
        for k in range(6):
            counts[k] += t_counts[tid, k]
    return counts, jackpots[:min(jp_count[0], 64)]

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--primes", type=str, default="11,13,17,19,23,29,31,37,41,43,47")
    ap.add_argument("--samples", type=int, default=4000)
    ap.add_argument("--seed", type=int, default=2026)
    ap.add_argument("--out", type=str, default="automation/results/erdos64_psl2_mitm.json")
    args = ap.parse_args()

    primes = [int(x) for x in args.primes.split(",")]
    print("=== Erdős #64 Numba MITM Cayley PSL(2, p) Scanner ===", flush=True)
    # Warmup compile
    t0 = time.time()
    scan_psl2_batch(11, 20, 1)
    print(f"Compiled in {time.time()-t0:.2f}s\n", flush=True)

    summary = []
    for p in primes:
        n = p * (p * p - 1) // 2
        t1 = time.time()
        counts, jps = scan_psl2_batch(p, args.samples, args.seed + p * 97)
        dt = time.time() - t1
        degen, has4, has8, has16, has32, jp = [int(x) for x in counts]
        valid = has4 + has8 + has16 + has32 + jp
        no4 = has8 + has16 + has32 + jp
        no8 = has16 + has32 + jp
        no16 = has32 + jp
        print(f"PSL(2,{p:2d}) | n={n:6d} | valid={valid:5d} | no4={no4:5d} | no8={no8:5d} | no16={no16:5d} | no32(JP)={jp:3d} | {dt:.2f}s", flush=True)
        if jp > 0:
            print(f"  [!!! JACKPOT C4=C8=C16=C32=0 FOUND IN PSL(2,{p}) !!!] generators={jps.tolist()}", flush=True)
        summary.append({
            "p": p, "n": n, "valid": valid, "no4": no4, "no8": no8, "no16": no16,
            "no32": jp, "elapsed_s": round(dt, 2), "jackpots": jps.tolist()
        })

    os.makedirs(os.path.dirname(args.out), exist_ok=True)
    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    print(f"\nSaved summary -> {args.out}", flush=True)
