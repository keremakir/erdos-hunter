"""
Erdős #902 Tournament Local Search (Vectorized Exact-Delta Surgery):
Starts from Paley(67) minus 1 vertex (m = 66) and uses exact O(C(32,3)) NumPy bitmask delta
to flip edges u -> v to v -> u, minimizing undominated 4-sets toward 0 (which proves f(4) <= 66).
"""
import numpy as np
import random
import math
import time
from itertools import combinations


def paley_tournament(p):
    qr = set((x * x) % p for x in range(1, p))
    A = np.zeros((p, p), dtype=np.int8)
    for u in range(p):
        for v in range(p):
            if u != v and ((v - u) % p) in qr:
                A[u, v] = 1
    return A


def build_masks(A):
    m = A.shape[0]
    in_lo = np.zeros(m, dtype=np.uint64)
    in_hi = np.zeros(m, dtype=np.uint64)
    for v in range(m):
        lo = 0
        hi = 0
        for u in range(m):
            if A[u, v]:
                if u < 64:
                    lo |= (1 << u)
                else:
                    hi |= (1 << (u - 64))
        in_lo[v] = np.uint64(lo)
        in_hi[v] = np.uint64(hi)
    return in_lo, in_hi


def find_undominated_4sets(in_lo, in_hi):
    m = len(in_lo)
    undom = []
    for a in range(m - 3):
        la, ha = in_lo[a], in_hi[a]
        for b in range(a + 1, m - 2):
            lab = la & in_lo[b]
            hab = ha & in_hi[b]
            if lab == 0 and hab == 0:
                for c in range(b + 1, m - 1):
                    for d in range(c + 1, m):
                        undom.append((a, b, c, d))
                continue
            for c in range(b + 1, m - 1):
                labc = lab & in_lo[c]
                habc = hab & in_hi[c]
                if labc == 0 and habc == 0:
                    for d in range(c + 1, m):
                        undom.append((a, b, c, d))
                    continue
                ds_lo = labc & in_lo[c + 1:]
                ds_hi = habc & in_hi[c + 1:]
                zeros = np.nonzero((ds_lo == 0) & (ds_hi == 0))[0]
                for idx in zeros:
                    undom.append((a, b, c, c + 1 + int(idx)))
    return undom


def exact_flip_delta(A, in_lo, in_hi, u, v):
    """
    Exact delta in number of undominated 4-sets when flipping u -> v to v -> u.
    Assumes A[u, v] == 1.
    1) Broken 4-sets: {v, a, b, c} with a,b,c in out(u) \ {v} whose ONLY dominator was u.
    2) Fixed 4-sets:  {u, a, b, c} with a,b,c in out(v) \ {u} that had 0 dominators.
    """
    # 1) Broken: triples from out(u) \ {v}
    out_u = np.nonzero(A[u] == 1)[0]
    out_u = out_u[out_u != v]
    k = len(out_u)
    broken = 0
    if k >= 3:
        # Remove bit u from in_mask[v]
        lv = in_lo[v] ^ (np.uint64(1 << u) if u < 64 else np.uint64(0))
        hv = in_hi[v] ^ (np.uint64(1 << (u - 64)) if u >= 64 else np.uint64(0))
        ilo = in_lo[out_u]
        ihi = in_hi[out_u]
        # Vectorized over (i, j, l) using pre-built index? k ~ 32 -> C(32,3)=4960, fast!
        for i in range(k - 2):
            l1 = lv & ilo[i]
            h1 = hv & ihi[i]
            if l1 == 0 and h1 == 0:
                broken += (k - 1 - i) * (k - 2 - i) // 2
                continue
            for j in range(i + 1, k - 1):
                l2 = l1 & ilo[j]
                h2 = h1 & ihi[j]
                if l2 == 0 and h2 == 0:
                    broken += (k - 1 - j)
                    continue
                broken += int(np.count_nonzero(((l2 & ilo[j + 1:]) == 0) & ((h2 & ihi[j + 1:]) == 0)))

    # 2) Fixed: triples from out(v) \ {u}
    out_v = np.nonzero(A[v] == 1)[0]
    out_v = out_v[out_v != u]
    k = len(out_v)
    fixed = 0
    if k >= 3:
        lu = in_lo[u]
        hu = in_hi[u]
        ilo = in_lo[out_v]
        ihi = in_hi[out_v]
        for i in range(k - 2):
            l1 = lu & ilo[i]
            h1 = hu & ihi[i]
            if l1 == 0 and h1 == 0:
                fixed += (k - 1 - i) * (k - 2 - i) // 2
                continue
            for j in range(i + 1, k - 1):
                l2 = l1 & ilo[j]
                h2 = h1 & ihi[j]
                if l2 == 0 and h2 == 0:
                    fixed += (k - 1 - j)
                    continue
                fixed += int(np.count_nonzero(((l2 & ilo[j + 1:]) == 0) & ((h2 & ihi[j + 1:]) == 0)))

    return broken - fixed


def flip_uv(A, in_lo, in_hi, u, v):
    """Flip u -> v to v -> u (assumes A[u,v] == 1)."""
    A[u, v] = 0
    A[v, u] = 1
    if u < 64:
        in_lo[v] ^= np.uint64(1 << u)
    else:
        in_hi[v] ^= np.uint64(1 << (u - 64))
    if v < 64:
        in_lo[u] ^= np.uint64(1 << v)
    else:
        in_hi[u] ^= np.uint64(1 << (v - 64))


def main():
    t0 = time.time()
    P67 = paley_tournament(67)
    A = P67[:66, :66].copy()
    in_lo, in_hi = build_masks(A)
    undom = find_undominated_4sets(in_lo, in_hi)
    cur_total = len(undom)
    best_total = cur_total
    best_A = A.copy()
    print(f"Paley(67) - {{66}} (m=66): initial undominated 4-sets = {cur_total} [{time.time()-t0:.2f}s]", flush=True)

    rng = random.Random(42)
    T = 2.0
    for step in range(1, 3001):
        if cur_total == 0:
            from pathlib import Path
            print("Found S_4 tournament witness for Erdős #902 on m=66 (f(4) <= 66).", flush=True)
            np.save(Path(__file__).resolve().parent / "erdos902_m66_witness.npy", A)
            break

        # Pick an undominated 4-set and find vertices x dominating 3 of its 4 vertices (so flipping target -> x to x -> target fixes S!)
        S = rng.choice(undom)
        cands = []
        for missing_idx in range(4):
            target = S[missing_idx]
            others = [S[i] for i in range(4) if i != missing_idx]
            m_lo = in_lo[others[0]] & in_lo[others[1]] & in_lo[others[2]]
            m_hi = in_hi[others[0]] & in_hi[others[1]] & in_hi[others[2]]
            if target < 64:
                m_lo &= ~np.uint64(1 << target)
            else:
                m_hi &= ~np.uint64(1 << (target - 64))
            val = int(m_lo) | (int(m_hi) << 64)
            while val:
                lsb = val & -val
                x = lsb.bit_length() - 1
                # Currently target -> x (since x does not dominate target)
                if A[target, x] == 1:
                    cands.append((target, x))
                val ^= lsb

        if not cands:
            continue
        rng.shuffle(cands)
        best_move = None
        best_delta = 10**9
        for (u, v) in cands[:12]:
            d = exact_flip_delta(A, in_lo, in_hi, u, v)
            if d < best_delta:
                best_delta = d
                best_move = (u, v)
                if d <= -3:
                    break

        if best_move is not None and (best_delta <= 0 or rng.random() < math.exp(-best_delta / max(T, 0.25))):
            u, v = best_move
            flip_uv(A, in_lo, in_hi, u, v)
            cur_total += best_delta
            if cur_total < best_total:
                best_total = cur_total
                best_A = A.copy()
                print(f"  step {step:4d}: NEW BEST undominated = {cur_total} (flip {u}->{v}, delta={best_delta:+d}) [{time.time()-t0:.1f}s]", flush=True)
            if cur_total == 0 or step % 40 == 0 or cur_total < 15:
                undom = find_undominated_4sets(in_lo, in_hi)
                cur_total = len(undom)
                if cur_total == 0:
                    from pathlib import Path
                    print("Found S_4 tournament witness for Erdős #902 on m=66 (f(4) <= 66).", flush=True)
                    np.save(Path(__file__).resolve().parent / "erdos902_m66_witness.npy", A)
                    break
        T = max(0.25, T * 0.999)

    print(f"Finished 3000 steps in {time.time()-t0:.2f}s. Best undominated 4-sets on m=66: {best_total}", flush=True)
    if best_total <= 50:
        from pathlib import Path
        np.save(Path(__file__).resolve().parent / "erdos902_m66_best.npy", best_A)


if __name__ == "__main__":
    main()
