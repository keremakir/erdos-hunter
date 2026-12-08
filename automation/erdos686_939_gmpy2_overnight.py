"""
Erdos #686 (consecutive product ratios N=4, 25, 49) + Erdos #939 (5-powerful sums)
Exact arbitrary-precision GMPY2 overnight hunter with self-calibration.
"""
import json
import math
import time
from pathlib import Path

import gmpy2

OUT_DIR = Path(__file__).resolve().parent / "results"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def prod_range(start: int, k: int) -> gmpy2.mpz:
    p = gmpy2.mpz(1)
    for i in range(1, k + 1):
        p *= (start + i)
    return p


def find_m_for_product(target: gmpy2.mpz, k: int):
    """Exact integer search for m >= 0 such that prod_{i=1}^k (m+i) == target."""
    r, _ = gmpy2.iroot(target, k)
    # m + (k+1)/2 approx r  => m approx r - (k+1)//2
    lo = max(0, int(r) - k - 2)
    hi = int(r) + 2
    while lo <= hi:
        mid = (lo + hi) // 2
        val = prod_range(mid, k)
        if val == target:
            return mid
        if val < target:
            lo = mid + 1
        else:
            hi = mid - 1
    return None


def calibrate_686():
    # Known witness from Wave 7: N=16, k=3, n=4, m=13 -> 14*15*16 = 3360 = 16 * (5*6*7)
    t = gmpy2.mpz(16) * prod_range(4, 3)
    m = find_m_for_product(t, 3)
    assert m == 13, f"Calibration failed: expected 13, got {m}"
    # Known witness: N=36, k=2, n=0, m=7 -> 8*9 = 72 = 36 * (1*2)
    t2 = gmpy2.mpz(36) * prod_range(0, 2)
    m2 = find_m_for_product(t2, 2)
    assert m2 == 7, f"Calibration failed: expected 7, got {m2}"
    print("[CALIBRATION OK] Erdos #686 exact GMPY2 solver verified.", flush=True)


def hunt_686():
    calibrate_686()
    targets = [4, 25, 49, 9, 8]
    # Ranges scaled by k so total runtime stays productive (~15-25 min)
    k_ranges = [
        (2, 2, 1_500_000),
        (3, 3, 600_000),
        (4, 5, 300_000),
        (6, 10, 120_000),
        (11, 20, 40_000),
        (21, 45, 10_000),
    ]
    witnesses = []
    t0 = time.time()
    for k_lo, k_hi, n_max in k_ranges:
        for k in range(k_lo, k_hi + 1):
            # Sliding product for P(n, k) = prod_{i=1}^k (n+i)
            p = prod_range(0, k)
            for n in range(0, n_max + 1):
                if n > 0:
                    p = (p // n) * (n + k)
                for N in targets:
                    if N == 4 and k < 4:
                        continue
                    m = find_m_for_product(p * N, k)
                    if m is not None and m >= n + k:
                        hit = {"problem": 686, "N": N, "k": k, "n": n, "m": m}
                        witnesses.append(hit)
                        print(f"[WITNESS FOUND] Erdos #686: {hit}", flush=True)
                        (OUT_DIR / "erdos686_hits.json").write_text(
                            json.dumps(witnesses, indent=2), encoding="utf-8"
                        )
            elapsed = time.time() - t0
            print(f"[#686] k={k} scanned up to n={n_max} ({elapsed:.1f}s), hits={len(witnesses)}", flush=True)
    return witnesses


def is_5_powerful(x: int) -> bool:
    if x <= 1:
        return x == 1
    n = gmpy2.mpz(x)
    # Trial small primes first
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        if n % p == 0:
            c = 0
            while n % p == 0:
                n //= p
                c += 1
            if c < 5:
                return False
    if n == 1:
        return True
    # Check if remaining n is a 5th power or product of >=5th powers
    _, exact5 = gmpy2.iroot(n, 5)
    if exact5:
        return True
    # Factor remainder up to 10^5
    d = 37
    while d * d <= n and d <= 100_000:
        if n % d == 0:
            c = 0
            while n % d == 0:
                n //= d
                c += 1
            if c < 5:
                return False
        d += 2
    if n == 1:
        return True
    _, exact5 = gmpy2.iroot(n, 5)
    return bool(exact5)


def hunt_939_parametric():
    """
    Search parametric identity from Wave 7:
    (X+Y)^5 = (X-Y)^5 + 10 X^4 Y + 2 Y^3 (10 X^2 + Y^2)
    Check coprime (X, Y) with 10|Y, X 2-powerful, Y 5-powerful (or 2*Y^3*(10X^2+Y^2) 5-powerful).
    """
    print("[#939] Starting parametric 5-powerful family search...", flush=True)
    # Generate 2-powerful X up to 20000 and 5-powerful Y up to 10^7 divisible by 10
    xs = []
    for a in range(1, 150):
        a2 = a * a
        for b in range(1, 40):
            v = a2 * (b ** 3)
            if v <= 20_000:
                xs.append(v)
    xs = sorted(set(xs))

    # 5-powerful Y = 2^e2 * 5^e5 * m^5 * ...
    ys = set()
    for e2 in range(5, 16):
        p2 = 1 << e2
        for e5 in range(5, 10):
            p5 = 5 ** e5
            base = p2 * p5
            if base > 10 ** 11:
                break
            for m in range(1, 20):
                v = base * (m ** 5)
                if v <= 10 ** 11:
                    ys.add(v)
    ys = sorted(ys)
    print(f"[#939] Testing {len(xs)} X-values x {len(ys)} Y-values...", flush=True)
    hits = []
    for y in ys:
        y2 = y * y
        for x in xs:
            if math.gcd(x, y) != 1:
                continue
            val = 10 * x * x + y2
            if is_5_powerful(val):
                # Verify all 3 terms
                t1 = (x - y) ** 5
                t2 = 10 * (x ** 4) * y
                t3 = 2 * (y ** 3) * val
                if t1 > 0 and is_5_powerful(t1) and is_5_powerful(t2) and is_5_powerful(t3):
                    hit = {"problem": 939, "X": x, "Y": y}
                    hits.append(hit)
                    print(f"[BREAKTHROUGH] Erdos #939 hit: {hit}", flush=True)
    print(f"[#939] Parametric sweep done. hits={len(hits)}", flush=True)


if __name__ == "__main__":
    hunt_686()
    hunt_939_parametric()
