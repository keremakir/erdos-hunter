"""
Erdős #939 (r = 5): Search for coprime 5-powerful triples (a, b, c) with a + b + c = d (5-powerful)
and test algebraic/parametric identities for (Erdos939Sums 5).Infinite.
"""
import math
import time
from collections import defaultdict

def is_5_powerful(n):
    if n <= 1:
        return True
    # Check small primes first
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61):
        if n % p == 0:
            c = 0
            while n % p == 0:
                n //= p
                c += 1
            if c < 5:
                return False
            if n == 1:
                return True
    # Check remaining factors up to n^(1/5)
    # If n > 1 and 5-powerful, smallest prime factor p <= n^(1/5)
    p = 67
    while True:
        if p ** 5 > n:
            return False
        if n % p == 0:
            c = 0
            while n % p == 0:
                n //= p
                c += 1
            if c < 5:
                return False
            if n == 1:
                return True
        p += 2

def gen_5_powerful(limit):
    """Generate all 5-powerful numbers <= limit."""
    # Any 5-powerful number is uniquely x^5 * y^6 * z^7 * w^8 * t^9?
    # Simpler: recursively multiply prime powers p^e (e >= 5).
    primes = []
    max_p = int(limit ** 0.2) + 2
    sieve = [True] * (max_p + 1)
    for i in range(2, max_p + 1):
        if sieve[i]:
            primes.append(i)
            for j in range(i * i, max_p + 1, i):
                sieve[j] = False

    res = [1]
    for p in primes:
        p5 = p ** 5
        if p5 > limit:
            break
        new_items = []
        for x in res:
            val = x * p5
            while val <= limit:
                new_items.append(val)
                val *= p
        res.extend(new_items)
    res.sort()
    return res

def main():
    t0 = time.time()
    # 1) Generate all 5-powerful numbers up to 10^10
    limit = 10**10
    nums = gen_5_powerful(limit)
    num_set = set(nums)
    print(f"Generated {len(nums)} 5-powerful numbers <= {limit:.0e} in {time.time()-t0:.2f}s")

    # 2) Check all triples a < b < c with a+b+c = d <= limit (using hash lookup)
    # Filter out 1 if needed? Wait: 1 is 5-powerful (empty prime factors!).
    # Wait: in Lean Nat.Full 5 1 is True! Let's check both with and without 1!
    sols = []
    n = len(nums)
    for i in range(n):
        a = nums[i]
        if 3 * a > limit:
            break
        for j in range(i + 1, n):
            b = nums[j]
            ab = a + b
            if ab + b > limit:
                break
            g = math.gcd(a, b)
            for k in range(j + 1, n):
                c = nums[k]
                s = ab + c
                if s > limit:
                    break
                if s in num_set:
                    if math.gcd(g, c) == 1:
                        sols.append((a, b, c, s))
                        print(f"  [SOL] {a} + {b} + {c} = {s}")
    print(f"Total coprime 5-powerful solutions <= {limit:.0e}: {len(sols)} ({time.time()-t0:.2f}s)")

if __name__ == "__main__":
    main()
