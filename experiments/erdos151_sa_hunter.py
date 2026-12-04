"""
Erdős #151 Counterexample Hunter (Ramsey Jump Thresholds n = 9, 14, 18):
Conjecture: tau(G) <= n - H(n) for every graph G on n vertices.
  n = 9:  H(9) = 4 (R(3,4)=9)  -> target tau(G) >= 6
  n = 14: H(14) = 5 (R(3,5)=14) -> target tau(G) >= 10
  n = 18: H(18) = 6 (R(3,6)=18) -> target tau(G) >= 13
Uses exact Bron-Kerbosch maximal cliques (>= 2 vertices) + exact bitmask branch-and-bound hitting set.
"""
import random
import math
import time
import json


def maximal_cliques_bitmask(adj, n):
    """Return list of bitmasks of maximal cliques of size >= 2."""
    cliques = []
    def bk(R, P, X):
        if P == 0 and X == 0:
            if R.bit_count() >= 2:
                cliques.append(R)
            return
        # Pivot from P | X maximizing |P & adj[u]|
        PX = P | X
        u = (PX & -PX).bit_length() - 1
        # Choose best pivot
        best_u = u
        best_deg = -1
        tmp = PX
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            d = (P & adj[v]).bit_count()
            if d > best_deg:
                best_deg = d
                best_u = v
            tmp ^= lsb
        cand = P & ~adj[best_u]
        while cand:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            bk(R | lsb, P & adj[v], X & adj[v])
            P ^= lsb
            X |= lsb
            cand ^= lsb

    bk(0, (1 << n) - 1, 0)
    return cliques


def exact_tau(cliques, n):
    """Exact minimum hitting set of bitmask list `cliques` via branch-and-bound."""
    if not cliques:
        return 0
    # Sort cliques by size ascending (smallest first gives tightest branching!)
    cliques = sorted(cliques, key=lambda c: c.bit_count())
    best = [n]

    def dfs(idx, used, hit_mask_count):
        if used >= best[0]:
            return
        # Find first uncovered clique
        while idx < len(cliques) and (cliques[idx] & hit_mask_count):
            idx += 1
        if idx == len(cliques):
            best[0] = used
            return
        # Lower bound: greedy disjoint cliques remaining? Quick check:
        c = cliques[idx]
        # Branch on vertices in c, ordered by how many remaining cliques they hit
        verts = []
        tmp = c
        while tmp:
            lsb = tmp & -tmp
            verts.append(lsb)
            tmp ^= lsb
        # Try highest-coverage vertices first
        if len(verts) > 1:
            verts.sort(key=lambda b: sum(1 for k in range(idx, len(cliques)) if (cliques[k] & b) and not (cliques[k] & hit_mask_count)), reverse=True)
        for b in verts:
            dfs(idx + 1, used + 1, hit_mask_count | b)
            if best[0] <= used + 1:
                return

    dfs(0, 0, 0)
    return best[0]


def graph_from_edges(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    return adj


def search_n(n, H_n, restarts=12, steps=1500, k4_free=False):
    target = n - H_n + 1
    rng = random.Random(1000 + n + (100 if k4_free else 0))
    best_tau = 0
    best_adj = None
    t0 = time.time()

    for r in range(restarts):
        # Start with random graph around density 0.45-0.65 (where triangles/K4s create many maximal cliques)
        p = rng.uniform(0.35, 0.7) if not k4_free else rng.uniform(0.35, 0.55)
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < p:
                    if k4_free:
                        # Check if u, v share an edge in common neighborhood (would form K4)
                        cn = adj[u] & adj[v]
                        has_edge = False
                        tmp = cn
                        while tmp:
                            lsb = tmp & -tmp
                            w = lsb.bit_length() - 1
                            if adj[w] & cn:
                                has_edge = True
                                break
                            tmp ^= lsb
                        if has_edge:
                            continue
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)

        clq = maximal_cliques_bitmask(adj, n)
        cur_tau = exact_tau(clq, n)
        # Secondary tie-breaker: number of minimal-size cliques (encourages harder hitting set)
        cur_score = cur_tau * 1000 + min(len(clq), 999)
        T = 80.0

        for step in range(steps):
            u = rng.randrange(n)
            v = rng.randrange(n)
            if u == v:
                continue
            # Toggle edge (u, v)
            had_edge = bool(adj[u] & (1 << v))
            if not had_edge and k4_free:
                cn = adj[u] & adj[v]
                has_edge = False
                tmp = cn
                while tmp:
                    lsb = tmp & -tmp
                    w = lsb.bit_length() - 1
                    if adj[w] & cn:
                        has_edge = True
                        break
                    tmp ^= lsb
                if has_edge:
                    continue

            adj[u] ^= (1 << v)
            adj[v] ^= (1 << u)
            new_clq = maximal_cliques_bitmask(adj, n)
            new_tau = exact_tau(new_clq, n)
            new_score = new_tau * 1000 + min(len(new_clq), 999)

            if new_score >= cur_score or rng.random() < math.exp((new_score - cur_score) / max(T, 1.0)):
                cur_tau = new_tau
                cur_score = new_score
                if cur_tau > best_tau:
                    best_tau = cur_tau
                    best_adj = list(adj)
                    if best_tau >= target:
                        from pathlib import Path
                        print(f"  Counterexample candidate for Erdős #151 at n={n} (k4_free={k4_free}): tau={best_tau} > {n-H_n}", flush=True)
                        with open(Path(__file__).resolve().parent / f"erdos151_counterexample_n{n}.json", "w") as f:
                            json.dump({"n": n, "H_n": H_n, "tau": best_tau, "adj": best_adj}, f)
                        return best_tau, best_adj
            else:
                adj[u] ^= (1 << v)
                adj[v] ^= (1 << u)
            T *= 0.997

    print(f"  n={n} (H={H_n}, bound={n-H_n}, k4_free={k4_free}): max tau = {best_tau} (gap = {best_tau - (n - H_n):+d}) [{time.time()-t0:.2f}s]", flush=True)
    return best_tau, best_adj


if __name__ == "__main__":
    print("=== ERDŐS #151 SA HUNTER (Ramsey Thresholds) ===", flush=True)
    search_n(9, 4, restarts=15, steps=1200, k4_free=False)
    search_n(9, 4, restarts=15, steps=1200, k4_free=True)
    search_n(14, 5, restarts=10, steps=1000, k4_free=True)
    search_n(14, 5, restarts=10, steps=800, k4_free=False)
