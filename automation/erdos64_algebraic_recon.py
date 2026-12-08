"""
Fast local reconnaissance of algebraic / voltage-graph lifts for Erdős Problem #64.
Tests whether abelian (Z_m) and non-abelian (D_m, Aff(p,q)) voltage lifts of small
cubic base graphs can avoid C4, C8, C16, C32 (using orbit-reduced exact cycle checks).
"""
import random
import time
from collections import deque

# ---------- Base cubic multigraphs ----------
# Represented as (n_base, edges) where each edge is (u, v) directed for voltage assignment.
def base_theta():
    return 2, [(0, 1), (0, 1), (0, 1)]

def base_k4():
    return 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def base_k33():
    return 6, [(i, 3 + j) for i in range(3) for j in range(3)]

def base_prism():
    return 6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]

def base_petersen():
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
        edges.append((5 + i, 5 + (i + 2) % 5))
        edges.append((i, 5 + i))
    return 10, edges

def base_heawood():
    # 14 vertices, bipartite: 0..6 and 7..13
    edges = []
    for i in range(7):
        for s in (0, 1, 3):
            edges.append((i, 7 + (i + s) % 7))
    return 14, edges

# ---------- Finite Groups ----------
# Each group is (order, mul_table, inv_table) where 0 is identity.
def group_cyclic(m):
    mul = [[(a + b) % m for b in range(m)] for a in range(m)]
    inv = [(-a) % m for a in range(m)]
    return m, mul, inv

def group_dihedral(k):
    # Order 2k: elements (r, f) with r in 0..k-1, f in 0..1, index = r + k*f
    # (r1, 0)*(r2, f2) = ((r1+r2)%k, f2)
    # (r1, 1)*(r2, f2) = ((r1-r2)%k, 1^f2)
    m = 2 * k
    mul = [[0] * m for _ in range(m)]
    inv = [0] * m
    for a in range(m):
        r1, f1 = a % k, a // k
        for b in range(m):
            r2, f2 = b % k, b // k
            if f1 == 0:
                r3, f3 = (r1 + r2) % k, f2
            else:
                r3, f3 = (r1 - r2) % k, 1 ^ f2
            c = r3 + k * f3
            mul[a][b] = c
            if c == 0:
                inv[a] = b
    return m, mul, inv

def group_affine(p, q, g):
    # Semidirect product Z_p \rtimes Z_q where g in Z_p^* has multiplicative order q.
    # Elements (x, y) with x in 0..p-1, y in 0..q-1, index = x*q + y
    # (x1, y1)*(x2, y2) = ((x1 + g^y1 * x2) % p, (y1 + y2) % q)
    m = p * q
    gp = [pow(g, y, p) for y in range(q)]
    mul = [[0] * m for _ in range(m)]
    inv = [0] * m
    for a in range(m):
        x1, y1 = divmod(a, q)
        for b in range(m):
            x2, y2 = divmod(b, q)
            x3 = (x1 + gp[y1] * x2) % p
            y3 = (y1 + y2) % q
            c = x3 * q + y3
            mul[a][b] = c
            if c == 0:
                inv[a] = b
    return m, mul, inv

def build_lift(b, edges, m, mul, inv, voltages):
    """Build adjacency list of the voltage lift on n = b * m vertices."""
    n = b * m
    adj = [[] for _ in range(n)]
    for (u, v), val in zip(edges, voltages):
        ival = inv[val]
        for g in range(m):
            gu = u * m + g
            gv = v * m + mul[g][val]
            adj[gu].append(gv)
            adj[gv].append(gu)
    # Check simple graph (no self-loops, no multi-edges)
    for u in range(n):
        if len(adj[u]) != 3 or u in adj[u] or len(set(adj[u])) != 3:
            return None
    return adj

def has_cycle_of_len_from_roots(adj, roots, target_len, node_limit=200000):
    """
    Exact DFS with distance-pruning from `roots` to check if a simple cycle of
    length `target_len` passes through any vertex in `roots`.
    Because of group symmetry, roots = [u*m for u in range(b)] suffices!
    """
    n = len(adj)
    half = target_len // 2
    for start in roots:
        # BFS distances from start up to half (to prune unreachable returns)
        dist = [-1] * n
        dist[start] = 0
        q = deque([start])
        while q:
            u = q.popleft()
            du = dist[u]
            if du == half:
                continue
            for w in adj[u]:
                if dist[w] == -1:
                    dist[w] = du + 1
                    q.append(w)

        # Iterative DFS
        visited = bytearray(n)
        visited[start] = 1
        # Check paths of length target_len - 1 ending at a neighbor of start
        # Stack entries: (u, depth, next_idx)
        neighbors_of_start = set(adj[start])
        # Symmetry break: only start from 2 of 3 neighbors? No, keep all 3 or 2 (actually 2 of 3 suffices!)
        start_nbs = adj[start][:2]
        nodes = 0
        for first in start_nbs:
            visited[first] = 1
            stack = [(first, 1, 0)]
            while stack:
                u, d, idx = stack[-1]
                if d == target_len - 1:
                    if u in neighbors_of_start and u != first:
                        return True
                    stack.pop()
                    visited[u] = 0
                    continue
                rem = target_len - d
                if idx >= len(adj[u]):
                    stack.pop()
                    visited[u] = 0
                    continue
                w = adj[u][idx]
                stack[-1] = (u, d, idx + 1)
                if visited[w]:
                    continue
                # Must be able to return to start in rem - 1 steps
                if rem - 1 <= half:
                    dw = dist[w]
                    if dw == -1 or dw > rem - 1:
                        continue
                nodes += 1
                if nodes > node_limit:
                    return None  # Budget exceeded (inconclusive)
                visited[w] = 1
                stack.append((w, d + 1, 0))
            visited[first] = 0
    return False

def spanning_tree_edges(b, edges):
    """Return indices of spanning tree edges (voltages can be fixed to 0 without loss of generality)."""
    parent = list(range(b))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    tree = set()
    for idx, (u, v) in enumerate(edges):
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
            tree.add(idx)
    return tree

def scan_family(name, base_fn, group_fn, samples=1500, seed=42):
    rng = random.Random(seed)
    b, edges = base_fn()
    m, mul, inv = group_fn()
    n = b * m
    tree = spanning_tree_edges(b, edges)
    free_idx = [i for i in range(len(edges)) if i not in tree]
    roots = [u * m for u in range(b)]

    valid = 0
    no4 = 0
    no8 = 0
    no16 = 0
    no32 = 0
    t0 = time.time()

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
        # Check C32!
        res32 = has_cycle_of_len_from_roots(adj, roots, 32, node_limit=400000)
        if res32 is False:
            no32 += 1
            print(f"  [!!! JACKPOT C4=C8=C16=C32=0 !!!] {name} n={n} volts={volts}")
        elif res32 is None:
            print(f"  [TIMEOUT C32] {name} n={n} volts={volts}")

    dt = time.time() - t0
    print(f"{name:32s} | n={n:4d} | valid={valid:4d} | no4={no4:4d} | no8={no8:4d} | no16={no16:3d} | no32={no32:2d} | {dt:.1f}s")

if __name__ == "__main__":
    print("=== Erdős #64 Algebraic Voltage-Lift Reconnaissance ===")
    tests = [
        # Abelian lifts
        ("Theta x Z_43",    base_theta,    lambda: group_cyclic(43), 2000),
        ("K4 x Z_23",       base_k4,       lambda: group_cyclic(23), 2000),
        ("K33 x Z_17",      base_k33,      lambda: group_cyclic(17), 2000),
        ("Prism x Z_17",    base_prism,    lambda: group_cyclic(17), 2000),
        ("Petersen x Z_11", base_petersen, lambda: group_cyclic(11), 2000),
        ("Heawood x Z_7",   base_heawood,  lambda: group_cyclic(7),  2000),
        # Non-Abelian Dihedral lifts
        ("K4 x D_13",       base_k4,       lambda: group_dihedral(13), 2000),
        ("K33 x D_9",       base_k33,      lambda: group_dihedral(9),  2000),
        ("Petersen x D_7",  base_petersen, lambda: group_dihedral(7),  2000),
        # Non-Abelian Affine Z_p \rtimes Z_q lifts
        ("Theta x Aff(19,3)",    base_theta,    lambda: group_affine(19, 3, 7),  2000),
        ("K4 x Aff(13,3)",       base_k4,       lambda: group_affine(13, 3, 3),  2000),
        ("K4 x Aff(11,5)",       base_k4,       lambda: group_affine(11, 5, 4),  2000),
        ("K33 x Aff(7,3)",       base_k33,      lambda: group_affine(7, 3, 2),   2000),
        ("Petersen x Aff(7,3)",  base_petersen, lambda: group_affine(7, 3, 2),   2000),
    ]
    for name, bfn, gfn, samp in tests:
        scan_family(name, bfn, gfn, samples=samp)
