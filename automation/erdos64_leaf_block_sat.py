"""
Erdos #64 ($1,000) — Exact Leaf-Block SAT + CEGAR Hunter (m <= 31, odd m)

Searches for a finite graph B on odd m <= 31 vertices such that:
  - deg(0) = 2 (the single bridge attachment port)
  - deg(v) = 3 for all v in 1..m-1
  - B contains NO C_4, C_8, or C_16.

Why this solves Erdos #64 instantly if SAT:
  Take two disjoint copies B1, B2 and add a single bridge edge (0_1, 0_2).
  Every vertex has degree 3. No simple cycle can cross a bridge, and each side
  has m <= 31 vertices, so cycles of length 32, 64, ... are mathematically impossible.
  Thus B1 -- B2 is an airtight counterexample to the Erdos-Gyarfas conjecture!
"""
import argparse
import json
import sys
import time
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from erdos64_sat_hunter import find_power_of_two_cycle, verify_exact_all_pow2

OUT_DIR = ROOT / "results"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def solve_leaf_block(m: int, timeout_sec: float = 60.0, max_iters: int = 50000):
    assert m % 2 == 1 and 5 <= m <= 31, "m must be odd and in [5, 31]"
    t0 = time.perf_counter()

    # Edge variables: 1 .. m*(m-1)//2
    edge_var = {}
    var_to_edge = {}
    vid = 1
    for u in range(m):
        for v in range(u + 1, m):
            edge_var[(u, v)] = vid
            edge_var[(v, u)] = vid
            var_to_edge[vid] = (u, v)
            vid += 1

    top_id = vid - 1
    solver = Cadical195()

    # 1. Degree constraints: deg(0) = 2, deg(1..m-1) = 3
    for u in range(m):
        lits = [edge_var[(u, v)] for v in range(m) if v != u]
        k = 2 if u == 0 else 3
        cnf = CardEnc.equals(lits=lits, bound=k, top_id=top_id, encoding=EncType.seqcounter)
        top_id = max(top_id, cnf.nv)
        for cl in cnf.clauses:
            solver.add_clause(cl)

    # 2. 100% WLOG symmetry breaking:
    #    - N(0) = {1, 2}
    #    - Vertex 1 has at least one neighbor outside {0, 2}: relabel it 3 => e(1, 3) = True
    #    - If not e(1, 2), vertex 1's third neighbor can be relabeled 4 => e(1, 2) v e(1, 4)
    solver.add_clause([edge_var[(0, 1)]])
    solver.add_clause([edge_var[(0, 2)]])
    solver.add_clause([edge_var[(1, 3)]])
    if m >= 5:
        solver.add_clause([edge_var[(1, 2)], edge_var[(1, 4)]])

    # 3. Static C_4-free encoding:
    #    Every pair (u < v) has at most 1 common neighbor w.
    for u in range(m):
        for v in range(u + 1, m):
            common_vars = []
            for w in range(m):
                if w == u or w == v:
                    continue
                top_id += 1
                c_var = top_id
                eu = edge_var[(u, w)]
                ev = edge_var[(v, w)]
                # (eu & ev) -> c_var
                solver.add_clause([-eu, -ev, c_var])
                common_vars.append(c_var)
            cnf = CardEnc.atmost(lits=common_vars, bound=1, top_id=top_id, encoding=EncType.seqcounter)
            top_id = max(top_id, cnf.nv)
            for cl in cnf.clauses:
                solver.add_clause(cl)

    # 4. CEGAR loop: block C_8 and C_16 cycles on demand
    iters = 0
    blocked_c8 = 0
    blocked_c16 = 0
    status = "TIMEOUT"

    while iters < max_iters:
        if time.perf_counter() - t0 > timeout_sec:
            status = "TIMEOUT"
            break
        iters += 1
        sat = solver.solve()
        if not sat:
            status = "UNSAT"
            break

        model = set(l for l in solver.get_model() if l > 0)
        adj = [[] for _ in range(m)]
        for ev_id, (u, v) in var_to_edge.items():
            if ev_id in model:
                adj[u].append(v)
                adj[v].append(u)

        cyc = find_power_of_two_cycle(adj, max_len=m)
        if cyc is None:
            # Verify full doubled bridged cubic graph B1 -- B2!
            full_adj = [list(nbrs) for nbrs in adj] + [[x + m for x in nbrs] for nbrs in adj]
            full_adj[0].append(m)
            full_adj[m].append(0)
            ok, msg = verify_exact_all_pow2(full_adj)
            elapsed = time.perf_counter() - t0
            print(
                f"[BREAKTHROUGH] m={m} LEAF-BLOCK FOUND in {elapsed:.2f}s ({iters} iters)! "
                f"Full 2m={2*m} cubic check: {ok} ({msg})",
                flush=True,
            )
            out_path = OUT_DIR / f"erdos64_leaf_block_HIT_m{m}.json"
            out_path.write_text(
                json.dumps(
                    {
                        "m": m,
                        "n_full": 2 * m,
                        "ok": ok,
                        "msg": msg,
                        "block_adj": adj,
                        "full_cubic_adj": full_adj,
                        "iters": iters,
                        "elapsed_sec": round(elapsed, 2),
                    },
                    indent=2,
                ),
                encoding="utf-8",
            )
            solver.delete()
            return {"m": m, "status": "SAT_HIT", "ok": ok, "iters": iters, "elapsed_sec": round(elapsed, 2)}

        length, edges = cyc
        if length == 8:
            blocked_c8 += 1
        elif length == 16:
            blocked_c16 += 1
        # Block this exact cycle
        solver.add_clause([-edge_var[(u, v)] for (u, v) in edges])

    elapsed = time.perf_counter() - t0
    solver.delete()
    print(
        f"  m={m:2d} | {status:7s} | iters={iters:6d} | C8_blk={blocked_c8:5d} | C16_blk={blocked_c16:5d} | {elapsed:.2f}s",
        flush=True,
    )
    return {
        "m": m,
        "status": status,
        "iters": iters,
        "c8_blocked": blocked_c8,
        "c16_blocked": blocked_c16,
        "elapsed_sec": round(elapsed, 2),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--m", type=int, nargs="+", default=[7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31])
    ap.add_argument("--timeout", type=float, default=30.0)
    ap.add_argument("--max-iters", type=int, default=50000)
    args = ap.parse_args()

    print("=== ERDOS #64 ($1,000) — LEAF-BLOCK SAT + CEGAR (m <= 31, odd m) ===", flush=True)
    results = []
    for m in args.m:
        res = solve_leaf_block(m, timeout_sec=args.timeout, max_iters=args.max_iters)
        results.append(res)
        (OUT_DIR / "erdos64_leaf_block_summary.json").write_text(
            json.dumps(results, indent=2), encoding="utf-8"
        )
        if res["status"] == "SAT_HIT":
            break


if __name__ == "__main__":
    main()
