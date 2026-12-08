r"""
Erdos #629 (Bipartite 4-choosability n(4) < 40)
OR-Tools CP-SAT multi-core solver with WLOG symmetry breaking and live incumbent saving.

Given a color universe U of size u, a bipartite graph K_{a, b} is NOT k-list-colorable
iff there exist list assignments A (size a) and B (size b) of k-subsets of U such that
for EVERY subset S subseteq U (colors used on side A):
  (exists L in A with L subseteq U\S) OR (exists L in B with L subseteq S).
"""
import itertools
import json
import time
from pathlib import Path

from ortools.sat.python import cp_model

OUT_DIR = Path(__file__).resolve().parent / "results"
OUT_DIR.mkdir(parents=True, exist_ok=True)


class IncumbentSaver(cp_model.CpSolverSolutionCallback):
    def __init__(self, k, u, subsets_k, a_vars, b_vars, out_path, start_time, record_threshold=40):
        super().__init__()
        self.k = k
        self.u = u
        self.subsets_k = subsets_k
        self.a_vars = a_vars
        self.b_vars = b_vars
        self.out_path = out_path
        self.start_time = start_time
        self.record_threshold = record_threshold
        self.best_total = None

    def on_solution_callback(self):
        A = [self.subsets_k[i] for i, v in enumerate(self.a_vars) if self.Value(v)]
        B = [self.subsets_k[i] for i, v in enumerate(self.b_vars) if self.Value(v)]
        total = len(A) + len(B)
        if self.best_total is None or total < self.best_total:
            self.best_total = total
            elapsed = round(time.time() - self.start_time, 1)
            lb = self.BestObjectiveBound()
            if self.out_path is not None:
                payload = {
                    "problem": 629,
                    "k": self.k,
                    "u": self.u,
                    "status": "INCUMBENT",
                    "total": total,
                    "best_lb": lb,
                    "elapsed_sec": elapsed,
                    "A": A,
                    "B": B,
                }
                self.out_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
                tag = "BREAKTHROUGH RECORD" if total < self.record_threshold else "RECORD"
                print(
                    f"[{tag}] Erdos #629 k={self.k} u={self.u}: |A|={len(A)}, |B|={len(B)}, "
                    f"total={total}, best_lb={lb:.2f} ({elapsed}s)",
                    flush=True,
                )


def solve_bipartite_choosability(
    k: int,
    u: int,
    upper_bound: int,
    time_limit: int = 1800,
    workers: int = 12,
    out_path: Path = None,
):
    r"""
    Find minimum |A| + |B| of k-subsets of {0..u-1} such that every S subseteq U
    either contains some B_j (B_j subseteq S) or its complement U\S contains some A_i.
    """
    subsets_k = list(itertools.combinations(range(u), k))
    m = len(subsets_k)
    sub_masks = []
    for sub in subsets_k:
        mask = 0
        for x in sub:
            mask |= (1 << x)
        sub_masks.append(mask)

    model = cp_model.CpModel()
    a_vars = [model.NewBoolVar(f"a_{i}") for i in range(m)]
    b_vars = [model.NewBoolVar(f"b_{i}") for i in range(m)]

    # WLOG symmetry breaking:
    # 1) |A| <= |B| (swap A and B)
    # 2) A is non-empty (S = empty requires some A_i subseteq U), and S_u acts transitively
    #    on k-subsets, so WLOG (0, 1, ..., k-1) in A -> cuts search space by C(u, k) (330x for k=4, u=11)!
    model.Add(sum(a_vars) <= sum(b_vars))
    model.Add(a_vars[0] == 1)
    if upper_bound is not None:
        model.Add(sum(a_vars) + sum(b_vars) <= upper_bound)

    full_mask = (1 << u) - 1
    for s in range(1 << u):
        comp = full_mask ^ s
        c_a = [a_vars[i] for i, mk in enumerate(sub_masks) if (mk & s) == 0]
        c_b = [b_vars[i] for i, mk in enumerate(sub_masks) if (mk & comp) == 0]
        if c_a or c_b:
            model.AddBoolOr(c_a + c_b)

    model.Minimize(sum(a_vars) + sum(b_vars))

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = workers
    solver.parameters.log_search_progress = False

    t0 = time.time()
    cb = IncumbentSaver(k, u, subsets_k, a_vars, b_vars, out_path, t0)
    status = solver.Solve(model, cb)
    elapsed = time.time() - t0
    status_name = solver.StatusName(status)

    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        A = [subsets_k[i] for i in range(m) if solver.Value(a_vars[i])]
        B = [subsets_k[i] for i in range(m) if solver.Value(b_vars[i])]
        total = len(A) + len(B)
        return status_name, total, A, B, solver.BestObjectiveBound(), elapsed
    return status_name, None, None, None, solver.BestObjectiveBound(), elapsed


def main():
    # 1. Self-calibration on k=3, u=7 (Fano plane -> n(3) = 14)
    st, tot, A, B, lb, el = solve_bipartite_choosability(
        k=3, u=7, upper_bound=20, time_limit=30, workers=8, out_path=None
    )
    assert st == "OPTIMAL" and tot == 14, f"Calibration failed: {st}, total={tot}"
    print(f"[CALIBRATION OK] Erdos #629 k=3, u=7 -> OPTIMAL n(3)={tot} in {el:.2f}s", flush=True)

    # 2. Hunt k=4, u=11 for |A|+|B| <= 39 (World Record if feasible!)
    out_path = OUT_DIR / "erdos629_u11_cpsat.json"
    print(
        "[#629] Starting CP-SAT search for k=4, u=11, target |A|+|B| <= 39 "
        "(12 workers, 3600s, WLOG a_0=1 symmetry breaking)...",
        flush=True,
    )
    st, tot, A, B, lb, el = solve_bipartite_choosability(
        k=4, u=11, upper_bound=39, time_limit=3600, workers=12, out_path=out_path
    )
    print(f"[#629] k=4, u=11 finished: status={st} total={tot} best_lb={lb} elapsed={el:.1f}s", flush=True)

    result = {
        "problem": 629,
        "k": 4,
        "u": 11,
        "status": st,
        "total": tot,
        "best_lb": lb,
        "elapsed_sec": round(el, 1),
        "A": A,
        "B": B,
    }
    out_path.write_text(json.dumps(result, indent=2), encoding="utf-8")

    if tot is not None and tot < 40:
        print(f"[BREAKTHROUGH RECORD] Erdos #629 n(4) <= {tot} < 40 FOUND!", flush=True)
    elif st == "INFEASIBLE":
        print(
            "[CERTIFIED] Erdos #629 k=4, u=11 has NO solution with |A|+|B| <= 39 (proves u >= 12 needed!)",
            flush=True,
        )


if __name__ == "__main__":
    main()
