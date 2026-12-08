r"""
Erdos #629 (Bipartite 4-choosability n(4) < 40) — Parameterized OR-Tools CP-SAT Hunt.
Supports any color-universe size u (e.g., u=14, 15, 16) with WLOG a_0=1 symmetry breaking
and immediate IncumbentSaver.
"""
import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from automation.erdos629_cpsat_overnight import OUT_DIR, solve_bipartite_choosability


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--u", type=int, required=True)
    ap.add_argument("--upper-bound", type=int, default=39)
    ap.add_argument("--time-limit", type=int, default=7200)
    ap.add_argument("--workers", type=int, default=12)
    args = ap.parse_args()

    st, tot, A, B, lb, el = solve_bipartite_choosability(
        k=3, u=7, upper_bound=20, time_limit=30, workers=8, out_path=None
    )
    assert st == "OPTIMAL" and tot == 14, f"Calibration failed: {st}, {tot}"
    print(f"[CALIBRATION OK] Erdos #629 k=3, u=7 -> OPTIMAL n(3)={tot} in {el:.2f}s", flush=True)

    out_path = OUT_DIR / f"erdos629_u{args.u}_cpsat.json"
    print(
        f"[#629] Starting CP-SAT search for k=4, u={args.u}, target |A|+|B| <= {args.upper_bound} "
        f"({args.workers} workers, {args.time_limit}s, WLOG a_0=1)...",
        flush=True,
    )
    st, tot, A, B, lb, el = solve_bipartite_choosability(
        k=4, u=args.u, upper_bound=args.upper_bound,
        time_limit=args.time_limit, workers=args.workers, out_path=out_path
    )
    print(f"[#629] k=4, u={args.u} finished: status={st} total={tot} best_lb={lb} elapsed={el:.1f}s", flush=True)

    result = {
        "problem": 629,
        "k": 4,
        "u": args.u,
        "status": st,
        "total": tot,
        "best_lb": lb,
        "elapsed_sec": round(el, 1),
        "A": A,
        "B": B,
    }
    out_path.write_text(json.dumps(result, indent=2), encoding="utf-8")
    if tot is not None and tot < 40:
        print(f"[BREAKTHROUGH RECORD] Erdos #629 n(4) <= {tot} < 40 FOUND at u={args.u}!", flush=True)
    elif st == "INFEASIBLE":
        print(f"[CERTIFIED] Erdos #629 k=4, u={args.u} has NO solution with |A|+|B| <= {args.upper_bound}!", flush=True)


if __name__ == "__main__":
    main()
