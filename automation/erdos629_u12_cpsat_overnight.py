r"""
Erdos #629 (Bipartite 4-choosability n(4) < 40) — u=12 OR-Tools CP-SAT Overnight Hunt.
u=11 reached best_lb=34.0 with no <40 solution in 3600s; now testing u=12 with WLOG a_0=1
symmetry breaking and immediate IncumbentSaver for 5400s (90 minutes).
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from automation.erdos629_cpsat_overnight import OUT_DIR, solve_bipartite_choosability


def main():
    # Self-calibration on k=3, u=7 -> 14
    st, tot, A, B, lb, el = solve_bipartite_choosability(
        k=3, u=7, upper_bound=20, time_limit=30, workers=8, out_path=None
    )
    assert st == "OPTIMAL" and tot == 14, f"Calibration failed: {st}, {tot}"
    print(f"[CALIBRATION OK] Erdos #629 k=3, u=7 -> OPTIMAL n(3)={tot} in {el:.2f}s", flush=True)

    out_path = OUT_DIR / "erdos629_u12_cpsat.json"
    print(
        "[#629] Starting CP-SAT search for k=4, u=12, target |A|+|B| <= 39 "
        "(12 workers, 5400s, WLOG a_0=1 symmetry breaking)...",
        flush=True,
    )
    st, tot, A, B, lb, el = solve_bipartite_choosability(
        k=4, u=12, upper_bound=39, time_limit=5400, workers=12, out_path=out_path
    )
    print(f"[#629] k=4, u=12 finished: status={st} total={tot} best_lb={lb} elapsed={el:.1f}s", flush=True)

    result = {
        "problem": 629,
        "k": 4,
        "u": 12,
        "status": st,
        "total": tot,
        "best_lb": lb,
        "elapsed_sec": round(el, 1),
        "A": A,
        "B": B,
    }
    out_path.write_text(json.dumps(result, indent=2), encoding="utf-8")
    if tot is not None and tot < 40:
        print(f"[BREAKTHROUGH RECORD] Erdos #629 n(4) <= {tot} < 40 FOUND at u=12!", flush=True)
    elif st == "INFEASIBLE":
        print("[CERTIFIED] Erdos #629 k=4, u=12 has NO solution with |A|+|B| <= 39!", flush=True)


if __name__ == "__main__":
    main()
