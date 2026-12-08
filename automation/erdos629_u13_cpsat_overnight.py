r"""
Erdos #629 (Bipartite 4-choosability n(4) < 40) — u=13 OR-Tools CP-SAT Overnight Hunt.
u=11 and u=12 both reached best_lb=34.0 with no <40 solution; now testing u=13 with
WLOG a_0=1 symmetry breaking and immediate IncumbentSaver for 7200s (2 hours).
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from automation.erdos629_cpsat_overnight import OUT_DIR, solve_bipartite_choosability


def main():
    st, tot, A, B, lb, el = solve_bipartite_choosability(
        k=3, u=7, upper_bound=20, time_limit=30, workers=8, out_path=None
    )
    assert st == "OPTIMAL" and tot == 14, f"Calibration failed: {st}, {tot}"
    print(f"[CALIBRATION OK] Erdos #629 k=3, u=7 -> OPTIMAL n(3)={tot} in {el:.2f}s", flush=True)

    out_path = OUT_DIR / "erdos629_u13_cpsat.json"
    print(
        "[#629] Starting CP-SAT search for k=4, u=13, target |A|+|B| <= 39 "
        "(12 workers, 7200s, WLOG a_0=1 symmetry breaking)...",
        flush=True,
    )
    st, tot, A, B, lb, el = solve_bipartite_choosability(
        k=4, u=13, upper_bound=39, time_limit=7200, workers=12, out_path=out_path
    )
    print(f"[#629] k=4, u=13 finished: status={st} total={tot} best_lb={lb} elapsed={el:.1f}s", flush=True)

    result = {
        "problem": 629,
        "k": 4,
        "u": 13,
        "status": st,
        "total": tot,
        "best_lb": lb,
        "elapsed_sec": round(el, 1),
        "A": A,
        "B": B,
    }
    out_path.write_text(json.dumps(result, indent=2), encoding="utf-8")
    if tot is not None and tot < 40:
        print(f"[BREAKTHROUGH RECORD] Erdos #629 n(4) <= {tot} < 40 FOUND at u=13!", flush=True)
    elif st == "INFEASIBLE":
        print("[CERTIFIED] Erdos #629 k=4, u=13 has NO solution with |A|+|B| <= 39!", flush=True)


if __name__ == "__main__":
    main()
