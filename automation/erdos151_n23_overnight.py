r"""
Erdos #151 (Clique-Transversal Conjecture: tau(G) <= n - H(n)) — Wave 2 Overnight SA Hunt.
Targets the next Ramsey threshold n=23 (H(23)=7, bound=16, target tau >= 17)
and deeper fresh-seed exploration of n=18 (H(18)=6, bound=12, target tau >= 13).
"""
import argparse
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from automation.erdos151_overnight import OUT_DIR, sa_worker
from experiments.erdos151_sa_hunter import exact_tau, maximal_cliques_bitmask


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--duration", type=int, default=7200)
    ap.add_argument("--workers", type=int, default=8)
    args = ap.parse_args()

    # Calibration: K3 x K2 (n=6, H(6)=3) has tau=3
    adj6 = [0] * 6
    for u, v in [(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(0,3),(1,4),(2,5)]:
        adj6[u] |= (1 << v)
        adj6[v] |= (1 << u)
    t6 = exact_tau(maximal_cliques_bitmask(adj6, 6), 6)
    assert t6 == 3, f"Calibration failed: tau(K3xK2)={t6}"
    print(f"[CALIBRATION OK] Erdos #151 K3xK2 (n=6) -> tau={t6}", flush=True)

    targets = [
        (23, 7, True),   # n=23, H(23)=7, bound=16, K4-free (keeps Bron-Kerbosch fast!)
        (18, 6, False),  # n=18, H(18)=6, bound=12, general
    ]
    per_target = max(120, args.duration // len(targets))
    seed_base = int(time.time()) & 0x7FFFFFFF
    summary = {}

    for idx, (n, H_n, k4_free) in enumerate(targets):
        t0 = time.time()
        bound = n - H_n
        best_tau = 0
        round_idx = 0
        label = f"n{n}_{'k4free' if k4_free else 'general'}"
        print(f"[#151] Hunting {label}: H({n})={H_n}, bound={bound}, target>={bound+1} ({per_target}s, {args.workers} workers)", flush=True)

        with ProcessPoolExecutor(max_workers=args.workers) as ex:
            while time.time() - t0 < per_target:
                round_idx += 1
                tasks = [
                    (n, H_n, seed_base + idx * 100000 + round_idx * 97 + w, 2, 1200 if n <= 18 else 600, k4_free)
                    for w in range(args.workers)
                ]
                futs = [ex.submit(sa_worker, task) for task in tasks]
                for f in as_completed(futs):
                    tau, adj = f.result()
                    if tau > best_tau:
                        best_tau = tau
                        (OUT_DIR / f"erdos151_{label}_best.json").write_text(json.dumps({
                            "problem": 151,
                            "n": n,
                            "H_n": H_n,
                            "bound": bound,
                            "k4_free": k4_free,
                            "best_tau": best_tau,
                            "adj": adj,
                            "elapsed_sec": round(time.time() - t0, 1),
                        }, indent=2), encoding="utf-8")
                        print(f"  [IMPROVED] #151 {label} best_tau={best_tau}/{bound} (round={round_idx})", flush=True)
                        if best_tau > bound:
                            print(f"[COUNTEREXAMPLE] Erdos #151 VIOLATED at {label}: tau={best_tau} > {bound}!", flush=True)
                            return
                if round_idx % 3 == 0:
                    print(f"[#151] {label} round={round_idx} best_tau={best_tau}/{bound} elapsed={time.time()-t0:.1f}s/{per_target}s", flush=True)
        summary[label] = {"n": n, "H_n": H_n, "bound": bound, "best_tau": best_tau, "rounds": round_idx}
        print(f"[#151] Finished {label}: best_tau={best_tau}/{bound} in {time.time()-t0:.1f}s", flush=True)

    (OUT_DIR / "erdos151_wave2_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
