# Computational & Formal Verification Notes

This document summarizes the certified bounds, formalizations, and bounded computational searches carried out in this repository.

## 1. Certified Bounds & Formal Proofs

1. **Erdős #128 — Sparse Half Conjecture (`problems/erdos_128/`, `papers/erdos128_upper_bound.tex`):**
   - Clarified the $\lceil n/2\rceil$ (prose, where odd balanced blowups $C_5[2s+1]$ exceed $n^2/50$ by $O(1)$) vs. $\lfloor n/2\rfloor$ (asymptotic / Lean statement, where both $C_5[t]$ and Petersen $P[t]$ achieve $1/50 = 0.02$) distinction.
   - **$N = 7$ Certificate (`verify_rational_cert_128.py`, `erdos128_exact_rational_cert.json`):** Using the unconditional weighted non-neighborhood padding rule $\psi_v^{(\alpha)}(w) = \alpha d(v) - d_{N(v)}(w)$ ($\alpha \ge 1$) across 107 triangle-free graphs, 18 PSD blocks, and 111 $\Delta(G)\le 1/2$ localizers, certified $c \le 289/10000 = 0.0289$ via exact `fractions.Fraction` $LDL^\top$ factorization ($\max_g S_{\text{exact}}[g] = -8.143 \times 10^{-5} < 0$).
   - **$N = 8$ Certificate (`verify_rational_cert_128_N8.py`, `audit_128_N8.py`, `erdos128_N8_cert.json`):** Across all 410 non-isomorphic 8-vertex triangle-free graphs (OEIS `A006785`), 43 PSD blocks ($r \le 65$), 431 $\Delta(G)\le 1/2$ localizers, 2-root independent-boosted padding (`R2`), and 2-root/3-root universal AM–GM shrink/pad inequalities (`T1/T2`, `X1/X2`, `U3_T1/U3_T2`), certified **$c \le 263/10000 = 0.026300$**, improving upon Razborov (2022) (`27/1024 = 0.0263671875`), with worst-case exact dual slack $-184451/25000000000 < 0$.

2. **Erdős #1186 — Asymptotic Monochromatic 3-AP Density $\delta_3$ (`problems/erdos_1186/`, `papers/erdos1186_lower_bound.tex`):**
   - Certified exact rational lower bounds improving upon Parrilo–Robertson–Saracino (2008) ($\delta_3 \ge 1675/32768 \approx 0.05111694$) at three discretization resolutions:
     - `m = 256` (`erdos1186_m256_certify.py`, `erdos1186_m256_cert.json`, exact `Fraction` $LDL^\top$ on both $128\times 128$ blocks): $\delta_3 \ge \frac{2694651459}{52428800000} \approx 0.05139640$ (`+0.00027945`).
     - `m = 512` (`erdos1186_certify.py`, `erdos1186_m512_cert.json`, exact big-integer Cholesky + Gershgorin): $\delta_3 \ge \frac{2170659883}{41943040000} \approx 0.05175256$ (`+0.00063562`).
     - `m = 1024` (`erdos1186_certify.py`, `erdos1186_m1024_cert.json`, exact big-integer Cholesky + Gershgorin): **$\delta_3 \ge \frac{4356531283}{83886080000} \approx 0.05193390$** (`+0.00081696`).
   - Standalone verification script `problems/erdos_1186/audit_1186.py` checks discrete-continuous calibration, exact integer kernel & cut-cell error $3/(16m)$, arbitrary-precision integer Gershgorin margins, and the exact rational inequality.

3. **Erdős #23 — Max-Cut / Bipartization of Triangle-Free Graphs (`problems/erdos_23/`):**
   - At $N = 7$ (107 triangle-free graphs, 18 PSD blocks, 35 1-neighborhood and 91 2-neighborhood cut localizers), obtained numerical SDP optimum $c^* \approx 0.047225$ ($1/21.18$) and certified the unconditional bound **$c \le 19/400 = 0.0475$** ($1/21.05$, improving upon $1/18 \approx 0.05556$) via exact `Fraction` $LDL^\top$ ($\max_g S_{\text{exact}}[g] = -3.256 \times 10^{-4} < 0$).

4. **Erdős #848 — Non-Squarefree $ab+1$ Extremal Subsets (`lean_proofs/Erdos848Proofs.lean`, `problems/erdos_848/`):**
   - Proved `Erdos848For N` universally in Lean 4.36.0 (`0 sorry`) for all $0 \le N \le 307$ via explicit clique-cover certificates.
   - Identified the mixed extremal 3-element tie $\{32, 43, 57\}$ breaking pure $\equiv 7 \text{ or } 18 \pmod{25}$ structure for $58 \le N \le 82$.
   - Extended exact MILP $K$-colorings to $N \le 1007$ and exact Bron–Kerbosch clique bounds to $N \le 2500$.

5. **Erdős #835 — Chromatic Number of Johnson Graphs (`lean_proofs/Erdos835Proofs.lean`):**
   - Formalized the composite $k+1$ case ($k+1 \le 101$) and the prime-successor cases $k=10$ (via $S(4,5,15)$ nonexistence, Mendelsohn–Hung 1972) and $k=12$ (via $S(4,5,17)$ nonexistence, Östergård–Pottonen 2008), resolving $3 \le k \le 15$.

6. **Erdős #552 — Star–Four-Cycle Ramsey Numbers $R(C_4, S_n)$ (`lean_proofs/Erdos552Proofs.lean`, `problems/erdos_552/`):**
   - Found and formally verified explicit $C_4$-free induced subgraphs of Erdős–Rényi polarity graphs $ER(7)$ and $ER(8)$ establishing $R(C_4, S_{39}) \ge 46$ and 11 exact values ($n \in \{45, 47, 55, 57 \dots 64\}$).

---

## 2. Bounded Computational & Negative Searches (`experiments/`)

No counterexamples were found in the following bounded computational investigations; scripts and JSON logs are archived in `experiments/` for reproducibility:

- **Erdős #7 (Odd Covering Systems — `erdos7_odd_covering.py`):** Exact subset-sum / CRT density and MILP search over candidate odd-lcm modulus sets.
- **Erdős #19 (Erdős–Faber–Lovász Conjecture — `erdos19_efl_hunter.py`):** Tested 902 maximal linear spaces on $n \in \{13, 14, 15\}$ (including mutations of $\mathrm{PG}(2,3)$ and $\mathrm{STS}(13)$); all 902 are $n$-colorable via exact DSATUR.
- **Erdős #64 ($2^k$ Cycle Lengths in Minimum-Degree-3 Graphs — `experiments/pilot_erdos64.py`, `experiments/erdos64_hunter_v2.py`, `automation/erdos64_*.py`):**
  - Calibrated against Markström's extremal small cubic graphs; SAT encoding (`erdos64_sat_hunter.py`) proved `UNSAT` for girth $\ge 7$ at $n \in \{26, 28\}$.
  - Adaptive-$C_{16}$ Numba simulated annealing (`erdos64_numba_v2_overnight.py`) across even orders $n \in \{40, 42, \dots, 86\}$ achieved $C_4 = C_8 = 0$ throughout, reduced $C_{16}$ monotonically from `142` ($n=40$) down to `4` ($n=78, 80$), and achieved **$C_4 = C_8 = C_{16} = 0$ at $n = 86$** (with $C_{32} > 0$, witness in `automation/results/erdos64_v2_hit_n86.json`).
  - Warm-started $C_{32}$ minimization (`erdos64_numba_v3_c32_overnight.py`) from the $n = 86$ witness reduced sampled $C_{32}$ down to `169` ($C_{64} = 5$) over 36 rounds (`erdos64_v3_summary_n86.json`, `erdos64_v3_best_n86.json`).
  - Leaf-block / 1-port cubic search (`erdos64_leaf_block_sat.py`, `erdos64_leaf_block_numba.py`): proved `UNSAT` for $m \in \{7, 9, 11\}$ via SAT and scanned $m \in \{13, 15, \dots, 31\}$ via Numba SA ($C_4 = C_8 = 0$ from $m \ge 23$, minimum $C_{16} = 111$ at $m = 23$).
  - Algebraic / Cayley $\mathrm{PSL}(2, p)$ MITM reconnaissance (`erdos64_algebraic_recon.py`, `erdos64_nonsolvable_recon.py`, `erdos64_psl2_mitm.py`): scanned cubic Cayley graphs on $\mathrm{PSL}(2, p)$ for $p \in \{37, 43, 53, 67\}$ ($n$ up to $150{,}348$), identifying 3-regular generators with $C_4 = C_8 = C_{16} = C_{32} = 0$ (all still containing higher $2^k$ cycles; recorded in `automation/results/erdos64_psl2_mitm.json`).
  - Planar cubic Whitehead-flip SA (`erdos64_planar_whitehead_numba.py`): scanned planar 3-regular graphs across $n \in \{50, 52, \dots, 62\}$ (`automation/kaggle_outputs_keremakir/results/erdos64_planar_summary.json`) and $n \in \{64, 68, \dots, 88\}$ (`automation/kaggle_outputs/results/erdos64_planar_summary.json`); no planar graph achieved $C_4 = C_8 = C_{16} = 0$ simultaneously (best reached $C_{16} = 0$ at $n \in \{56, 64, 68, 76\}$ with $C_4 \ge 1, C_8 \ge 4$).
- **Erdős #107 (Happy Ending Conjecture $f(7) \stackrel{?}{=} 33$):** Calibrated against the 32-point $E(7)$ configuration ($0$ convex 7-gons); $7.18 \times 10^6$ multi-core evaluations at $n = 33$ reached a minimum of $1$ convex 7-gon (`0` counterexamples).
- **Erdős #151, #629, #902 (`erdos151_sa_hunter.py`, `erdos629_milp_hunter.py`, `erdos629_u11_orbits.py`, `erdos902_paley_surgery.py`, `wave7_902_963_151.py`):**
  - **#151:** Exact Bron–Kerbosch + branch-and-bound SA tested Ramsey thresholds at $n = 14$ ($H=5$: best $\tau = 9$, target $\ge 10$) and $n = 18$ ($H=6$: best $\tau = 11$, target $\ge 13$).
  - **#629 ($n(4) < 40$):** Multi-core OR-Tools CP-SAT with $a_0 = 1$ symmetry breaking scanned $u \in \{11, 12, 13\}$ (`best_lb = 34, 34, 30`; no $< 40$ solution found).
  - **#902 ($S_4$ Tournaments):** ~128M Iterated Local Search + greedy-polish steps around `Paley(67)-{66}` confirmed local minimum `330` without improvement.
- **Erdős #167 (Tuza's Conjecture), #556 ($R(C_n; 3)$), #701 (Chvátal's Intersecting Families) (`erdos_graph_comb_hunter.py`):** Exact HiGHS MILP checks across 276 dense/Paley/$K_4$-blowup graphs for Tuza's conjecture (tightest ratio `2.0000`), circulant 3-colorings for $n \in \{5,7,9\}$ (#556), and 202 down-sets on $n \in \{7,8\}$ for Chvátal's conjecture (`0` counterexamples).
- **Erdős #307 (Prime Unit Fractions — `erdos307_hunter.py`):** Squarefree cross-product filtering ($\sum_{q \in Q} q \equiv 2 \pmod 4$ when $2 \notin Q$) across 4,002 odd-prime subsets; closest ratio `0.650584`.
- **Erdős #742 (Murty–Simon Diameter-2 Critical Graphs — `erdos742_murty_simon.py`):** Simulated annealing and edge-criticality verification on small orders.
- **Erdős #967 (`erdos967_hunter.py`) & #1052 (Unitary Perfect Numbers — `erdos1052_unitary_perfect.py`):** Bounded numerical/number-theoretic scans confirming absence of small solutions in tested regimes.
