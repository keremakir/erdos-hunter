# Erdős-Hunter: Machine-Verified Bounds, Lean 4 Formalizations & Exact Rational Certificates

[![Formal & Exact Verification CI](https://github.com/keremakir/erdos-hunter/actions/workflows/ci.yml/badge.svg)](https://github.com/keremakir/erdos-hunter/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24845733.svg)](https://doi.org/10.5281/zenodo.24845733)
[![License: CC0-1.0](https://img.shields.io/badge/License-CC0_1.0-lightgrey.svg)](LICENSE)

Computational and formal mathematics repository combining **flag algebra semidefinite relaxations**, **exact rational `LDL^T` and arbitrary-precision integer Cholesky–Gershgorin dual certification**, **MILP combinatorial witness search**, **Lean 4.36.0 + Mathlib v4.36.0 kernel verification** (with `google-deepmind/formal-conjectures` statement bridges), and **standalone verification scripts** for open Erdős problems (`erdosproblems.com`).

> **Verification Standard:** Every Lean 4 module in `lean_proofs/` is checked in CI by [`scripts/check_lean_integrity.py`](scripts/check_lean_integrity.py) and `lake build` with **0 `sorry`**, **0 `admit`**, **0 `axiom`**, **0 `native_decide`**, **no monolith `import Mathlib`**, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`. Every SDP bound is certified using exact rational or arbitrary-precision integer arithmetic without floating-point rounding trust.

---

## Summary of Verified Results

| Problem | Prize | Result | Verification Method | Key Files & Preprints |
| :--- | :---: | :--- | :--- | :--- |
| **Erdős #128** *(Sparse Half Conjecture)* | \$250 | **Unconditional upper bound `263/10000 = 0.026300`** at $N=8$ (410 triangle-free graphs, 43 PSD blocks, 431 $\Delta(G)\le 1/2$ localizers, 2-root/3-root AM–GM shrink/pad and independent-boosted rules), improving upon Razborov (2022) (`27/1024 = 0.0263671875`). *(Preprint DOI: [10.5281/zenodo.24845733](https://doi.org/10.5281/zenodo.24845733); $N=7$ bound: `289/10000 = 0.0289`.)* | **Exact Rational Certificate + Standalone Audit (CI-verified)** (`fractions.Fraction` `LDL^T`: 43/43 PD, 410/410 graphs $\max_g S_{\text{exact}}[g] = -184451/25000000000 < 0$) | [`papers/erdos128_upper_bound.tex`](papers/erdos128_upper_bound.tex), [`problems/erdos_128/`](problems/erdos_128/) |
| **Erdős #1186** *(Monochromatic 3-AP Density $\delta_3$)* | \$100 | **Unconditional lower bound `4356531283/83886080000 ≈ 0.05193390`** ($m=1024$), improving upon Parrilo–Robertson–Saracino (2008) (`1675/32768 ≈ 0.05111694`) by `+0.00081696`. Also certified at $m=512$ (`0.05175256`) and $m=256$ (`0.05139640`). | **Exact Integer Cholesky–Gershgorin + `Fraction` `LDL^T` + CI Audit** (4/4 checks pass) | [`papers/erdos1186_lower_bound.tex`](papers/erdos1186_lower_bound.tex), [`problems/erdos_1186/`](problems/erdos_1186/) |
| **Erdős #23** *(Max-Cut / Bipartization of Triangle-Free Graphs)* | — | **Unconditional upper bound `19/400 = 0.0475` (`1/21.05`)** via $N=7$ flag algebras with 35 1-neighborhood and 91 2-neighborhood cut localizers (improving upon Erdős–Faudree–Pach–Spencer `1/18 ≈ 0.05556`; numerical SDP value `0.047225`). | **Exact Rational Certificate** (`fractions.Fraction` `LDL^T`: 18/18 PD, 107/107 graphs $\max_g S_{\text{exact}}[g] = -3.256\times 10^{-4} < 0$) | [`problems/erdos_23/`](problems/erdos_23/) |
| **Erdős #848** *(Non-Squarefree $ab+1$ Sets)* | — | **Universal Lean 4.36.0 proof for all $0 \le N \le 307$** via dual $K$-coloring clique-cover certificates; exact MILP $K$-colorings verified up to $N \le 1007$ and exact Bron–Kerbosch max-clique up to $N \le 2500$; identifies mixed extremal tie $\{32, 43, 57\}$ alongside $\bmod 25$ classes for $58 \le N \le 82$. *(Upstream PR [#9125](https://github.com/google-deepmind/formal-conjectures/pull/9125) — **Approved**, awaiting merge)* | **Lean 4 Kernel Proof ($N \le 307$, CI-verified)** + Exact MILP/Clique ($N \le 2500$) | [`lean_proofs/Erdos848Proofs.lean`](lean_proofs/Erdos848Proofs.lean), [`problems/erdos_848/`](problems/erdos_848/) |
| **Erdős #835** *(Johnson Graph $\chi(J(2k,k))$)* | — | Settles **$k=10$** (5-fold derivation $\to S(4,5,15)$, Mendelsohn–Hung 1972) and **$k=12$** (7-fold derivation $\to S(4,5,17)$, Östergård–Pottonen 2008), extending the resolved range to **$3 \le k \le 15$** (smallest open case: $k=16$). *(Upstream PR [#8338](https://github.com/google-deepmind/formal-conjectures/pull/8338) — **Approved**, awaiting merge)* | **Lean 4 Kernel Proof (CI-verified)** + Literature Steiner Nonexistence | [`lean_proofs/Erdos835Proofs.lean`](lean_proofs/Erdos835Proofs.lean) |
| **Erdős #552** *(Ramsey $R(C_4, S_n)$)* | \$100 | **11 exact values** verified via explicit $C_4$-free induced subgraphs of $ER(7)$ and $ER(8)$ ($n \in \{45, 47, 55, 57..64\}$), lower bound $R(C_4, S_{39}) \ge 46$, and an Expander Mixing Lemma obstruction for $ER(q)$ vertex-deletion constructions in prime-power gaps ($n \ge 441$). | **Lean 4 Kernel Proof (CI-verified)** + Standalone Python Audit | [`lean_proofs/Erdos552Proofs.lean`](lean_proofs/Erdos552Proofs.lean), [`problems/erdos_552/`](problems/erdos_552/) |
| **Bounded Computational Searches** *(Erdős #7, #19, #64, #107, #151, #167, #307, #556, #629, #701, #742, #902, #967, #1052)* | Various | Exhaustive SAT/CP-SAT, MILP, branch-and-bound, and local-search investigations across additional open problems (no counterexamples found within tested ranges; exact finite bounds recorded in `experiments/` and `docs/COMPUTATIONAL_NOTES.md`). | Bounded Computational Search | [`docs/COMPUTATIONAL_NOTES.md`](docs/COMPUTATIONAL_NOTES.md), [`experiments/`](experiments/) |

---

## Repository Layout

```text
erdos-hunter/
├── lean_proofs/      # Formal Lean 4.36.0 + Mathlib proofs (Erdos552, 835, 848, MathlibBridges)
├── problems/         # Per-problem solvers, exact certificates, and standalone audit scripts
│   ├── erdos_128/    # #128 Sparse Half upper bound (N=8 flag algebra, exact cert, audit)
│   ├── erdos_1186/   # #1186 Monochromatic 3-AP density lower bound (m=256, 512, 1024 certs)
│   ├── erdos_23/     # #23 Max-Cut in triangle-free graphs (N=7 flag algebra & rational cert)
│   ├── erdos_552/    # #552 Ramsey R(C4, Sn) MILP witnesses & Lean generator
│   └── erdos_848/    # #848 Non-squarefree ab+1 prefix certificates & Lean generator
├── papers/           # Preprint LaTeX manuscripts (#128, #1186)
├── scripts/          # Repository-wide checks (independent_audit.py, check_lean_integrity.py)
├── experiments/      # Bounded computational searches on additional Erdős problems
├── automation/       # Overnight & distributed search runners (#64, #107, #151, #629, #902) and JSON logs
└── docs/             # Computational notes and submission tracking
```

---

## Lean 4.36.0 + Mathlib Formalization Status

| Module / Target | Status | Lean 4 File | Mathlib / `formal-conjectures` Bridge | Upstream PR |
| :--- | :---: | :--- | :--- | :---: |
| **Erdős #848 (`∀ N ≤ 307`, universal `Erdos848For N`)** | Proved | [`lean_proofs/Erdos848Proofs.lean`](lean_proofs/Erdos848Proofs.lean) | `Finset ℕ` & `Squarefree` bridge in [`MathlibBridges.lean`](lean_proofs/MathlibBridges.lean) | [#9125](https://github.com/google-deepmind/formal-conjectures/pull/9125) |
| **Erdős #835 (`3 ≤ k ≤ 15` & composite `k+1 ≤ 101`)** | Proved | [`lean_proofs/Erdos835Proofs.lean`](lean_proofs/Erdos835Proofs.lean) | `fcJohnsonBound` + `Nat.choose` bridge in [`MathlibBridges.lean`](lean_proofs/MathlibBridges.lean) | [#8338](https://github.com/google-deepmind/formal-conjectures/pull/8338) |
| **Erdős #552 (11 exact $R(C_4, S_n)$ values + $n=39$)** | Proved | [`lean_proofs/Erdos552Proofs.lean`](lean_proofs/Erdos552Proofs.lean) | Mathlib `SimpleGraph (Fin N)` witness bridge in [`MathlibBridges.lean`](lean_proofs/MathlibBridges.lean) | — |
| **Erdős #848 (`308 ≤ N < N_0` finite gap to Sawhney's bound)** | Open | — | Exact MILP/Clique verified up to $N \le 2500$ | — |
| **Erdős #835 ($k = 16$ and larger prime $k+1$)** | Open | — | Next open case: $J(32, 16)$ | — |

---

## Reproducibility & Standalone Verification

### 1. Lean 4.36.0 + Mathlib v4.36.0 Kernel Verification

Pinned via [`lean-toolchain`](lean-toolchain) and [`lakefile.toml`](lakefile.toml), and verified on every push in [GitHub Actions CI](.github/workflows/ci.yml):

```bash
python3 scripts/check_lean_integrity.py
lake exe cache get && lake build
```

Or check each module directly inside the pinned Lake environment (`exit code 0`, no `sorryAx`, no `Lean.ofReduceBool`):

```bash
lake env lean lean_proofs/Erdos835Proofs.lean
lake env lean lean_proofs/Erdos552Proofs.lean
lake env lean lean_proofs/Erdos848Proofs.lean
lake env lean lean_proofs/MathlibBridges.lean
```

### 2. Standalone Exact Rational & Integer Audits (No SDP Solver Required)

```bash
pip install numpy
python scripts/independent_audit.py                # Standalone audit for #552, #835, #128 (N=7), #23
python problems/erdos_128/audit_128_N8.py          # Exact rational N=8 audit for #128
python problems/erdos_1186/audit_1186.py           # Exact integer Cholesky-Gershgorin audit for #1186
```

### 3. Recomputing SDP Certificates from Scratch

```bash
pip install -r requirements.txt
cd problems/erdos_128
python flag_algebra_128_N8.py
python flag_algebra_128_N8_refine.py
python verify_rational_cert_128_N8.py
python audit_128_N8.py
cd ../erdos_23
python erdos23_flag_algebra_N7.py
```

---

## License & Disclosure

- Dedicated to the public domain under [CC0 1.0 Universal](LICENSE). Citation metadata is provided in [`CITATION.cff`](CITATION.cff).
- Environment secrets (`.env`), external PDFs (`*.pdf`), scratch logs, and large regenerable solver caches are excluded via [`.gitignore`](.gitignore); only the standalone certificates needed for exact CI verification are tracked.
- *AI Usage Disclosure:* Exploration scripts, literature triage, LaTeX drafting, and Lean 4 proof scaffolding were assisted by AI tools; every formal theorem and certified bound is independently verified by the Lean 4 kernel or exact rational/integer arithmetic.
