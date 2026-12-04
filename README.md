# Erdős-Hunter: Machine-Verified World Records, Zero-Sorry Lean 4 Proofs & Exact Rational Certificates

[![Formal & Zero-Float Verification CI](https://github.com/keremakir/erdos-hunter/actions/workflows/ci.yml/badge.svg)](https://github.com/keremakir/erdos-hunter/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24789624.svg)](https://doi.org/10.5281/zenodo.24789624)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Automated mathematical research pipeline combining **Razborov Flag Algebras (SDP)**, **exact rational `LDL^T` & big-integer Cholesky–Gershgorin dual certification (zero floating-point error)**, **HiGHS MILP combinatorial witness search**, **Lean 4.36.0 + Mathlib v4.36.0 kernel verification** (with exact `google-deepmind/formal-conjectures` bridges), and **independent zero-import auditing** across open Erdős problems (`erdosproblems.com` / `google-deepmind/formal-conjectures`).

> **Formal Verification Standard:** Every Lean 4 module in `lean_proofs/` is checked in CI by [`scripts/check_lean_integrity.py`](scripts/check_lean_integrity.py) and `lake build` with **0 `sorry`**, **0 `admit`**, **0 `axiom`**, **0 `native_decide`**, **no monolith `import Mathlib`**, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## Verified Results Summary

| Problem | Prize | Result | Verification Level | Key Files & Drafts |
| :--- | :---: | :--- | :--- | :--- |
| **Erdős #128** *(Sparse Half Conjecture)* | \$250 | **WORLD RECORD — 100% Unconditional upper bound `263/10000 = 0.026300`** at $N=8$ (410 triangle-free graphs, 43 PSD blocks, 431 $\Delta(G)\le 1/2$ localizers, 2-root/3-root AM-GM shrink/pad & independent-boosted rules), **strictly beating Alexander Razborov's (2022) `27/1024 = 0.0263671875`**. *(Preprint DOI: [10.5281/zenodo.24789624](https://doi.org/10.5281/zenodo.24789624); prior $N=7$ milestone: `289/10000 = 0.0289`.)* | **Zero-Float Exact Rational Certificate + Zero-Import Referee Audit (CI-verified)** (`fractions.Fraction` `LDL^T`: 43/43 PD, 410/410 graphs $\max_g S_{\text{exact}}[g] = -184451/25000000000 < 0$) | [`papers/erdos128_worldrecord.tex`](papers/erdos128_worldrecord.tex), [`problems/erdos_128/`](problems/erdos_128/) |
| **Erdős #1186** *(Monochromatic 3-AP Density $\delta_3$)* | \$100 | **WORLD RECORD — 100% Unconditional lower bound `4356531283/83886080000 = 0.05193390`** ($m=1024$), **shattering the 18-year Parrilo–Robertson–Saracino (2008) record `1675/32768 = 0.05111694`** by `+0.00081696`. Also certified at $m=512$ (`0.05175256`) and $m=256$ (`0.05139640`). | **Zero-Float Exact Integer Cholesky–Gershgorin + `Fraction` `LDL^T` + CI Zero-Import Audit** (4/4 checks pass) | [`papers/erdos1186_worldrecord.tex`](papers/erdos1186_worldrecord.tex), [`problems/erdos_1186/`](problems/erdos_1186/) |
| **Erdős #23** *(Max-Cut / Bipartization of Triangle-Free Graphs)* | — | **100% Unconditional upper bound `19/400 = 0.0475` (`1/21.05`)** via $N=7$ Flag Algebras + 35 1-nbr & 91 2-nbr cut localizers (shattering Erdős–Faudree–Pach–Spencer `1/18 = 0.05556`). Optimal SDP bound: `0.047225` (`1/21.18`). | **Zero-Float Exact Rational Certificate** (`fractions.Fraction` `LDL^T`: 18/18 PD, 107/107 graphs $\max_g S_{\text{exact}}[g] = -3.256\times 10^{-4} < 0$) | [`problems/erdos_23/`](problems/erdos_23/) |
| **Erdős #848** *(Non-Squarefree $ab+1$ Sets)* | — | **Universal zero-`sorry` Lean 4.36.0 proof for ALL $0 \le N \le 307$** (all $2^{307}$ subsets) via dual $K$-coloring clique-cover certificates; exact MILP $K$-colorings verified up to $N \le 1007$ and exact Bron–Kerbosch max-clique up to $N \le 2500$; discovered mixed extremal tie $\{32, 43, 57\}$ breaking $\bmod 25$ purity for $58 \le N \le 82$. *(Upstream PR [#9125](https://github.com/google-deepmind/formal-conjectures/pull/9125))* | **Universal Zero-`sorry` Lean 4 Kernel Proof ($N \le 307$, CI-verified)** + Exact MILP/Clique ($N \le 2500$) | [`lean_proofs/Erdos848Proofs.lean`](lean_proofs/Erdos848Proofs.lean), [`problems/erdos_848/`](problems/erdos_848/) |
| **Erdős #835** *(Johnson Graph $\chi(J(2k,k))$)* | — | Closes **$k=10$** (5-fold derivation $\to S(4,5,15)$, Mendelsohn–Hung 1972) and **$k=12$** (7-fold derivation $\to S(4,5,17)$, Östergård–Pottonen 2008), extending closed frontier to **$3 \le k \le 15$** (new smallest open case: $k=16$). *(Upstream PR [#8338](https://github.com/google-deepmind/formal-conjectures/pull/8338) — **APPROVED**)* | **Zero-`sorry` Lean 4 Kernel Proof (CI-verified)** + Literature Steiner Obstructions | [`lean_proofs/Erdos835Proofs.lean`](lean_proofs/Erdos835Proofs.lean) |
| **Erdős #552** *(Ramsey $R(C_4, S_n)$)* | \$100 | **11 exact values** verified with explicit $C_4$-free induced subgraph witnesses in $ER(7)$ and $ER(8)$ ($n \in \{45, 47, 55, 57..64\}$) + $R(C_4, S_{39})=46$ witness + Expander Mixing Lemma spectral obstruction for $ER(q)$ deletions across prime-power gaps ($n \ge 441$). | **Zero-`sorry` Lean 4 Kernel Proof (CI-verified)** + Independent Python Audit | [`lean_proofs/Erdos552Proofs.lean`](lean_proofs/Erdos552Proofs.lean), [`problems/erdos_552/`](problems/erdos_552/) |
| **Computational / Negative Searches** *(Erdős #7, #19, #64, #167, #307, #556, #617, #701, #742, #967, #1052)* | Various | Exhaustive MILP, branch-and-bound, and SA counterexample searches across 11 additional open problems (zero counterexamples found; exact bounded obstructions documented in `experiments/`). | Experimental / Exact Bounded | [`docs/VERIFIED_BREAKTHROUGHS.md`](docs/VERIFIED_BREAKTHROUGHS.md), [`experiments/`](experiments/) |

---

## Repository Layout

```text
erdos-hunter/
├── lean_proofs/      # Formal Lean 4.36.0 + Mathlib proofs (Erdos552, 835, 848, MathlibBridges)
├── problems/         # Self-contained per-problem solvers, exact certificates, & referee auditors
│   ├── erdos_128/    # #128 Sparse Half world record (N=8 flag algebra, exact cert, referee audit)
│   ├── erdos_1186/   # #1186 Monochromatic 3-AP density world record (m=512, m=1024 exact certs)
│   ├── erdos_23/     # #23 Max-Cut triangle-free graphs (N=7 flag algebra & exact rational cert)
│   ├── erdos_552/    # #552 Ramsey R(C4, Sn) MILP witnesses & Lean generator
│   └── erdos_848/    # #848 Non-squarefree ab+1 prefix certificates & Lean generator
├── papers/           # LaTeX manuscripts for arXiv / Zenodo (#128, #1186)
├── scripts/          # Repo-wide verification (independent_audit.py, check_lean_integrity.py)
├── experiments/      # Negative & bounded computational searches on other open Erdős problems
└── docs/             # Detailed breakthrough notes & submission guide
```

---

## Lean 4.36.0 + Mathlib Formalization Roadmap

| Module / Target | Status | Lean 4 File | Mathlib / `formal-conjectures` Bridge | Upstream PR |
| :--- | :---: | :--- | :--- | :---: |
| **Erdős #848 (`∀ N ≤ 307`, universal `Erdos848For N`)** | ✅ Proved (Lean 4 + Mathlib) | [`lean_proofs/Erdos848Proofs.lean`](lean_proofs/Erdos848Proofs.lean) | Exact `Finset ℕ` & `Squarefree` bridge in [`MathlibBridges.lean`](lean_proofs/MathlibBridges.lean) | [#9125](https://github.com/google-deepmind/formal-conjectures/pull/9125) |
| **Erdős #835 (`3 ≤ k ≤ 15` & composite `k+1 ≤ 101`)** | ✅ Proved (Lean 4 + Mathlib) | [`lean_proofs/Erdos835Proofs.lean`](lean_proofs/Erdos835Proofs.lean) | Exact `fcJohnsonBound` + `Nat.choose` bridge in [`MathlibBridges.lean`](lean_proofs/MathlibBridges.lean) | [#8338](https://github.com/google-deepmind/formal-conjectures/pull/8338) |
| **Erdős #552 (11 exact $R(C_4, S_n)$ values + $n=39$)** | ✅ Proved (Lean 4 + Mathlib) | [`lean_proofs/Erdos552Proofs.lean`](lean_proofs/Erdos552Proofs.lean) | Mathlib `SimpleGraph (Fin N)` witness bridge in [`MathlibBridges.lean`](lean_proofs/MathlibBridges.lean) | — |
| **Erdős #848 (`308 ≤ N < N_0` gap to Sawhney asymptotic)** | ⏳ Open | — | Exact MILP/Clique certified up to $N \le 2500$ | — |
| **Erdős #835 ($k = 16$ and larger prime $k+1$)** | ⏳ Open | — | Next open case: $J(32, 16)$ | — |

---

## Independent Verification (One Command)

### 1. Formal Lean 4.36.0 + Mathlib v4.36.0 Kernel Verification (Zero `sorry`, Zero `native_decide`)

Pinned via [`lean-toolchain`](lean-toolchain) and [`lakefile.toml`](lakefile.toml), and verified automatically on every push in [GitHub Actions CI](.github/workflows/ci.yml):

```bash
python3 scripts/check_lean_integrity.py
lake exe cache get && lake build
```

Or audit each module directly inside the pinned Lake environment (`exit code 0`, zero `sorryAx`, zero `Lean.ofReduceBool`):

```bash
lake env lean lean_proofs/Erdos835Proofs.lean
lake env lean lean_proofs/Erdos552Proofs.lean
lake env lean lean_proofs/Erdos848Proofs.lean
lake env lean lean_proofs/MathlibBridges.lean
```

### 2. Python Zero-Import Independent Audits (CI-Verified)

```bash
pip install numpy
python scripts/independent_audit.py                        # Zero-import audit for #552, #835, #128 (N=7), #23
python problems/erdos_128/audit_128_N8_worldrecord.py      # Zero-float N=8 world-record audit for #128
python problems/erdos_1186/audit_1186_worldrecord.py       # Zero-float exact integer Cholesky-Gershgorin audit for #1186
```

### 3. Full Regeneration of Erdős #128 ($N=8$) & #23 Certificates from Scratch

```bash
pip install -r requirements.txt
cd problems/erdos_128
python flag_algebra_128_N8.py
python flag_algebra_128_N8_worldrecord.py
python verify_rational_cert_128_N8.py
python audit_128_N8_worldrecord.py
cd ../erdos_23
python erdos23_flag_algebra_N7.py
```

---

## Repository Hygiene & License

- Licensed under the [Apache License 2.0](LICENSE).
- API keys (`.env`), third-party paper PDFs (`*.pdf`), local scratch logs, and large regenerable solver caches (`*.npz`) are excluded via [`.gitignore`](.gitignore); only the standalone exact certificates required for zero-float CI auditing are tracked.
- All mathematical proofs and certificates use portable relative paths and are reproducible on a single consumer CPU with zero external API calls.
- *AI Usage Disclosure:* Exploration scripts, literature triage, LaTeX drafting, and Lean 4 drafting were assisted by AI tools; every formal theorem and computational bound is independently machine-checked by the Lean 4 kernel or exact rational/integer arithmetic.
