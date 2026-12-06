# Submission Tracker & Comment Drafts

Repository: `https://github.com/keremakir/erdos-hunter`

## Upstream Status

| Target | Problem | Status | Link / Source |
| :--- | :--- | :--- | :--- |
| `google-deepmind/formal-conjectures` | **Erdős #835** ($k=10, 12$; $3 \le k \le 15$) | **Approved** (`bocowgill`, PR #8338, CLA signed; awaiting maintainer merge) | https://github.com/google-deepmind/formal-conjectures/pull/8338 |
| `google-deepmind/formal-conjectures` | **Erdős #848** ($N \le 307$ universal Lean 4) | **Approved** (`bocowgill`, PR #9125, CLA signed; awaiting maintainer merge) | https://github.com/google-deepmind/formal-conjectures/pull/9125 |
| Zenodo (Preprint + DOI) | **Erdős #128** ($c \le 263/10000$) | Preprint v2 published (DOI `10.5281/zenodo.24845733`, concept `10.5281/zenodo.24789623`); canonical verification bundle ready (`docs/zenodo_erdos128_bundle.zip`) | [`papers/erdos128_upper_bound.tex`](../papers/erdos128_upper_bound.tex) |
| Zenodo (Preprint + DOI) | **Erdős #1186** ($\delta_3 \ge 4356531283/83886080000$) | Manuscript & verification bundle ready (`docs/zenodo_erdos1186_bundle.zip`); Zenodo upload pending | [`papers/erdos1186_lower_bound.tex`](../papers/erdos1186_lower_bound.tex) |
| `erdosproblems.com` | **#128, #1186, #23, #835, #552, #848** | Ready-to-post comment drafts prepared below & in [`erdos128_submission_post.md`](erdos128_submission_post.md) | `https://www.erdosproblems.com/` |

---

## 1. Zenodo Packaging Notes (#128 & #1186)
Primary preprint archival venue: **Zenodo** (immediate citable DOI, CC0-1.0). Author: **Kerem Şakir** (ORCID `0009-0005-5700-1770`, `keremakir1@gmail.com`).
1. **Erdős #128:** Already published at DOI [`10.5281/zenodo.24845733`](https://doi.org/10.5281/zenodo.24845733). An updated canonical bundle (`docs/zenodo_erdos128_bundle.zip`, using `audit_128_N8.py` and `erdos128_N8_cert.json`) is ready if a v3 sync is desired.
2. **Erdős #1186:** Upload the compiled PDF (`papers/erdos1186_lower_bound.tex`) together with `docs/zenodo_erdos1186_bundle.zip` (`main.tex` + `anc/` containing `audit_1186.py`, `erdos1186_m512_cert.json`, `erdos1186_m512_exact_cert.npz`, `erdos1186_m1024_cert.json`, `erdos1186_m1024_exact_cert.npz`, `README_VERIFY.txt`) to Zenodo under CC0-1.0 to mint a permanent DOI.
3. Share the verified summaries (with Zenodo DOI + GitHub link) on `erdosproblems.com`.

---

## 2. Comment Draft for `erdosproblems.com/1186`

> **Improved unconditional lower bound: $\delta_3 \ge \frac{4356531283}{83886080000} \approx 0.05193390$ (improving Parrilo–Robertson–Saracino 2008)**
>
> Using higher-resolution semidefinite relaxations of the Parrilo–Robertson–Saracino (2008) continuous 3-AP density functional and exact arbitrary-precision integer Cholesky–Gershgorin certification, we obtain certified unconditional lower bounds improving upon $1675/32768 \approx 0.05111694$:
> - $m = 256$ (exact `Fraction` $LDL^\top$): $\delta_3 \ge \frac{2694651459}{52428800000} \approx 0.05139640$ ($+0.00027945$),
> - $m = 512$ (exact integer Cholesky–Gershgorin): $\delta_3 \ge \frac{2170659883}{41943040000} \approx 0.05175256$ ($+0.00063562$),
> - $m = 1024$ (exact integer Cholesky–Gershgorin): **$\delta_3 \ge \frac{4356531283}{83886080000} \approx 0.05193390$** ($+0.00081696$).
>
> Standalone zero-float verification (`python problems/erdos_1186/audit_1186.py`, CI-verified, no SDP solver required) and manuscript: `https://github.com/keremakir/erdos-hunter`.
> *(AI assistance disclosure: exploration scripts and LaTeX drafting were assisted by AI tools; all kernel identities and exact integer certificates are deterministically machine-verified.)*

---

## 3. Comment Draft for `erdosproblems.com/23`

> **Exact rational $N = 7$ flag algebra upper bound: $c \le \frac{19}{400} = 0.0475$ ($1/21.05$)**
>
> Using $N = 7$ flag algebras over triangle-free graphs ($107$ basis graphs, $18$ PSD blocks) with $35$ $1$-neighborhood and $91$ $2$-neighborhood bipartization cut localizers, we obtain a numerical SDP optimum of $0.047225$ and certify the unconditional upper bound
> $$c \le \frac{19}{400} = 0.0475 \quad \left(\approx \frac{1}{21.05}\right),$$
> improving upon Erdős–Faudree–Pach–Spencer's $1/18 \approx 0.05556$. All $18/18$ PSD blocks pass exact `fractions.Fraction` $LDL^\top$ and all $107/107$ basis graph slacks are strictly negative ($\max_g S_{\text{exact}}[g] = -3.256 \times 10^{-4} < 0$).
>
> Standalone certificate and CI-verified audit (`python scripts/independent_audit.py`): `https://github.com/keremakir/erdos-hunter`.
> *(AI assistance disclosure: exploration scripts were assisted by AI tools; the rational dual certificate is independently verified in exact arithmetic.)*

---

## 4. Comment Draft for `erdosproblems.com/848`

> **Lean 4.36.0 universal proof for all $0 \le N \le 307$, exact MILP/clique verification up to $N \le 2500$, and mixed extremal tie $\{32, 43, 57\}$**
>
> 1. **Kernel-verified Lean 4 proof ($0 \le N \le 307$):** Using explicit $K$-colorings of the conflict graph at the 12 step endpoints $N_K = 7 + 25K$ ($1 \le K \le 12$), we formalized `Erdos848For N` for all $N \le 307$ in Lean 4.36.0 (`0 sorry`, `0 native_decide`, standard axioms only; `google-deepmind/formal-conjectures` PR #9125, reviewed & approved).
> 2. **Mixed extremal tie ($58 \le N \le 82$):** The 3-element set $\{32, 43, 57\}$ achieves the same extremal size as the pure $\equiv 7$ or $18 \pmod{25}$ classes without lying in a single residue class $\bmod 25$.
> 3. **Exact finite verification:** Exact MILP $K$-colorings confirm the bound for all $N \le 1007$ and exact Bron–Kerbosch max-clique computations confirm it up to $N \le 2500$.
>
> Code, certificates, and Lean 4 proof: `https://github.com/keremakir/erdos-hunter`.

---

## 5. Comment Draft for `erdosproblems.com/835`

> **Closing $k = 10$ and $k = 12$ (extending the resolved range to $3 \le k \le 15$; smallest open case $k = 16$)**
>
> Combining Ma and Tang's composite theorem ($\chi(J(2k,k)) > k+1$ whenever $k+1$ is composite, covering $k \in \{11, 13, 14, 15\}$) with the Johnson bound equality conditions settles the two remaining prime-successor cases below $16$:
>
> 1. **$k = 10$ ($p = 11$):** $\chi(J(20,10)) = 11$ forces $\alpha(J(20,10)) \ge \binom{20}{10}/11 = 16796 = \text{johnsonBound}(20, 4, 10)$, requiring a Steiner system $S(9, 10, 20)$. Five successive derivations yield an $S(4, 5, 15)$, ruled out by **Mendelsohn & Hung (1972)**.
> 2. **$k = 12$ ($p = 13$):** $\chi(J(24,12)) = 13$ forces $\alpha(J(24,12)) \ge \binom{24}{12}/13 = 208012 = \text{johnsonBound}(24, 4, 12)$, requiring an $S(11, 12, 24)$. Seven successive derivations yield an $S(4, 5, 17)$, ruled out by **Östergård & Pottonen (2008)**.
>
> Formalized in Lean 4.36.0 (`0 sorry`, CI-verified): `https://github.com/keremakir/erdos-hunter` (and `google-deepmind/formal-conjectures` PR #8338).

---

## 6. Comment Draft for `erdosproblems.com/552`

> **Lean 4 kernel-verified $C_4$-free witnesses in $ER(7)$ and $ER(8)$ ($n = 39 \dots 64$) & spectral obstruction in prime-power gaps**
>
> 1. **Explicit MILP witnesses verified in Lean 4.36.0 (`0 sorry`):** Induced subgraphs of $ER(7)$ and $ER(8)$ establish $R(C_4, S_{39}) \ge 46$ and $11$ exact values ($n \in \{45, 47, 55, 57 \dots 64\}$) matching the double-counting + parity upper bound. Formally verified in `lean_proofs/Erdos552Proofs.lean`.
> 2. **Spectral obstruction for $ER(q)$ vertex-deletion constructions:** The Expander Mixing Lemma prevents induced subgraphs of $ER(q_2)$ from achieving $\delta(G[S]) \ge \sqrt{n} - c$ in the interior of prime-power gaps $(q_1, q_2)$ once $q_2 - q_1 \ge 4$ (starting at $(19, 23)$, $n \approx 441$).
>
> Code, JSON witnesses, and CI-verified Lean 4 proofs: `https://github.com/keremakir/erdos-hunter`
