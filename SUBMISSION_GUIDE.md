# Official Submission Tracker & Ready-to-Post Drafts

Repository: `https://github.com/keremakir/erdos-hunter`

## Upstream Status Tracker

| Target | Problem | Status | Link / Artifact |
| :--- | :--- | :--- | :--- |
| `google-deepmind/formal-conjectures` | **Erdős #835** ($k=10, 12$; $3 \le k \le 15$) | **APPROVED** (PR #8338, CLA passed) | https://github.com/google-deepmind/formal-conjectures/pull/8338 |
| `google-deepmind/formal-conjectures` | **Erdős #848** ($N \le 307$ universal Lean 4) | **OPEN** (PR #9125, CLA passed) | https://github.com/google-deepmind/formal-conjectures/pull/9125 |
| arXiv (`math.CO`) | **Erdős #128** ($c \le 263/10000$, world record) | Draft ready | [papers/erdos128_worldrecord.tex](papers/erdos128_worldrecord.tex) |
| arXiv (`math.CO`) | **Erdős #1186** ($\delta_3 \ge 4356531283/83886080000$, world record) | Draft ready | [papers/erdos1186_worldrecord.tex](papers/erdos1186_worldrecord.tex) |

---

## 1. arXiv Submission Checklist (#128 & #1186)
Before uploading `papers/erdos128_worldrecord.tex` or `papers/erdos1186_worldrecord.tex` to arXiv (`math.CO`):
1. Replace `[Author Name]` and `[author@email.com]` with your real name and contact email.
2. Compile locally with `pdflatex` to verify layout and citations.
3. Attach or link the exact commit hash / Zenodo DOI of this repository.
4. After arXiv assigns an ID, share the preprint link and summary on the relevant community threads (`erdosproblems.com` / `teorth/erdosproblems` wiki).

---

## 2. Comment Draft for `erdosproblems.com/835`

> **Closing $k = 10$ and $k = 12$ (extending the known range to $3 \le k \le 15$; new smallest open case $k = 16$)**
>
> Combining Ma and Tang's composite theorem ($\chi(J(2k,k)) > k+1$ whenever $k+1$ is composite, covering $k \in \{11, 13, 14, 15\}$) with the Johnson bound equality conditions settles the two remaining prime-successor cases below $16$:
>
> 1. **$k = 10$ ($p = 11$):** $\chi(J(20,10)) = 11$ forces $\alpha(J(20,10)) \ge \binom{20}{10}/11 = 16796 = \text{johnsonBound}(20, 4, 10)$, requiring a Steiner system $S(9, 10, 20)$. Five successive derivations yield an $S(4, 5, 15)$, ruled out by **Mendelsohn & Hung (1972)**.
> 2. **$k = 12$ ($p = 13$):** $\chi(J(24,12)) = 13$ forces $\alpha(J(24,12)) \ge \binom{24}{12}/13 = 208012 = \text{johnsonBound}(24, 4, 12)$, requiring an $S(11, 12, 24)$. Seven successive derivations yield an $S(4, 5, 17)$, ruled out by **Östergård & Pottonen (2008)**.
>
> Formalized in Lean 4.36.0 (zero `sorry`, CI-verified): `https://github.com/keremakir/erdos-hunter` (and `google-deepmind/formal-conjectures` PR #8338).

---

## 3. Comment Draft for `erdosproblems.com/552`

> **Lean 4 kernel-verified $C_4$-free witnesses in $ER(7)$ and $ER(8)$ ($n = 39 \dots 64$) & spectral obstruction in prime-power gaps**
>
> 1. **Explicit MILP witnesses verified in Lean 4.36.0 (`zero sorry`):** Induced subgraphs of $ER(7)$ and $ER(8)$ establish $R(C_4, S_{39}) \ge 46$ and $11$ exact values ($n \in \{45, 47, 55, 57 \dots 64\}$) matching the double-counting + parity upper bound. Formally verified in `lean_proofs/Erdos552Proofs.lean`.
> 2. **Spectral obstruction for $ER(q)$ vertex-deletion constructions:** The Expander Mixing Lemma blocks induced subgraphs of $ER(q_2)$ from achieving $\delta(G[S]) \ge \sqrt{n} - c$ in the middle of prime-power gaps $(q_1, q_2)$ once $q_2 - q_1 \ge 4$ (starting at $(19, 23)$, $n \approx 441$).
>
> Code, JSON witnesses, and CI-verified Lean 4 proofs: `https://github.com/keremakir/erdos-hunter`
