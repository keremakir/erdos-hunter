# Erdős Problem #128 — Submission Summary (`erdosproblems.com/128` & arXiv)

## 1. Ready-to-Post `erdosproblems.com/128` Comment

**Improved unconditional upper bound: $c \le \frac{263}{10000} = 0.0263 < \frac{27}{1024} = 0.0263671875$ (Razborov 2022)**

We obtain an improved unconditional upper bound for the Sparse Half Conjecture (Erdős #128): every triangle-free graph $G$ on $n$ vertices contains a subset $S$ of size $\lfloor n/2 \rfloor$ spanning at most
$$\frac{263}{10000}\,n^2 + o(n^2) = 0.0263\,n^2 + o(n^2)$$
edges, improving upon Razborov's (2022) bound of $\frac{27}{1024} = 0.0263671875$.

**Main ingredients:**
1. **$N = 8$ Flag Algebras** ($410$ triangle-free graphs, $43$ PSD blocks with $r \le 65$, $431$ exact $\Delta(G) \le 1/2$ localizers).
2. **Localized 2-root & 3-root sparse-half inequalities:**
   - 2-root excluded-neighborhood padding (`R1`, $S_{v,\bar{u}}$) and independent-boosted padding (`R2`, $p_A = 1$, $p_B = \frac{2(1/2-\alpha)}{1-\alpha+\beta}$, $p_C = \frac{1/2-\alpha}{1-\alpha+\beta}$) localized across all $25$ canonical $2$-rooted $4$-vertex triangle-free flags.
   - 2-localized weighted non-neighborhood padding $\psi_v^{(\alpha)}(w) = \alpha d(v) - d_{N(v)}(w)$ ($\alpha \in \{1, 3/2, 3\}$), satisfying $0 \le p(w) \le 1$ under $\Delta(G) \le 1/2$.
   - **AM–GM Shrink/Pad inequality** (`T1/T2`, `X1/X2`, `U3_T1/U3_T2`) combining $\mu \le 1/2$ (padding) and $\mu > 1/2$ (shrinking) in a single degree-2 polynomial in $\mu$, overcoming the Clebsch blowup obstruction ($0.023711 < 27/1024$).
3. **Exact Rational Dual Certificate:**
   - All $43$ dual PSD blocks are verified strictly positive definite in pure Python `fractions.Fraction` $LDL^\top$ arithmetic ($\min \text{pivot} = 1.20 \times 10^{-6} > 0$).
   - All $410/410$ basis graph dual slacks are strictly negative in exact rational arithmetic, with worst-case slack $-\frac{184451}{25000000000} \approx -7.378 \times 10^{-6} < 0$.

**Reproducibility & Standalone Verification (~15 seconds, no SDP solver required):**
- **Zenodo Preprint & DOI:** `https://doi.org/10.5281/zenodo.24845733`
- **Repository & CI-Verified Code:** `https://github.com/keremakir/erdos-hunter`
```bash
git clone https://github.com/keremakir/erdos-hunter && cd erdos-hunter
python problems/erdos_128/audit_128_N8.py
```
The standalone script `problems/erdos_128/audit_128_N8.py` imports no solver or project modules and independently checks: (1) OEIS A006785 enumeration and 410-to-410 basis bijection, (2) direct $8! = 40{,}320$ permutation verification of every active rule (max discrepancy $2.08 \times 10^{-17}$), (3) exact graphon evaluations on $C_5[t]$, $P[t]$, $K_{2,2} \sqcup 2K_1$, and unbalanced random bipartite $G_{0.65}(0.4, 0.6)$, and (4) exact `fractions.Fraction` $LDL^\top$ and 410/410 slack verification.

*Disclosure: Computational exploration, SDP formulation, and drafting were assisted by AI tools; all mathematical inequalities and the exact rational dual certificate are independently verified using exact arithmetic.*

---

## 2. Manuscript Source
LaTeX manuscript (`math.CO`): [`papers/erdos128_upper_bound.tex`](../papers/erdos128_upper_bound.tex)
