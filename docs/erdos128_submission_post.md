# Erdős Problem #128 — Submission Post (`erdosproblems.com/128` & arXiv)

## 1. Ready-to-Paste `erdosproblems.com/128` Comment

**Improved unconditional upper bound: $c \le \frac{263}{10000} = 0.0263 < \frac{27}{1024} = 0.0263671875$ (Razborov 2022)**

We have obtained an improved unconditional upper bound for the Sparse Half Conjecture (Erdős #128): every triangle-free graph $G$ on $n$ vertices contains a subset $S$ of size $\lfloor n/2 \rfloor$ with at most
$$\frac{263}{10000}\,n^2 + o(n^2) = 0.0263\,n^2 + o(n^2)$$
edges, strictly improving Alexander Razborov's (2022) record of $\frac{27}{1024} = 0.0263671875$.

**Key ingredients:**
1. **$N = 8$ Flag Algebras** ($410$ triangle-free graphs, $43$ PSD blocks with $r \le 65$, $431$ exact $\Delta(G) \le 1/2$ localizers).
2. **Localized 2-root & 3-root sparse-half rules:**
   - 2-root excluded-neighborhood padding (`R1`, $S_{v,\bar{u}}$) and independent-boosted padding (`R2`, $p_A = 1$, $p_B = \frac{2(1/2-\alpha)}{1-\alpha+\beta}$, $p_C = \frac{1/2-\alpha}{1-\alpha+\beta}$) localized across all $25$ canonical $2$-rooted $4$-vertex triangle-free flags.
   - 2-localized weighted non-neighborhood padding $\psi_v^{(\alpha)}(w) = \alpha d(v) - d_{N(v)}(w)$ ($\alpha \in \{1, 3/2, 3\}$), unconditionally satisfying $0 \le p(w) \le 1$ under $\Delta(G) \le 1/2$.
   - **Universal AM--GM Shrink/Pad inequality** (`T1/T2`, `X1/X2`, `U3_T1/U3_T2`) combining $\mu \le 1/2$ (pad) and $\mu > 1/2$ (shrink) in a single degree-2 polynomial in $\mu$, which breaks Razborov's Clebsch blowup barrier ($0.023711 < 27/1024$).
3. **Zero-Float Exact Rational Certificate:**
   - All $43$ dual PSD blocks are verified strictly positive definite in pure Python `fractions.Fraction` exact $LDL^\top$ ($\min \text{pivot} = 1.20 \times 10^{-6} > 0$).
   - All $410/410$ basis graph dual slacks are strictly negative in exact rational arithmetic, with worst-case slack $-\frac{184451}{25000000000} \approx -7.378 \times 10^{-6} < 0$.

**Reproducibility & Independent Zero-Import Audit (~15 seconds, no SDP solver required):**
- **Zenodo Preprint & Permanent DOI:** `https://doi.org/10.5281/zenodo.24789624`
- **Repository & CI-Verified Code:** `https://github.com/keremakir/erdos-hunter`
```bash
git clone https://github.com/keremakir/erdos-hunter && cd erdos-hunter
python audit_128_N8_worldrecord.py
```
The standalone script `audit_128_N8_worldrecord.py` imports zero project files and independently checks: (1) OEIS A006785 enumeration & 410-to-410 basis bijection, (2) raw $8! = 40{,}320$ permutation verification of every active rule (max error $2.08 \times 10^{-17}$), (3) exact zero-Monte-Carlo graphon evaluations on $C_5[t]$, $P[t]$, $K_{2,2} \sqcup 2K_1$, and unbalanced random bipartite $G_{0.65}(0.4, 0.6)$, and (4) full exact `fractions.Fraction` $LDL^\top$ and 410/410 slack verification.

*Disclosure: Computational exploration, SDP formulation, and drafting were assisted by AI tools; all mathematical inequalities and the exact rational dual certificate were independently verified with zero floating-point arithmetic.*

---

## 2. Manuscript Source
Full LaTeX manuscript (arXiv `math.CO` ready): [papers/erdos128_worldrecord.tex](https://github.com/keremakir/erdos-hunter/blob/main/papers/erdos128_worldrecord.tex)
