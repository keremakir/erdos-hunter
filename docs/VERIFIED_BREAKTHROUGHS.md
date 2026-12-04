# Erdős-Hunter Doğrulanmış 1. Dalga Bulguları (Kalıcı Arşiv)
Tarih: 2026-11-25

1. **Erdős #835:** Tüm bileşik $k+1$ durumları (Kummer $p$-adik elde teoremi), $k=10$ (Mendelsohn-Hung $S(4,5,15)$) ve $k=12$ (Östergård-Pottonen $S(4,5,17)$) kapatıldı. $3 \le k \le 15$ tamamen kapandı; yeni açık sınır $k=16$. Detay: `subagent_alpha/report.md`.
2. **Erdős #552 (\$100):** `ER(7)`/`ER(8)`/`ER(9)` üzerinde HiGHS MILP tanık avcısı (`erdos552_milp_hunter.py`, `erdos552_exact_values.json`) ile $n=38\dots 72$ aralığı tarandı; $R(C_4, S_{39})=46$ ile birlikte 11 kesin değer ($n \in \{45, 47, 55, 57..64\}$) bağımsız $C_4$-free + $\delta \ge N-n$ tanıklarıyla doğrulandı ve Expander Mixing Lemma spektral engeli kanıtlandı (`subagent_alpha/report.md`).
3. **Erdős #128 (\$250):** Metin ($\lceil n/2\rceil$, $C_5[2s+1]$ karşı-örnek) vs Lean ($\lfloor n/2\rfloor$) farkı netleştirildi; hem $C_5[2s]$ hem Petersen $P[t]$ tam $1/50=0.020000$ sınırına oturuyor, 0 karşı-örnek. Detay: `subagent_beta/report.md`.
   - **2. Dalga Kesin Rasyonel Sertifika (`verify_rational_cert_128.py` + `erdos128_exact_rational_cert.json`):** Yeni koşulsuz ağırlıklı tamamlama kuralı $\psi_v^{(\alpha)}(w) = \alpha d(v) - d_{N(v)}(w)$ ($\alpha \ge 1$) ile $N=7$ (107 üçgensiz graf, 18 PSD bloğu, 111 adet $\Delta(G)\le 1/2$ yerelleştirmesi) Flag Algebra SDP'sinde **%100 koşulsuz** $c^* = 0.028822$ (`optimal`) elde edildi. **`c = 289/10000 = 0.0289`** için **sıfır floating-point hatalı** (`fractions.Fraction` kesin LDLᵀ) dual sertifika üretilip doğrulandı (18/18 matris kesin pozitif tanımlı, 107/107 graf için $\max_g S_{\text{exact}}[g] = -8.143 \times 10^{-5} < 0$).
   - **8. Dalga DÜNYA REKORU (`N=8`, `verify_rational_cert_128_N8.py` + `audit_128_N8_worldrecord.py`):** 410 üçgensiz 8-köşeli graf, 43 PSD bloğu, 431 adet $\Delta(G)\le 1/2$ yerelleştirmesi ve 2-köklü/3-köklü AM-GM Shrink/Pad (`T1/T2`, `X1/X2`, `U3_T1/U3_T2`) + bağımsız-destekli `R1/R2` + 2-yerelleştirilmiş $\psi_v^{(\alpha)}$ kurallarıyla **`c = 263/10000 = 0.026300`** sıfır-float kesin rasyonel dual sertifikayla kanıtlandı — **Alexander Razborov'un (2022) `27/1024 = 0.0263671875` dünya rekorunu kesin olarak geçti!** Bağımsız sıfır-import hakem denetimi (`audit_128_N8_worldrecord.py`) 14.6 sn'de 4/4 testten geçti (OEIS A006785 410-410 birebir eşleme, ham $8!$ permütasyon hatası `0.000e+00`, sıfır-MC grafon denetimi, 43/43 `Fraction` LDLᵀ PD ve 410/410 $\max_g S_{\text{exact}}[g] = -184451/25000000000 < 0$).
4. **Erdős #64 (\$1.000) & #628:** #64 için 0.57s Markström kalibrasyonu tamamlandı (`pilot_erdos64.py`); #628 için 450+ 6-kritik çizgede 0 karşı-örnek (`subagent_beta/report.md`).
5. **Lean 4 PR Taslağı:** `835_PR_draft.lean` ($k=10, 12$ ve $3 \le k \le 15$ kapama teoremi, `google-deepmind/formal-conjectures` formatında hazır).
6. **Erdős #23 (Max-Cut / Bipartizasyon — 3. Dalga Kesin Rasyonel Sertifika):** `erdos23_flag_algebra_N7.py` + `erdos23_exact_rational_cert.json` ile $N=7$ 107 graf + 35 (1-nbr) + 91 (2-nbr) kesim lokalizasyonlarıyla **%100 koşulsuz** `c* = 0.047225` (`1/21.18`), ve **`c = 19/400 = 0.0475`** için sıfır-float kesin `Fraction` LDLᵀ dual sertifikası doğrulandı (18/18 PD, 107/107 graf $\max S = -3.256 \times 10^{-4} < 0$).
7. **Erdős #19 (\$500, EFL):** `erdos19_efl_hunter.py` ile $n=13..15$'te 902 maksimal lineer uzay tarandı (`PG(2,3)`, `STS(13)` mutasyonları dahil), 902/902 DSATUR ile $n$-renklendirildi (`0` karşı-örnek).
8. **Bağımsız Denetim:** `independent_audit.py` sıfır-import ile #552, #128, #835 ve #23'ü sıfır hatayla doğruladı.
9. **Resmi Lean 4.36.0 Sıfır-`sorry` İspatları (`lean_proofs/`):** `Erdos835Proofs.lean` ve `Erdos552Proofs.lean` (`generate_lean_552.py`) doğrudan Lean 4.36.0 çekirdeğinde `exit code 0` ve **sıfır `sorryAx`** (`#print axioms` onaylı) ile derlendi.

---

# Erdős-Hunter Wave 8 Bulguları (2026-12-03)

10. **Erdős #1186 (\$100 — Tek Renkli 3-AP Asimptotik Alt Sınırı $\delta_3$, DÜNYA REKORU KESİN SERTİFİKA):**
    - 18 yıllık **Parrilo–Robertson–Saracino (2008)** kesin rasyonel alt sınır rekoru $\delta_3 \ge \frac{1675}{32768} \approx 0.05111694$ üç farklı çözünürlükte **sıfır floating-point hatalı** bağımsız sertifikalarla kırıldı:
      - `m=256` (`erdos1186_worldrecord.py` + `erdos1186_worldrecord_cert.json`, kesin `Fraction` LDLᵀ, 128/128 + 128/128 pozitif pivot): $\delta_3 \ge \frac{2694651459}{52428800000} = 0.051396397762$ (`+0.00027945`).
      - `m=512` (`erdos1186_certify_worldrecord.py` + `erdos1186_m512_worldrecord_cert.json`, kesin büyük-tamsayı Cholesky + Gershgorin): $\delta_3 \ge \frac{2170659883}{41943040000} = 0.051752564502$ (`+0.00063562`).
      - **`m=1024`** (`erdos1186_m1024_worldrecord_cert.json` + `.npz`, kesin büyük-tamsayı Cholesky + Gershgorin): **$\delta_3 \ge \frac{4356531283}{83886080000} = 0.051933899915$** (**`+0.00081696` iyileştirme**).
    - Sıfır-import bağımsız hakem denetçisi (`audit_1186_worldrecord.py`) 4/4 testten %100 geçti.
11. **Erdős #307 (Barbeau Asal Birim Kesirleri — `erdos307_hunter.py`):** Kare-serbest çapraz eşleşme indirgemesi ($A = \Pi_Q$, $B = \Pi_P$, $P \cap Q = \emptyset$, $2 \notin Q \implies \sum_{q\in Q} q \equiv 2 \pmod 4$) ile 3.106 küçük küme + 896 mod-4 filtreli çift-boyutlu tek-asal kümesi tarandı; en yakın kare-serbest yaklaşım `ratio = 0.650584` (`Q=(3,5,7,13,17,19,23,31,37,41,43,47)`).
12. **Erdős #967 (`erdos967_hunter.py`):** `two_three_five` için $t \le 1.81 \times 10^7$ tarandı (en derin $|f(t)| = 1.26 \times 10^{-4}$ at $t = 371893.72$, kök yok); 3-smooth altkümelerde $\mathbb{T}^2$ üzerinde 1D sıfır eğrisi çıkmadı.
13. **Erdős #167 (Tuza), #556 ($R(C_n;3)$) & #701 (Chvátal) (`erdos_graph_comb_hunter.py`):**
    - **#167 (Tuza):** 276 çizge (`K_n`, `Paley(13/17)`, $K_4$ blowup'lar, yoğun $G(n,p)$ + lokal arama) kesin HiGHS MILP ile tarandı: `0` karşı-örnek, en sıkı oran `2.0000`.
    - **#556 (Bondy–Erdős):** $n \in \{5, 7, 9\}$ ($N = 17, 25, 33$) sirkülant 3-renklendirmelerinde `0` karşı-örnek.
    - **#701 (Chvátal):** $n=7, 8$ üzerinde Fano-3, Fano-4 ve 200 rastgele down-set kesin HiGHS MILP ile tarandı: `0` karşı-örnek, 202/202 sıkı (`gap = 0`).
