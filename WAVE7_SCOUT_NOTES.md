# Wave 7 — Tarama ve Ön Bulgular Kaydı (2026-12-02)

## 1. Google DeepMind `formal-conjectures` PR #8338 Durumu
- **Bağlantı:** https://github.com/google-deepmind/formal-conjectures/pull/8338 (`Erdős #835`: $k=10$ ve $k=12$ çözümleri)
- **CLA (`cla/google`):** `SUCCESS` (tamamlandı)
- **Hakem İncelemesi:** `bocowgill` (`CONTRIBUTOR`) tarafından tüm Steiner türevleri ($S(4,5,15)$ ve $S(4,5,17)$) ve Johnson sınırı aritmetiği doğrulanarak **APPROVED** verildi. Merge için hazır durumda bekliyor.
- **Yerel Önbellek Uyumluluğu:** Güncel `upstream/main` hâlâ `leanprover/lean4:v4.33.1` kullanıyor; `formal-conjectures-pr/.lake/build` önbelleği %100 uyumlu.

## 2. Çapraz Tarama Özeti (`teorth/erdosproblems` × `FormalConjectures`)
- `teorth/erdosproblems` toplam problem: **1.221** (`falsifiable`: 27, `decidable`: 7, `verifiable`: 9, `open`: 526).
- `FormalConjectures/ErdosProblems` toplam dosya: **1.028**; sonsuzluk/yoğunluk içermeyen doğrudan sonlu açık alt-varyant sayısı: **129**.

## 3. Bugünkü Ön Deneyler ve Analitik Bulgular
1. **Erdős #151 (`151.lean` — Klik Transversal Sayısı $\tau(G) \le n - H(n)$):**
   - NetworkX Graph Atlas'taki tüm **1.253** çizge ($n \le 7$) tam MILP ile tarandı: **0 karşı-örnek**, maksimum fark `0`.
   - Sirkülant ve Kartezyen çarpım ailelerinde ($n \le 35$) $n \in \{6, 8, 9, 10, 11, 13, 14, 16, 18\}$ için **sıfır boşluk** ($\tau(G) = n - H(n)$) yakalandı; özellikle $n=6$'da üçgensiz olmayan $K_3 \square K_2$ ($\alpha=2 < H(6)=3$) tam sınıra ($\tau=3$) ulaşıyor.
   - Sonraki adım: $H(n)$'in sıçradığı Ramsey eşikleri $n \in \{9, 14, 18, 23\}$ üzerinde doğrudan $\tau(G)$ maksimize eden Simulated Annealing ($K_4$-free ve genel).
2. **Erdős #488 (`488.lean` — Katlar Kümesi Yoğunluk İkileme Eşitsizliği $F_A(m)/m < 2 F_A(n)/n$):**
   - Analitik indirgeme: $1 \notin A \implies F_A(m)/m < 1$ olduğundan $F_A(n)/n \ge 1/2$ durumları otomatik doğru. Ayrıca $A \subseteq (n/2, n]$ ise birleşim sınırıyla $\frac{F_A(m)}{m} \le \frac{2|A|}{n+1} = \frac{2 F_A(n)}{n+1} < \frac{2 F_A(n)}{n}$ kanıtlandı; olası tek açık bölge $[1,n]$ içinde yüksek EKOK çakışmalı $A \cap [2, n/2]$ kümeleri.
   - 5.000+ rastgele ve çift küme taramasında ($m \le 720$) oran daima $< 2$ kaldı (en yüksek `446/224 = 1.99107`, $A=\{112\}, n=223, m=224$).

## 4. Bir Sonraki Oturum İçin Seçilmiş Yüksek Getirili Hedefler Sırası
1. **Erdős #963 (`963.lean` — `erdos_963.parts.ii` & `erdos_963.variants.positive`):** $m$ pozitif reel sayıda $\ge \lfloor\log_2 m\rfloor + 1$ boyutlu dissociated altküme varlığı ($m=8, 16$ için tam LP/MILP karşı-örnek veya kanıt testi).
2. **Erdős #686 (`686.lean` — `erdos_686.variants.four`, `twenty_five` & `four_three`):** $N = \prod_{i=1}^k(m+i)/\prod_{i=1}^k(n+i)$ ardışık çarpım oranında $N=4$ ($k \ge 4$) ve $N=25$ ($k \ge 2$) araması + `686.lean` içindeki `four_three` (`sorry`) kanıtı.
3. **Erdős #629 (`629.lean` — Bipartit $4$-choosability $n(4) \le 40$) & Erdős #902 (`902.lean` — Schütte Turnuvası $48 \le f(4) \le 67$):** $n(4) < 40$ ve $f(4) < 67$ için yapısal/64-bit bitmask arama.
4. **Erdős #939 (`939.lean` — `(Erdos939Sums 5).Infinite`):** Aralarında asal üç adet $5$-powerful sayının toplamının $5$-powerful olması için sonsuz parametrik aile araştırması.
5. **Erdős #848 (`848.lean` — 2. DeepMind PR hazır):** `erdos_848.variants.le_307` eklenmesi ve asimptotik/evrensel etiket düzeltmesi.

## 5. `C:\Users\Kerem\Desktop\ERDOS` Taşıma ve Wave 7 Hesaplama Sonuçları (2026-12-02)
Tüm çalışma dosyaları (`erdos-hunter`, `formal-conjectures-pr`, `docs/`, `scout_data/`) tek çatı altında `C:\Users\Kerem\Desktop\ERDOS\` klasörüne taşındı ve aşağıdaki 5 hedef üzerinde hızlı deneyler tamamlandı:

1. **Erdős #686 (`wave7_probe_686_963.py`):**
   - $k \le 34$, $n \le 80.000$ ($k \le 6$) aralığı tarandı.
   - Yeni kesin tanıklar: $N=16$ için $(k,n,m)=(3,4,13)$ ve $N=36$ için $(2,0,7)$; $N \in \{4, 25, 49\}$ bu aralıkta çözüm vermedi.
   - `erdos_686.variants.four_three` ($4(x^3-x)=y^3-y$): mod $2\dots 27$ yerel engel yok (eliptik eğri / Thue argümanı gerekli).
2. **Erdős #963 (`wave7_probe_686_963.py`, `wave7_902_963_151.py`):**
   - $m=8$ (4-dissociated) için en düşük **6** altküme: `A = [1, 2, 3, 4, 5, 6, 7, 9]` (70'ten 6'ya; `[1..8]` 10 veriyor).
   - $m=16$ (5-dissociated) için en düşük **89** altküme: `A = [1..15, 17]` (`[1..16]`'nın 125'ini geçti, ancak karşı-örnek yok).
3. **Erdős #902 (`wave7_902_963_151.py`, `erdos902_paley_surgery.py`):**
   - `Paley(67)` kalibrasyonu `0` baskılanmamış 4-lü doğrulandı.
   - Sirkülant SA ($m=65$): en iyi `204` / 41.664 (%0,49).
   - `Paley(67) - {66}` ($m=66$): yalnızca **330** / 720.720 baskılanmamış 4-lü; kesin $\Delta$ denetimiyle tek kenar çevirmesinde $\min \Delta = +29$ olduğu (derin yerel minimum) kanıtlandı.
4. **Erdős #151 (`erdos151_sa_hunter.py`):**
   - Kesin Bron–Kerbosch + bitmask branch-and-bound SA: $n=9$ ($H(9)=4$, sınır $5$) için genel ve $K_4$-free'de **sıfır boşluk** ($\tau = 5$), $n=14$ ($H(14)=5$, sınır $9$) için $\tau = 8$ (boşluk $-1$) elde edildi.
5. **Erdős #939 (`erdos939_r5_explorer.py`):**
   - $\le 10^{10}$ aralığındaki tüm 659 adet 5-powerful sayı tarandı (0 aralarında asal çözüm; Cambie'nin $3^7\cdot 61^5 \approx 1.85\times 10^{12}$ örneği alt sınıra yakın).
   - Analitik indirgeme: $(X+Y)^5 = (X-Y)^5 + 10 X^4 Y + 2 Y^3(10 X^2 + Y^2)$ 3-terimli özdeşliği türetildi (`X` 2-powerful, `Y` 5-powerful & $10\mid Y$, $10X^2+Y^2$ 5-powerful).
6. **Erdős #629 (`erdos629_milp_hunter.py`, `erdos629_u11_orbits.py`):**
   - Kalibrasyon: $n(2)=6$ (`0.02s`) ve $n(3)=14$ (`0.02s`, Fano düzlemi) tam optimal geri üretildi.
   - Kesin LP/HiGHS alt sınırı: $|U| \le 8 \implies \ge 70$, $|U| \in \{9,10\} \implies \ge 42$ (HiGHS $\ge 44, \ge 43$). Yani $n(4) < 40$ için **en az 11 renk** zorunlu; faz geçişi $|U|=11$'de (`42 → 33`). Döngüsel yörünge ailelerinde (`Z_11`, `Z_10+1`, `Z_5+Z_5+1`, `Z_12`) en iyi `50`.
7. **Erdős #542 (`erdos542_milp_hunter.py`):**
   - `erdos_542.variants.only_two` için $n = 5 \dots 319$ aralığı tam HiGHS MILP ile 5,5s'de doğrulandı (0 yeni karşı-örnek; en yakın takipçi $n=31$'de `0.989308`).
8. **Erdős #848 (`feat/erdos-848-le-307` — 2. DeepMind PR Hazır!):**
   - `FormalConjectures/ErdosProblems/848.lean` içine `erdos_848.variants.le_307` sıfır-`sorry` ispatı entegre edildi ve Lean 4.33.1 (`lake env lean`) ile **38,24 saniyede Exit 0** doğrulandı.
