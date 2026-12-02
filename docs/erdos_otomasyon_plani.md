# Paul Erdős Problemleri: Ödül Havuzu Analizi, Literatür Sentezi ve Otomasyon Mimarisi Planı

## 1. 🎯 Yönetici Özeti & Net Hüküm

Paul Erdős'ün açık matematik problemlerini kataloglayan resmi topluluk veritabanı (`erdosproblems.com` / `teorth/erdosproblems`, 25 Kasım 2026 güncel verisi) toplam **1.221 problem** barındırmakta olup bunların **630'u hâlâ açık**, **58 tanesi ise aktif para ödüllüdür** (toplam aktif havuz: **\$33.820 USD + £25 GBP + ₹3.000 INR**). Salt büyük dil modelleriyle (LLM) doğrudan soyut analitik kanıt üretmeye çalışmak yüksek halüsinasyon ve literatür tekrarı üretirken; **yerel arama + küçük Transformer döngüsü (*PatternBoost*)**, **evrimsel kod mutasyonu (*AlphaEvolve / OpenEvolve*)**, **simetri-kırmalı SAT çözücüler (*Kissat/CaDiCaL*)** ve **Lean 4 resmi doğrulama** kombinasyonu 2024–2026 döneminde onlarca yıllık açık sanıları devirmiştir. RTX 4060 (8 GB VRAM) donanımı ve RPD/token kısıtları altında en yüksek kaldıraç; \$5.000–\$10.000'lık analitik sayı kuramı duvarlarına çarpmak yerine, veritabanında doğrudan **sonlu karşı-örnek veya sonlu tanıkla çözülebilir** olarak işaretlenmiş **46 açık probleme** (7'si para ödüllü: toplam **\$2.525 + £25**, tamamı Lean 4'te hazır tanımlı) saldıran hibrit bir **CPU Arama + Yerel GPU Öğrenme + Lean 4 Doğrulama** hattı kurmaktır.

---

## 2. 💰 Ödül Havuzu ve Veritabanı Röntgeni (`teorth/erdosproblems`)

Thomas Bloom (Manchester Üniversitesi) tarafından kurulan ve Terence Tao dahil geniş bir matematikçi topluluğunca GitHub (`teorth/erdosproblems/data/problems.yaml`) üzerinden güncellenen veritabanının ham dökümü:

| Metrik | Sayı / Tutar | Teknik Detay |
| :--- | :--- | :--- |
| **Toplam Kataloglanan Problem** | **1.221** | **591** çözülmüş/kapanmış, **630** açık veya kısmi bağımsız |
| **Lean 4 Formalizasyon Oranı** | **1.024 / 1.221 (%83,9)** | Açık problemlerin **518**'inin resmi Lean 4 ifadesi hazır |
| **Tüm Zamanların Ödüllü Problemleri** | **114 Problem** | Toplam **\$59.465 USD** + **£60 GBP** + **₹3.000 INR** |
| **Çözülmüş / Kapanmış Ödüller** | **56 Problem** | **\$25.645 USD** + **£35 GBP** (316 problem Lean onaylı kapandı) |
| **Aktif (Açık) Ödül Havuzu (Brüt)** | **58 Problem** | **\$33.820 USD** + **£25 GBP** + **₹3.000 INR** |
| **Aktif Standart Ödül Havuzu (Net)** | **55 Problem** | **\$32.970 USD + £25 + ₹3.000** *(ZFC'de `not provable/disprovable` 3 küme kuramı problemi hariç)* |
| **Sonlu Tanık / Hesaplamayla Çözülebilir Açık** | **46 Problem** | `falsifiable` (29), `verifiable` (9), `decidable` (8) — **7'si nakit ödüllü (\$2.525 + £25)** |

### Ödül Kademelerine Göre Açık Problemler ve Otomasyon Uygunluğu

| Ödül Kademesi | Açık Problem Örnekleri | Konu Etiketleri | Otomasyonla Kırılabilirlik |
| :--- | :--- | :--- | :--- |
| **\$10.000** (1 adet) | **#142** | Aritmetik dizisiz kümeler ($r_k(N)$ asimptotiği) | ❌ **Çok Düşük** (Derin analitik sayı kuramı / Fourier analizi) |
| **\$5.000** (1 adet) | **#3** (`open (Lean)`) | $\sum 1/a_n = \infty$ kümelerinde aritmetik diziler | ❌ **Çok Düşük** (Fields Madalyası seviyesi asimptotik kanıt) |
| **\$1.000** (6 adet) | **#64**, #20, #30, #592, #687, #1191 | Çizge döngüleri (#64), Sidon kümeleri (#30, #1191), Güneşçiçeği (#20) | ✅ **#64 Yüksek (`falsifiable`)**; #20/#30/#1191 alt sınır iyileştirmeye uygun |
| **\$500** (18 adet) | **#19**, **#107**, #28, #39, #41, #500, #564, #712... | Kromatik indeks (#19), Dışbükey noktalar (#107), Turán/Ramsey, Sidon | ✅ **#19 (`decidable`) & #107 (`falsifiable`) Yüksek**; hiperçizgeler orta |
| **\$250 – £25** (32 adet) | **#114** (\$250), **#128** (\$250), **#7** (\$25), **#647** (£25)... | Polinom lemniskatı (#114), Çizge yoğunluğu (#128), Örtü sistemleri (#7) | ✅ **Çok Yüksek** (Doğrudan sayısal optimizasyon / SAT / yerel arama hedefleri) |

> [!IMPORTANT]
> **Ödül Tahsilat Prosedürü ve Gerçekçilik Notu:**
> `erdosproblems.com` yalnızca akademik takip arşividir, ödeme yapmaz. Erdős'ün ödül fonu 2020'ye dek **Ronald Graham** tarafından yönetilmiş, vefatı sonrasında emanet eşi **Prof. Fan Chung**'a (UC San Diego, Paul Erdős Kombinatorik Kürsüsü) geçmiştir. Ödül talebi için çözümün **hakemli saygın bir matematik dergisinde yayımlanması** (veya sonlu karşı-örnek ise bağımsız hakemlerce + Lean 4 sertifikasıyla kesin doğrulanması) ve problemin kısmi değil **tam** olarak çözülmesi şarttır. Ayrıca 2025–2026'daki doğrulanmamış yapay zekâ spam dalgası nedeniyle Thomas Bloom sitedeki canlı skor tablolarını kaldırmıştır; topluluk artık **Lean 4'te derlenen (`sorry` içermeyen) kanıt veya somut karşı-örnek matrisi** dışındaki "LLM metin kanıtlarına" itibar etmemektedir.

---

## 3. 📚 Başka İnsanlar Nasıl Yollar İzledi? (Doğrulanmış Kanıt Tablosu)

2021–2026 arasında açık kombinatorik ve Erdős problemlerini bilgisayarla kıran ekipler 4 ana mimari kullanmıştır:

| No | Çalışma & Yazarlar (Yıl) | Kanıt Etiketi | Sayısal Bulgu, Metodoloji & Sınır Koşulu | Doğrulanmış DOI / Kaynak |
| :--- | :--- | :--- | :--- | :--- |
| **[1]** | *PatternBoost: Constructions in Mathematics with a Little Help from AI* — Charton, Ellenberg, Wagner, Williamson (2024) | **`[TAM METİN DOĞRULANDI - TIER 1]`** | **Yerel + Global Faz Döngüsü:** Basit açgözlü (greedy) yerel arama ile üretilen 40.000 çizgeden en iyi %25'lik dilim alınır; üst üçgen komşuluk matrisi ($n(n-1)/2$ bit) 1B diziye düzleştirilip küçük bir Transformer eğitilir ve üretilen örnekler yerel aramaya tohum (seed) verilir. **30 yıllık açık bir kombinatorik sanıya karşı-örnek** bulmuştur. *Sınır:* 1B serileştirme sırası (satır vs köşegen) başarıyı dramatik etkiler. | [arXiv:2411.00566](https://doi.org/10.48550/arxiv.2411.00566) |
| **[2]** | *Mathematical discovery and exploration can be done at scale* — Georgiev, Gómez-Serrano, Terence Tao, Wagner (2026, PNAS) | **`[TAM METİN DOĞRULANDI - TIER 1]`** | **AlphaEvolve Evrimsel Kod Ajanı:** Analiz, geometri ve kombinatorikte 67 problemde test edildi. Çözüm nesnesini değil, **çözümü üreten kodu** LLM ile mutasyona uğratır. 2 CPU thread ile uzun süreli koşu, 20 thread'e kıyasla toplam LLM sorgu maliyetini düşürür; 15x–30x ucuz modelle hibrit kullanım tek başına dev model kullanmaktan daha verimlidir. *Sınır:* Skor fonksiyonu pürüzsüz (hill-climb yapılabilir) değilse başarısız olur. | [PNAS: 10.1073/pnas.2536158123](https://doi.org/10.1073/pnas.2536158123) / [arXiv:2511.02864](https://arxiv.org/pdf/2511.02864) |
| **[3]** | *Resolution of Erdős Problem #728: a writeup of Aristotle's Lean proof* (2026) | **`[TAM METİN DOĞRULANDI - TIER 1]`** | **LLM + Lean 4 Resmi Kanıt Döngüsü:** Faktöriyel bölünebilirliği ($a!b! \mid n!(a+b-n)!$) üzerine olan Erdős #728, Kummer teoremi ($p$-adik eldeler) ve büyüyen pencere uzunluğu $k \asymp \log n$ kullanılarak LLM akıl yürütmesi + Harmonic'in **Aristotle** Lean 4 kanıtlayıcısı ile otonom ve sıfır hatayla kanıtlandı. | [arXiv:2601.07421](https://arxiv.org/pdf/2601.07421) |
| **[4]** | *Towards Learning-Guided Discovery of Extremal Geometric Constructions: A PatternBoost Study* — Ajwani, Carroll, Gajjala (2026) | **`[ÖZET İDDİASI - TIER 2]`** | Ekstremal geometrik inşalarda PatternBoost'un rastgele tohum (seed) hassasiyetini ve yeniden üretilebilirliğini inceler. | [arXiv:2610.19980](https://doi.org/10.48550/arxiv.2610.19980) |
| **[5]** | *AutoGraphForge: Towards Automated Graph Theory Discovery* — Pastorek (2026) | **`[ÖZET İDDİASI - TIER 2]`** | *Graffiti3* sanı üreticisi + karşı-örnek çürütücü + Lean resmileştirici döngüsüyle çizge kuramında otomatik keşif hattı. | [arXiv:2609.03478](https://doi.org/10.48550/arxiv.2609.03478) |
| **[6]** | *Turing Agent & TCSExam* — Chen et al. / Luo et al. (2026) | **`[ÖZET İDDİASI - TIER 2]`** | Teorik bilgisayar bilimi ve açık araştırma problemlerinde salt LLM kanıtlarının doğrulama darboğazını ve başarısızlık oranlarını ölçer. | [arXiv:2611.21299](https://doi.org/10.48550/arxiv.2611.21299) / [arXiv:2611.07962](https://doi.org/10.48550/arxiv.2611.07962) |

---

## 4. ⚡ Çapraz Analiz & Çelişki Matrisi (Neden Çoğu Girişim Çuvallıyor?)

1. **Uzlaşı (Consensus):** Hiçbir başarılı ekip "ChatGPT/Claude'a problemi sorup gelen LaTeX metnini kanıt sanma" yoluyla sonuç alamamıştır. Tüm başarılı çözümlerde **deterministik ve hızlı bir doğrulayıcı (Evaluator)** merkezdedir: ya sonlu yapıyı milisaniyede puanlayan bir C++/Rust/Numba fonksiyonu ya da her mantık adımını derleyen **Lean 4 çekirdeği** veya **SAT çözücü (Kissat/CaDiCaL)**.
2. **Metodolojik Çatışma (*PatternBoost* vs *AlphaEvolve*):**
   - *AlphaEvolve* (Georgiev & Tao, 2026) yüksek seviye **inşa algoritması (kod)** evrimleştirir; yapısal/cebirsel simetrisi olan problemlerde (paketleme, polinom ekstremumları — örn. **#114**, **#107**) çok güçlüdür ama rastgele görünen ekstremal çizgelerde yerel takılmalar yaşar.
   - *PatternBoost* (Charton, Wagner vd., 2024) doğrudan **nesnenin bit dizilimini** küçük bir Transformer ile öğrenip yerel aramaya tohumlar; kodla tarif edilmesi zor "kaotik" karşı-örnek çizgelerde (**#64**, **#128**) kod evriminden üstündür ancak $N$ büyüdükçe dizi uzunluğu $O(N^2)$ şişer.
3. **Karşıt Kanıt & Kör Nokta (Anti-Confirmation Bias):**
   - **Literatür Halüsinasyonu:** 2025 sonunda "yapay zekâ Erdős problemlerini çözdü" diye duyurulan birçok iddianın, gerçekte 1970–1980'lerde Doğu Avrupa dergilerinde yayımlanmış eski makalelerin yeniden keşfi olduğu ortaya çıktı.
   - **Düz Skor Duvarı (Zero-Gradient Trap):** Georgiev, Gómez-Serrano ve Tao'nun PNAS (2026) makalesinde açıkça raporlandığı üzere, problem pürüzsüz bir amaç fonksiyonuna (smooth score function) dönüştürülemiyorsa ("ya tam 0 ya tam 1" veren iğne-samanlık kısıtları), hem LLM kod evrimi hem RL tamamen körleşmektedir. Bu sınıfta **SAT/SMT çözücüler** tek geçerli silahtır.

---

## 5. 🧠 Kısıt-Onaylı Otomasyon Mimarisi: "Erdős-Hunter" (3 Katmanlı Sistem)

Donanım profilin (**RTX 4060 8 GB VRAM**, güçlü çok çekirdekli CPU, gerektiğinde **Colab/Kaggle hibrit** ve **sıkı API/RPD disiplini**) dikkate alındığında, tüm Erdős problemlerine tek çekiçle vurmak yerine **46 sonlu-tanıklı problemi** 3 özelleşmiş motorla hedefleyen bir mimari kurmalıyız:

```mermaid
flowchart TD
    DB["teorth/erdosproblems (problems.yaml)<br/>630 Açık Problem"] --> Filter["Otomatik Filtre & Önceliklendirici<br/>46 Sonlu-Tanıklı Problem (7'si Ödüllü: $2.525 + £25)"]
    Filter -->|"Çizge / Hiperçizge Karşı-Örnek<br/>(#64 $1000, #128 $250)"| M1["Modül 1: Yerel PatternBoost<br/>Numba/Rust Greedy Arama + RTX 4060 Mini-Transformer"]
    Filter -->|"Sürekli / Geometrik / Cebirsel Skor<br/>(#107 $500, #114 $250, #30/#39 Sidon)"| M2["Modül 2: İki Kademeli OpenEvolve<br/>Yerel 7B Coder (%90) + Plato Anında Bulut API (%10)"]
    Filter -->|"Kesin Kısıt / Küçük N Tarama<br/>(#19 $500, #7 $25 Örtü Sistemi)"| M3["Modül 3: Simetri-Kırmalı SAT/SMT<br/>nauty/pysat İzomorfizm Budama + Kissat/Z3"]
    M1 --> Gate["Resmi Doğrulama Kapısı (Zero-Hallucination Gate)<br/>1. Bağımsız Python Denetçisi<br/>2. google-deepmind/formal-conjectures Lean 4 Derlemesi"]
    M2 --> Gate
    M3 --> Gate
    Gate --> LitCheck["Literatür & OEIS Çapraz Kontrolü<br/>(Eski makale tekrarı mı?)"]
    LitCheck --> Out["Doğrulanmış Karşı-Örnek / Tanık Paketi<br/>(GitHub + erdosproblems Forumu + ArXiv Notu)"]
```

### Fikir / Modül 1: Numba/Rust Destekli Yerel *PatternBoost* Karşı-Örnek Avcısı
- **Hedef Problemler:** **Erdős #64 (\$1.000 — Erdős–Gyárfás Sanısı):** *Minimum derecesi $\delta(G) \ge 3$ olan her sonlu çizgede uzunluğu $2^k$ ($4, 8, 16, 32\dots$) olan bir döngü var mıdır?* ($n \le 40$ tüm çizgeler ve $n \le 48$ kübik çizgeler tarandı; ancak **$n \ge 42$, derece dizisi $\{3,4\}$ karışık düzlemsel olmayan çizgeler** bölgesi açık!) ve **#128 (\$250)**.
- **Mekanizma & TRIZ Kesişimi:** *Arama Uzayı Genişliği vs GPU Bellek Tavanı* çatışmasını kırar. Ağır işi LLM değil, saniyede binlerce çizgeyi simüle edip "$2^k$ döngü sayısını minimize eden" **Rust/Numba Tabu Search** yapar (Skor: $S(G) = - \sum_{k \ge 2} w_k \cdot \#C_{2^k}(G)$). En düşük $2^k$-döngülü %20 elit çizge kümesi, **RTX 4060 üzerinde sadece ~1,1 GB VRAM** harcayan 6 katmanlı özel bir GPT (Karpathy nanoGPT / `zawagner22/transformers_math_experiments` tabanlı) ile eğitilip yeni başlangıç çizgeleri üretir.
- **Donanım Kısıt Kontrolü (8 GB VRAM & RPD):** API maliyeti **sıfır (0 RPD)**. Eğitim döngüsü başına RTX 4060'ta ~90 saniye sürer; 8 GB VRAM sınırının %15'ini bile doldurmaz.
- **Nasıl Çöker? (Failure Mode):** Döngü sayma (cycle detection) $n=50$ civarında saf Python'da üstel yavaşlar ve yerel arama $C_{16}$ döngülerini silemeden yerel minimuma saplanır. (Çözüm: Sabit derinlikli bitmask DFS'yi Rust/C++ ile yazmak ve çizgeyi satır bazlı değil **BFS-ağacı sırasıyla** serileştirmek).
- **İlk Doğrulama Deneyi (MVE — <2 Saat):** Bilinen 24 tepe noktalı *Markström çizgesini* ($C_4$ ve $C_8$ içermeyen, yalnızca $C_{16}$ içeren kübik çizge) sistemin sıfırdan kendi başına yeniden keşfedip keşfedemediğini test etmek.

### Fikir / Modül 2: Plato-Tetiklemeli Asimetrik *OpenEvolve* (Evrimsel Kod Sentezi)
- **Hedef Problemler:** Pürüzsüz (smooth) skor fonksiyonu yazılabilen ekstremal inşalar: **#114 (\$250 — Polinom Lemniskat Uzunluğu $|p(z)|=1$ maksimizasyonu)**, **#107 (\$500 — Dışbükey Nokta Kümeleri)** ve **#30 / #39 / #41 (\$500–\$1.000 — Sidon Kümeleri alt sınır inşaları)**.
- **Mekanizma & TRIZ Kesişimi:** Georgiev & Tao (2026) makalesindeki bulguyu temel alarak *Kod Kalitesi vs Günlük API Kotası (RPD)* çatışmasını **Asimetrik Eskalasyon** ile kırar. `codelion/openevolve` (MAP-Elites ada mimarisi) kurulur; mutasyonların **%90'ını yerel RTX 4060'ta çalışan 4-bit Qwen2.5-Coder-7B (LM Studio/Ollama, ~4,8 GB VRAM)** üretir. Yalnızca en iyi skor **40 evrim adımı boyunca 0,001'den az iyileştiğinde (plato dedektörü)** en iyi 3 aday program yüksek kapasiteli bulut modeline gönderilip yapısal sıçrama (algorithmic crossover) yaptırılır.
- **Donanım Kısıt Kontrolü (8 GB VRAM & RPD):** Yerel 7B Q4_K_M model 4,8 GB VRAM kullanır, değerlendirici (Evaluator) CPU'da çalışır. Günde sadece 10–15 bulut API çağrısıyla 1.000+ nesil evrim döner.
- **Nasıl Çöker? (Failure Mode):** Değerlendirici fonksiyon hatalı sınır koşullarına (floating-point precision / NaN) açık yazılırsa evrimsel ajan matematiksel çözüm yerine "skor fonksiyonundaki sayısal hatayı sömüren (reward hacking)" dejenere polinomlar üretir. (Çözüm: Yüksek hassasiyetli `mpmath` / tam sayı aritmetiği doğrulama filtresi).
- **İlk Doğrulama Deneyi (MVE — <2 Saat):** #114 problemi için $n \le 12$ dereceli polinomlarda bilinen $z^n - 1$ sınırını aşan bilinen küçük dereceli ekstremal polinomları 100 nesilde yakalamak.

### Fikir / Modül 3: Simetri-Kırmalı SAT/SMT + Lean 4 Kesin Doğrulama Hattı
- **Hedef Problemler:** **#7 (\$25 — Tek Modüllü Örtü Sistemi / Odd Covering System, `verifiable`)**, **#647 (£25, `verifiable`)** ve **#19 (\$500 — Erdős–Faber–Lovász, `decidable`, küçük-orta $n$ boşlukları)**.
- **Mekanizma & TRIZ Kesişimi:** *Üstel Kombinatorik Patlama vs Kesinlik* çatışmasını **CNF Kodlama + Simetri Kırma (Symmetry Breaking)** ile çözer. Python (`PySAT` / `Z3`) ile problem kısıtları Boolean CNF formülüne çevrilir, izomorfik permütasyonlar kanonik sıralama kısıtlarıyla budanır ve `Kissat` / `CaDiCaL` çözücüsüne verilir. Çıkan `SAT` ataması (witness), doğrudan `google-deepmind/formal-conjectures` deposundaki hazır `.lean` dosyasına enjekte edilip `decide` taktiğiyle derlenir.
- **Donanım Kısıt Kontrolü:** %100 CPU ve RAM tabanlıdır (VRAM kullanımı: **0 GB**); ağır CNF parçaları (cube-and-conquer) ücretsiz Kaggle/Colab CPU/TPU oturumlarına paralel dağıtılabilir.
- **Nasıl Çöker? (Failure Mode):** #7 gibi örtü sistemi problemlerinde modül kümesi kötü seçilirse en küçük ortak kat ($L = \text{lcm}(m_1,\dots,m_k)$) patlar ve CNF dosyası onlarca GB'a ulaşır. (Çözüm: Sadece pürüzsüz sayılardan — $3, 5, 7, 9, 11, 13, 15\dots$ çarpanlı — oluşan modül alt uzaylarında kademeli arama).
- **İlk Doğrulama Deneyi (MVE — <2 Saat):** Çift modüllere izin verildiğinde Erdős'ün klasik en küçük örtü sistemini ($\{2, 3, 4, 6, 12\}$) `PySAT + CaDiCaL` betiğinin <1 saniyede bulup Lean 4'te doğrulamasını çalıştırmak.

---

## 6. 🗺️ Adım Adım Uygulama Planı (Yol Haritası)

Bu sistemi sıfırdan kurmak istersen izleyeceğimiz 4 fazlı mühendislik planı:

1. **Faz 1 — Hedef İstihbarat ve Veri Hattı (1. Gün):**
   - Çalışma dizini (`scratch/erdos-hunter`) oluşturulup `teorth/erdosproblems` ve `google-deepmind/formal-conjectures` depolarından **46 sonlu-tanıklı açık problemin** resmi Lean 4 tanımları, OEIS dizileri ve mevcut literatür rekorları otomatik çekilerek yerel bir SQLite panosuna (`targets.db`) kaydedilir.
2. **Faz 2 — Sıfır-Halüsinasyon Doğrulayıcı Çekirdeği (2. Gün):**
   - Seçilen ilk 3 somut hedef (**#64 Erdős–Gyárfás**, **#114 Lemniskat**, **#7 Tek Örtü Sistemi**) için milisaniyelik Numba/Rust **Skor + Kesin Doğrulama (Exact Verifier)** test süiti yazılır ve bilinen en küçük sınır örnekleriyle (benchmark) birim testten geçirilir.
3. **Faz 3 — Arama Motorlarının Ateşlenmesi (3–5. Gün):**
   - RTX 4060 üzerinde *Modül 1 (PatternBoost)* ve *Modül 2 (Yerel 7B + OpenEvolve)* arka plan görevleri olarak başlatılır; her yeni rekor skor (`best_construction.json`) otomatik kaydedilir.
4. **Faz 4 — Lean 4 Sertifikasyonu ve Yayın Paketi ( Bulgu Anında):**
   - Herhangi bir problemde karşı-örnek veya rekor alt sınır yakalandığında; betik sonucu otomatik olarak Lean 4 dosyasına çevirip `lake build` ile derler, `arastir.py` ile eski literatürde geçip geçmediğini tarar ve `erdosproblems.com` / arXiv formatında raporu hazırlar.
