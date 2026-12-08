# ERDOS Gece Otomasyonu Raporu (2026-12-04)

- **Başlangıç:** 2026-12-04 01:25 (+03:00)
- **Denetim & Yeniden Başlatma:** 2026-12-04 01:34 (+03:00)
- **Donanım:** 16 CPU thread, 15.8 GB RAM, RTX 4060
- **Kontrol Döngüsü:** Her 15 dakikada bir otomatik denetim (`*/15 * * * *`, sabaha kadar ~7 saat)

## 01:34 Sistem Denetimi & Giderilen Açıklar
1. **Zombi İş Kilitlenmesi (`worker.py`):** Önceki oturum kapandığında `worker.py` (PID 1300) ve `job_629_cpsat_u11` (PID 11832) sonlanmıştı; ancak `queue.json` içinde iş `"running"` kalmıştı ve worker tekrar başlasa bu işi sonsuza dek atlayacaktı. Açılışta otomatik zombi iş kurtarma (`recover_zombie_jobs`), tekil örnek PID kilidi (`ensure_single_instance`), Windows `PermissionError` korumalı atomik JSON yazımı, `PYTHONIOENCODING=utf-8` (Türkçe/Unicode `Erdős` çökme koruması) ve O(1) artımlı log taraması eklendi.
2. **Erdős #629 (`erdos629_cpsat_overnight.py`):** Raw docstring ile `SyntaxWarning` temizlendi; `a_vars[0] == 1` WLOG simetri kırma eklendi (`C(11,4) = 330x` arama uzayı daraltma, `k=3, u=7 -> OPTIMAL 14` ile doğrulandı); `IncumbentSaver` callback'i ile `< 40` çözüm bulunduğu saniye diske kayıt ve canlı loglama eklendi.
3. **Erdős #902 (`erdos902_numba_sa_overnight.py`):** Tek çekirdekten 12-thread `nogil` Numba paralelliğine geçirildi ve `count_affected_4` içine erken çıkış (early-exit) budaması eklendi (20 rastgele kenar çevirmesinde birebir doğrulandı).
4. **Gece Kuyruğu Genişletildi (`queue.json`):** İlk kuyruk ~2.5 saat sonra boşa çıkacaktı; sabaha kadar tam kapasite için `$1,000` ödüllü **Erdős #64** (`erdos64_girth7_sat.py` + `erdos64_numba_hunter.py`) işleri kuyruğa eklendi (~6 saat toplam çalışma).

## Canlı Özet & Bulgular
- `01:27` — `job_686_939_gmpy2` tamamlandı (90s): #686 için `N=8` (8 tanık) ve `N=9` (1 tanık) kaydedildi; `N=4, 25, 49` ve #939 parametrik taramasında bu aralıkta yeni tanık çıkmadı.
- `01:34` — Güncellenen worker başlatıldı; `job_629_cpsat_u11` kuyruktan alınıyor.
- `02:34` — `job_629_cpsat_u11` tamamlandı (3600.2s, `exit_code=0`): `status=UNKNOWN`, `best_lb=34.0` (`u=11` için 1 saatte LP/MIP alt sınırı $\ge 34$ kanıtlandı; `< 40` çözüm bulunamadı).
- `02:43` — **Canlı Müdahale (`job_902_numba_sa`):** İlk 7 dakikalık logda `t_start=45..120` sıcaklığının `Paley(67)-{66}` (330) yapısını eritip `batch_best=929..2120` bandına savurduğu tespit edildi. İş durduruldu; `erdos902_numba_sa_overnight.py` **Iterated Local Search (elitism) + düşük sıcaklık (`t_start=8..18`) + Greedy Polish** ile güncellenip yeniden başlatıldı.
- `04:14` — `job_902_numba_sa` tamamlandı (5467s, `exit_code=0`): ~852 restart (~128M adım + greedy polish) boyunca `Paley(67)-{66}`'nın `330` yerel minimumundan daha düşük havza bulunamadı (`global_best=330`).
- `04:14` — `job_64_girth7_sat` (\$1.000 ödüllü Erdős #64) başladı: `n=26` (0.74s) ve `n=28` (102.58s) için `UNSAT(g>=7)` kesin kanıtlandı; `n=32, 34, 36, 38` için `C4=C8=0` aşılıp `C16` bloklama sürüyor.
- `04:30` — `job_64_girth7_sat` tamamlandı (942s, `exit_code=0`): `n=26, 28` kesin `UNSAT(g>=7)`; `n=30..40` 50k iterasyon sınırına ulaştı (`C16` blok sayısı `n=32` 1334'ten `n=40` 152'ye düştü).
- `04:38` — `job_64_numba_sa` tamamlandı (476s, `exit_code=0`): **Açık Yakalandı!** `erdos64_numba_hunter.py` içindeki sabit `cap=200` nedeniyle `n=32..62` boyunca tüm graflar `C16=200` düz platosunda sıfır gradyanla takılı kalmıştı.
- `04:43` — **Dalga 2 Başlatıldı:** `cap=50.000` adaptif erken-çıkış gradyanlı `erdos64_numba_v2_overnight.py` (`job_64_numba_v2`), `u=12` CP-SAT (`job_629_cpsat_u12`, 90 dk) ve derin `job_64_girth7_sat_deep` (`900s/n, 500k iter`) kuyruğa eklendi (~4 saat ek gece yükü).
- `04:44` — `job_64_numba_v2` 30 saniyede tamamlandı ve `C16` platosunu kırdı: `n=32 (236) -> n=34 (181) -> n=38 (176) -> n=40 (148) -> n=42 (147)` (tümünde `C4=C8=0`). Hızın çok yüksek çıkması üzerine kuyruğa `job_64_numba_v2_deep` (`n=40..62, 500k adım x 12 tur`) eklendi. Şu an `job_629_cpsat_u12` aktif.
- `06:14` — `job_629_cpsat_u12` tamamlandı (5400.3s, `exit_code=0`): `status=UNKNOWN`, `best_lb=34.0` (`u=12` için `< 40` çözüm bulunamadı).
- `06:14` — `job_64_girth7_sat_deep` (`900s/n, 500k iter`) başladı; `n=26, 28` `UNSAT(g>=7)` tekrar doğrulandı, şu an `n=30` derin taramada.
- `07:46` — `job_64_girth7_sat_deep` tamamlandı; `job_64_numba_v2_deep` başladı ve `n=40 (C16=142, 389s)` ile `n=42 (C16=130, 537.6s)` kayıt edildi.
- `08:08` — Kullanıcı isteğiyle temiz durduruldu. Kuyruktaki `job_64_numba_v2_deep` akşam kaldığı yerden (`n=44..62`) devam edecek şekilde `"pending"` olarak hazırlandı.


---

# ERDOS Gece Otomasyonu Raporu (2026-12-05)

- **Başlangıç – Bitiş:** 2026-12-05 02:03 – 08:14 (+03:00) (~6 saat 10 dakika kesintisiz)
- **Kaggle İzolasyonu:** `job_64_numba_v2_deep_p2` (Erdős #64, `n=52..62`) Kaggle üzerinde çakışmasız tamamlandı (`C16 = 70, 55, 47, 37, 23, 17`). Yerel kuyruk 3 tamamen bağımsız hedefi yürüttü.
- **Sağlık:** 3/3 iş `exit_code=0` ile tamamlandı; 0 hata, 0 `RAM_GUARD`, RAM ortalaması `%59–63`.

## Bulgular
- **`job_107_happy_ending_overnight` (Erdős #107, \$500 — `f(7) =?= 33`):** `8407s` (`02:03–04:23`), 8 çekirdek, **7.184.000** değerlendirme. Kalibrasyon `E(7)` = 32 nokta (0 dışbükey 7-gen) doğrulandı; 33 noktada en iyi yapılandırma **1 dışbükey 7-gen** seviyesinde kaldı (`0` karşı-örnek bulunamadı).
- **`job_629_cpsat_u13` (Erdős #629 — `n(4) < 40`, `u=13`):** `7207s` (`04:23–06:23`), 12 worker OR-Tools CP-SAT (`WLOG a_0=1`). Sonuç: `status=UNKNOWN`, `best_lb=30.0`, `<40` çözüm bulunamadı (`automation/results/erdos629_u13_cpsat.json`).
- **`job_151_ramsey_overnight` (Erdős #151 — Ramsey eşikleri `n=14, 18`):** `6605s` (`06:23–08:14`), 8 çekirdek kesin Bron–Kerbosch + branch-and-bound SA. `n=14` (`H=5`, sınır `9`): `best_tau = 9` (hedef `>=10`); `n=18` (`H=6`, sınır `12`): `best_tau = 11` (hedef `>=13`) (`automation/results/erdos151_summary.json`).
