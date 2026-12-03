ERDŐS PROBLEM #128 — EXACT RATIONAL DUAL CERTIFICATE VERIFICATION GUIDE
Bound certified: c <= 263/10000 = 0.02630000 < 27/1024 = 0.0263671875 (Razborov 2022)

Files in anc/:
  - erdos128_N8_exact_cert.npz        (94 KB, SHA-256: DBD4C60A0672E56D61DEBC5B0906D60667A67F091F2FF9620015411CB5C51218)
  - erdos128_N8_worldrecord_cert.json (human-readable verification summary)
  - audit_128_N8_worldrecord.py       (standalone zero-import referee auditor)

To independently verify the proof from scratch (NO SDP solver required):
  git clone https://github.com/keremakir/erdos-hunter
  cd erdos-hunter
  python flag_algebra_128_N8.py             # builds N8_cache.npz (~21s)
  python flag_algebra_128_N8_worldrecord.py # builds N8_extra_rules.npz (~3.5s)
  python audit_128_N8_worldrecord.py        # 4-stage zero-import exact Fraction audit (~15s)

To also regenerate erdos128_N8_exact_cert.npz from scratch via Clarabel:
  python verify_rational_cert_128_N8.py
