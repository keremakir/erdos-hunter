ERDŐS PROBLEM #128 — EXACT RATIONAL DUAL CERTIFICATE VERIFICATION GUIDE
Author: Kerem Şakir (ORCID: 0009-0005-5700-1770, keremakir1@gmail.com)
Bound certified: c <= 263/10000 = 0.02630000 < 27/1024 = 0.0263671875 (Razborov 2022)

Self-contained files in anc/:
  - erdos128_N8_exact_cert.npz        (94 KB, SHA-256: DBD4C60A0672E56D61DEBC5B0906D60667A67F091F2FF9620015411CB5C51218)
  - N8_cache.npz                      (1.76 MB, N=8 triangle-free flag algebra tables)
  - N8_extra_rules.npz                (50 KB, R2 and psi rule tables)
  - erdos128_N8_worldrecord_cert.json (human-readable verification summary)
  - audit_128_N8_worldrecord.py       (standalone zero-import referee auditor)

To independently verify the proof out of the box (ONLY numpy required, NO SDP solver, ~15s):
  cd anc
  python audit_128_N8_worldrecord.py

Or directly from the repository root:
  git clone https://github.com/keremakir/erdos-hunter
  cd erdos-hunter
  python audit_128_N8_worldrecord.py

To optionally regenerate all tables and the exact dual certificate from scratch:
  python flag_algebra_128_N8.py             # rebuilds N8_cache.npz (~21s)
  python flag_algebra_128_N8_worldrecord.py # rebuilds N8_extra_rules.npz (~3.5s)
  python verify_rational_cert_128_N8.py     # resolves SDP via Clarabel & exports exact cert
