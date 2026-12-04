#!/usr/bin/env python3
"""Static integrity guard for all Lean 4 proof modules in lean_proofs/.

Strips line comments (`-- ...`) and nested/non-nested block comments (`/- ... -/`)
and fails if any proof module contains:
  - `sorry`, `admit`, `sorryAx`, `axiom`
  - `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`
  - monolith `import Mathlib` (only targeted Mathlib imports are allowed)
"""

from __future__ import annotations

import pathlib
import re
import sys

FORBIDDEN = [
    ("sorry", r"\bsorry\b"),
    ("admit", r"\badmit\b"),
    ("sorryAx", r"\bsorryAx\b"),
    ("axiom", r"\baxiom\b"),
    ("native_decide", r"\bnative_decide\b"),
    ("Lean.ofReduceBool", r"Lean\.ofReduceBool"),
    ("Lean.trustCompiler", r"Lean\.trustCompiler"),
    ("monolith import Mathlib", r"^\s*import\s+Mathlib\s*$"),
]


def strip_lean_comments(text: str) -> str:
    """Remove Lean 4 block comments (with nesting) and single-line comments."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0:
            if text.startswith("/-", i):
                depth = 1
                i += 2
            elif text.startswith("--", i):
                nl = text.find("\n", i)
                if nl == -1:
                    break
                out.append("\n")
                i = nl + 1
            else:
                out.append(text[i])
                i += 1
        else:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
    return "".join(out)


def main() -> int:
    proof_dir = pathlib.Path("lean_proofs")
    files = sorted(proof_dir.glob("*.lean"))
    if not files:
        print("FAIL: No Lean proof files found in lean_proofs/")
        return 1

    failed = False
    for path in files:
        raw = path.read_text(encoding="utf-8")
        clean = strip_lean_comments(raw)
        hits = [
            label
            for label, pat in FORBIDDEN
            if re.search(pat, clean, re.MULTILINE)
        ]
        if hits:
            print(f"FAIL {path}: forbidden token(s) found: {hits}")
            failed = True
        else:
            print(f"OK   {path} ({len(raw.splitlines())} lines)")

    if failed:
        return 1
    print(f"Integrity check passed for all {len(files)} Lean 4 proof modules.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
