#!/usr/bin/env python3
"""Generic multi-file Lean assembler: merges modular local .lean files into a single strict-LF file.

Strips leading `import` headers from appended layer files, preserves the header of the first
file, normalizes line endings to LF, and optionally validates statement SHA-256 hash.

Independently authored.
"""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path


def strip_leading_imports(text: str) -> str:
    lines = text.splitlines()
    i = 0
    while i < len(lines) and (lines[i].strip() == "" or lines[i].startswith("import ")):
        i += 1
    return "\n".join(lines[i:])


def main() -> int:
    ap = argparse.ArgumentParser(description="Assemble layered .lean modules into a single LF-clean file")
    ap.add_argument("--base", required=True, type=Path, help="First .lean file (keeps its imports)")
    ap.add_argument("--layers", nargs="*", type=Path, default=[], help="Additional .lean files (leading imports stripped)")
    ap.add_argument("--footer", type=Path, default=None, help="Optional trailing Lean snippet (e.g., final theorem wrapper)")
    ap.add_argument("--out", required=True, type=Path, help="Output .lean file path")
    ap.add_argument("--check-stmt-file", type=Path, default=None, help="Optional text file containing exact target statement")
    ap.add_argument("--expected-sha256", default=None, help="Expected SHA-256 of --check-stmt-file (UTF-8, LF)")
    args = ap.parse_args()

    if args.check_stmt_file and args.expected_sha256:
        stmt_text = args.check_stmt_file.read_text(encoding="utf-8").replace("\r\n", "\n")
        actual = hashlib.sha256(stmt_text.encode("utf-8")).hexdigest()
        if actual != args.expected_sha256.lower():
            raise SystemExit(f"Statement SHA-256 mismatch: expected {args.expected_sha256}, got {actual}")
        print(f"Statement SHA-256 verified: {actual}")

    chunks = [args.base.read_text(encoding="utf-8")]
    for layer in args.layers:
        chunks.append(strip_leading_imports(layer.read_text(encoding="utf-8")))
    if args.footer:
        chunks.append(args.footer.read_text(encoding="utf-8"))

    merged = "\n\n".join(c.strip("\r\n") for c in chunks) + "\n"
    merged = merged.replace("\r\n", "\n").replace("\r", "\n")
    raw = merged.encode("utf-8")

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_bytes(raw)
    print(f"Wrote {args.out} ({len(merged.splitlines()):,d} lines, {len(raw):,d} bytes, strict LF)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
