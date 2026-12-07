#!/usr/bin/env python3
"""Check that Tier-1 toolkit modules import only Mathlib and the toolkit itself.

`AGENTS.md` promises that `lean/GoldbachCircleToolkit/` is pure Mathlib, but
nothing enforced the import side of that promise: a module could import an
upstream `Conjectures.*` module or the GRH library (`Main`, `New.*`) and still
pass the catalog checker.  This script scans the import headers and reports any
foreign import.

Tier 2 (`lean/TwistedPrimeSumGRH/`) is out of scope: it is allowed to depend on
the upstream GRH closure.

Usage:
    python scripts/check_tier1_imports.py [--root PATH]

Exit code 0 when every Tier-1 module is pure, 1 otherwise.
"""
from __future__ import annotations

import argparse
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_tool_catalog import parse_lean_imports  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parents[1]
TIER1_DIR = "lean/GoldbachCircleToolkit"
TIER1_ALLOWED_PREFIXES = ("Mathlib", "GoldbachCircleToolkit")


def _allowed(imp: str) -> bool:
    return any(imp == p or imp.startswith(p + ".") for p in TIER1_ALLOWED_PREFIXES)


def scan(root: Path | str) -> list[str]:
    """Return one formatted problem per foreign import under `lean/GoldbachCircleToolkit`."""
    root = Path(root)
    kit_dir = root / TIER1_DIR
    if not kit_dir.is_dir():
        return [f"[missing-dir] {TIER1_DIR} does not exist under {root}"]
    problems: list[str] = []
    for path in sorted(kit_dir.glob("*.lean")):
        if not path.is_file():
            continue
        rel = path.relative_to(root).as_posix()
        for imp in parse_lean_imports(path.read_text(encoding="utf-8")):
            if not _allowed(imp):
                problems.append(f"[foreign-import] {rel}: {imp}")
    return problems


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Check Tier-1 toolkit imports are pure Mathlib.")
    parser.add_argument("--root", type=Path, default=REPO_ROOT, help="repository root (default: this repository)")
    args = parser.parse_args(argv)
    problems = scan(args.root)
    if problems:
        for problem in problems:
            print(problem)
        print(f"FAIL: {len(problems)} foreign import(s) in Tier 1.")
        return 1
    print("PASS: every Tier-1 module imports only Mathlib and GoldbachCircleToolkit.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
