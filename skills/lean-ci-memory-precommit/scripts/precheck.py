#!/usr/bin/env python3
"""Static pre-commit memory-safety scan for a Lean 4 file.

No Lean process is started. Checks only the major general Lean 4 memory and
stack-overflow pitfalls:
  - raising `exponentiation.threshold` (MetaM whnf OOM)
  - closed `1 <<< N` / `Nat.shiftLeft 1 N` with large N (especially in def/abbrev)
  - closed `b ^ N` above Meta's default threshold 256 (outside decide +kernel)
  - `set_option Elab.async false` (forces everything onto Linux 8 MiB main stack)
  - heavy `def`/`abbrev` returning `PLift` with inline `decide +kernel` / `reduce`
  - Mathlib `reduce; rfl` double traversal
  - many `decide +kernel` theorems with no `PLift` sync barrier
  - bare file-level `set_option maxHeartbeats` / huge `maxRecDepth`
  - giant hex literals (memory & .olean bloat)

Exit code 1 on any ERROR.

Usage:
  python -B precheck.py PROOF.lean
"""
from __future__ import annotations

import argparse
import re
from pathlib import Path

META_EXP_THRESHOLD = 256  # Lean's default exponentiation.threshold
BIG_EXP_ERROR = 1 << 20
HEX_TOTAL_ERROR = 10 * 1024 * 1024
HEX_SINGLE_WARN = 64 * 1024

findings: list[tuple[str, str, str]] = []


def add(sev: str, tag: str, msg: str) -> None:
    findings.append((sev, tag, msg))


def strip_comments(src: str) -> str:
    """Blank out `--` and nested `/- -/` comments, keeping line numbers."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth:
            if src.startswith("/-", i):
                depth += 1; out.append("  "); i += 2
            elif src.startswith("-/", i):
                depth -= 1; out.append("  "); i += 2
            else:
                out.append("\n" if src[i] == "\n" else " "); i += 1
        elif src.startswith("/-", i):
            depth = 1; out.append("  "); i += 2
        elif src.startswith("--", i):
            while i < n and src[i] != "\n":
                out.append(" "); i += 1
        else:
            out.append(src[i]); i += 1
    return "".join(out)


def scan(path: Path) -> None:
    raw = path.read_text(encoding="utf-8")
    code = strip_comments(raw)
    lines = code.split("\n")

    # ---- exponent / shift unfolding hazards -----------------------------------
    decl_re = re.compile(
        r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
        r"(theorem|lemma|def|abbrev|instance|structure|inductive)\b"
    )
    cur_kind = ""
    in_plift_def = False
    plift_warned = False
    pow_hits: dict[int, list[int]] = {}
    for i, l in enumerate(lines, 1):
        dm = decl_re.match(l)
        if dm:
            cur_kind = dm.group(1)
            in_plift_def = cur_kind in ("def", "abbrev") and bool(re.search(r":\s*PLift\b", l))
            plift_warned = False
        elif cur_kind in ("def", "abbrev") and not in_plift_def and re.search(r":\s*PLift\b", l):
            in_plift_def = True

        if in_plift_def and not plift_warned and (
            re.search(r"\bdecide\s*\+\s*kernel\b", l)
            or re.search(r"(?<![\w.])reduce(?![\w'])", l)
        ):
            add("WARN", "heavy-plift",
                f"L{i}: `def`/`abbrev` returning PLift runs decide +kernel / reduce on the main thread "
                "(8 MiB stack on Linux); move heavy checks into `theorem` workers and keep PLift barriers shallow")
            plift_warned = True

        kernel_line = bool(re.search(r"\bdecide\s*\+\s*kernel\b", l))
        for m in re.finditer(r"(?<![\w.])(\d+)\s*\)?\s*\^\s*\(?\s*(\d+)\b", l):
            e = int(m.group(2))
            if e > META_EXP_THRESHOLD and not kernel_line:
                pow_hits.setdefault(e, []).append(i)
        for m in re.finditer(r"(?:(?<![\w.])1\s*<<<\s*|Nat\.shiftLeft\s+1\s+)\(?(\d+)\)?", l):
            e = int(m.group(1))
            if e > META_EXP_THRESHOLD * 4:
                in_def = cur_kind in ("def", "abbrev", "instance")
                add("ERROR" if (in_def and e >= BIG_EXP_ERROR) else "WARN", "shl-literal",
                    f"L{i}: closed `1 <<< {e}` inside {cur_kind or 'top level'}; "
                    + ("make the shift exponent a parameter instead of a closed literal" if in_def
                       else "keep it symbolic, never let simp/norm_num/whnf evaluate it"))
    for e, ls in sorted(pow_hits.items()):
        add("WARN", "pow-literal",
            f"closed power with exponent {e} x{len(ls)} (first L{ls[0]}); stays safe only while Meta's threshold "
            f"({META_EXP_THRESHOLD}) keeps it symbolic - never evaluate with simp/norm_num/omega, use decide +kernel")

    if re.search(r"\bset_option\s+exponentiation\.threshold\b", code):
        add("ERROR", "exp-threshold", "never raise exponentiation.threshold: whnf/simp/norm_num will materialise huge powers into m_whnf_cache")
    if re.search(r"(?m)^\s*set_option\s+maxHeartbeats\s+\d+\s*$", code):
        add("ERROR", "heartbeats", "bare file-level set_option maxHeartbeats (use `set_option maxHeartbeats N in` per declaration)")
    if re.search(r"\bset_option\s+maxRecDepth\s+\d{5,}\b", code):
        add("WARN", "recdepth", "very large maxRecDepth can turn a runaway whnf into a stack overflow")
    if re.search(r"\bset_option\s+Elab\.async\s+false\b", code):
        add("ERROR", "elab-async", "Elab.async false disables workers and runs everything on the 8 MiB Linux main stack")

    # ---- giant hex literals ---------------------------------------------------
    hex_runs = [len(m.group(0)) for m in re.finditer(r"0x[0-9a-fA-F]+", code)]
    if hex_runs:
        total = sum(hex_runs)
        if total >= HEX_TOTAL_ERROR:
            add("ERROR", "hex-total", f"{total / 1048576:.1f} MiB of hex literals (bloats memory and .olean)")
        if max(hex_runs) >= HEX_SINGLE_WARN:
            add("WARN", "hex-single", f"largest hex literal {max(hex_runs):,} chars; compute it in-kernel instead")

    # ---- reduce; rfl double-traversal trap ------------------------------------
    for i, l in enumerate(lines, 1):
        if re.search(r"(?<![\w.])reduce\s*;\s*rfl\b", l) and not re.search(r"conv\s*=>\s*rhs\s*;\s*reduce\b", l):
            add("ERROR", "reduce-rfl", f"L{i}: Mathlib `reduce; rfl` double-traverses; use `decide +kernel` or `conv => rhs; reduce; try exact rfl`")

    # ---- async kernel barrier hygiene -----------------------------------------
    dk = len(re.findall(r"\bdecide\s*\+\s*kernel\b", code))
    pl = len(re.findall(r"\bPLift\b", code))
    if dk >= 8 and pl == 0:
        add("ERROR", "no-barrier", f"{dk} decide +kernel with no PLift barrier: multi-threaded async kernel burst can OOM")
    else:
        add("PASS", "barrier", f"{dk} decide +kernel, {pl} PLift barrier mentions")


def main() -> int:
    ap = argparse.ArgumentParser(description="Static pre-commit scan for major Lean 4 memory/stack pitfalls.")
    ap.add_argument("lean_file", type=Path)
    args = ap.parse_args()

    scan(args.lean_file)
    order = {"ERROR": 0, "WARN": 1, "PASS": 2}
    for sev, tag, msg in sorted(findings, key=lambda f: order[f[0]]):
        print(f"[{sev:5s}] {tag}: {msg}")
    n_err = sum(1 for f in findings if f[0] == "ERROR")
    n_warn = sum(1 for f in findings if f[0] == "WARN")
    print(f"precheck: {n_err} error(s), {n_warn} warning(s)")
    return 1 if n_err else 0


if __name__ == "__main__":
    raise SystemExit(main())

