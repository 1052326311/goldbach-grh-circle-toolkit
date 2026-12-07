#!/usr/bin/env python3
"""Inline the community imports of a Lean file into one Mathlib-only file.

Desk submissions may import at most 16 community modules (transitive closure). When a
proof needs more, people inline module sources by hand. This tool does it mechanically:

* it follows every non-kept `import` of the input recursively inside `--src` (the `lean/`
  directory of goldbach-proofs) and emits the module bodies in dependency order;
* each body is wrapped in `section` / `end`, so its `open`, `variable` and `set_option`
  commands stay local; sections left open at the end of a module (for example a leading
  `noncomputable section`) are closed;
* `private` declarations whose short name occurs in several inlined modules are renamed
  per module, because after inlining they share one file;
* kept imports (default `Mathlib`) are hoisted to the header.

Run `scripts/prune_decls.py` on the result to drop what the root theorem does not use.

Usage:
  python scripts/inline_imports.py Delivery.lean --src <goldbach-proofs>/lean -o Flat.lean
  python scripts/inline_imports.py Delivery.lean --src <goldbach-proofs>/lean --keep Mathlib --keep Main -o Flat.lean

Independently authored for goldbach-grh-circle-toolkit.
"""
from __future__ import annotations

import argparse
from collections.abc import Iterator
import re
import sys
from pathlib import Path

from assemble_module import _scan_header
from minify_lean import _source_parts

IMPORT = re.compile(r"^import\s+(\S+)\s*$")
OPENER = re.compile(r"^(?:noncomputable\s+)?(?:section|namespace|mutual)\b")
CLOSER = re.compile(r"^end\b")
PRIVATE = re.compile(r"\bprivate\s+(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance|structure|inductive)\s+([^\s(:{\[]+)")


def split_header(text: str) -> tuple[list[str], str]:
    """Read only the leading header, retaining comments and the entire body."""
    imports, comments, body = _scan_header(text)
    return [line.removeprefix("import ") for line in imports], "\n".join(
        part for part in (comments, body) if part
    )


def open_scopes(body: str) -> int:
    """Number of `section`/`namespace`/`mutual` scopes still open at the end of `body`."""
    depth = 0
    for ln in _code_mask(body).split("\n"):
        ln = ln.lstrip()
        if OPENER.match(ln):
            depth += 1
        elif CLOSER.match(ln) and depth:
            depth -= 1
    return depth


def _code_mask(body: str) -> str:
    """Keep code positions and line breaks while hiding comments and literals."""
    return "".join(part if kind == "code" else
                   "".join("\n" if char == "\n" else " " for char in part)
                   for kind, part in _source_parts(body))


def kept(mod: str, keep: list[str]) -> bool:
    return any(mod == k or mod.startswith(k + ".") for k in keep)


def collect(roots: list[str], src: Path, keep: list[str]) -> tuple[list[str], dict[str, str], set[str]]:
    """Dependency-ordered inlined modules, their bodies, and the kept imports they need."""
    order: list[str] = []
    bodies: dict[str, str] = {}
    hoisted: set[str] = set()
    state: dict[str, int] = {}

    frames: list[tuple[str, Iterator[str]]] = []

    def push(mod: str) -> None:
        if kept(mod, keep):
            hoisted.add(mod)
            return
        if state.get(mod) == 2:
            return
        if state.get(mod) == 1:
            raise SystemExit(f"import cycle through {mod}")
        path = src / (mod.replace(".", "/") + ".lean")
        if not path.exists():
            raise SystemExit(f"module source not found: {path} (add its prefix with --keep?)")
        state[mod] = 1
        deps, body = split_header(path.read_text(encoding="utf-8"))
        bodies[mod] = body
        frames.append((mod, iter(deps)))

    for r in roots:
        push(r)
        while frames:
            mod, dependencies = frames[-1]
            try:
                dependency = next(dependencies)
            except StopIteration:
                frames.pop()
                state[mod] = 2
                order.append(mod)
                continue
            push(dependency)
    return order, bodies, hoisted


def rename_shared_privates(order: list[str], bodies: dict[str, str], reserved_text: str = "") -> int:
    """Rename colliding code identifiers without changing literal/comment data.

    Qualified and interpolated references need a name resolver or an expression
    parser. Refuse those ambiguous cases before changing any module instead of
    silently emitting broken or semantically changed Lean code.
    """
    owners: dict[str, list[str]] = {}
    masks = {m: _code_mask(bodies[m]) for m in order}
    taken = {name for m in order for name in re.findall(r"[\w']+", bodies[m])}
    taken.update(re.findall(r"[\w']+", reserved_text))
    for m in order:
        for name in sorted(set(PRIVATE.findall(masks[m]))):
            owners.setdefault(name.rsplit(".", 1)[-1], []).append(m)
    renamed = 0
    replacements: dict[str, dict[str, str]] = {}
    for short, mods in owners.items():
        if len(mods) < 2:
            continue
        for k, m in enumerate(mods):
            token = re.compile(rf"(?<![\w']){re.escape(short)}(?![\w'])")
            if re.search(rf"\.{re.escape(short)}(?![\w'])", masks[m]):
                raise ValueError(f"Cannot safely rename qualified private reference {short} in {m}; "
                                 "rename it in the source module before inlining")
            offset = 0
            for kind, part in _source_parts(bodies[m]):
                if kind == "literal" and (
                    part == f"«{short}»" or
                    (offset > 0 and bodies[m][offset - 1] == "!" and token.search(part))
                ):
                    raise ValueError(f"Cannot safely rename private reference {short} inside a "
                                     f"quoted identifier or interpolated string in {m}; "
                                     "rename it in the source module before inlining")
                offset += len(part)
            fresh, suffix = f"{short}_m{k}", 0
            while fresh in taken:
                suffix += 1
                fresh = f"{short}_m{k}_{suffix}"
            taken.add(fresh)
            replacements.setdefault(m, {})[short] = fresh
            renamed += 1
    for m, names in replacements.items():
        pattern = re.compile(r"(?<![\w.'])(?:" + "|".join(map(re.escape, names)) + r")(?![\w'])")
        bodies[m] = "".join(pattern.sub(lambda match: names[match.group()], part)
                             if kind == "code" else part
                             for kind, part in _source_parts(bodies[m]))
    return renamed


def flatten(text: str, src: Path, keep: list[str]) -> str:
    roots, main_body = split_header(text)
    order, bodies, hoisted = collect(roots, src, keep)
    rename_shared_privates(order, bodies, reserved_text=main_body)
    parts = [f"import {m}" for m in sorted(hoisted)]
    for m in order:
        body = bodies[m].strip("\n")
        tail = ["end"] * open_scopes(body)
        parts.append("\n".join([f"\n-- inlined module {m}", "section", body, *tail, "end"]))
    parts.append(main_body.strip("\n") + "\n")
    return "\n".join(parts)


def main() -> int:
    ap = argparse.ArgumentParser(description="Inline community imports into one Mathlib-only Lean file")
    ap.add_argument("file", type=Path)
    ap.add_argument("--src", type=Path, required=True, help="source root of the modules, e.g. <goldbach-proofs>/lean")
    ap.add_argument("--keep", action="append", default=None, help="module prefix left as an import (default Mathlib)")
    ap.add_argument("-o", "--out", type=Path, required=True)
    args = ap.parse_args()
    keep = args.keep or ["Mathlib"]
    text = args.file.read_text(encoding="utf-8")
    try:
        out = flatten(text, args.src.resolve(), keep)
    except ValueError as exc:
        ap.error(str(exc))
    args.out.write_text(out, encoding="utf-8", newline="\n")
    roots, _ = split_header(text)
    order, _, hoisted = collect(roots, args.src.resolve(), keep)
    print(f"inlined {len(order)} modules; imports left: {sorted(hoisted)}; bytes {len(out.encode())}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
