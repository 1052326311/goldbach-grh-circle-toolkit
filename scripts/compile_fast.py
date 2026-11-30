#!/usr/bin/env python3
"""Fast incremental Lean 4 typechecker using cached LEAN_PATH and optional local stub/module layers.

Independently authored for rapid Lean 4.36.0 development iteration.
"""
from __future__ import annotations

import argparse
import os
import subprocess
import sys
from pathlib import Path


def find_exe(name: str, elan_home: Path | None) -> str:
    if elan_home:
        ext = ".exe" if os.name == "nt" else ""
        cand = elan_home / "bin" / f"{name}{ext}"
        if cand.exists():
            return str(cand)
    return name


def main() -> int:
    ap = argparse.ArgumentParser(description="Fast incremental Lean typechecker")
    ap.add_argument("file", type=Path, help="Lean file to typecheck")
    ap.add_argument("--repo", required=True, type=Path, help="Path to local goldbach-proofs checkout (for lean-toolchain & .lake)")
    ap.add_argument("--stub-dir", type=Path, default=None, help="Optional scratch GRH stub directory (prepended to LEAN_PATH)")
    ap.add_argument("--cache-lean-path", type=Path, default=None, help="Optional cached LEAN_PATH file")
    ap.add_argument("--elan-home", type=Path, default=Path(os.environ["ELAN_HOME"]) if "ELAN_HOME" in os.environ else None)
    ap.add_argument("--olean-out", type=Path, default=None, help="Optional -o output path to emit an .olean for layered compilation")
    ap.add_argument("extra", nargs=argparse.REMAINDER, help="Extra args passed to lean (prefix with --)")
    args = ap.parse_args()

    src = args.file.resolve()
    lean_dir = args.repo.resolve() / "lean"
    toolchain = (lean_dir / "lean-toolchain").read_text(encoding="utf-8").strip()

    env = os.environ.copy()
    if args.elan_home:
        env["ELAN_HOME"] = str(args.elan_home)
        env["PATH"] = str(args.elan_home / "bin") + os.pathsep + env.get("PATH", "")
    env["ELAN_TOOLCHAIN"] = toolchain

    lake_exe = find_exe("lake", args.elan_home)
    lean_exe = find_exe("lean", args.elan_home)

    if args.cache_lean_path and args.cache_lean_path.exists():
        base_lean_path = args.cache_lean_path.read_text(encoding="utf-8").strip()
    else:
        base_lean_path = subprocess.check_output(
            [lake_exe, "env", sys.executable, "-c", "import os; print(os.environ.get('LEAN_PATH', ''))"],
            cwd=lean_dir,
            env=env,
            text=True,
        ).strip()
        if args.cache_lean_path:
            args.cache_lean_path.parent.mkdir(parents=True, exist_ok=True)
            args.cache_lean_path.write_text(base_lean_path, encoding="utf-8")

    parts = []
    if args.stub_dir:
        parts.append(str(args.stub_dir.resolve()))
    parts.append(str(src.parent))
    parts.append(base_lean_path)
    env["LEAN_PATH"] = os.pathsep.join(parts)

    extra = [a for a in args.extra if a != "--"]
    cmd = [lean_exe, "-R", str(src.parent)]
    if args.olean_out:
        cmd.extend(["-o", str(args.olean_out.resolve())])
    cmd.extend(extra)
    cmd.append(str(src))

    print(f"Typechecking {src.name} ...")
    res = subprocess.run(cmd, cwd=lean_dir, env=env, capture_output=True, text=True)
    if res.stdout:
        print(res.stdout, end="")
    if res.stderr:
        print(res.stderr, end="", file=sys.stderr)
    print(f"Exit code: {res.returncode}")
    return res.returncode


if __name__ == "__main__":
    raise SystemExit(main())
