#!/usr/bin/env python3
"""Pre-submission verifier: enforces strict LF, simulates full `import Mathlib`, and prints axioms.

Why this exists:
  Files compiled against a lightweight stub may pass locally but hit heartbeat limits or
  typeclass ambiguities when CI imports full `Mathlib` via real `Main.lean`. This verifier
  injects `import Mathlib` and `#print axioms <theorem>` into a temporary copy and checks
  strict axiom hygiene before submission.

Independently authored.
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path


def find_exe(name: str, elan_home: Path | None) -> str:
    if elan_home:
        ext = ".exe" if os.name == "nt" else ""
        cand = elan_home / "bin" / f"{name}{ext}"
        if cand.exists():
            return str(cand)
    return name


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify Lean file under full `import Mathlib` + #print axioms")
    ap.add_argument("file", type=Path, help="Assembled Lean proof file to verify")
    ap.add_argument("theorem", help="Fully-qualified theorem name (e.g., Conjectures.Goldbach.MyTheorem)")
    ap.add_argument("--repo", required=True, type=Path, help="Path to local goldbach-proofs checkout")
    ap.add_argument("--stub-dir", type=Path, default=None, help="Optional GRH stub dir (omit to use real repo Main.olean)")
    ap.add_argument("--cache-lean-path", type=Path, default=None, help="Optional cached LEAN_PATH file")
    ap.add_argument("--elan-home", type=Path, default=Path(os.environ["ELAN_HOME"]) if "ELAN_HOME" in os.environ else None)
    ap.add_argument("--inject-mathlib", action="store_true", help="Insert `import Mathlib` after `import Main` if not already present")
    ap.add_argument("--allowed-axioms", default="propext,Classical.choice,Quot.sound,LFunction_eq_zero_re",
                    help="Comma-separated allowlist of axioms (use propext,Classical.choice,Quot.sound for pure Mathlib)")
    args = ap.parse_args()

    src = args.file.resolve()
    raw = src.read_bytes()
    if b"\r" in raw:
        print(f"ERROR: CRLF line endings detected in {src}", file=sys.stderr)
        return 2

    text = raw.decode("utf-8")
    if args.inject_mathlib and "import Mathlib\n" not in text:
        if text.startswith("import Main\n"):
            mod_text = "import Main\nimport Mathlib\n" + text[len("import Main\n"):]
        else:
            mod_text = "import Mathlib\n" + text
    else:
        mod_text = text
    mod_text = mod_text.rstrip() + f"\n\n#print axioms {args.theorem}\n"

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

    parts = []
    if args.stub_dir:
        parts.append(str(args.stub_dir.resolve()))
    parts.append(str(src.parent))
    parts.append(base_lean_path)
    env["LEAN_PATH"] = os.pathsep.join(parts)

    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td) / f"_verify_{src.stem}.lean"
        tmp.write_bytes(mod_text.encode("utf-8"))
        print(f"Verifying {src.name} (theorem={args.theorem}, inject_mathlib={args.inject_mathlib}) ...")
        res = subprocess.run([lean_exe, "-R", str(td), str(tmp)], cwd=lean_dir, env=env, capture_output=True, text=True)

    if res.stdout:
        print(res.stdout, end="")
    if res.stderr:
        print(res.stderr, end="", file=sys.stderr)
    if res.returncode != 0:
        print(f"FAILED (exit code {res.returncode})", file=sys.stderr)
        return res.returncode

    allowed = {a.strip() for a in args.allowed_axioms.split(",") if a.strip()}
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", res.stdout)
    if not m:
        if "does not depend on any axioms" in res.stdout:
            found: set[str] = set()
        else:
            print("ERROR: Could not parse `#print axioms` output!", file=sys.stderr)
            return 3
    else:
        found = {a.strip() for a in m.group(1).split(",") if a.strip()}

    disallowed = found - allowed
    if disallowed:
        print(f"ERROR: Disallowed axioms found: {sorted(disallowed)} (allowed: {sorted(allowed)})", file=sys.stderr)
        return 4

    print(f"PASS! Axioms verified: {sorted(found)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
