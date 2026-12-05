#!/usr/bin/env python3
"""Memory-walled full single-file compile that mimics CI memory limits (bundled lean_gate).

Runs `lean --threads=N --tstack=8192 FILE` under a Windows Job Object memory wall and reports
wall time, PeakPWS (private working set), and PeakCommit. Run with both multi-threaded and
single-threaded settings when CI retries single-threaded on OOM:
  1) --threads 16 : multi-threaded burst peak
  2) --threads 1  : low-concurrency / single-thread fallback wall time

Environment overrides (no code edits needed):
  LEAN_BIN   path to lean.exe (defaults to `lean` on PATH)
  LEAN_ROOT  Lean project dir with lean-toolchain / lakefile.* (auto-detected from file path)

Usage:
  python -B mem_gate.py FILE.lean [--threads 16] [--cap-gib 16]
                        [--root-theorem MyModule.myTheorem] [--timeout-min 60]
"""
from __future__ import annotations

import argparse
import os
import pathlib
import shutil
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import lean_gate  # noqa: E402

HEADROOM = 0.85  # keep PeakCommit under 85% of the memory cap


def find_lean_root(start: pathlib.Path) -> pathlib.Path:
    for p in (start, *start.parents):
        if any((p / marker).exists() for marker in ("lean-toolchain", "lakefile.lean", "lakefile.toml")):
            return p
    return pathlib.Path.cwd()


def configure_paths(src: pathlib.Path) -> None:
    if os.environ.get("LEAN_BIN"):
        lean_gate.LEAN_BIN = pathlib.Path(os.environ["LEAN_BIN"])
    else:
        found = shutil.which("lean")
        if found:
            lean_gate.LEAN_BIN = pathlib.Path(found)

    if os.environ.get("LEAN_ROOT"):
        lean_gate.LEAN_ROOT = pathlib.Path(os.environ["LEAN_ROOT"])
    else:
        lean_gate.LEAN_ROOT = find_lean_root(src.parent)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("lean_file", type=pathlib.Path)
    ap.add_argument("--threads", type=int, default=16)
    ap.add_argument("--cap-gib", type=float, default=16.0, help="memory cap in GiB (default: 16)")
    ap.add_argument("--root-theorem", default=None, help="append #print axioms for this theorem")
    ap.add_argument("--timeout-min", type=float, default=60.0, help="compile time limit in minutes (default: 60)")
    args = ap.parse_args()

    src = args.lean_file.resolve()
    configure_paths(src)
    cap = args.cap_gib
    text = src.read_text(encoding="utf-8")
    check = src
    if args.root_theorem:
        check = src.with_name(src.stem + f"_gate_t{args.threads}.lean")
        check.write_text(text.rstrip() + f"\n\n#print axioms {args.root_theorem}\n", encoding="utf-8", newline="\n")

    log = src.with_name(src.stem + f"_gate_t{args.threads}.log")
    env = lean_gate.build_lean_env()
    rc, rec, out = lean_gate.run_gated(
        cmd=[str(lean_gate.LEAN_BIN), f"--threads={args.threads}", "--tstack=8192", str(check)],
        cwd=lean_gate.LEAN_ROOT, env=env, label=f"memgate_t{args.threads}", log_path=log,
        timeout_s=args.timeout_min * 60.0,
        max_commit_bytes=int(cap * 1024**3), max_pws_bytes=int(cap * 1024**3),
        source_file=check, skip_cpu_wait=True, precheck_skeleton=False,
    )
    pws = rec.get("peak_private_working_set_gib", 0.0)
    commit = rec.get("peak_commit_gib", 0.0)
    errs = [l for l in out.splitlines() if "error:" in l]
    wall = rec.get("wall_s", 0.0)
    ok_mem = commit <= cap * HEADROOM
    ok_time = wall <= args.timeout_min * 60.0 * 0.9
    print(f"[MEMGATE] rc={rc} threads={args.threads} wall={wall / 60:.1f}min PeakPWS={pws:.2f}GiB "
          f"PeakCommit={commit:.2f}GiB cap={cap:.0f}GiB errs={len(errs)}")
    print(f"[MEMGATE] memory headroom {'OK' if ok_mem else 'TOO TIGHT'} (<= {HEADROOM:.0%} of cap), "
          f"time {'OK' if ok_time else 'TOO TIGHT'} (<= 90% of {args.timeout_min:.0f} min)")
    for l in out.splitlines():
        if "depends on axioms" in l:
            print("  AXIOMS:", l.strip())
    if rec.get("killed_reason"):
        print("  KILLED:", rec["killed_reason"])
    for l in errs[:15]:
        print("  ERR:", l[:200])
    return 0 if (rc == 0 and ok_mem and ok_time and not errs) else 1


if __name__ == "__main__":
    raise SystemExit(main())

