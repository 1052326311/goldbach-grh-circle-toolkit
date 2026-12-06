"""Rebuild the Lean components of the class-mass perturbation note and audit their axioms."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
TOOLKIT_LEAN = HERE.parents[2] / "lean"
TOOLKIT_IMPORTS = ("FareySobolevKit", "ContinuousParsevalTrigKit", "ClassMassPerturbations")
PAPERLIB_RESEARCH_MODULES = {
    "ClassMassRealification",
    "ClassMassRealChernoff",
    "ClassMassChernoffTransport",
    "ClassMassUnconditional",
}
PAPERLIB_AUDIT = {
    "PaperLib.Probability.Concentration.MatrixChernoff": ["Matrix.matrix_chernoff_lambdaMax_ge"],
    "PaperLib.Analysis.Matrix.GoldenThompson": ["Matrix.re_trace_exp_add_le_re_trace_exp_mul_exp"],
}
LEAN_VERSION = "4.36.0"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB_COMMIT = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def add_toolchain_arguments(parser):
    parser.add_argument("--project", required=True, type=Path, help="Lean project with the locked Mathlib cache")
    parser.add_argument("--lake", default="lake", help="path to the locked Lake executable")


def locked_lean_environment(project, lake_argument):
    lake = shutil.which(lake_argument)
    if lake is None:
        raise SystemExit("Lake was not found. Pass --lake with its path.")

    toolchain = (project / "lean-toolchain").read_text(encoding="utf-8").strip()
    if toolchain != f"leanprover/lean4:v{LEAN_VERSION}":
        raise SystemExit(f"Unexpected project toolchain: {toolchain}")
    manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib = next(pkg for pkg in manifest["packages"] if pkg["name"] == "mathlib")
    mathlib_dir = project / manifest["packagesDir"] / "mathlib"
    revision = subprocess.check_output(
        ["git", "-C", str(mathlib_dir), "rev-parse", "HEAD"], encoding="utf-8",
    ).strip()
    if mathlib["rev"] != MATHLIB_COMMIT or revision != MATHLIB_COMMIT:
        raise SystemExit(
            f"Expected locked Mathlib {MATHLIB_COMMIT}. Manifest: {mathlib['rev']}. Checkout: {revision}."
        )

    env = dict(os.environ, PYTHONUTF8="1")
    env.pop("LEAN_PATH", None)
    probe = "import json, os, shutil; print(json.dumps([shutil.which('lean'), os.environ['LEAN_PATH']]))"
    lean, search = json.loads(subprocess.check_output(
        [os.path.abspath(lake), "env", sys.executable, "-c", probe], cwd=project, env=env, encoding="utf-8",
    ))
    if lean is None:
        raise SystemExit("Lake did not provide a Lean executable")
    version = subprocess.check_output([lean, "--version"], cwd=project, env=env, encoding="utf-8").strip()
    if f"version {LEAN_VERSION}," not in version or LEAN_COMMIT not in version:
        raise SystemExit(f"Unexpected Lean executable: {version}")
    print(f"{version}. Mathlib {revision}", flush=True)
    env["LEAN_PATH"] = search
    return lean, env


def audit_declarations(lean, project, env, probe_file, modules):
    symbols = [symbol for module_symbols in modules.values() for symbol in module_symbols]
    probe_file.write_text(
        "".join(f"import {module}\n" for module in modules)
        + "".join(f"#print axioms {symbol}\n" for symbol in symbols),
        encoding="utf-8", newline="\n",
    )
    result = subprocess.run(
        [lean, "-DwarningAsError=true", str(probe_file)],
        cwd=project, env=env, encoding="utf-8", stdout=subprocess.PIPE,
    )
    output = result.stdout
    print(output, end="", flush=True)
    result.check_returncode()
    for symbol in symbols:
        name = re.escape(f"'{symbol}'")
        report = re.search(rf"{name} depends on axioms:\s*\[([^\]]*)\]", output)
        if report is not None and {a.strip() for a in report[1].split(",") if a.strip()} <= ALLOWED:
            continue
        if re.search(rf"{name} does not depend on any axioms", output):
            continue
        raise SystemExit(f"Unexpected or missing axiom report for {symbol}")
    return len(symbols)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    add_toolchain_arguments(parser)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--paperlib-build", type=Path,
        help="directory with PaperLib and TauCeti oleans, produced by build_paperlib_chernoff.py for the full audit",
    )
    mode.add_argument(
        "--conditional-only", action="store_true",
        help="audit the Mathlib-only conditional results (the default without --paperlib-build)",
    )
    args = parser.parse_args()
    conditional_only = args.paperlib_build is None
    project = args.project.resolve()
    lean, base_env = locked_lean_environment(project, args.lake)

    external_audit = {}
    if args.paperlib_build is not None:
        paperlib = args.paperlib_build.resolve()
        for module in PAPERLIB_AUDIT:
            relative = Path(*module.split(".")).with_suffix(".olean")
            if not (paperlib / relative).is_file():
                parser.error(f"Missing {relative} under {paperlib}. See build_paperlib_chernoff.py --help.")
        external_audit = PAPERLIB_AUDIT
        base_env["LEAN_PATH"] += os.pathsep + str(paperlib)

    sources = {path.stem for path in HERE.glob("*.lean")}
    audit = json.loads((HERE / "lean-audit.json").read_text(encoding="utf-8"))
    if conditional_only:
        sources -= PAPERLIB_RESEARCH_MODULES
        audit = {name: symbols for name, symbols in audit.items() if name not in PAPERLIB_RESEARCH_MODULES}
    elif not PAPERLIB_RESEARCH_MODULES <= sources:
        missing = ", ".join(sorted(PAPERLIB_RESEARCH_MODULES - sources))
        raise SystemExit(f"Missing Lean modules for the full audit: {missing}")
    if set(audit) != sources:
        missing = ", ".join(sorted(sources - audit.keys())) or "none"
        extra = ", ".join(sorted(audit.keys() - sources)) or "none"
        raise SystemExit(f"The audit manifest must cover the selected Lean files. Missing: {missing}. Extra: {extra}.")

    with TemporaryDirectory(prefix="class-mass-lean-") as temporary:
        build = Path(temporary)
        env = dict(base_env, LEAN_PATH=str(build) + os.pathsep + base_env["LEAN_PATH"])
        if external_audit:
            audit_declarations(lean, project, env, build / "CheckPaperLibAxioms.lean", external_audit)
        (build / "GoldbachCircleToolkit").mkdir()
        for name in TOOLKIT_IMPORTS:
            relative = Path("GoldbachCircleToolkit") / f"{name}.lean"
            subprocess.run(
                [lean, "-DwarningAsError=true", "-R", str(TOOLKIT_LEAN),
                 "-o", str((build / relative).with_suffix(".olean")), str(TOOLKIT_LEAN / relative)],
                cwd=project, env=env, check=True,
            )
        for name in audit:
            source = HERE / f"{name}.lean"
            print(f"Building {name}", flush=True)
            subprocess.run(
                [lean, "-DwarningAsError=true", "-R", str(HERE), "-o", str(build / f"{name}.olean"), str(source)],
                cwd=project, env=env, check=True,
            )
        count = audit_declarations(lean, project, env, build / "CheckAxioms.lean", audit)
    if external_audit:
        count += sum(map(len, external_audit.values()))
    scope = "conditional" if conditional_only else "full"
    print(f"Verified {len(audit)} research modules in {scope} mode and audited {count} declarations.")


if __name__ == "__main__":
    main()
