"""Build the pinned PaperLib Chernoff import closure against the locked Mathlib cache."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time
from urllib.request import urlopen

from verify_lean import PAPERLIB_AUDIT, add_toolchain_arguments, audit_declarations, locked_lean_environment


PINS = {
    "PaperLib": ("google-deepmind/formal-papers", "91adefe6461210c45db016e24d90cbff62062886"),
    "TauCeti": ("TauCetiProject/TauCeti", "d91980bdc255e6e50506be147ad9bcb88eb9fcc0"),
    "Cslib": ("leanprover/cslib", "22b39634cb3dc80d829683ad1f65c5680b722309"),
}


def relative_file(module, suffix):
    return Path(*module.split(".")).with_suffix(suffix)


def fetch_module(module, source_root):
    repo, revision = PINS[module.split(".", 1)[0]]
    relative = relative_file(module, ".lean")
    url = f"https://raw.githubusercontent.com/{repo}/{revision}/{relative.as_posix()}"
    for attempt in range(3):
        try:
            with urlopen(url, timeout=30) as response:
                content = response.read()
            break
        except OSError:
            if attempt == 2:
                raise
            time.sleep(2 ** attempt)
    source = source_root / relative
    source.parent.mkdir(parents=True, exist_ok=True)
    source.write_bytes(content)
    return source


def import_closure(lean, project, base_env, source_root):
    for namespace in PINS:
        (source_root / namespace).mkdir(parents=True)
    # Lean resolves import paths here without requiring the corresponding oleans.
    env = dict(base_env, LEAN_PATH=str(source_root) + os.pathsep + base_env["LEAN_PATH"])

    def fetch_imports(module):
        source = fetch_module(module, source_root)
        paths = subprocess.check_output([lean, "--deps", str(source)], cwd=project, env=env, encoding="utf-8")
        imports = set()
        for line in paths.splitlines():
            path = Path(line)
            if path.is_relative_to(source_root):
                relative = path.relative_to(source_root).with_suffix("")
                imports.add(".".join(relative.parts))
        return imports

    graph = {}
    pending = set(PAPERLIB_AUDIT)
    with ThreadPoolExecutor(max_workers=12) as pool:
        while pending:
            modules = sorted(pending)
            graph.update(zip(modules, pool.map(fetch_imports, modules)))
            pending = set().union(*graph.values()) - graph.keys()
    return graph


def compile_closure(lean, project, env, sources, build, graph, jobs):
    def compile_module(module):
        source = sources / relative_file(module, ".lean")
        target = build / relative_file(module, ".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        options = ["-DwarningAsError=true"]
        if module.startswith("PaperLib."):
            options += ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"]
        subprocess.run(
            [lean, *options, "-R", str(sources), "-o", str(target), str(source)],
            cwd=project, env=env, check=True,
        )
        print(f"Built {module}", flush=True)

    done = set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while len(done) < len(graph):
            ready = sorted(module for module, imports in graph.items() if module not in done and imports <= done)
            if not ready:
                raise SystemExit("No remaining module can be built. Check the upstream import graph.")
            list(pool.map(compile_module, ready))
            done.update(ready)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    add_toolchain_arguments(parser)
    parser.add_argument("--output", required=True, type=Path, help="new directory for oleans, used by --paperlib-build")
    parser.add_argument("--jobs", default=4, type=int, help="maximum parallel Lean compilers (default: 4)")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    output = args.output.resolve()
    if output.exists():
        parser.error(f"--output must be a new directory: {output}")

    project = args.project.resolve()
    lean, base_env = locked_lean_environment(project, args.lake)
    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="paperlib-chernoff-", dir=output.parent) as temporary:
        stage = Path(temporary)
        sources = stage / "src"
        build = stage / "olean"
        graph = import_closure(lean, project, base_env, sources)
        for namespace in sorted({name.split(".", 1)[0] for name in graph}):
            repo, revision = PINS[namespace]
            print(f"{repo} at {revision}", flush=True)
        env = dict(base_env, LEAN_PATH=base_env["LEAN_PATH"] + os.pathsep + str(build))
        compile_closure(lean, project, env, sources, build, graph, args.jobs)
        audit_declarations(lean, project, env, stage / "CheckPaperLibAxioms.lean", PAPERLIB_AUDIT)
        build.rename(output)
    print(f"Built and audited {len(graph)} modules in {output}. Pass this directory to --paperlib-build.")


if __name__ == "__main__":
    main()
