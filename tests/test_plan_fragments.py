#!/usr/bin/env python3
"""Regression tests for ``scripts/plan_fragments.py`` (Issue #20).

Run from the repository root:
  python -m unittest discover -s tests -p test_plan_fragments.py -v
"""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT = REPO_ROOT / "scripts" / "plan_fragments.py"
CATALOG = REPO_ROOT / "docs" / "tool_catalog.json"

sys.path.insert(0, str(SCRIPT.parent))
from plan_fragments import PlanError, plan_fragments  # noqa: E402  (after sys.path tweak)


def _entry(entry_id: str, imports: list[str], module: str | None = None) -> dict:
    """Build one synthetic ``kind == "lean"`` catalog entry."""
    return {
        "id": entry_id,
        "kind": "lean",
        "path": f"lean/Synthetic/{entry_id}.lean",
        "import": module if module is not None else f"Demo.{entry_id}",
        "imports": imports,
    }


def _catalog(*entries: dict) -> dict:
    return {"schema_version": 1, "entries": list(entries)}


def _diamond_catalog() -> dict:
    """D imports B and C; B and C both import A (a small diamond)."""
    return _catalog(
        _entry("A", ["Mathlib"]),
        _entry("B", ["Mathlib", "Demo.A"]),
        _entry("C", ["Mathlib", "Demo.A"]),
        _entry("D", ["Mathlib", "Demo.B", "Demo.C"]),
    )


def _run_cli(*args: str, cwd: Path) -> subprocess.CompletedProcess:
    """Run the planner CLI from an unrelated working directory, using an absolute script path."""
    return subprocess.run(
        [sys.executable, str(SCRIPT), *args],
        cwd=str(cwd),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=120,
    )


class RealCatalogCliTest(unittest.TestCase):
    """Integration tests against this repository's real ``docs/tool_catalog.json``."""

    def test_fejer_sampling_plan_is_exact(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            proc = _run_cli("--module", "FejerSamplingKit", cwd=Path(tmp))
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(proc.stdout.strip(), '["FareySobolevKit", "FejerSamplingKit"]')
        self.assertEqual(json.loads(proc.stdout), ["FareySobolevKit", "FejerSamplingKit"])
        self.assertEqual(proc.stderr, "")
        self.assertEqual(len(proc.stdout.splitlines()), 1)

    def test_unknown_module_exits_non_zero(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            proc = _run_cli("--module", "NoSuchKit", cwd=Path(tmp))
        self.assertNotEqual(proc.returncode, 0)
        self.assertEqual(proc.stdout.strip(), "")
        self.assertIn("NoSuchKit", proc.stderr)
        self.assertIn("unknown target module", proc.stderr)

    def test_external_community_dependency_exits_non_zero(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            proc = _run_cli("--module", "TwistedPrimeSumGRH", cwd=Path(tmp))
        self.assertNotEqual(proc.returncode, 0)
        self.assertEqual(proc.stdout.strip(), "")
        self.assertIn("TwistedPrimeSumGRH", proc.stderr)
        self.assertIn("Conjectures.Goldbach.GmSmoothedExplicitFormula", proc.stderr)
        self.assertIn("external", proc.stderr)

    def test_planable_modules_plan_dependencies_first(self) -> None:
        catalog = json.loads(CATALOG.read_text(encoding="utf-8"))
        lean_entries = [entry for entry in catalog["entries"] if entry.get("kind") == "lean"]
        module_to_id = {entry["import"]: entry["id"] for entry in lean_entries}
        by_id = {entry["id"]: entry for entry in lean_entries}
        # Do not pin which modules are unplanable: the catalog grows over time. Any target
        # whose closure reaches a community module must fail with the external-module
        # diagnostic (covered by the CLI test above), and every other target must produce a
        # valid dependency-first plan. A "missing local dependency" error is never tolerated.
        for entry in lean_entries:
            with self.subTest(module=entry["id"]):
                try:
                    plan = plan_fragments(catalog, entry["id"])
                except PlanError as exc:
                    self.assertIn("external module", str(exc))
                    self.assertIn(entry["id"], str(exc))
                    continue
                self.assertEqual(plan[-1], entry["id"], "target must be last")
                self.assertEqual(len(plan), len(set(plan)), "shared ancestors must occur once")
                position = {module_id: index for index, module_id in enumerate(plan)}
                for module_id in plan:
                    for import_name in by_id[module_id]["imports"]:
                        if import_name in module_to_id:
                            self.assertLess(position[module_to_id[import_name]], position[module_id])


class SyntheticGraphTest(unittest.TestCase):
    """Deterministic small-graph regressions that do not depend on the real catalog."""

    def test_diamond_plan_is_exact_and_target_last(self) -> None:
        plan = plan_fragments(_diamond_catalog(), "D")
        self.assertEqual(plan, ["A", "B", "C", "D"])
        self.assertEqual(len(plan), len(set(plan)))
        self.assertEqual(plan[-1], "D")

    def test_diamond_order_respects_all_edges(self) -> None:
        catalog = _diamond_catalog()
        plan = plan_fragments(catalog, "D")
        position = {module_id: index for index, module_id in enumerate(plan)}
        module_to_id = {entry["import"]: entry["id"] for entry in catalog["entries"]}
        for entry in catalog["entries"]:
            for import_name in entry["imports"]:
                if import_name in module_to_id:
                    self.assertLess(position[module_to_id[import_name]], position[entry["id"]])

    def test_cycle_raises(self) -> None:
        catalog = _catalog(
            _entry("A", ["Mathlib", "Demo.B"]),
            _entry("B", ["Mathlib", "Demo.A"]),
        )
        with self.assertRaises(PlanError) as ctx:
            plan_fragments(catalog, "A")
        message = str(ctx.exception)
        self.assertIn("cycle", message)
        self.assertIn("A", message)
        self.assertIn("B", message)

    def test_self_cycle_raises(self) -> None:
        catalog = _catalog(_entry("A", ["Mathlib", "Demo.A"]))
        with self.assertRaises(PlanError) as ctx:
            plan_fragments(catalog, "A")
        self.assertIn("cycle", str(ctx.exception))

    def test_unknown_target_raises(self) -> None:
        with self.assertRaises(PlanError) as ctx:
            plan_fragments(_diamond_catalog(), "Ghost")
        self.assertIn("unknown target module", str(ctx.exception))
        self.assertIn("Ghost", str(ctx.exception))

    def test_external_community_dependency_raises(self) -> None:
        catalog = _catalog(
            _entry("A", ["Mathlib"]),
            _entry("E", ["Mathlib", "Demo.A", "Conjectures.Goldbach.GmSmoothedExplicitFormula"]),
        )
        with self.assertRaises(PlanError) as ctx:
            plan_fragments(catalog, "E")
        message = str(ctx.exception)
        self.assertIn("E", message)
        self.assertIn("Conjectures.Goldbach.GmSmoothedExplicitFormula", message)
        self.assertIn("external", message)

    def test_missing_local_dependency_raises(self) -> None:
        catalog = _catalog(_entry("A", ["Mathlib", "Demo.MissingKit"]))
        with self.assertRaises(PlanError) as ctx:
            plan_fragments(catalog, "A")
        message = str(ctx.exception)
        self.assertIn("Demo.MissingKit", message)
        self.assertIn("missing local dependency", message)

    def test_cli_reads_default_catalog_outside_working_directory(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            other_cwd = Path(tmp) / "elsewhere"
            other_cwd.mkdir()
            proc = _run_cli("--module", "FejerSamplingKit", cwd=other_cwd)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(json.loads(proc.stdout), ["FareySobolevKit", "FejerSamplingKit"])

    def test_cli_accepts_explicit_catalog_from_any_directory(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            catalog_path = Path(tmp) / "catalog.json"
            catalog_path.write_text(json.dumps(_diamond_catalog()), encoding="utf-8")
            other_cwd = Path(tmp) / "elsewhere"
            other_cwd.mkdir()
            proc = _run_cli("--module", "D", "--catalog", str(catalog_path), cwd=other_cwd)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(json.loads(proc.stdout), ["A", "B", "C", "D"])


if __name__ == "__main__":
    unittest.main()
