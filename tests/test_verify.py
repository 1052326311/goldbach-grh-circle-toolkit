"""Tests for verify.py module discovery and executable lookup (stdlib unittest, offline)."""
from __future__ import annotations

import os
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import verify  # noqa: E402


def make_tree(root: Path, files: dict[str, str]) -> Path:
    for rel, text in files.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8", newline="\n")
    return root / "lean"


def names(mods) -> list[str]:
    return [name for name, _ in mods]


class DiscoverOrderedModulesTest(unittest.TestCase):
    def test_dependencies_come_before_dependents(self):
        with tempfile.TemporaryDirectory() as tmp:
            lean = make_tree(Path(tmp), {
                "lean/GoldbachCircleToolkit/A.lean": "import GoldbachCircleToolkit.B\n",
                "lean/GoldbachCircleToolkit/B.lean": "import Mathlib\n",
            })
            self.assertEqual(
                names(verify.discover_ordered_modules(lean)),
                ["GoldbachCircleToolkit.B", "GoldbachCircleToolkit.A"],
            )

    def test_alphabetical_tie_break(self):
        with tempfile.TemporaryDirectory() as tmp:
            lean = make_tree(Path(tmp), {
                "lean/GoldbachCircleToolkit/C.lean": "import Mathlib\n",
                "lean/GoldbachCircleToolkit/A.lean": "import Mathlib\n",
                "lean/GoldbachCircleToolkit/B.lean": "import Mathlib\n",
            })
            self.assertEqual(
                names(verify.discover_ordered_modules(lean)),
                ["GoldbachCircleToolkit.A", "GoldbachCircleToolkit.B", "GoldbachCircleToolkit.C"],
            )

    def test_block_comment_imports_are_ignored(self):
        with tempfile.TemporaryDirectory() as tmp:
            lean = make_tree(Path(tmp), {
                "lean/GoldbachCircleToolkit/A.lean": (
                    "/-\nimport GoldbachCircleToolkit.C\n-/\n"
                    "import GoldbachCircleToolkit.B\nimport Mathlib\n"
                ),
                "lean/GoldbachCircleToolkit/B.lean": "import Mathlib\n",
                "lean/GoldbachCircleToolkit/C.lean": "import Mathlib\n",
            })
            self.assertEqual(
                names(verify.discover_ordered_modules(lean)),
                ["GoldbachCircleToolkit.B", "GoldbachCircleToolkit.A", "GoldbachCircleToolkit.C"],
            )

    def test_line_comment_imports_are_ignored(self):
        with tempfile.TemporaryDirectory() as tmp:
            lean = make_tree(Path(tmp), {
                "lean/GoldbachCircleToolkit/A.lean": (
                    "-- import GoldbachCircleToolkit.C\nimport Mathlib\n"
                ),
                "lean/GoldbachCircleToolkit/C.lean": "import Mathlib\n",
            })
            self.assertEqual(
                names(verify.discover_ordered_modules(lean)),
                ["GoldbachCircleToolkit.A", "GoldbachCircleToolkit.C"],
            )

    def test_unknown_and_self_imports_are_ignored(self):
        with tempfile.TemporaryDirectory() as tmp:
            lean = make_tree(Path(tmp), {
                "lean/GoldbachCircleToolkit/A.lean": (
                    "import GoldbachCircleToolkit.A\n"
                    "import GoldbachCircleToolkit.Missing\n"
                    "import Mathlib\n"
                ),
            })
            self.assertEqual(names(verify.discover_ordered_modules(lean)),
                             ["GoldbachCircleToolkit.A"])

    def test_import_after_code_is_not_counted(self):
        with tempfile.TemporaryDirectory() as tmp:
            lean = make_tree(Path(tmp), {
                "lean/GoldbachCircleToolkit/A.lean": (
                    "import Mathlib\n\ntheorem t : True := trivial\n"
                    "import GoldbachCircleToolkit.B\n"
                ),
                "lean/GoldbachCircleToolkit/B.lean": "import Mathlib\n",
            })
            self.assertEqual(
                names(verify.discover_ordered_modules(lean)),
                ["GoldbachCircleToolkit.A", "GoldbachCircleToolkit.B"],
            )

    def test_cycle_is_reported(self):
        with tempfile.TemporaryDirectory() as tmp:
            lean = make_tree(Path(tmp), {
                "lean/GoldbachCircleToolkit/A.lean": "import GoldbachCircleToolkit.B\n",
                "lean/GoldbachCircleToolkit/B.lean": "import GoldbachCircleToolkit.A\n",
            })
            with self.assertRaises(RuntimeError) as ctx:
                verify.discover_ordered_modules(lean)
            self.assertIn("Cyclic", str(ctx.exception))

    def test_missing_toolkit_directory(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(FileNotFoundError):
                verify.discover_ordered_modules(Path(tmp) / "lean")

    def test_empty_toolkit_directory(self):
        with tempfile.TemporaryDirectory() as tmp:
            lean = Path(tmp) / "lean"
            (lean / "GoldbachCircleToolkit").mkdir(parents=True)
            with self.assertRaises(RuntimeError):
                verify.discover_ordered_modules(lean)

    def test_examples_are_appended_after_kit_modules(self):
        with tempfile.TemporaryDirectory() as tmp:
            lean = make_tree(Path(tmp), {
                "lean/GoldbachCircleToolkit/A.lean": "import Mathlib\n",
                "lean/Examples/Y.lean": "import GoldbachCircleToolkit.A\n",
                "lean/Examples/X.lean": "import Mathlib\n",
                "lean/Examples.lean": "import Mathlib\n",
            })
            self.assertEqual(
                names(verify.discover_ordered_modules(lean)),
                ["GoldbachCircleToolkit.A", "Examples.X", "Examples.Y", "Examples"],
            )

    def test_non_lean_files_are_ignored(self):
        with tempfile.TemporaryDirectory() as tmp:
            lean = make_tree(Path(tmp), {
                "lean/GoldbachCircleToolkit/A.lean": "import Mathlib\n",
                "lean/GoldbachCircleToolkit/README.md": "# notes\n",
            })
            self.assertEqual(names(verify.discover_ordered_modules(lean)),
                             ["GoldbachCircleToolkit.A"])


class FindExeTest(unittest.TestCase):
    def test_explicit_path_wins(self):
        self.assertEqual(verify.find_exe("lean", Path("/custom/lean"), None), str(Path("/custom/lean")))

    def test_elan_home_binary_is_used_when_present(self):
        with tempfile.TemporaryDirectory() as tmp:
            home = Path(tmp)
            binary = home / "bin" / ("lean.exe" if os.name == "nt" else "lean")
            binary.parent.mkdir()
            binary.write_text("#!/bin/sh\n", encoding="utf-8")
            self.assertEqual(verify.find_exe("lean", None, home), str(binary))

    def test_falls_back_to_bare_name(self):
        with tempfile.TemporaryDirectory() as tmp:
            self.assertEqual(verify.find_exe("lean", None, Path(tmp)), "lean")


if __name__ == "__main__":
    unittest.main()
