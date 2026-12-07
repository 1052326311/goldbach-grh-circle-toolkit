"""Tests for scripts/check_tier1_imports.py (stdlib unittest, offline)."""
from __future__ import annotations

import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import check_tier1_imports  # noqa: E402


def make_tree(root: Path, files: dict[str, str]) -> Path:
    for rel, text in files.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8", newline="\n")
    return root


def run_main(argv: list[str]) -> tuple[int, str]:
    out = io.StringIO()
    with mock.patch.object(sys, "argv", ["check_tier1_imports.py", *argv]):
        with contextlib.redirect_stdout(out):
            code = check_tier1_imports.main()
    return code, out.getvalue()


class ScanTest(unittest.TestCase):
    def test_pure_imports_pass(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = make_tree(Path(tmp), {
                "lean/GoldbachCircleToolkit/A.lean": (
                    "import Mathlib\nimport Mathlib.Data.Finset.Card\n"
                    "import GoldbachCircleToolkit.B\n"
                ),
                "lean/GoldbachCircleToolkit/B.lean": "import Mathlib\n",
            })
            self.assertEqual(check_tier1_imports.scan(root), [])

    def test_conjectures_import_is_flagged(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = make_tree(Path(tmp), {
                "lean/GoldbachCircleToolkit/A.lean": (
                    "import Mathlib\nimport Conjectures.Goldbach.Endgame\n"
                ),
            })
            problems = check_tier1_imports.scan(root)
            self.assertEqual(len(problems), 1)
            self.assertIn("Conjectures.Goldbach.Endgame", problems[0])

    def test_grh_library_imports_are_flagged(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = make_tree(Path(tmp), {
                "lean/GoldbachCircleToolkit/A.lean": "import Main\nimport New.Main\n",
            })
            problems = check_tier1_imports.scan(root)
            self.assertEqual(len(problems), 2)

    def test_comment_imports_are_ignored(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = make_tree(Path(tmp), {
                "lean/GoldbachCircleToolkit/A.lean": (
                    "/-\nimport Conjectures.Hidden\n-/\n"
                    "-- import Main\nimport Mathlib\n"
                ),
            })
            self.assertEqual(check_tier1_imports.scan(root), [])

    def test_non_lean_files_are_ignored(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = make_tree(Path(tmp), {
                "lean/GoldbachCircleToolkit/README.md": "import Conjectures.X\n",
                "lean/GoldbachCircleToolkit/A.lean": "import Mathlib\n",
            })
            self.assertEqual(check_tier1_imports.scan(root), [])

    def test_missing_directory_is_reported(self):
        with tempfile.TemporaryDirectory() as tmp:
            problems = check_tier1_imports.scan(Path(tmp))
            self.assertEqual(len(problems), 1)
            self.assertIn("missing-dir", problems[0])

    def test_tier2_is_out_of_scope(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = make_tree(Path(tmp), {
                "lean/GoldbachCircleToolkit/A.lean": "import Mathlib\n",
                "lean/TwistedPrimeSumGRH/T.lean": "import Conjectures.Goldbach.Endgame\n",
            })
            self.assertEqual(check_tier1_imports.scan(root), [])


class MainTest(unittest.TestCase):
    def test_pass_returns_zero(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = make_tree(Path(tmp), {
                "lean/GoldbachCircleToolkit/A.lean": "import Mathlib\n",
            })
            code, out = run_main(["--root", str(root)])
        self.assertEqual(code, 0)
        self.assertIn("PASS", out)

    def test_failure_returns_one_and_lists_import(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = make_tree(Path(tmp), {
                "lean/GoldbachCircleToolkit/A.lean": "import Conjectures.Goldbach.Endgame\n",
            })
            code, out = run_main(["--root", str(root)])
        self.assertEqual(code, 1)
        self.assertIn("[foreign-import]", out)
        self.assertIn("Conjectures.Goldbach.Endgame", out)


if __name__ == "__main__":
    unittest.main()
