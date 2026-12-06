#!/usr/bin/env python3
"""Regression tests for verify.py --build-dir resolution (#362).

Every lean invocation inside verify.py runs with cwd=project_dir (the Lean
checkout), so a relative --build-dir that is not resolved against the caller
runs lands somewhere else: -o, LEAN_PATH and the audit source are all
re-interpreted relative to project_dir, which reproduces the very
`failed to create file` this option is meant to work around.

Run from the repository root:
  python -m unittest discover -s tests -p test_verify_build_dir.py -v
"""
from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import resolve_build_dir  # noqa: E402


class ResolveBuildDirTest(unittest.TestCase):
    def test_relative_path_is_resolved_against_the_caller_cwd(self) -> None:
        # A bare name must not stay relative: lean would read it under project_dir.
        original = Path.cwd()
        with tempfile.TemporaryDirectory() as tmp:
            try:
                import os
                os.chdir(tmp)
                resolved = resolve_build_dir(Path("relout"))
            finally:
                os.chdir(original)
        self.assertTrue(resolved.is_absolute(), resolved)
        self.assertEqual(resolved.name, "relout")

    def test_nested_directories_are_created(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "a" / "b" / "c"
            self.assertFalse(target.exists())
            resolved = resolve_build_dir(target)
            self.assertTrue(resolved.is_dir())
            self.assertEqual(resolved, target.resolve())

    def test_existing_file_is_rejected_with_its_path(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            blocker = Path(tmp) / "not-a-dir"
            blocker.write_text("x", encoding="utf-8")
            with self.assertRaises(ValueError) as ctx:
                resolve_build_dir(blocker)
            self.assertIn(str(blocker.resolve()), str(ctx.exception))
            self.assertIn("not a directory", str(ctx.exception))

    def test_absolute_path_is_returned_unchanged(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "abs"
            self.assertEqual(resolve_build_dir(target), target.resolve())

    def test_existing_directory_is_reused(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "reuse"
            target.mkdir()
            (target / "keep.txt").write_text("x", encoding="utf-8")
            self.assertEqual(resolve_build_dir(target), target.resolve())
            self.assertTrue((target / "keep.txt").is_file(), "existing contents must survive")


if __name__ == "__main__":
    unittest.main()
