"""Tests for scripts/build_grh_stub.py (stdlib unittest, offline, mocked Lean)."""
from __future__ import annotations

import contextlib
import io
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import build_grh_stub  # noqa: E402


class BuildGrhStubTest(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        self.repo = self.root / "repo"
        (self.repo / "lean").mkdir(parents=True)
        self.out = self.root / "stub"
        self.runs: list[tuple[list[str], dict, Path]] = []

    def tearDown(self):
        self._tmp.cleanup()

    def fake_run(self, cmd, cwd=None, env=None, check=True):
        self.runs.append((list(cmd), dict(env or {}), Path(cwd)))
        target = Path(cmd[cmd.index("-o") + 1])
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(b"stub")
        return subprocess.CompletedProcess(args=cmd, returncode=0)

    def patch_lean(self):
        return [
            mock.patch.object(build_grh_stub, "project_env", return_value={"PATH": "/fake/bin"}),
            mock.patch.object(build_grh_stub, "find_exe", return_value="/fake/lean"),
            mock.patch.object(build_grh_stub, "lake_lean_path", return_value="/base/lean/path"),
            mock.patch.object(build_grh_stub.subprocess, "run", side_effect=self.fake_run),
        ]

    def run_main(self, argv: list[str]) -> tuple[int, str]:
        out = io.StringIO()
        with mock.patch.object(sys, "argv", ["build_grh_stub.py", *argv]):
            with contextlib.redirect_stdout(out):
                code = build_grh_stub.main()
        return code, out.getvalue()

    def test_writes_all_stub_modules_and_oleans(self):
        patches = self.patch_lean()
        for p in patches:
            p.start()
        try:
            code, out = self.run_main(["--repo", str(self.repo), "--out", str(self.out)])
        finally:
            for p in reversed(patches):
                p.stop()
        self.assertEqual(code, 0)
        for module, _ in build_grh_stub.STUB_MODULES:
            src = self.out / f"{module}.lean"
            self.assertTrue(src.is_file(), module)
            self.assertIn("SCRATCH-ONLY STUB", src.read_text(encoding="utf-8"))
            self.assertTrue((self.out / f"{module}.olean").is_file(), module)
        self.assertIn("axiom riemannHypothesis", (self.out / "Main.lean").read_text(encoding="utf-8"))
        self.assertEqual(len(self.runs), len(build_grh_stub.STUB_MODULES))
        for cmd, _, cwd in self.runs:
            self.assertIn("-o", cmd)
            self.assertEqual(cwd, self.repo / "lean")
        self.assertIn("NEVER commit or submit", out)

    def test_lean_path_starts_with_output_directory(self):
        patches = self.patch_lean()
        for p in patches:
            p.start()
        try:
            self.run_main(["--repo", str(self.repo), "--out", str(self.out)])
        finally:
            for p in reversed(patches):
                p.stop()
        env = self.runs[0][1]
        self.assertTrue(env["LEAN_PATH"].startswith(str(self.out.resolve()) + os.pathsep))
        self.assertTrue(env["LEAN_PATH"].endswith("/base/lean/path"))

    def test_lean_failure_propagates(self):
        patches = [
            mock.patch.object(build_grh_stub, "project_env", return_value={}),
            mock.patch.object(build_grh_stub, "find_exe", return_value="/fake/lean"),
            mock.patch.object(build_grh_stub, "lake_lean_path", return_value=""),
            mock.patch.object(
                build_grh_stub.subprocess, "run",
                side_effect=subprocess.CalledProcessError(1, "lean"),
            ),
        ]
        for p in patches:
            p.start()
        try:
            with self.assertRaises(subprocess.CalledProcessError):
                self.run_main(["--repo", str(self.repo), "--out", str(self.out)])
        finally:
            for p in reversed(patches):
                p.stop()

    def test_every_stub_source_is_marked_scratch_only(self):
        for module, text in build_grh_stub.STUB_MODULES:
            self.assertIn("NEVER commit or submit", text, module)
            self.assertIn("SCRATCH-ONLY STUB", text, module)


if __name__ == "__main__":
    unittest.main()
