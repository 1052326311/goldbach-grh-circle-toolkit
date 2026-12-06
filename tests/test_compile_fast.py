"""Tests for scripts/compile_fast.py (stdlib unittest, offline, mocked Lean)."""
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

import compile_fast  # noqa: E402


def run_main(argv: list[str]) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with mock.patch.object(sys, "argv", ["compile_fast.py", *argv]):
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = compile_fast.main()
    return code, out.getvalue(), err.getvalue()


class CompileFastTest(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        self.file = self.root / "Proof.lean"
        self.file.write_text("theorem t : True := trivial\n", encoding="utf-8", newline="\n")
        self.repo = self.root / "repo"
        (self.repo / "lean").mkdir(parents=True)
        self.stub = self.root / "stub"
        self.stub.mkdir()
        self.lib1 = self.root / "lib1"
        self.lib2 = self.root / "lib2"
        self.lib1.mkdir()
        self.lib2.mkdir()
        self.runs: list[tuple[list[str], dict, Path]] = []

    def tearDown(self):
        self._tmp.cleanup()

    def fake_run(self, cmd, cwd=None, env=None, capture_output=True, text=True):
        self.runs.append((list(cmd), dict(env or {}), Path(cwd)))
        return subprocess.CompletedProcess(args=cmd, returncode=0, stdout="", stderr="")

    def patch_lean(self, code: int = 0):
        def fake_run(cmd, cwd=None, env=None, capture_output=True, text=True):
            self.runs.append((list(cmd), dict(env or {}), Path(cwd)))
            return subprocess.CompletedProcess(args=cmd, returncode=code, stdout="", stderr="")

        return [
            mock.patch.object(compile_fast, "project_env", return_value={"PATH": "/fake/bin"}),
            mock.patch.object(compile_fast, "find_exe", return_value="/fake/lean"),
            mock.patch.object(compile_fast, "lake_lean_path", return_value="/base/lean/path"),
            mock.patch.object(compile_fast.subprocess, "run", side_effect=fake_run),
        ]

    def test_builds_lean_path_layers_and_command(self):
        patches = self.patch_lean()
        for p in patches:
            p.start()
        try:
            code, out, _ = run_main([
                str(self.file), "--repo", str(self.repo),
                "--stub-dir", str(self.stub),
                "-L", str(self.lib1), "-L", str(self.lib2),
                "--olean-out", str(self.root / "build" / "Proof.olean"),
                "--extra",
            ])
        finally:
            for p in reversed(patches):
                p.stop()
        self.assertEqual(code, 0)
        self.assertIn("Typechecking Proof.lean", out)
        cmd, env, cwd = self.runs[0]
        self.assertEqual(cmd[0], "/fake/lean")
        self.assertEqual(cmd[1:3], ["-R", str(self.file.parent)])
        self.assertIn("-o", cmd)
        self.assertEqual(cmd[-2:], ["--extra", str(self.file.resolve())])
        self.assertEqual(cwd, self.repo / "lean")
        parts = env["LEAN_PATH"].split(os.pathsep)
        self.assertEqual(parts[:4], [
            str(self.stub.resolve()), str(self.lib1.resolve()),
            str(self.lib2.resolve()), str(self.file.parent),
        ])
        self.assertEqual(parts[-1], "/base/lean/path")

    def test_default_root_is_file_parent_and_no_olean(self):
        patches = self.patch_lean()
        for p in patches:
            p.start()
        try:
            code, _, _ = run_main([str(self.file), "--repo", str(self.repo)])
        finally:
            for p in reversed(patches):
                p.stop()
        self.assertEqual(code, 0)
        cmd, _, _ = self.runs[0]
        self.assertEqual(cmd[1:3], ["-R", str(self.file.parent)])
        self.assertNotIn("-o", cmd)

    def test_extra_arguments_after_double_dash(self):
        patches = self.patch_lean()
        for p in patches:
            p.start()
        try:
            run_main([str(self.file), "--repo", str(self.repo), "--", "-D", "maxHeartbeats=0"])
        finally:
            for p in reversed(patches):
                p.stop()
        cmd, _, _ = self.runs[0]
        self.assertEqual(cmd[-3:], ["-D", "maxHeartbeats=0", str(self.file.resolve())])

    def test_caller_lean_path_is_appended(self):
        patches = self.patch_lean()
        for p in patches:
            p.start()
        try:
            with mock.patch.dict(os.environ, {"LEAN_PATH": "/caller/path"}):
                run_main([str(self.file), "--repo", str(self.repo)])
        finally:
            for p in reversed(patches):
                p.stop()
        parts = self.runs[0][1]["LEAN_PATH"].split(os.pathsep)
        self.assertIn("/caller/path", parts)
        self.assertEqual(parts[-2:], ["/caller/path", "/base/lean/path"])

    def test_failure_exit_code_is_returned(self):
        patches = self.patch_lean(code=7)
        for p in patches:
            p.start()
        try:
            code, out, _ = run_main([str(self.file), "--repo", str(self.repo)])
        finally:
            for p in reversed(patches):
                p.stop()
        self.assertEqual(code, 7)
        self.assertIn("Exit code: 7", out)


if __name__ == "__main__":
    unittest.main()
