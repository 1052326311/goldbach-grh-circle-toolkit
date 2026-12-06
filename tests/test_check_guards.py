"""Tests for scripts/check_guards.py (stdlib unittest, offline, mocked subprocesses)."""
from __future__ import annotations

import contextlib
import io
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts import check_guards  # noqa: E402


def completed(code: int, out: str = "", err: str = "") -> subprocess.CompletedProcess:
    return subprocess.CompletedProcess(args=[], returncode=code, stdout=out, stderr=err)


def make_repo(root: Path) -> Path:
    repo = root / "repo"
    (repo / "tools").mkdir(parents=True)
    (repo / "tools" / "goldbach.py").write_text(
        "CALLS = []\n"
        "def local_check_proof(raw, gap, repo):\n"
        "    CALLS.append((raw, gap, str(repo)))\n",
        encoding="utf-8",
    )
    guard = repo / ".github" / "scripts" / "outside-guard.mjs"
    guard.parent.mkdir(parents=True)
    guard.write_text("// stub\n", encoding="utf-8")
    return repo


def make_proof(root: Path, text: str = "theorem t : True := trivial\n") -> Path:
    proof = root / "Proof.lean"
    proof.write_text(text, encoding="utf-8", newline="\n")
    return proof


def run_main(argv: list[str]) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with mock.patch.object(sys, "argv", ["check_guards.py", *argv]):
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = check_guards.main()
    return code, out.getvalue(), err.getvalue()


class ResolveNodeTest(unittest.TestCase):
    def test_existing_file_is_returned(self):
        with tempfile.TemporaryDirectory() as tmp:
            node = Path(tmp) / "node"
            node.write_text("#!/bin/sh\n", encoding="utf-8")
            self.assertEqual(check_guards._resolve_node(str(node)), str(node.resolve()))

    def test_name_is_looked_up_on_path(self):
        with mock.patch.object(check_guards.shutil, "which", return_value="/usr/bin/node"):
            self.assertEqual(check_guards._resolve_node("node"), "/usr/bin/node")

    def test_missing_binary_is_none(self):
        with mock.patch.object(check_guards.shutil, "which", return_value=None):
            self.assertIsNone(check_guards._resolve_node("definitely-not-a-node"))


class PrintFailureTest(unittest.TestCase):
    def test_reports_label_code_and_streams(self):
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            check_guards._print_failure("[2/3] imports", completed(3, "out text", "err text"))
        text = err.getvalue()
        self.assertIn("[2/3] imports FAILED (exit code 3):", text)
        self.assertIn("out text", text)
        self.assertIn("err text", text)


class MainTest(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        self.repo = make_repo(self.root)
        self.proof = make_proof(self.root)
        self.argv = [
            str(self.proof),
            "--repo", str(self.repo),
            "--module", "Conftest.Test",
            "--rel-path", "lean/Conftest/Test.lean",
        ]

    def tearDown(self):
        sys.modules.pop("goldbach", None)
        sys.path[:] = [p for p in sys.path if p != str(self.repo / "tools")]
        self._tmp.cleanup()

    def test_crlf_is_rejected_before_any_guard(self):
        proof = make_proof(self.root, "theorem t : True := trivial\r\n")
        code, _, err = run_main([
            str(proof), "--repo", str(self.repo),
            "--module", "Conftest.Test", "--rel-path", "lean/Conftest/Test.lean",
        ])
        self.assertEqual(code, 2)
        self.assertIn("CRLF line endings", err)

    def test_missing_node_returns_127(self):
        with mock.patch.object(check_guards, "_resolve_node", return_value=None):
            code, out, err = run_main(self.argv)
        self.assertEqual(code, 127)
        self.assertIn("not found in PATH", err)
        self.assertIn("[1/3]", out)

    def test_happy_path_runs_all_three_steps(self):
        runs: list[list[str]] = []

        def fake_run(cmd, capture_output=True, text=True):
            runs.append(list(cmd))
            return completed(0, "ok", "")

        with mock.patch.object(check_guards, "_resolve_node", return_value="/usr/bin/node"):
            with mock.patch.object(check_guards.subprocess, "run", side_effect=fake_run):
                code, out, err = run_main(self.argv + ["--community-imports", " A , B "])
        self.assertEqual(code, 0)
        self.assertIn("[1/3] goldbach.local_check_proof PASS", out)
        self.assertIn("[2/3] outside-guard.mjs imports PASS", out)
        self.assertIn("[3/3] outside-guard.mjs closure PASS", out)
        self.assertEqual(len(runs), 2)
        self.assertEqual(runs[0][2], "imports")
        self.assertEqual(runs[1][2], "closure")
        import goldbach  # type: ignore
        self.assertEqual(goldbach.CALLS[0][1]["module"], "Conftest.Test")
        self.assertEqual(goldbach.CALLS[0][1]["imports"], ["A", "B"])

    def test_imports_step_failure_propagates(self):
        with mock.patch.object(check_guards, "_resolve_node", return_value="/usr/bin/node"):
            with mock.patch.object(check_guards.subprocess, "run",
                                   return_value=completed(4, "", "bad imports")):
                code, out, err = run_main(self.argv)
        self.assertEqual(code, 4)
        self.assertIn("outside-guard.mjs imports FAILED", err)
        self.assertIn("bad imports", err)
        self.assertNotIn("[3/3]", out)

    def test_closure_step_failure_propagates(self):
        results = [completed(0, "ok", ""), completed(5, "", "bad closure")]
        with mock.patch.object(check_guards, "_resolve_node", return_value="/usr/bin/node"):
            with mock.patch.object(check_guards.subprocess, "run", side_effect=results):
                code, out, err = run_main(self.argv)
        self.assertEqual(code, 5)
        self.assertIn("closure FAILED", err)
        self.assertIn("bad closure", err)


if __name__ == "__main__":
    unittest.main()
