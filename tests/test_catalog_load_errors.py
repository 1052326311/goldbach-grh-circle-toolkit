"""Help must work without catalog data; bad authoritative data must fail clearly."""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "scripts/tool_catalog.py"


class CatalogLoadErrorsTests(unittest.TestCase):
    def run_catalog(self, content, *args):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "docs").mkdir()
            (root / "docs/tool_catalog.json").write_text(content, encoding="utf-8")
            return subprocess.run([sys.executable, str(SCRIPT), "--root", str(root), *args],
                                  capture_output=True, encoding="utf-8", timeout=30)

    def test_help_does_not_load_a_broken_catalog(self):
        result = self.run_catalog("[]", "--help")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("--query", result.stdout)
        self.assertEqual(result.stderr, "")

    def test_bad_json_and_schema_fail_without_tracebacks(self):
        for content in ("{", "[]", '{"entries": {}}',
                        json.dumps({"entries": [None]}), json.dumps({"entries": [{"id": "bad"}]})):
            with self.subTest(content=content):
                result = self.run_catalog(content)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, "")
                self.assertIn("cannot load tool catalog", result.stderr)
                self.assertNotIn("Traceback", result.stderr)
