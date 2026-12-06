"""Tests for scripts/build-agent-atlas.py pure helpers (stdlib unittest, offline)."""
from __future__ import annotations

import hashlib
import importlib.util
import json
import subprocess
import tempfile
import unittest
from datetime import datetime
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts" / "build-agent-atlas.py"

spec = importlib.util.spec_from_file_location("build_agent_atlas", SCRIPT)
atlas = importlib.util.module_from_spec(spec)
spec.loader.exec_module(atlas)


def manifest_digest(manifest) -> str:
    return hashlib.sha256(json.dumps(manifest, separators=(",", ":")).encode()).hexdigest()


class NowTest(unittest.TestCase):
    def test_returns_iso_timestamp_with_timezone(self):
        value = atlas.now()
        parsed = datetime.fromisoformat(value)
        self.assertIsNotNone(parsed.tzinfo)


class PutTest(unittest.TestCase):
    def test_writes_compact_json_and_replaces_atomically(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "out.json"
            path.write_text("old", encoding="utf-8")
            atlas.put(path, {"名字": "值", "n": [1, 2]})
            self.assertEqual(
                path.read_text(encoding="utf-8"),
                '{"名字":"值","n":[1,2]}',
            )
            self.assertEqual(json.loads(path.read_text(encoding="utf-8")),
                             {"名字": "值", "n": [1, 2]})
            self.assertEqual([p.name for p in Path(tmp).iterdir()], ["out.json"])


class GraphTest(unittest.TestCase):
    def test_sends_query_and_variables_and_returns_data(self):
        seen = {}

        def fake_run(cmd, input=None, capture_output=True, check=True, timeout=90):
            seen["cmd"] = cmd
            seen["payload"] = json.loads(input.decode("utf-8"))
            return subprocess.CompletedProcess(
                args=cmd, returncode=0,
                stdout=json.dumps({"data": {"ok": True}}).encode(), stderr=b"",
            )

        with mock.patch.object(atlas.subprocess, "run", side_effect=fake_run):
            data = atlas.graph("query Q($c: String) { x }", c="cur", n=2)
        self.assertEqual(data, {"ok": True})
        self.assertEqual(seen["cmd"], ["gh", "api", "graphql", "--input", "-"])
        self.assertEqual(seen["payload"],
                         {"query": "query Q($c: String) { x }", "variables": {"c": "cur", "n": 2}})

    def test_graphql_errors_raise(self):
        def fake_run(cmd, input=None, capture_output=True, check=True, timeout=90):
            return subprocess.CompletedProcess(
                args=cmd, returncode=0,
                stdout=json.dumps({"errors": [{"message": "boom"}]}).encode(), stderr=b"",
            )

        with mock.patch.object(atlas.subprocess, "run", side_effect=fake_run):
            with self.assertRaises(ValueError):
                atlas.graph("query { x }")


class ConnectionTest(unittest.TestCase):
    def test_follows_cursors_until_last_page(self):
        pages = {
            None: {"nodes": [1, 2], "pageInfo": {"hasNextPage": True, "endCursor": "c1"}},
            "c1": {"nodes": [3], "pageInfo": {"hasNextPage": False, "endCursor": None}},
        }
        calls = []

        def fake_graph(query, **values):
            calls.append(values.get("c"))
            return {"conn": pages[values.get("c")]}

        with mock.patch.object(atlas, "graph", side_effect=fake_graph):
            items = list(atlas.connection("query($c: String){ conn }",
                                          lambda data: data["conn"], owner="o"))
        self.assertEqual(items, [1, 2, 3])
        self.assertEqual(calls, [None, "c1"])


class DeskTest(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.cache = Path(self._tmp.name)
        self.manifest = [["A", "2026-12-01", "aa" * 32], ["B", "2026-12-02", "bb" * 32]]

    def tearDown(self):
        self._tmp.cleanup()

    def fake_get(self, pages, meta=None, overview=None):
        meta = meta or {
            "manifest": self.manifest,
            "manifest_sha256": manifest_digest(self.manifest),
            "catalogue_revision": "rev-1",
        }
        overview = overview or {"counts": {"total": 2}, "available": 7}

        def get(url):
            if "catalogue-status" in url:
                return meta
            if "task-page" in url:
                page = int(url.split("page=")[1].split("&")[0])
                return pages[page]
            if "overview" in url:
                return overview
            raise AssertionError(url)

        return get

    def test_happy_path_marks_open_tasks_and_caches(self):
        pages = {1: {"page": 1, "total": 2, "gaps": [
            {"id": "A", "proved": False, "resolved": False, "refutation": None},
            {"id": "B", "proved": True, "resolved": False, "refutation": None},
        ]}}
        with mock.patch.object(atlas, "get", side_effect=self.fake_get(pages)):
            result = atlas.desk("goldbach", self.cache)
        self.assertEqual(result["revision"], "rev-1")
        self.assertEqual(result["available"], 7)
        self.assertEqual(result["overview"], {"total": 2})
        self.assertTrue(result["rows"]["A"]["mathematically_open"])
        self.assertFalse(result["rows"]["B"]["mathematically_open"])
        self.assertEqual(result["rows"]["A"]["desk"], "goldbach")
        self.assertEqual(result["rows"]["A"]["generated"], "2026-12-01")
        self.assertEqual(result["rows"]["A"]["statement_sha256"], "aa" * 32)
        cached = json.loads((self.cache / "goldbach.json").read_text(encoding="utf-8"))
        self.assertEqual(cached["sha"], result["manifest"])

    def test_manifest_digest_mismatch_raises(self):
        meta = {"manifest": self.manifest, "manifest_sha256": "deadbeef",
                "catalogue_revision": "rev-1"}
        with mock.patch.object(atlas, "get", side_effect=self.fake_get({}, meta=meta)):
            with self.assertRaises(ValueError):
                atlas.desk("goldbach", self.cache)

    def test_duplicate_task_across_pages_raises(self):
        pages = {
            1: {"page": 1, "total": 96, "gaps": [{"id": "A", "proved": False,
                                                  "resolved": False, "refutation": None}]},
            2: {"page": 2, "total": 96, "gaps": [{"id": "A", "proved": False,
                                                  "resolved": False, "refutation": None}]},
        }
        with mock.patch.object(atlas, "get", side_effect=self.fake_get(pages)):
            with self.assertRaises(ValueError):
                atlas.desk("goldbach", self.cache)

    def test_inventory_mismatch_raises(self):
        pages = {1: {"page": 1, "total": 1, "gaps": [
            {"id": "A", "proved": False, "resolved": False, "refutation": None},
        ]}}
        with mock.patch.object(atlas, "get", side_effect=self.fake_get(pages)):
            with self.assertRaises(ValueError):
                atlas.desk("goldbach", self.cache)


if __name__ == "__main__":
    unittest.main()
