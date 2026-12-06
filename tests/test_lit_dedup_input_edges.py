"""Regression coverage for GitHub identities, raw revisions, and CLI input errors."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
import contextlib
import io

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import lit_dedup


class GitHubIdentityTests(unittest.TestCase):
    def test_url_variants_match_one_repository(self):
        variants = [
            "Owner/Repo", "Owner/Repo.git", "https://github.com/Owner/Repo/",
            "https://github.com/Owner/Repo?tab=readme-ov-file",
            "https://github.com/Owner/Repo#readme",
            "https://github.com/Owner/Repo.git?download=1#readme",
            "https://www.GITHUB.com/Owner/Repo/tree/main/docs",
            "//github.com/Owner/Repo/issues/1", "Owner/Repo.git/tree/main",
        ]
        with tempfile.TemporaryDirectory() as tmp:
            idx = lit_dedup.DedupIndex(Path(tmp))
            idx.classify_candidate({"id": "repo", "github_repo": "owner/repo"})
            for value in variants:
                with self.subTest(value=value):
                    self.assertEqual(lit_dedup.normalize_github(value), "owner/repo")
                    result = idx.classify_candidate({"github_repo": value})
                    self.assertEqual(result["decision"], "EXACT_IDENTIFIER_DUPLICATE")
                    self.assertEqual(result["matched_id"], "repo")

    def test_invalid_repository_references_are_not_identifiers(self):
        for value in (None, "", "owner", "owner/", "owner//repo", "owner/..",
                      "https://example.com/owner/repo", "https://github.com/owner",
                      "https://[bad", "ftp://github.com/owner/repo"):
            with self.subTest(value=value):
                self.assertIsNone(lit_dedup.normalize_github(value))


class RawRevisionTests(unittest.TestCase):
    def test_missing_arxiv_base_does_not_crash_registration(self):
        with tempfile.TemporaryDirectory() as tmp:
            idx = lit_dedup.DedupIndex(Path(tmp))
            self.assertEqual(idx.classify_candidate({"arxiv": "v1"})["decision"], "NEW_CANDIDATE")

    def test_arxiv_batch_revisions_are_ordered(self):
        for first, later, expected in ((1, 2, "VERSION_UPDATE_CANDIDATE"),
                                       (2, 2, "EXACT_IDENTIFIER_DUPLICATE"),
                                       (2, 1, "EXACT_IDENTIFIER_DUPLICATE")):
            with self.subTest(first=first, later=later), tempfile.TemporaryDirectory() as tmp:
                idx = lit_dedup.DedupIndex(Path(tmp))
                self.assertEqual(idx.classify_candidate({
                    "id": "first", "arxiv": f"2610.12345v{first}"
                })["decision"], "NEW_CANDIDATE")
                result = idx.classify_candidate({"arxiv": f"2610.12345v{later}"})
                self.assertEqual(result["decision"], expected)
                self.assertEqual(result["matched_pool"], "incoming_batch")

    def test_explicit_version_precedes_attached_arxiv_revision(self):
        with tempfile.TemporaryDirectory() as tmp:
            idx = lit_dedup.DedupIndex(Path(tmp))
            idx.classify_candidate({"arxiv": "2610.12345v1", "version": "2026-published"})
            self.assertEqual(idx.classify_candidate({
                "arxiv": "2610.12345v2"
            })["decision"], "VERSION_REVIEW_NEEDED")

    def test_batch_commit_differences_require_review(self):
        with tempfile.TemporaryDirectory() as tmp:
            idx = lit_dedup.DedupIndex(Path(tmp))
            idx.classify_candidate({"github_repo": "owner/repo", "pinned_commit": "abc123"})
            self.assertEqual(idx.classify_candidate({
                "github_repo": "owner/repo", "pinned_commit": "commit:abc123"
            })["decision"], "EXACT_IDENTIFIER_DUPLICATE")
            self.assertEqual(idx.classify_candidate({
                "github_repo": "owner/repo", "pinned_commit": "def456"
            })["decision"], "VERSION_REVIEW_NEEDED")

    def test_queue_revisions_and_curated_lifecycle_priority(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            queue = root / "docs/literature/state/crawl_queue.d/batch.json"
            queue.parent.mkdir(parents=True)
            queue.write_text(json.dumps({"candidates": [
                {"id": "raw", "arxiv": "2610.12345v1"},
                {"id": "curated", "arxiv": "2610.54321v1", "version": "arXiv:2610.54321v1",
                 "lifecycle": {"latest_version": "arXiv:2610.54321v3"}},
            ]}), encoding="utf-8")
            idx = lit_dedup.DedupIndex(root)
            result = idx.classify_candidate({"arxiv": "2610.12345v2"})
            self.assertEqual(result["decision"], "VERSION_UPDATE_CANDIDATE")
            self.assertEqual(result["matched_pool"], "queued")
            self.assertEqual(idx.classify_candidate({
                "arxiv": "2610.54321v2"
            })["decision"], "EXACT_IDENTIFIER_DUPLICATE")


class CandidateInputTests(unittest.TestCase):
    def run_cli(self, root, source, *extra):
        return subprocess.run(
            [sys.executable, str(ROOT / "scripts/lit_dedup.py"), "--root", str(root),
             "--candidates", str(source), *extra],
            capture_output=True, text=True, encoding="utf-8", check=False,
        )

    def test_invalid_inputs_fail_before_outputs_are_written(self):
        cases = [b"{oops", b"\xff", b"{}", b'{"candidates":null}',
                 b'{"candidates":{}}', b"null", b"42", b'[{}, "bad"]']
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source, out_new, out_matches = (root / n for n in ("in.json", "new.json", "matches.json"))
            out_new.write_bytes(b"keep-new")
            out_matches.write_bytes(b"keep-matches")
            for payload in cases:
                with self.subTest(payload=payload):
                    source.write_bytes(payload)
                    result = self.run_cli(root, source, "--out-new", str(out_new),
                                          "--out-matches", str(out_matches))
                    self.assertEqual(result.returncode, 2, result.stderr)
                    self.assertEqual(result.stdout, "")
                    self.assertIn("ERROR:", result.stderr)
                    self.assertNotIn("Traceback", result.stderr)
                    self.assertEqual(out_new.read_bytes(), b"keep-new")
                    self.assertEqual(out_matches.read_bytes(), b"keep-matches")

    def test_read_error_has_documented_exit_code(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "in.json"
            source.write_text("[]", encoding="utf-8")
            with patch.object(Path, "read_text", side_effect=OSError("read failed")), \
                    contextlib.redirect_stderr(io.StringIO()) as err:
                result = lit_dedup.main(["--candidates", str(source)])
            self.assertEqual(result, 2)
            self.assertIn("read failed", err.getvalue())

    def test_empty_lists_and_object_batches_remain_valid(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "in.json"
            for data in ([], {"candidates": []}, {"candidates": [{"doi": "10.9999/new"}]}):
                with self.subTest(data=data):
                    source.write_text(json.dumps(data), encoding="utf-8")
                    result = self.run_cli(root, source)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    report = json.loads(result.stdout)
                    count = len(data if isinstance(data, list) else data["candidates"])
                    self.assertEqual(report["total_candidates"], count)
                    self.assertEqual(report["new_count"], count)


if __name__ == "__main__":
    unittest.main()
