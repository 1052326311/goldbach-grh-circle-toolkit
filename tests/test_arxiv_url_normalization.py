"""Regression coverage for public arXiv URL forms in identifier deduplication."""
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from lit_dedup import DedupIndex, split_arxiv_id


class ArxivUrlNormalizationTests(unittest.TestCase):
    def test_html_pdf_queries_and_fragments_preserve_base_and_version(self):
        for url in (
            "https://arxiv.org/html/2608.14777v2",
            "https://arxiv.org/pdf/2608.14777v2.pdf?download=1#page=2",
            "https://export.arxiv.org/abs/2608.14777v2?context=math#top",
        ):
            with self.subTest(url=url):
                self.assertEqual(split_arxiv_id(url), ("2608.14777", "v2"))

    def test_legacy_and_unversioned_ids(self):
        self.assertEqual(split_arxiv_id("https://arxiv.org/pdf/hep-th/9901001v3.pdf?download=1"),
                         ("hep-th/9901001", "v3"))
        self.assertEqual(split_arxiv_id("arXiv:hep-th/9901001v3"), ("hep-th/9901001", "v3"))
        self.assertEqual(split_arxiv_id("https://arxiv.org/html/2608.14777#intro"), ("2608.14777", None))

    def test_malformed_url_does_not_raise(self):
        self.assertEqual(split_arxiv_id("https://[invalid"), (None, None))

    def test_html_candidate_matches_an_accepted_plain_id(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pool = root / "docs/literature/index.d"
            pool.mkdir(parents=True)
            (pool / "paper.json").write_text(json.dumps({"id": "paper", "identifiers":
                {"arxiv_base": "2608.14777"}, "lifecycle": {"latest_version": "arXiv:2608.14777v2"}}),
                encoding="utf-8")
            result = DedupIndex(root).classify_candidate({"id": "candidate",
                "arxiv": "https://arxiv.org/html/2608.14777v2?download=1"})
        self.assertEqual(result["decision"], "EXACT_IDENTIFIER_DUPLICATE")
        self.assertEqual(result["matched_id"], "paper")
