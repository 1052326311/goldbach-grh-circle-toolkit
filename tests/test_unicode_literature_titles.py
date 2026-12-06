"""Multilingual title matching must retain non-ASCII letters and digits."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from lit_dedup import DedupIndex, normalize_title


class UnicodeLiteratureTitleTests(unittest.TestCase):
    def test_chinese_and_other_scripts_are_not_discarded(self):
        self.assertEqual(normalize_title("哥德巴赫猜想：筛法"), "哥德巴赫猜想 筛法")
        self.assertEqual(normalize_title("Αλφα — Теория"), "αλφα теория")
        self.assertNotEqual(normalize_title("素数筛法"), normalize_title("椭圆曲线"))

    def test_latin_accent_folding_and_stopwords_are_preserved(self):
        self.assertEqual(normalize_title("Méthode über the Primes!"), "methode primes")

    def test_chinese_only_title_detects_batch_duplicate(self):
        with tempfile.TemporaryDirectory() as tmp:
            index = DedupIndex(Path(tmp))
            first = index.classify_candidate({"id": "first", "title": "哥德巴赫猜想的筛法"})
            duplicate = index.classify_candidate({"id": "second", "title": "哥德巴赫猜想的筛法。"})
        self.assertEqual(first["decision"], "NEW_CANDIDATE")
        self.assertEqual(duplicate["decision"], "FUZZY_HIGH_DUPLICATE")
        self.assertEqual(duplicate["matched_id"], "first")
