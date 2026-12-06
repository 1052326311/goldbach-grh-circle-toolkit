"""Independent regressions for offline identities, transforms, budgets and dates."""
from __future__ import annotations

import contextlib
import datetime as dt
import io
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import inline_imports
import lit_dedup
import lit_index
import minify_lean
import olean_budget


class DoiResolverTests(unittest.TestCase):
    def test_resolver_urls_match_bare_identifiers(self):
        for value in ("10.1234/abc", "doi:10.1234/ABC",
                      "https://doi.org/10.1234/ABC?utm_source=mail#abstract",
                      "https://dx.doi.org/10.1234%2FABC#abstract"):
            with self.subTest(value=value), tempfile.TemporaryDirectory() as tmp:
                self.assertEqual(lit_dedup.normalize_doi(value), "10.1234/abc")
                idx = lit_dedup.DedupIndex(Path(tmp))
                idx.classify_candidate({"doi": "10.1234/abc"})
                self.assertEqual(idx.classify_candidate({"doi": value})["decision"],
                                 "EXACT_IDENTIFIER_DUPLICATE")

    def test_url_decoding_does_not_change_bare_doi_punctuation(self):
        self.assertEqual(lit_dedup.normalize_doi("10.1234/a?b#c+%2F"), "10.1234/a?b#c+%2f")
        self.assertEqual(lit_dedup.normalize_doi("https://doi.org/10.1234/a%3Fb%23c+d"),
                         "10.1234/a?b#c+d")
        self.assertIsNone(lit_dedup.normalize_doi("https://example.org/10.1234/a"))
        self.assertIsNone(lit_dedup.normalize_doi("https://[invalid"))


class UnicodeAuthorTests(unittest.TestCase):
    def test_distinct_unicode_authors_require_review(self):
        for left, right in (("张三", "李四"), ("Иван Иванов", "Петр Петров")):
            with self.subTest(left=left), tempfile.TemporaryDirectory() as tmp:
                self.assertNotEqual(lit_dedup.normalize_author_surname(left, {}), "")
                self.assertNotEqual(lit_dedup.normalize_author_surname(left, {}),
                                    lit_dedup.normalize_author_surname(right, {}))
                idx = lit_dedup.DedupIndex(Path(tmp))
                idx.classify_candidate({"title": "Large Prime Gaps", "authors": [left], "year": 2026})
                self.assertEqual(idx.classify_candidate({
                    "title": "Large Prime Gaps", "authors": [right], "year": 2026
                })["decision"], "FUZZY_REVIEW_NEEDED")

    def test_transliteration_and_latin_names_still_match(self):
        self.assertEqual(lit_dedup.normalize_author_surname("陈景润", {"陈景润": "chen"}), "chen")
        self.assertEqual(lit_dedup.normalize_author_surname("Guangshi Lü", {}), "lu")
        self.assertEqual(lit_dedup.normalize_author_surname("Иванов, Иван", {}), "иванов")


class CommentSeparatorTests(unittest.TestCase):
    def test_comments_separate_tokens_and_layout(self):
        self.assertEqual(minify_lean.strip_comments("theorem/- note -/foo : True := by trivial\n"),
                         "theorem foo : True := by trivial\n")
        self.assertEqual(minify_lean.strip_comments("a/- outer /- inner -/ comment -/b"), "a b\n")
        self.assertEqual(minify_lean.strip_comments("a/- note\nnext -/  b"), "a\n  b\n")

    def test_string_comment_markers_are_preserved(self):
        source = 'def s := "a/- keep -/b -- c" -- remove\n'
        self.assertEqual(minify_lean.strip_comments(source), 'def s := "a/- keep -/b -- c"\n')


class DeepImportTests(unittest.TestCase):
    def test_deep_chain_shared_ancestors_and_cycle(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            depth = 1100
            for i in range(depth):
                imports = f"import M{i+1}\n" if i + 1 < depth else "import Mathlib\n"
                (root / f"M{i}.lean").write_text(imports + f"-- body {i}\n", encoding="utf-8")
            order, bodies, hoisted = inline_imports.collect(["M0", "M550"], root, ["Mathlib"])
            self.assertEqual(order, [f"M{i}" for i in reversed(range(depth))])
            self.assertEqual(set(bodies), set(order))
            self.assertEqual(hoisted, {"Mathlib"})
            (root / f"M{depth-1}.lean").write_text("import M0\n", encoding="utf-8")
            with self.assertRaisesRegex(SystemExit, "import cycle through M0"):
                inline_imports.collect(["M0"], root, ["Mathlib"])

    def test_missing_source_remains_a_concise_error(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(SystemExit, "module source not found"):
                inline_imports.collect(["Missing"], Path(tmp), ["Mathlib"])


class ExactPageTests(unittest.TestCase):
    def test_page_boundary_above_float_precision(self):
        for extra, pages in ((0, 1), (1, 2)):
            with self.subTest(extra=extra):
                result = olean_budget.estimate_budget(lanes=2**53+extra, residues=1,
                                                       widths=[1], page_bits=2**56)
                self.assertEqual(result["inputs"]["num_pages"], pages)
                self.assertEqual(len(result["inputs"]["page_widths"]), pages)

    def test_small_partial_and_exact_pages(self):
        for lanes, pages in ((1, 1), (8, 1), (9, 2)):
            with self.subTest(lanes=lanes):
                result = olean_budget.estimate_budget(lanes=lanes, residues=1,
                                                       widths=[8], page_bits=64)
                self.assertEqual(result["inputs"]["num_pages"], pages)


class AsOfDateTests(unittest.TestCase):
    def test_invalid_cli_dates_are_not_truncated(self):
        for value in ("2026-12-06nonsense", "2026-12-06T00:00:00Z", "20261206", "2026-02-30"):
            with self.subTest(value=value), tempfile.TemporaryDirectory() as tmp, \
                    contextlib.redirect_stdout(io.StringIO()) as out, \
                    contextlib.redirect_stderr(io.StringIO()) as err:
                result = lit_index.main(["--root", tmp, "--as-of", value])
                self.assertEqual(result, 2)
                self.assertEqual(out.getvalue(), "")
                self.assertIn("invalid --as-of", err.getvalue())

    def test_cli_date_and_lifecycle_timestamps_remain_supported(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(lit_index.main(["--root", tmp, "--as-of", "2026-12-06"]), 0)
        self.assertEqual(lit_index._parse_iso_date("2026-12-06T12:00:00Z"), dt.date(2026, 12, 6))


if __name__ == "__main__":
    unittest.main()
