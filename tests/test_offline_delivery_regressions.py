"""Regressions for delivery text preservation and literature metadata."""
from __future__ import annotations

import hashlib
import io
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import assemble_module
import inline_imports
import lit_dedup
import lit_fetch
import minify_lean


class HeaderRegressionTests(unittest.TestCase):
    def test_import_example_in_body_comment_never_discards_declarations(self):
        source = ('import Mathlib\ndef keep : Nat := 7\n/- example:\n'
                  'import Missing.Example\n-/\ndef alsoKeep : Nat := keep\n')
        modules, body = inline_imports.split_header(source)
        self.assertEqual(modules, ["Mathlib"])
        self.assertIn("def keep : Nat := 7", body)
        with tempfile.TemporaryDirectory() as tmp:
            result = inline_imports.flatten(source, Path(tmp), ["Mathlib"])
        self.assertIn("def keep : Nat := 7", result)
        self.assertIn("def alsoKeep : Nat := keep", result)

    def test_multi_import_filters_only_the_inlined_sibling(self):
        result = assemble_module.assemble(
            'import Mathlib\ndef base : Nat := 7\n',
            ['import Local.Base Mathlib.Data.Nat.Basic -- dependency\n'
             'def answer : Nat := base\n'], local_modules={"Local.Base"})
        self.assertEqual(result.splitlines()[:2],
                         ["import Mathlib", "import Mathlib.Data.Nat.Basic"])
        self.assertNotIn("import Local.Base", result)
        self.assertIn("def answer : Nat := base", result)


class MinifierLiteralTests(unittest.TestCase):
    def test_stripping_preserves_raw_strings_characters_and_literal_whitespace(self):
        literals = ['r#"a " /- keep -/ -- keep"#', "'\"'", "'\\''",
                    '"a  \n\nb  "', '\u00abname/-keep-/\u00bb',
                    'r###"embedded "# /- keep -/"###',
                    's!"{{literal}} {("nested -- string").length}"']
        for literal in literals:
            with self.subTest(literal=literal):
                source = 'def value := ' + literal + ' -- remove\ndef next := 1\n'
                self.assertEqual(minify_lean.strip_comments(source),
                                 'def value := ' + literal + '\ndef next := 1\n')

    def test_renaming_and_aliasing_leave_literal_contents_unchanged(self):
        src = ('theorem helperLong : True := trivial\n'
               'def label := "helperLong"\n'
               'theorem use : True := helperLong\n')
        recs = [{"n": "helperLong", "r": [1, 0, 1, 41], "d": [], "t": []}]
        result = minify_lean.rename_own(src, recs, [])
        self.assertIn('def label := "helperLong"', result)
        text = 'def names := "' + 'Nat.succ ' * 20 + '"\n'
        recs = [{"n": "names", "r": None, "d": ["Nat.succ"], "t": []}]
        self.assertEqual(minify_lean.alias_outside(text, recs), text)

    def test_interpolation_references_keep_their_declarations(self):
        source = ('theorem helperLong : True := trivial\n'
                  'def message := s!"value {decide (helperLong = helperLong)}"\n')
        records = [{"n": "helperLong", "r": [1, 0, 1, 41], "d": [], "t": []}]
        self.assertEqual(minify_lean.rename_own(source, records, []), source)

    def test_real_code_is_still_shortened_next_to_literals(self):
        source = 'def label := "Nat.succ"\n' + 'example := Nat.succ 0\n' * 20
        records = [{"n": "label", "r": None, "d": ["Nat.succ"], "t": []}]
        result = minify_lean.alias_outside(source, records)
        self.assertIn('def label := "Nat.succ"', result)
        self.assertIn('open Nat renaming succ->', result)
        self.assertNotIn('example := Nat.succ', result)

    def test_alias_insertion_never_splits_a_multiline_string(self):
        literal = '"example:\nimport Something\n"'
        source = 'import Mathlib\ndef label := ' + literal + '\n' + 'example := Nat.succ 0\n' * 20
        records = [{"n": "label", "r": None, "d": ["Nat.succ"], "t": []}]
        result = minify_lean.alias_outside(source, records)
        self.assertIn('def label := ' + literal, result)
        self.assertTrue(result.startswith('import Mathlib\nopen Nat renaming'))


class LiteratureRegressionTests(unittest.TestCase):
    def test_candidate_alternative_title_is_compared_symmetrically(self):
        a = {"title": "Prime distribution in arithmetic progressions", "authors": ["A Smith"]}
        b = {"title": "An unrelated translated heading", "authors": ["A Smith"],
             "title_alt": [a["title"]]}
        for first, second in ((a, b), (b, a)):
            with tempfile.TemporaryDirectory() as tmp:
                index = lit_dedup.DedupIndex(Path(tmp))
                index.classify_candidate(first)
                self.assertEqual(index.classify_candidate(second)["decision"], "FUZZY_HIGH_DUPLICATE")

    def test_download_records_only_an_actually_checked_hash_as_verified(self):
        payload = b"offline paper"
        digest = hashlib.sha256(payload).hexdigest()
        for expected, verified in ((None, False), ("", False), ("   ", False),
                                   (digest.upper(), True)):
            with self.subTest(expected=expected), tempfile.TemporaryDirectory() as tmp:
                response = mock.MagicMock()
                response.__enter__.return_value = io.BytesIO(payload)
                with mock.patch.object(lit_fetch.urllib.request, "urlopen", return_value=response):
                    manifest = lit_fetch.download_source("paper", {
                        "kind": "oa_pdf", "url": "https://example.org/paper", "sha256": expected
                    }, Path(tmp))
                self.assertEqual(manifest["sha256_verified"], verified)

    def test_hash_mismatch_preserves_a_preexisting_cached_artifact(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "paper" / "paper.pdf"
            target.parent.mkdir()
            target.write_bytes(b"original")
            response = mock.MagicMock()
            response.__enter__.return_value = io.BytesIO(b"wrong bytes")
            with mock.patch.object(lit_fetch.urllib.request, "urlopen", return_value=response):
                with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                    lit_fetch.download_source("paper", {
                        "kind": "oa_pdf", "url": "https://example.org/paper", "sha256": "0" * 64
                    }, Path(tmp))
            self.assertEqual(target.read_bytes(), b"original")
            self.assertFalse((target.parent / "manifest.json").exists())


if __name__ == "__main__":
    unittest.main()
