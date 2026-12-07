#!/usr/bin/env python3
"""Regression tests for ``scripts/inline_imports.py`` (pure text, no Lean needed).

Run from the repository root:
  python -m unittest discover -s tests -p test_inline_imports.py -v
"""
from __future__ import annotations

import sys
import subprocess
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from inline_imports import flatten, open_scopes, rename_shared_privates  # noqa: E402

MODS = {
    "C/A.lean": "import Mathlib\n\nnoncomputable section\nopen Real\nprivate theorem helper : True := trivial\ntheorem a : True := helper\n",
    "C/B.lean": "import Mathlib\nimport C.A\n\nnamespace B\nprivate theorem helper : True := trivial\ntheorem b : True := helper\nend B\n",
}
MAIN = "import Mathlib\nimport C.B\nimport C.A\n\ntheorem main : True := B.b\n"


class InlineTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        root = Path(self.tmp.name)
        for rel, text in MODS.items():
            (root / rel).parent.mkdir(parents=True, exist_ok=True)
            (root / rel).write_text(text, encoding="utf-8")
        self.out = flatten(MAIN, root, ["Mathlib"])

    def tearDown(self):
        self.tmp.cleanup()

    def test_order_header_and_scopes(self):
        out = self.out
        self.assertEqual(out.count("import "), 1)
        self.assertTrue(out.startswith("import Mathlib\n"))
        self.assertLess(out.index("inlined module C.A"), out.index("inlined module C.B"))
        self.assertEqual(out.count("inlined module C.A"), 1)  # imported twice, inlined once
        self.assertEqual(open_scopes(out), 0)
        self.assertTrue(out.rstrip().endswith("theorem main : True := B.b"))

    def test_shared_private_names_are_renamed(self):
        self.assertIn("private theorem helper_m0", self.out)
        self.assertIn("private theorem helper_m1", self.out)
        self.assertIn("theorem b : True := helper_m1", self.out)


class LexicalInlineTest(unittest.TestCase):
    def test_scope_words_in_comments_and_literals_do_not_open_scopes(self):
        body = ('/- outer\nnamespace Phantom\n/- section -/\n-/\n'
                'def message := "first\nsection\nnamespace Ghost\nlast"\n'
                'def raw := r#"first\nnamespace RawGhost\nlast"#\n')
        self.assertEqual(open_scopes(body), 0)

    def test_indented_scopes_and_comment_end_are_handled(self):
        body = '  namespace RealScope\n/-\nend\n-/\n  noncomputable section\n  end\n'
        self.assertEqual(open_scopes(body), 1)

    def test_rename_preserves_comments_and_string_values(self):
        body = ('private def helper : String := "helper"\n'
                '-- helper is a private declaration\n'
                'def raw := r#"helper"#\n'
                'def quoted := «helper label»\n'
                'def result : String := helper\n')
        bodies = {'A': body, 'B': body}
        self.assertEqual(rename_shared_privates(['A', 'B'], bodies), 2)
        for index, module in enumerate(('A', 'B')):
            self.assertIn(f'private def helper_m{index} : String := "helper"', bodies[module])
            self.assertIn('-- helper is a private declaration', bodies[module])
            self.assertIn('r#"helper"#', bodies[module])
            self.assertIn('«helper label»', bodies[module])
            self.assertIn(f'def result : String := helper_m{index}', bodies[module])

    def test_generated_names_do_not_capture_existing_names(self):
        bodies = {'A': ('private theorem helper : True := trivial\n'
                        'theorem helper_m0 : True := trivial\n'
                        'theorem result : True := helper\n'),
                  'B': 'private theorem helper : True := trivial\n'}
        rename_shared_privates(['A', 'B'], bodies)
        self.assertNotIn('private theorem helper_m0 :', bodies['A'])
        self.assertIn('theorem helper_m0 : True := trivial', bodies['A'])

    def test_commented_private_declarations_do_not_trigger_renaming(self):
        bodies = {'A': 'private theorem helper : True := trivial\n',
                  'B': '/- private theorem helper : False := nope -/\n'}
        self.assertEqual(rename_shared_privates(['A', 'B'], bodies), 0)
        self.assertIn('private theorem helper :', bodies['A'])

    def test_main_module_names_are_reserved_too(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for module in ('A', 'B'):
                (root / f'{module}.lean').write_text(
                    'import Mathlib\nprivate theorem helper : True := trivial\n', encoding='utf-8')
            out = flatten('import A\nimport B\ntheorem helper_m0 : True := trivial\n', root, ['Mathlib'])
        self.assertNotIn('private theorem helper_m0 :', out)
        self.assertIn('theorem helper_m0 : True := trivial', out)

    def test_ambiguous_references_fail_before_changing_any_module(self):
        for reference in ('s!"{helper}"', 'N.helper', '«helper»'):
            with self.subTest(reference=reference):
                bodies = {'A': 'private def helper := 7\n',
                          'B': 'private def helper := 8\ndef value := ' + reference + '\n'}
                original = bodies.copy()
                with self.assertRaisesRegex(ValueError, 'Cannot safely rename'):
                    rename_shared_privates(['A', 'B'], bodies)
                self.assertEqual(bodies, original)

    def test_cli_refusal_preserves_an_existing_output_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'A.lean').write_text('private def helper : Nat := 7\n', encoding='utf-8')
            (root / 'B.lean').write_text(
                'private def helper : Nat := 8\ndef label := s!"{helper}"\n', encoding='utf-8')
            source = root / 'Delivery.lean'
            source.write_text('import A\nimport B\n', encoding='utf-8')
            output = root / 'Flat.lean'
            output.write_bytes(b'previous delivery\n')
            script = Path(__file__).resolve().parents[1] / 'scripts' / 'inline_imports.py'
            proc = subprocess.run([sys.executable, str(script), str(source), '--src', str(root),
                                   '-o', str(output)], capture_output=True, text=True,
                                  encoding='utf-8', timeout=30)
            self.assertEqual(proc.returncode, 2)
            self.assertIn('Cannot safely rename', proc.stderr)
            self.assertNotIn('Traceback', proc.stderr)
            self.assertEqual(output.read_bytes(), b'previous delivery\n')


if __name__ == "__main__":
    unittest.main()
