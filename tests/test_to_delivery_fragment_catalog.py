#!/usr/bin/env python3
"""Regression tests for catalog handling in scripts/to_delivery_fragment.py (Issue #107).

``discover_toolkit_modules`` used to swallow every failure while reading
``docs/tool_catalog.json``, so a catalog that existed but was corrupt produced the
same (sorted, alphabetical) order as a repository that has no catalog at all -- with
no diagnostic anywhere. The order is documented as the assembly order, so that is the
"input broken, output plausible" failure this pins down:

* a **missing** catalog keeps the silent fallback (a module can be copied out alone);
* an **existing but broken** catalog warns on stderr and still returns disk order;
* ``strict=True`` raises instead, for CI and scripts.

Run from the repository root:
  python -m unittest discover -s tests -p test_to_delivery_fragment_catalog.py -v
"""
from __future__ import annotations

import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "scripts"))
import to_delivery_fragment as tdf  # noqa: E402

MODULES = ("ZetaKit", "AlphaKit", "MidKit")


def _make_repo(root: Path, catalog: str | None) -> Path:
    """A minimal repository: three toolkit modules, optional docs/tool_catalog.json."""
    kit = root / "lean" / "GoldbachCircleToolkit"
    kit.mkdir(parents=True)
    for name in MODULES:
        (kit / (name + ".lean")).write_text("import Mathlib\n", encoding="utf-8")
    docs = root / "docs"
    docs.mkdir()
    if catalog is not None:
        (docs / "tool_catalog.json").write_text(catalog, encoding="utf-8")
    return root


def _catalog(modules) -> str:
    return json.dumps({
        "schema_version": 1,
        "entries": [
            {"id": m, "kind": "lean", "path": f"lean/GoldbachCircleToolkit/{m}.lean"}
            for m in modules
        ],
    })


class CatalogFallbackTest(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)

    def tearDown(self):
        self._tmp.cleanup()

    def _run(self, **kwargs):
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            order = tdf.discover_toolkit_modules(self.root, **kwargs)
        return order, err.getvalue()

    def test_valid_catalog_sets_the_order(self):
        _make_repo(self.root, _catalog(["ZetaKit", "MidKit", "AlphaKit"]))
        order, err = self._run()
        self.assertEqual(order, ["ZetaKit", "MidKit", "AlphaKit"])
        self.assertEqual(err, "")

    def test_missing_catalog_is_silent(self):
        _make_repo(self.root, None)
        order, err = self._run()
        self.assertEqual(order, sorted(MODULES))
        self.assertEqual(err, "", "a missing catalog must stay silent")

    def test_broken_catalog_warns_and_falls_back(self):
        _make_repo(self.root, "{ this is not valid json")
        order, err = self._run()
        self.assertEqual(order, sorted(MODULES))
        self.assertIn("warning", err)
        self.assertIn("tool_catalog.json", err)
        self.assertIn("JSONDecodeError", err)

    def test_broken_catalog_can_be_strict(self):
        _make_repo(self.root, '{"entries": "not-a-list"}')
        with self.assertRaises(tdf.CatalogError):
            self._run(strict=True)

    def test_strict_is_a_no_op_for_a_valid_catalog(self):
        _make_repo(self.root, _catalog(["MidKit", "ZetaKit", "AlphaKit"]))
        order, err = self._run(strict=True)
        self.assertEqual(order, ["MidKit", "ZetaKit", "AlphaKit"])
        self.assertEqual(err, "")


if __name__ == "__main__":
    unittest.main()
