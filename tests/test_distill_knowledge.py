#!/usr/bin/env python3
"""Unit tests for `scripts/distill_knowledge.py`."""
from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts"
for _p in (str(REPO_ROOT), str(SCRIPTS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import distill_knowledge as DK  # noqa: E402


class DistillKnowledgeTest(unittest.TestCase):
    def test_classify_lean_module_separates_l1_general_from_l2_and_l3(self) -> None:
        l1 = DK.classify_lean_module(
            "PositiveSpectralExcessKit",
            "lean/GoldbachCircleToolkit/PositiveSpectralExcessKit.lean",
            "import Mathlib\ntheorem rayleigh_bound (x : ℝ) : 0 ≤ x ^ 2 := sq_nonneg x\n",
            "",
        )
        self.assertEqual(l1["layer"], DK.LAYER_L1)
        self.assertTrue(l1["general_lean_reusable"])

        l2 = DK.classify_lean_module(
            "PrimeWindowSieveKit",
            "lean/GoldbachCircleToolkit/PrimeWindowSieveKit.lean",
            "import Mathlib\ntheorem prime_sum (n : ℕ) (hp : Nat.Prime n) : 2 ≤ n := hp.two_le\n",
            "",
        )
        self.assertEqual(l2["layer"], DK.LAYER_L2)
        self.assertFalse(l2["general_lean_reusable"])

        l3 = DK.classify_lean_module(
            "MajorArcGRH",
            "lean/TwistedPrimeSumGRH/MajorArcGRH.lean",
            "import Main\n",
            "",
        )
        self.assertEqual(l3["layer"], DK.LAYER_L3)
        self.assertFalse(l3["general_lean_reusable"])

    def test_distill_attempt_eliminates_low_signal_and_rewards_verified_reductions(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            att = root / "docs" / "attempts"
            att.mkdir(parents=True)

            # Low-signal unverified diary -> ELIMINATE_LOW_SIGNAL
            noisy = att / "2026-12-03-random-diary.md"
            noisy.write_text(
                "# 随手试试某个想法\n\n今天跑了几次没跑通，后面再看看。\n",
                encoding="utf-8",
                newline="\n",
            )
            c_low = DK.distill_attempt_document(noisy, root)
            self.assertEqual(c_low["grade"], "ELIMINATE_LOW_SIGNAL")
            self.assertFalse(c_low["retain"])

            # High-signal attempt with sorry-free companion Lean + quantitative deficit + task ID -> GOLD
            gold_md = att / "2026-12-03-cut-abc12345.md"
            comp_dir = att / "2026-12-03-cut-abc12345"
            comp_dir.mkdir()
            (comp_dir / "Reduction.lean").write_text(
                "import Mathlib\n"
                "theorem r1 (n : ℕ) : n ≤ n + 1 := Nat.le_succ n\n"
                "theorem r2 (a b : ℝ) : 0 ≤ (a - b) ^ 2 := sq_nonneg _\n"
                "theorem r3 (k : ℕ) : 0 ≤ k := Nat.zero_le k\n",
                encoding="utf-8",
                newline="\n",
            )
            gold_md.write_text(
                "# L-goldbach-cut-abc12345 — 常数倒挂的坏切题\n\n"
                "## 0. 核心结论\n\n"
                "1. 这是一条坏切题：赤字 0.00725，复用 `FareySobolevKit` 与 `ApBlockSieveTrimKit` 验证。\n",
                encoding="utf-8",
                newline="\n",
            )
            c_gold = DK.distill_attempt_document(gold_md, root)
            self.assertEqual(c_gold["grade"], "GOLD")
            self.assertTrue(c_gold["retain"])
            self.assertGreaterEqual(c_gold["value_score"], 80)
            self.assertEqual(c_gold["verified_theorems"], 3)

    def test_mine_upstream_reproved_lemmas_clusters_alpha_equivalent_helpers(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tk = Path(td) / "toolkit"
            up = Path(td) / "upstream"
            (tk / "lean" / "GoldbachCircleToolkit").mkdir(parents=True)
            (up / "lean" / "Conjectures" / "A").mkdir(parents=True)

            # Existing toolkit lemma (must be excluded from mined output)
            (tk / "lean" / "GoldbachCircleToolkit" / "ExistingKit.lean").write_text(
                "import Mathlib\n"
                "theorem already_known (x y : ℝ) : 0 ≤ (x - y) ^ 2 := sq_nonneg _\n",
                encoding="utf-8",
                newline="\n",
            )

            # Upstream helper re-proved across 3 files under different binder & theorem names
            for idx, (tname, v1, v2) in enumerate([("helper_a", "n", "m"), ("helper_b", "a", "b"), ("helper_c", "u", "v")]):
                (up / "lean" / "Conjectures" / "A" / f"Task00{idx}.lean").write_text(
                    "import Mathlib\n"
                    f"theorem {tname} ({v1} {v2} : ℕ) (h : 1 ≤ {v1}) : Nat.totient ({v1} * {v2}) ≤ ({v1} * {v2}) := by omega\n"
                    "theorem dup_tk (p q : ℝ) : 0 ≤ (p - q) ^ 2 := sq_nonneg _\n",
                    encoding="utf-8",
                    newline="\n",
                )

            res = DK.mine_upstream_reproved_lemmas(tk, up, min_files=3, top_k=10)
            self.assertEqual(res["scanned_files"], 3)
            self.assertEqual(res["total_clusters_above_threshold"], 1)
            top = res["top_candidates"][0]
            self.assertEqual(top["reproved_in_files"], 3)
            self.assertIn("Nat.totient", top["representative_statement"])

    def test_live_repository_distillation_builds_cleanly(self) -> None:
        data = DK.build_distillation_index(REPO_ROOT, upstream_root=None)
        self.assertGreaterEqual(data["summary"]["total_lean_modules"], 50)
        self.assertGreaterEqual(data["summary"]["general_lean_l1_modules"], 12)
        md = DK.render_distillation_markdown(data)
        self.assertIn("L1 · 全 Lean 社区通用纯 Mathlib 数学层", md)


if __name__ == "__main__":
    unittest.main()
