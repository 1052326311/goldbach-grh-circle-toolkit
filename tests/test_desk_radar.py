"""Tests for scripts/desk_radar.py pure helpers (stdlib unittest, offline)."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts import desk_radar  # noqa: E402


def base_task(**overrides) -> dict:
    task = {
        "proved": False,
        "resolved": False,
        "claims_closed": False,
        "refutation": None,
        "active_claims": 0,
        "pending_verifications": 0,
        "points": 900,
    }
    task.update(overrides)
    return task


class AvailabilityTest(unittest.TestCase):
    def test_missing_snapshot_is_unknown(self):
        self.assertEqual(desk_radar.availability(None), "UNKNOWN")

    def test_closure_flags_close_the_task(self):
        for flag in ("proved", "resolved", "claims_closed"):
            self.assertEqual(desk_radar.availability(base_task(**{flag: True})), "CLOSED")

    def test_refutation_is_reported(self):
        self.assertEqual(desk_radar.availability(base_task(refutation="counterexample")), "REFUTATION")

    def test_pending_verification_wins_over_active_claims(self):
        task = base_task(active_claims=2, pending_verifications=1)
        self.assertEqual(desk_radar.availability(task), "PENDING")

    def test_active_claim_is_claimed(self):
        self.assertEqual(desk_radar.availability(base_task(active_claims=3)), "CLAIMED")

    def test_free_task_at_or_above_threshold(self):
        self.assertEqual(desk_radar.availability(base_task(points=desk_radar.MIN_PTS)), "FREE")
        self.assertEqual(desk_radar.availability(base_task(points=desk_radar.MIN_PTS + 50)), "FREE")

    def test_below_threshold(self):
        self.assertEqual(desk_radar.availability(base_task(points=desk_radar.MIN_PTS - 1)), "BELOW_MIN")

    def test_missing_points_is_unknown(self):
        task = base_task()
        del task["points"]
        self.assertEqual(desk_radar.availability(task), "UNKNOWN")

    def test_bool_is_not_an_int_claim_count(self):
        self.assertEqual(desk_radar.availability(base_task(active_claims=True)), "UNKNOWN")

    def test_missing_closure_flag_is_unknown(self):
        task = base_task()
        del task["proved"]
        self.assertEqual(desk_radar.availability(task), "UNKNOWN")

    def test_is_free_matches_availability(self):
        self.assertTrue(desk_radar.is_free(base_task()))
        self.assertFalse(desk_radar.is_free(base_task(active_claims=1)))
        self.assertFalse(desk_radar.is_free(None))


class ClassifyTest(unittest.TestCase):
    def test_mertens_parent_family_is_excluded(self):
        excluded, reason = desk_radar.classify({"route_parent": "L-goldbach-mertens-tail"})
        self.assertTrue(excluded)
        self.assertEqual(reason, "mertens-tail-js32 家族")

    def test_exclusion_pattern_in_chinese_statement(self):
        task = {"plain_statement": {"zh": "Mertens 常数与 0.94 上界"}}
        excluded, reason = desk_radar.classify(task)
        self.assertTrue(excluded)
        self.assertIn("0.94sqrt", reason)

    def test_psi_bound_below_exclusion_max_is_excluded(self):
        task = {"statement": "a Chebyshev psi upper bound", "points": desk_radar.EXCL_MAX}
        excluded, reason = desk_radar.classify(task)
        self.assertTrue(excluded)
        self.assertIn("psi", reason)

    def test_psi_bound_above_exclusion_max_is_kept(self):
        task = {"statement": "a Chebyshev psi upper bound", "points": desk_radar.EXCL_MAX + 1}
        self.assertEqual(desk_radar.classify(task), (False, ""))

    def test_clean_task_is_kept(self):
        task = {
            "plain_statement": {"zh": "一个普通的素数计数引理", "en": "a plain prime counting lemma"},
            "statement": "theorem plain : True",
            "route_parent": "L-goldbach-plain",
        }
        self.assertEqual(desk_radar.classify(task), (False, ""))

    def test_plain_statement_as_string_is_supported(self):
        task = {"plain_statement": "contains 2964 constant"}
        excluded, _ = desk_radar.classify(task)
        self.assertTrue(excluded)


class SummarizeTest(unittest.TestCase):
    def test_prefers_chinese(self):
        self.assertEqual(desk_radar.summarize("中文", "english"), "中文")

    def test_falls_back_to_english(self):
        self.assertEqual(desk_radar.summarize("", "english"), "english")

    def test_newlines_become_spaces(self):
        self.assertEqual(desk_radar.summarize("line one\nline two"), "line one line two")

    def test_truncates_to_limit(self):
        self.assertEqual(desk_radar.summarize("x" * 200, n=10), "x" * 10)


if __name__ == "__main__":
    unittest.main()
