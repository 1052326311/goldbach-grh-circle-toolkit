#!/usr/bin/env python3
"""Regression test for the single-round crash in scripts/desk_radar.py (Issue #101).

``_run`` assigns to the module-level ``last_max_at`` but never declared it
``global``, so every round raised ``UnboundLocalError`` -- which the per-round
``except Exception`` then swallowed, leaving the process with exit code 0 and no
output at all. These tests pin both halves of the fix:

1. one round really does update ``last_max_at`` (the assignment now reaches the
   module global), and
2. a failure inside a round is reported with its exception type and frame
   instead of vanishing.

No network: activities with a kind other than ``released`` never reach ``task()``,
and ``get``/``L`` are replaced for the duration of the test.

Run from the repository root:
  python -m unittest discover -s tests -p test_desk_radar_globals.py -v
"""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT = REPO_ROOT / "scripts" / "desk_radar.py"

sys.path.insert(0, str(SCRIPT.parent))
import desk_radar  # noqa: E402


class _Harness:
    """Replace the network fetch and the log sink for one test."""

    def __init__(self, overview):
        self.overview = overview
        self.lines: list[str] = []
        self._get = desk_radar.get
        self._L = desk_radar.L
        self._sleep = desk_radar.time.sleep

    def __enter__(self):
        desk_radar.get = lambda _path: self.overview
        desk_radar.L = self.lines.append
        desk_radar.time.sleep = lambda _s: None
        return self

    def __exit__(self, *exc):
        desk_radar.get = self._get
        desk_radar.L = self._L
        desk_radar.time.sleep = self._sleep
        return False


def _overview(activities):
    return {"desk": {"activities": activities}}


class SingleRoundTest(unittest.TestCase):
    def setUp(self):
        desk_radar.seen.clear()
        desk_radar.reported.clear()
        desk_radar.last_max_at = 0

    def test_one_round_updates_last_max_at(self):
        fake = _overview([
            {"at": 1000, "lemma_id": "L-goldbach-a", "kind": "claim"},
            {"at": 1007, "lemma_id": "L-goldbach-b", "kind": "claim"},
        ])
        with _Harness(fake) as h:
            desk_radar._run(interval=0, rounds=1)

        self.assertEqual(desk_radar.last_max_at, 1007,
                         "the round must reach the module-level last_max_at")
        self.assertEqual([l for l in h.lines if "EXC" in l], [],
                         "no exception should be swallowed silently")

    def test_second_round_reports_the_gap(self):
        with _Harness(_overview([{"at": 2000, "lemma_id": "L-goldbach-c", "kind": "claim"}])) as h:
            desk_radar._run(interval=0, rounds=1)
            desk_radar._run(interval=0, rounds=1)

        # the second run starts at 2000, so no gap on the first pass; the point is
        # that reading the global does not raise UnboundLocalError any more.
        self.assertEqual(desk_radar.last_max_at, 2000)
        self.assertEqual([l for l in h.lines if "UnboundLocalError" in l], [])

    def test_broken_round_reports_type_and_frame(self):
        class Boom(dict):
            def get(self, _k, _d=None):
                raise RuntimeError("synthetic failure")

        with _Harness(Boom()) as h:
            desk_radar._run(interval=0, rounds=1)

        exc_lines = [l for l in h.lines if "EXC" in l]
        self.assertTrue(exc_lines, "a failing round must not be silent")
        self.assertIn("RuntimeError", exc_lines[0])
        self.assertIn("synthetic failure", exc_lines[0])
        self.assertIn("@ ", exc_lines[0], "the failing frame should be reported")


if __name__ == "__main__":
    unittest.main()
