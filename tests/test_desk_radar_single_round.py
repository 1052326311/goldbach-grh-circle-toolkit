"""Regression tests for scripts/desk_radar.py single-round mode (issue #101).

``_run`` assigns the module-level ``last_max_at``; without a ``global``
declaration Python treats it as a local name and the read in the first round
raised ``UnboundLocalError``, which the broad ``try/except`` swallowed so the
tool exited 0 while doing nothing. These tests call ``_run`` directly with a
mocked network layer, so they stay offline and fast.
"""
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import desk_radar  # noqa: E402  (import after sys.path tweak)


class DeskRadarSingleRoundTest(unittest.TestCase):
    """The single-round path must update last_max_at instead of crashing."""

    def setUp(self) -> None:
        self._orig_get = desk_radar.get
        self._orig_L = desk_radar.L
        self.messages: list[str] = []
        desk_radar.get = lambda path, tries=6: {
            "desk": {
                "activities": [
                    {"kind": "claimed", "at": 1700000000, "lemma_id": "L-demo-issue-101"}
                ]
            },
            "counts": {"open": 1, "accepted": 0},
        }
        desk_radar.L = self.messages.append
        desk_radar.seen.clear()
        desk_radar.reported.clear()
        desk_radar.rel_count = 0
        desk_radar.last_max_at = 0

    def tearDown(self) -> None:
        desk_radar.get = self._orig_get
        desk_radar.L = self._orig_L

    def test_single_round_updates_last_max_at_without_crash(self) -> None:
        """--once/--rounds 1 must not raise UnboundLocalError (issue #101)."""
        desk_radar._run(interval=0, rounds=1)
        self.assertEqual(desk_radar.last_max_at, 1700000000)
        self.assertTrue(
            any("acts=1" in message for message in self.messages),
            "expected a round summary line, got: %r" % (self.messages,),
        )

    def test_single_round_with_no_activities_keeps_last_max_at(self) -> None:
        """An empty activity list must leave last_max_at untouched and not crash."""
        desk_radar.get = lambda path, tries=6: {"desk": {"activities": []}, "counts": {}}
        desk_radar._run(interval=0, rounds=1)
        self.assertEqual(desk_radar.last_max_at, 0)


if __name__ == "__main__":
    unittest.main()
