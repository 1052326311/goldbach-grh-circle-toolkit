"""Valid deep catalog graphs must not depend on Python's recursion limit."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from plan_fragments import PlanError, plan_fragments


def chain(size):
    return {"entries": [{"id": f"M{i}", "kind": "lean", "import": f"Demo.M{i}",
                         "imports": [f"Demo.M{i - 1}"] if i else ["Mathlib"]}
                        for i in range(size)]}


class DeepFragmentPlansTests(unittest.TestCase):
    def test_deep_acyclic_chain_retains_dependency_order(self):
        self.assertEqual(plan_fragments(chain(2500), "M2499"), [f"M{i}" for i in range(2500)])

    def test_deep_cycle_has_a_descriptive_plan_error(self):
        catalog = chain(2500)
        catalog["entries"][0]["imports"] = ["Demo.M2499"]
        with self.assertRaisesRegex(PlanError, "dependency cycle detected"):
            plan_fragments(catalog, "M2499")
