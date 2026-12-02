"""Tests for audit_statements.py (standard library only)."""
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts import audit_statements as A  # noqa: E402

LI_LIU_SHAPE = """(∃ h : ℕ → ℝ, ∀ N : ℕ,
  let Sser : ℂ → ℂ := fun w =>
    ∑' k : ℕ, if 0 < k then ((S (k * N) : ℝ) : ℂ) / ((k : ℂ) ^ w) else 0
  ∀ g : Fin 2 × ℝ → ℂ,
    (∑ i : Fin 2, ∫ t : ℝ, ‖g (i, t)‖ ^ 2) ≤ 1 →
    (∑ i : Fin 2, ∫ t : ℝ, ‖∑ j : Fin 2, ∫ t' : ℝ, K t t' * g (j, t')‖ ^ 2) ≤ (Sser 1).re)"""

HOLDER_GUARDED = """∀ (x1 : Set ℝ) (x2 x3 x4 : ℝ → ℂ), x1 ⊆ Set.Icc (0 : ℝ) (1 : ℝ) →
  Continuous x2 → Continuous x3 → Continuous x4 →
  ‖∫ (x9 : ℝ) in x1, x2 x9 * x3 x9 * x4 x9‖ ^ (8 : ℕ) ≤ (∫ (x9 : ℝ) in x1, ‖x2 x9‖ ^ (4 : ℕ))"""

NAT_SUB = """∀ (x5 x6 : ℕ), x6 ≤ x5 + 3 → (↑(x5 - x6) : ℝ) ≤ (↑x5 : ℝ)"""

TSUM_GUARDED = """∀ (f : ℕ → ℝ), Summable f → 0 ≤ ∑' n, f n ^ 2"""

CLEAN = """∀ (n : ℕ), 4 ≤ n → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n"""


def rules(stmt, sev=None):
    return {f["rule"] for f in A.scan_statement(stmt) if sev is None or f["severity"] == sev}


class TestStatements(unittest.TestCase):
    def test_li_liu_shape_is_high(self):
        high = rules(LI_LIU_SHAPE, A.HIGH)
        self.assertIn("J1D", high)
        self.assertIn("J3", high)

    def test_guarded_holder_has_no_integral_finding(self):
        r = rules(HOLDER_GUARDED)
        self.assertNotIn("J3", r)
        self.assertNotIn("J3B", r)

    def test_unguarded_holder_is_flagged(self):
        s = HOLDER_GUARDED.replace("Continuous x2 → ", "")
        self.assertTrue({"J3", "J3B"} & rules(s))

    def test_nat_subtraction_cast(self):
        self.assertIn("J6", rules(NAT_SUB))

    def test_guarded_tsum_is_low(self):
        fs = [f for f in A.scan_statement(TSUM_GUARDED) if f["rule"] == "J1"]
        self.assertTrue(fs)
        self.assertTrue(all(f["severity"] == A.LOW for f in fs))

    def test_unguarded_tsum_is_medium(self):
        fs = [f for f in A.scan_statement("0 ≤ ∑' n : ℕ, (1 : ℝ) / n") if f["rule"] == "J1"]
        self.assertTrue(fs and fs[0]["severity"] == A.MEDIUM)

    def test_clean_statement(self):
        self.assertEqual(A.scan_statement(CLEAN), [])

    def test_comments_are_ignored(self):
        self.assertEqual(A.scan_statement(CLEAN + " -- ∑' and ∫ in a comment"), [])

    def test_let_does_not_truncate_statement(self):
        src = "theorem T : (∀ N : ℕ, let f : ℕ → ℝ := fun n => n; ∑' n, f n ≤ N) := by\n  sorry\n"
        (name, stmt), = A.statements_in_file(src)
        self.assertIn("∑'", stmt)

    def test_fun_binders_are_not_quantified(self):
        s = ("have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => (x4 x3 : ℂ); "
             "(∫ (t : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x3 1 (fun n => n) t‖ ^ 2) ≤ 1 → True")
        self.assertEqual(A.function_variables(" ".join(s.split())), set())
        self.assertNotIn("J3", rules(s))

    def test_pole_and_sup(self):
        r = rules("∀ s : ℂ, ‖riemannZeta s‖ ≤ sSup (Set.range fun n : ℕ => (n : ℝ))")
        self.assertIn("J5", r)
        self.assertIn("J10", r)


class TestProofs(unittest.TestCase):
    def test_benign_integrability_by_contradiction(self):
        src = ("theorem t : Integrable f := by\n  by_contra hn\n"
               "  rw [integral_undef hn] at h\n  exact h0.ne' h\n")
        (hit,) = A.scan_proof(src)
        self.assertEqual(hit["kind"], "benign")

    def test_refutation_use_needs_review(self):
        src = "theorem t : x = 0 :=\n  integral_undef (h_not_integrable hδ)\n"
        (hit,) = A.scan_proof(src, refutation=True)
        self.assertEqual(hit["kind"], "review")

    def test_zeta_at_parameter_sum(self):
        fs = [f for f in A.scan_statement("∀ a b : ℂ, a.re = 1 / 2 → ‖riemannZeta (a + b)‖ ≤ 1")
              if f["rule"] == "J5"]
        self.assertEqual(fs[0]["severity"], A.MEDIUM)
        fs = [f for f in A.scan_statement("∀ a b : ℂ, a + b ≠ 1 → ‖riemannZeta (a + b)‖ ≤ 1")
              if f["rule"] == "J5"]
        self.assertEqual(fs[0]["severity"], A.LOW)

    def test_vacuous_closure_hint(self):
        src = "theorem frozenPrimeRatiosPremise_false (w : ℝ) : ¬ P w := by\n  sorry\n"
        self.assertEqual([h["rule"] for h in A.scan_proof(src)], ["P1"])

    def test_cut_children(self):
        src = ("-- child 1 en: First child.\n-- child 2 en: Second child.\n"
               "theorem Conjectures.Cuts.Cut0 (h₁ : ∀ n : ℕ, ∑' k, f k ≤ n) (h₂ : True) : True := by\n"
               "  trivial\n")
        ch = A.cut_children(src)
        self.assertEqual([(k, p) for k, p, _ in ch], [(1, "First child."), (2, "Second child.")])
        self.assertIn("∑'", ch[0][2])


if __name__ == "__main__":
    unittest.main()
