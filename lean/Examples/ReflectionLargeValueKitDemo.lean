import GoldbachCircleToolkit.ReflectionLargeValueKit

open scoped BigOperators

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.ReflectionLargeValue

/-- At modulus five the reflected level set is `{1, 4}`, with upper half `{4}`. -/
theorem reflectionFivePairingDemo :
    (largeResidues 5 (fun a => if a = 1 ∨ a = 4 then (2 : ℝ) else 0) 1).card = 2 ∧
      (upperLargeResidues 5 (fun a => if a = 1 ∨ a = 4 then (2 : ℝ) else 0) 1).card = 1 := by
  classical
  have hIoo : Finset.Ioo 0 5 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  norm_num [largeResidues, upperLargeResidues, hIoo, Finset.filter_insert,
    Finset.filter_singleton]

/-- The upper-half second-moment bound for the finite von Mangoldt exponential sum. -/
theorem mangoldtUpperHalfEnergyDemo (N p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    2 * ((upperLargeResidues p
      (fun a => ‖weightedExpSum (Finset.range N) ArithmeticFunction.vonMangoldt
        ((a : ℝ) / p)‖) ((N : ℝ) ^ (3 / 4 : ℝ))).card : ℝ) *
        ((N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 ≤
      ∑ a ∈ Finset.Ioo 0 p,
        ‖weightedExpSum (Finset.range N) ArithmeticFunction.vonMangoldt ((a : ℝ) / p)‖ ^ 2 := by
  exact weightedExpSum_upper_card_energy (Finset.range N) ArithmeticFunction.vonMangoldt
    p (hp.odd_of_ne_two hp2) _ (Real.rpow_nonneg (Nat.cast_nonneg N) _)

end GoldbachCircleToolkitExamples
