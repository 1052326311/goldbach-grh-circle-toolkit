import GoldbachCircleToolkit.FiniteProductBoundsKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit

/-- `(1 + 1/2)^2 ≤ exp (1/2 + 1/2)`. -/
theorem finiteProductBoundsAddDemo :
    ∏ _i ∈ ({0, 1} : Finset ℕ), (1 + (1 / 2 : ℝ)) ≤
      Real.exp (∑ _i ∈ ({0, 1} : Finset ℕ), (1 / 2 : ℝ)) := by
  exact FiniteProductBounds.prod_one_add_le_exp_sum _ _ (by intro i _; norm_num)

/-- `(1 - 1/4)^2 ≤ exp (-(1/4 + 1/4))`. -/
theorem finiteProductBoundsSubDemo :
    ∏ _i ∈ ({0, 1} : Finset ℕ), (1 - (1 / 4 : ℝ)) ≤
      Real.exp (-∑ _i ∈ ({0, 1} : Finset ℕ), (1 / 4 : ℝ)) := by
  exact FiniteProductBounds.prod_one_sub_le_exp_neg_sum _ _ (by intro i _; norm_num)

/-- `1 - (1/4 + 1/4) ≤ (1 - 1/4)^2`. -/
theorem finiteProductBoundsWeierstrassDemo :
    1 - ∑ _i ∈ ({0, 1} : Finset ℕ), (1 / 4 : ℝ) ≤
      ∏ _i ∈ ({0, 1} : Finset ℕ), (1 - (1 / 4 : ℝ)) := by
  exact FiniteProductBounds.one_sub_sum_le_prod_one_sub _ _
    (by intro i _; norm_num) (by intro i _; norm_num) (by norm_num)

end GoldbachCircleToolkitExamples
