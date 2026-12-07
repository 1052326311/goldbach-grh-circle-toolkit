import GoldbachCircleToolkit.GeometricSummabilityKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.GeometricSummability

/-- A concrete instance: `|2 * (1/3)^n| ≤ 2 * (1/3)^n`, so the square-root series converges. -/
theorem geometricSummabilityDemo :
    Summable (fun n : ℕ => |(2 * (1 / 3 : ℝ) ^ n)| ^ (1 / 2 : ℝ)) := by
  refine summable_abs_rpow_of_geometric_bound (C := 2) (l := 1 / 3)
    (a := fun n => 2 * (1 / 3 : ℝ) ^ n) (by norm_num) (by norm_num) (by norm_num) (fun n => ?_)
    (p := 1 / 2) (by norm_num)
  rw [abs_of_nonneg (by positivity)]

/-- The existential-domination form on the same instance. -/
theorem geometricSummabilityExistsDemo :
    Summable (fun n : ℕ => |(2 * (1 / 3 : ℝ) ^ n)| ^ (1 / 2 : ℝ)) :=
  summable_abs_rpow_of_exists_geometric_bound (fun n => 2 * (1 / 3 : ℝ) ^ n) (p := 1 / 2) (by norm_num)
    ⟨2, 1 / 3, by norm_num, by norm_num, by norm_num, fun n => by
      rw [abs_of_nonneg (by positivity)]⟩

/-- The same instance with the explicit tail bound. -/
theorem geometricSummabilityBoundDemo :
    ∑' n : ℕ, |(2 * (1 / 3 : ℝ) ^ n)| ^ (1 / 2 : ℝ) ≤
      2 ^ (1 / 2 : ℝ) / (1 - (1 / 3) ^ (1 / 2 : ℝ)) := by
  refine tsum_abs_rpow_le (C := 2) (l := 1 / 3)
    (a := fun n => 2 * (1 / 3 : ℝ) ^ n) (by norm_num) (by norm_num) (by norm_num) (fun n => ?_)
    (p := 1 / 2) (by norm_num)
  rw [abs_of_nonneg (by positivity)]


end GoldbachCircleToolkitExamples