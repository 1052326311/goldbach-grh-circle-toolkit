import GoldbachCircleToolkit.VonMangoldtNoncoprimeAndLogSeriesKit

/-! Generic real and rational logarithm partial-sum examples. -/

namespace GoldbachCircleToolkitExamples.LogPartialSum

open GoldbachCircleToolkit.VonMangoldtLogSeries

/-- Arbitrary truncations at `x = 1 / 3` give lower bounds for `log 2`. -/
theorem logTwoPartialSumDemo (N : ℕ) :
    (∑ j ∈ Finset.range N, 2 * (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) ≤
      Real.log 2 := by
  have h := partial_sum_le_log_sub_log (x := 1 / 3) (by norm_num) (by norm_num) N
  have heq : Real.log (1 + (1 / 3 : ℝ)) - Real.log (1 - (1 / 3 : ℝ)) =
      Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    congr 1
    norm_num
  rwa [heq] at h

/-- The finite arithmetic can instead be carried out exactly in `ℚ`. -/
theorem rationalPartialSumDemo (N : ℕ) :
    ((∑ j ∈ Finset.range N,
      2 * (3 / 5 : ℚ) ^ (2 * j + 1) / (2 * (j : ℚ) + 1) : ℚ) : ℝ) ≤
      Real.log (1 + ((3 / 5 : ℚ) : ℝ)) - Real.log (1 - ((3 / 5 : ℚ) : ℝ)) := by
  exact rat_partial_sum_le_log_sub_log (by norm_num) (by norm_num) N

end GoldbachCircleToolkitExamples.LogPartialSum
