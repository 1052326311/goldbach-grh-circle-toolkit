import GoldbachCircleToolkit.KuznetsovJGreen

open MeasureTheory Set
open GoldbachCircleToolkit.KuznetsovBesselTransforms
open scoped ContDiff

namespace GoldbachCircleToolkitExamples

/-- A smooth compactly supported window admits arbitrary spectral decay after
iterating the positive-axis Bessel differential operator. -/
theorem maassJTransformIteratedDecayDemo {r : ℝ} (hr : 1 ≤ |r|) (hr0 : r ≠ 0)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo (1 : ℝ) 2)
    (n : ℕ) :
    ‖maassJPositiveAxisTransform r hr0 φ‖ ≤
      ((Real.pi * Real.exp 1 * √(2 / (Real.pi * |r|))) *
        ∫ x in Icc (1 : ℝ) 2, ‖(maassJTestOperator^[n]) φ x‖) /
        (4 * |r| ^ 2) ^ n := by
  simpa using norm_maassJPositiveAxisTransform_le_iterate_testOperator hr hr0
    (by norm_num : 0 < (1 : ℝ)) (by norm_num : (1 : ℝ) ≤ 2) hφ hsupp n

end GoldbachCircleToolkitExamples
