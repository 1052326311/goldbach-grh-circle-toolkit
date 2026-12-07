import GoldbachCircleToolkit.BesselJLargeArgumentKit

namespace GoldbachCircleToolkitExamples

/-- The bound also applies at order zero, a degenerate purely imaginary order. -/
theorem besselJZeroLargeArgumentDemo :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖Complex.besselJ 0 (x : ℂ)‖ ≤ C / √x := by
  simpa using GoldbachCircleToolkit.BesselJ.norm_besselJ_imaginary_order_le_div_sqrt 0

end GoldbachCircleToolkitExamples
