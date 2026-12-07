import GoldbachCircleToolkit.KuznetsovJDecayKit

open MeasureTheory Set GoldbachCircleToolkit.KuznetsovBesselTransforms

namespace GoldbachCircleToolkitExamples

/-- For a fixed window `[1, 2]`, the explicit constant simplifies. -/
theorem maassJTransformSpectralDecayDemo {r : ℝ} (hr : 1 ≤ r) (hr0 : r ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) :
    ‖maassJTransform r hr0 φ 1 2‖ ≤
      (Real.pi * Real.exp 1 * √(2 / (Real.pi * r))) * ∫ x in Icc (1 : ℝ) 2, ‖φ x‖ := by
  simpa using norm_maassJTransform_le_div_sqrt_spectral (b := 2) hr hr0
    (by norm_num : 0 < (1 : ℝ)) hφ

end GoldbachCircleToolkitExamples
