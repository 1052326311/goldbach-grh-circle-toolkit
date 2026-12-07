import GoldbachCircleToolkit.DICuspStationaryPhaseKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.DICuspKloosterman

/-- The shifts of 1 modulo 4 cancel for the inverse-only phase of frequency 1. -/
theorem diSquareModulusCancellationDemo :
    ∑ t : ZMod 2, ZMod.stdAddChar
      ((1 + squareModulusShift 2 t : ZMod (2 * 2))⁻¹) = 0 := by
  have h := sum_kloostermanPhase_squareModulus_eq_zero
    (1 : (ZMod (2 * 2))ˣ) 1 0 (by change (-1 : ZMod 2) ≠ 0; decide)
  simpa using h

end GoldbachCircleToolkitExamples
