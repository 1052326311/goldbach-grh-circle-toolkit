import GoldbachCircleToolkit.BesselJSmallArgumentKit

open Asymptotics
open scoped Topology

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.BesselJSmallArgument

/-- At order zero, the first two terms are `1 - z²/4`. -/
theorem besselJZeroQuadraticDemo :
    (fun z : ℂ ↦ Complex.besselJ 0 z - (1 - z ^ 2 / 4)) =O[𝓝 0]
      (fun z : ℂ ↦ z ^ 4) := by
  have hΓ : Complex.Gamma (1 + 1) = 1 := by
    simpa using Complex.Gamma_nat_eq_factorial 1
  refine (normalizedBesselJ_sub_sum_isBigO 0 2).congr_left ?_
  intro z
  rw [besselJ_eq_cpow_mul_normalizedBesselJ, Complex.cpow_zero, one_mul]
  simp [Finset.sum_range_succ, Complex.Gamma_one, hΓ]
  ring

end GoldbachCircleToolkitExamples
