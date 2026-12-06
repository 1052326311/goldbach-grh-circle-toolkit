/-
Copyright (c) 2026 21dora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked drop-in example for `GoldbachCircleToolkit.DiskTaylorCoeffKit`.

The identity `f z = z` is holomorphic and bounded by `1` on the open unit disk, so the main
theorem produces a power series all of whose coefficients are bounded by `1`.
-/
import GoldbachCircleToolkit.DiskTaylorCoeffKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.DiskTaylorCoeff

theorem diskTaylorCoeffDemo :
    ∃ P : PowerSeries ℂ, (∀ m : ℕ, ‖PowerSeries.coeff m P‖ ≤ 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun m : ℕ => PowerSeries.coeff m P * z ^ m) z := by
  refine exists_powerSeries_of_bounded_unitBall (f := fun z => z) (M := 1) ?_ ?_
  · exact differentiableOn_id
  · intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact le_of_lt hz

end GoldbachCircleToolkitExamples
