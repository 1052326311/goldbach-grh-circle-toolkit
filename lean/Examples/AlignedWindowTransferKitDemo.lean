/-
Copyright (c) 2026 Rongjun-ANU. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.AlignedWindowTransferKit

open scoped BigOperators
open GoldbachCircleToolkit.AlignedWindowTransfer

namespace GoldbachCircleToolkitExamples

/-- A square-root block scale transfers a half-power saving to a quarter-power saving. -/
theorem squareScaleDeficitDemo (P : ℕ → Prop) [DecidablePred P] {X H w : ℕ}
    (hw : 0 < w) (hwH : w ≤ H) (hscale : (H : ℝ) ≤ (w : ℝ)^2)
    (hlocal : ∀ j ∈ blockIndices X H w,
      ∃ (margin : ℝ) (err : ℕ → ℝ), 0 < margin ∧
        (∀ n ∈ block w j, P n → err n ≤ -margin) ∧
        (∑ n ∈ block w j, clippedDeficit margin (err n)) ≤ (w : ℝ) ^ (1 / 2 : ℝ)) :
    (((Finset.Icc X (X + H)).filter P).card : ℝ) ≤ 3 * (H : ℝ) ^ (3 / 4 : ℝ) := by
  have h := window_card_power_bound_of_deficits P hw hwH
    (L := 1) (a := 2) (δ := 1 / 2) (C := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [one_mul, Real.rpow_two] using hscale) (by
      simpa only [one_mul, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hlocal)
  simpa only [Real.one_rpow, mul_one,
    show (1 : ℝ) - (1 / 2) / 2 = 3 / 4 by norm_num] using h

end GoldbachCircleToolkitExamples
