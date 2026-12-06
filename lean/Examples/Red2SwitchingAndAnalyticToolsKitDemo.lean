import GoldbachCircleToolkit.Red2SwitchingAndAnalyticToolsKit

namespace GoldbachCircleToolkit.Red2Tools

/-- Concrete demo of `central_window_ap_fiber_card_le` at `N = 100, d = 7, r = 3`. -/
theorem centralWindowApFiberDemo :
    ((Finset.range 100).filter (fun p => 100 < 3 * p ∧ 3 * p < 200 ∧ p % 7 = 3 % 7)).card ≤
      100 / (3 * 7) + 1 :=
  central_window_ap_fiber_card_le (by norm_num)

/-- Concrete demo of `psi1_diff_sandwich` at `x = 10, h = 2`. -/
theorem psi1DiffSandwichDemo :
    (smoothedPsi1 10 - smoothedPsi1 (10 - 2)) / 2 ≤ Chebyshev.psi 10 ∧
    Chebyshev.psi 10 ≤ (smoothedPsi1 (10 + 2) - smoothedPsi1 10) / 2 :=
  psi1_diff_sandwich (by norm_num) (by norm_num)

/-- Concrete demo of `local_spacing_weighted_diagonal_quadratic_bound4` on equally spaced
points `x_r = r` (`δ_r = 1`, `r ∈ Fin R`). -/
theorem localSpacingDiagonalDemo (R : ℕ) (a b : Fin R → ℝ) :
    ∑ s : Fin R,
      (a s ^ 2 + b s ^ 2) *
        (∑ r : Fin R, (1 : ℝ) * (1 / ((r : ℝ) - (s : ℝ))) ^ 2) ≤
      4 * ∑ s : Fin R, (a s ^ 2 + b s ^ 2) / (1 : ℝ) := by
  refine local_spacing_weighted_diagonal_quadratic_bound4
    (x := fun r : Fin R => (r : ℝ)) (δ := fun _ => (1 : ℝ)) ?_ ?_ ?_
  · intro i j hij
    exact Nat.cast_lt.mpr hij
  · intro _; norm_num
  · intro r s hrs
    have hne : (r : ℕ) ≠ (s : ℕ) := fun h => hrs (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (r : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]
      linarith
    · have h1 : (s : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]
      linarith

end GoldbachCircleToolkit.Red2Tools
