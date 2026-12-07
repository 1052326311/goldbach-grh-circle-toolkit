import GoldbachCircleToolkit.PowerSumGridKit

namespace GoldbachCircleToolkit.PowerSumGridDemo

open PowerSumGrid

/-- Ten certified mesh intervals give an explicit error for t minus t squared. -/
theorem quadraticGridDemo (B : ℝ)
    (hgrid : ∀ j : ℕ, j ≤ 10 → |(j : ℝ) / 10 - ((j : ℝ) / 10)^2| ≤ B)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |t - t^2| ≤ B + 3/20 := by
  let S : Finset ℕ := {0, 1}
  let c : ℕ → ℝ := fun i => if i = 0 then 1 else -1
  let d : ℕ → ℕ := fun i => if i = 0 then 1 else 2
  have heq (x : ℝ) : powerSum S c d x = x - x^2 := by
    norm_num [powerSum, S, c, d, sub_eq_add_neg]
  have hslope : slopeBudget S c d = 3 := by
    norm_num [slopeBudget, S, c, d]
  have h := powerSum_bound_of_grid S c d (K := 10) (by decide) B
    (fun j hj => by simpa only [heq, Nat.cast_ofNat] using hgrid j hj) ht0 ht1
  norm_num only [heq, hslope, Nat.cast_ofNat, show (2:ℝ)*10=20 by norm_num] at h
  exact h

/-- Equal-degree cancellation makes the grouped cost zero, even with large coefficients. -/
theorem cancellationGridDemo {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |powerSum ({0, 1} : Finset ℕ) (fun i => if i = 0 then 100 else -100)
      (fun _ => 7) t| ≤ 0 := by
  let S : Finset ℕ := {0, 1}
  let c : ℕ → ℝ := fun i => if i = 0 then 100 else -100
  let d : ℕ → ℕ := fun _ => 7
  have heq (x : ℝ) : powerSum S c d x = 0 := by
    norm_num [powerSum, S, c, d]
  have hbudget : slopeBudget (S.image d) (groupedCoefficient S c d) id = 0 := by
    norm_num [slopeBudget, groupedCoefficient, S, c, d]
  have h := powerSum_bound_of_grouped_grid S c d (K := 1) (by decide) 0
    (fun j _ => by simp only [heq, abs_zero, le_refl]) ht0 ht1
  simpa only [hbudget, zero_div, add_zero] using h

end GoldbachCircleToolkit.PowerSumGridDemo
