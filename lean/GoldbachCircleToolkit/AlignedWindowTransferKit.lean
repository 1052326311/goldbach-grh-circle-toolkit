import Mathlib

/-!
Copyright (c) 2026 Rongjun-ANU. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Aligned-window transfer

Transfer nonnegative mass from half-open aligned blocks to closed windows.
If the window length satisfies `H ≤ (L * w)^a`, the transferred power saving
is `δ / a`. A capped negative-error cost gives the corresponding count bound.

The quotient-block geometry is motivated by WeiKun's public aligned-window
reduction in goldbach-proofs PR 5055. The weighted statements below use
division fibers and do not assume a particular square-root scale.
-/

open scoped BigOperators

namespace GoldbachCircleToolkit.AlignedWindowTransfer

def block (w j : ℕ) : Finset ℕ := Finset.Ico (j * w) ((j + 1) * w)

def blockIndices (X H w : ℕ) : Finset ℕ := Finset.Icc (X / w) ((X + H) / w)

/-- Nonnegative mass in a closed window is bounded by the mass in its quotient blocks. -/
theorem window_sum_le_block_sum (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (X H w : ℕ) (hw : 0 < w) :
    (∑ n ∈ Finset.Icc X (X + H), f n) ≤ ∑ j ∈ blockIndices X H w, ∑ n ∈ block w j, f n := by
  have hmem : ∀ n ∈ Finset.Icc X (X + H), n / w ∈ blockIndices X H w := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right hlo, Nat.div_le_div_right hhi⟩
  calc
    (∑ n ∈ Finset.Icc X (X + H), f n) =
        ∑ j ∈ blockIndices X H w, ∑ n ∈ (Finset.Icc X (X + H)).filter (fun n => n / w = j), f n :=
      (Finset.sum_fiberwise_of_maps_to hmem f).symm
    _ ≤ ∑ j ∈ blockIndices X H w, ∑ n ∈ block w j, f n := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => hf n)
      intro n hn
      have hq := (Finset.mem_filter.mp hn).2
      rw [← hq]
      exact Finset.mem_Ico.mpr ⟨Nat.div_mul_le_self n w,
        (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self (n / w))⟩

/-- Endpoint overlap costs at most two block widths. -/
theorem blockIndices_card_mul_le (X H w : ℕ) (hw : 0 < w) :
    (blockIndices X H w).card * w ≤ H + 2 * w := by
  let a := X / w
  let b := (X + H) / w
  have hab : a ≤ b := Nat.div_le_div_right (by omega : X ≤ X + H)
  have hleft : X < (a + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self a)
  have hright : b * w ≤ X + H := Nat.div_mul_le_self _ _
  have hc : b + 1 - a + a = b + 1 := by omega
  have hmul := congrArg (fun k : ℕ => k * w) hc
  simp only [Nat.add_mul, Nat.one_mul] at hmul hleft
  change (Finset.Icc a b).card * w ≤ H + 2 * w
  rw [Nat.card_Icc]
  omega

theorem scale_power_bound {w H N L a δ C : ℝ} (hw : 0 < w) (hH : 0 < H)
    (hN : 0 ≤ N) (hL : 0 ≤ L) (ha : 0 < a) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hscale : H ≤ (L * w)^a) (hcount : N * w ≤ 3 * H) :
    N * (C * w ^ (1 - δ)) ≤ 3 * C * L^δ * H ^ (1 - δ / a) := by
  have hpower : H ^ (δ / a) ≤ L^δ * w^δ := by
    calc
      H ^ (δ / a) ≤ ((L * w)^a) ^ (δ / a) :=
        Real.rpow_le_rpow hH.le hscale (div_nonneg hδ ha.le)
      _ = (L * w)^δ := by
        rw [← Real.rpow_mul (mul_nonneg hL hw.le), show a * (δ / a) = δ by field_simp [ha.ne']]
      _ = L^δ * w^δ := Real.mul_rpow hL hw.le
  have hwprod : w ^ (1 - δ) * w^δ = w := by
    rw [← Real.rpow_add hw, sub_add_cancel, Real.rpow_one]
  have hHprod : H ^ (1 - δ / a) * H ^ (δ / a) = H := by
    rw [← Real.rpow_add hH, sub_add_cancel, Real.rpow_one]
  refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hH (δ / a))
  calc
    N * (C * w ^ (1 - δ)) * H ^ (δ / a) ≤
        N * (C * w ^ (1 - δ)) * (L^δ * w^δ) :=
      mul_le_mul_of_nonneg_left hpower (by positivity)
    _ = (C * L^δ) * (N * (w ^ (1 - δ) * w^δ)) := by ring
    _ = (C * L^δ) * (N * w) := by rw [hwprod]
    _ ≤ (C * L^δ) * (3 * H) :=
      mul_le_mul_of_nonneg_left hcount (mul_nonneg hC (Real.rpow_nonneg hL _))
    _ = (3 * C * L^δ) * (H ^ (1 - δ / a) * H ^ (δ / a)) := by rw [hHprod]; ring
    _ = 3 * C * L^δ * H ^ (1 - δ / a) * H ^ (δ / a) := by ring

/-- A uniform per-block mass bound with saving `δ` transfers with saving `δ / a`. -/
theorem window_sum_power_bound (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    {X H w : ℕ} {L a δ C : ℝ} (hw : 0 < w) (hwH : w ≤ H)
    (hL : 0 ≤ L) (ha : 0 < a) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hscale : (H : ℝ) ≤ (L * (w : ℝ))^a)
    (hblock : ∀ j ∈ blockIndices X H w, (∑ n ∈ block w j, f n) ≤ C * (w : ℝ) ^ (1 - δ)) :
    (∑ n ∈ Finset.Icc X (X + H), f n) ≤ 3 * C * L^δ * (H : ℝ) ^ (1 - δ / a) := by
  have hcount : (blockIndices X H w).card * w ≤ 3 * H := by
    have hwindow := blockIndices_card_mul_le X H w hw
    omega
  calc
    _ ≤ _ := window_sum_le_block_sum f hf X H w hw
    _ ≤ ∑ _j ∈ blockIndices X H w, C * (w : ℝ) ^ (1 - δ) := Finset.sum_le_sum hblock
    _ = ((blockIndices X H w).card : ℝ) * (C * (w : ℝ) ^ (1 - δ)) := by simp [nsmul_eq_mul]
    _ ≤ _ := scale_power_bound (by exact_mod_cast hw) (by exact_mod_cast hw.trans_le hwH)
      (by positivity) hL ha hδ hC hscale (by exact_mod_cast hcount)

/-- A deficit of at least the positive margin costs one, and larger deficits still cost one. -/
noncomputable def clippedDeficit (margin error : ℝ) : ℝ := min 1 ((max 0 (-error) / margin)^2)

theorem clippedDeficit_nonneg (margin error : ℝ) : 0 ≤ clippedDeficit margin error :=
  le_min zero_le_one (sq_nonneg _)

theorem clippedDeficit_eq_one {margin error : ℝ} (hm : 0 < margin) (he : error ≤ -margin) :
    clippedDeficit margin error = 1 := by
  have h : margin ≤ max 0 (-error) := (by linarith : margin ≤ -error).trans (le_max_right _ _)
  have hone : 1 ≤ max 0 (-error) / margin := (le_div_iff₀ hm).mpr (by simpa using h)
  exact min_eq_left (by nlinarith only [hone, sq_nonneg (max 0 (-error) / margin - 1)])

theorem clippedDeficit_le_first_moment (margin error : ℝ) (hm : 0 < margin) :
    clippedDeficit margin error ≤ max 0 (-error) / margin := by
  set t := max 0 (-error) / margin
  have ht : 0 ≤ t := div_nonneg (le_max_left _ _) hm.le
  change min 1 (t^2) ≤ t
  by_cases h : t ≤ 1
  · exact (min_le_right 1 (t^2)).trans (by nlinarith only [mul_nonneg ht (sub_nonneg.mpr h)])
  · exact (min_le_left 1 (t^2)).trans (lt_of_not_ge h).le

theorem clippedDeficit_le_second_moment (margin error : ℝ) :
    clippedDeficit margin error ≤ (max 0 (-error) / margin)^2 := min_le_right _ _

/-- Count marked points from block-local errors. Both the margin and the error may vary by block. -/
theorem window_card_power_bound_of_deficits (P : ℕ → Prop) [DecidablePred P]
    {X H w : ℕ} {L a δ C : ℝ} (hw : 0 < w) (hwH : w ≤ H)
    (hL : 0 ≤ L) (ha : 0 < a) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hscale : (H : ℝ) ≤ (L * (w : ℝ))^a)
    (hlocal : ∀ j ∈ blockIndices X H w,
      ∃ (margin : ℝ) (err : ℕ → ℝ), 0 < margin ∧
        (∀ n ∈ block w j, P n → err n ≤ -margin) ∧
        (∑ n ∈ block w j, clippedDeficit margin (err n)) ≤ C * (w : ℝ) ^ (1 - δ)) :
    (((Finset.Icc X (X + H)).filter P).card : ℝ) ≤ 3 * C * L^δ * (H : ℝ) ^ (1 - δ / a) := by
  let f (n : ℕ) : ℝ := if P n then 1 else 0
  have hf (n : ℕ) : 0 ≤ f n := by unfold f; split_ifs <;> norm_num
  have hmass (S : Finset ℕ) : (∑ n ∈ S, f n) = ((S.filter P).card : ℝ) := by simp [f]
  rw [← hmass]
  refine window_sum_power_bound f hf hw hwH hL ha hδ hC hscale fun j hj => ?_
  obtain ⟨margin, err, hm, herr, hbudget⟩ := hlocal j hj
  refine (Finset.sum_le_sum fun n hn => ?_).trans hbudget
  by_cases hp : P n
  · simp only [f, ite_eq_left hp, clippedDeficit_eq_one hm (herr n hn hp), le_refl]
  · simpa only [f, ite_eq_right hp] using clippedDeficit_nonneg margin (err n)

end GoldbachCircleToolkit.AlignedWindowTransfer
