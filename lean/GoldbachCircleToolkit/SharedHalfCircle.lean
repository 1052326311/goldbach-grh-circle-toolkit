import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Coset.Card

/-! Finite half-circle collision counts and common weighted refinements. -/

open scoped BigOperators
open Finset

namespace GoldbachCircleToolkit.SharedHalfCircle

namespace HalfCircleCollision

private theorem sum_min_split (d m : ℕ) (hcut : m + 1 ≤ d)
    (hleft : 2 * m ≤ d) (hright : d ≤ 2 * m + 1) :
    (∑ j ∈ range d, min j (d - j)) =
      (∑ j ∈ range (m + 1), j) + ∑ j ∈ range (d - m), j := by
  have hlo : (∑ j ∈ range (m + 1), min j (d - j)) = ∑ j ∈ range (m + 1), j := by
    refine sum_congr rfl fun j hj => min_eq_left ?_
    rw [mem_range] at hj
    omega
  have hup : (∑ j ∈ Ico (m + 1) d, min j (d - j)) = ∑ j ∈ range (d - m), j := by
    calc
      _ = ∑ j ∈ Ico (m + 1) d, (d - j) := by
        refine sum_congr rfl fun j hj => min_eq_right ?_
        rw [mem_Ico] at hj
        omega
      _ = ∑ j ∈ Ico 1 (d - m), j := by
        rw [sum_Ico_reflect (fun j : ℕ => j) (m + 1) (Nat.le_succ d)]
        rw [show d + 1 - d = 1 by omega, show d + 1 - (m + 1) = d - m by omega]
      _ = _ := by
        symm
        simpa only [zero_add] using sum_range_eq_add_Ico (fun j => j) (show 0 < d - m by omega)
  rw [← sum_range_add_sum_Ico (fun j => min j (d - j)) hcut, hlo, hup]

/-- For `2m` evenly spaced phases the sum of their circular distances in
mesh units is `m²`. -/
theorem sum_min_even (m : ℕ) : (∑ j ∈ range (2 * m), min j (2 * m - j)) = m * m := by
  cases m with
  | zero => simp
  | succ m =>
    have hs := sum_min_split (2 * (m + 1)) (m + 1) (by omega) le_rfl (by omega)
    change (∑ j ∈ range (2 * (m + 1)), min j (2 * (m + 1) - j)) = (m + 1) * (m + 1)
    rw [hs, show 2 * (m + 1) - (m + 1) = m + 1 by omega]
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [add_mul, sum_range_id_mul_two, sum_range_id_mul_two]
    simp only [Nat.add_sub_cancel]
    ring

/-- For `2m + 1` evenly spaced phases the sum of their circular distances in
mesh units is `m(m + 1)`. -/
theorem sum_min_odd (m : ℕ) :
    (∑ j ∈ range (2 * m + 1), min j (2 * m + 1 - j)) = m * (m + 1) := by
  rw [sum_min_split (2 * m + 1) m (by omega) (by omega) le_rfl,
    show 2 * m + 1 - m = m + 1 by omega, ← two_mul,
    mul_comm 2, sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

/-- The circular distance sum as a product of two rounded half-lengths. -/
theorem sum_min_eq (d : ℕ) :
    (∑ j ∈ range d, min j (d - j)) = (d / 2) * ((d + 1) / 2) := by
  have hd : ∃ m, d = 2 * m ∨ d = 2 * m + 1 := ⟨d / 2, by omega⟩
  obtain ⟨m, hd | hd⟩ := hd
  · rw [hd, sum_min_even, show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega]
  · rw [hd, sum_min_odd, show (2 * m + 1) / 2 = m by omega,
      show (2 * m + 1 + 1) / 2 = m + 1 by omega]

/-- Mean of the common half-circle collision probabilities over the uniform
`d`-point phase mesh. Each phase separation contributes `1 - 2·dist`. -/
noncomputable def collisionAverage (d : ℕ) : ℝ :=
  (∑ j ∈ range d, (1 - 2 * ((min j (d - j) : ℕ) : ℝ) / d)) / d

private theorem collisionAverage_eq (d : ℕ) (hd : 0 < d) :
    collisionAverage d = 1 - 2 * ((∑ j ∈ range d, min j (d - j) : ℕ) : ℝ) / (d : ℝ) ^ 2 := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold collisionAverage
  rw [sum_sub_distrib, ← sum_div, ← mul_sum, ← Nat.cast_sum]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  field_simp

/-- The even-order uniform half-circle collision probability is one half. -/
theorem collisionAverage_even (m : ℕ) (hm : 0 < m) : collisionAverage (2 * m) = 1 / 2 := by
  rw [collisionAverage_eq _ (by omega), sum_min_even]
  push_cast
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp
  norm_num

/-- The odd-order mesh adds exactly `1 / (2d²)` to the mean collision. -/
theorem collisionAverage_odd (m : ℕ) :
    collisionAverage (2 * m + 1) = 1 / 2 + 1 / (2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by
  rw [collisionAverage_eq _ (by omega), sum_min_odd]
  push_cast
  field_simp
  ring

/-- The common half-circle collision bound for a cyclic phase group of order
at least two. It is sharp at order three. -/
theorem collisionAverage_le_five_ninths (d : ℕ) (hd : 2 ≤ d) : collisionAverage d ≤ 5 / 9 := by
  have hparity : ∃ m, d = 2 * m ∨ d = 2 * m + 1 := ⟨d / 2, by omega⟩
  obtain ⟨m, he | ho⟩ := hparity
  · rw [he, collisionAverage_even m (by omega)]
    norm_num
  · rw [ho, collisionAverage_odd]
    have hthree : (3 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ 2 * m + 1 by omega)
    have hden : (18 : ℝ) ≤ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hrec := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 18) hden
    linarith

/-- Number of half-circle cuts at which a phase and its rotate by `s` occupy
the same half. A cut is sampled on the cyclic `2d`-cell mesh. -/
def halfCircleCount (d s : ℕ) : ℕ :=
  ((range (2 * d)).filter fun r => r < d ↔ (r + s) % (2 * d) < d).card

private theorem wrap_once (d s r : ℕ) (hs : s < 2 * d) (hr : r < 2 * d) :
    (r + s) % (2 * d) = if r + s < 2 * d then r + s else r + s - 2 * d := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem noncollision_count (d s : ℕ) (hs : s < 2 * d) :
    ((range (2 * d)).filter fun r => ¬ (r < d ↔ (r + s) % (2 * d) < d)).card =
      2 * min s (2 * d - s) := by
  by_cases hsmall : s ≤ d
  · have hset : ((range (2 * d)).filter fun r => ¬ (r < d ↔ (r + s) % (2 * d) < d)) =
        Ico (d - s) d ∪ Ico (2 * d - s) (2 * d) := by
      ext r
      simp only [mem_filter, mem_range, mem_union, mem_Ico]
      by_cases hr : r < 2 * d
      · rw [wrap_once d s r hs hr]
        split <;> omega
      · omega
    have hdisj : Disjoint (Ico (d - s) d) (Ico (2 * d - s) (2 * d)) := by
      refine disjoint_left.mpr fun r hl hr => ?_
      rw [mem_Ico] at hl hr
      omega
    rw [hset, card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico, min_eq_left (by omega)]
    omega
  · let e := 2 * d - s
    have he : e < d := by dsimp [e]; omega
    have hset : ((range (2 * d)).filter fun r => ¬ (r < d ↔ (r + s) % (2 * d) < d)) =
        range e ∪ Ico d (d + e) := by
      ext r
      simp only [mem_filter, mem_range, mem_union, mem_Ico]
      by_cases hr : r < 2 * d
      · rw [wrap_once d s r hs hr]
        dsimp [e]
        split <;> omega
      · omega
    have hdisj : Disjoint (range e) (Ico d (d + e)) := by
      refine disjoint_left.mpr fun r hl hr => ?_
      rw [mem_range] at hl
      rw [mem_Ico] at hr
      omega
    rw [hset, card_union_of_disjoint hdisj, card_range, Nat.card_Ico, min_eq_right (by omega)]
    change e + (d + e - d) = 2 * e
    omega

/-- The cuts separating the two phases occupy two intervals, each of length
the shorter cyclic distance between the phases. -/
theorem halfCircleCount_eq (d s : ℕ) (hs : s < 2 * d) :
    halfCircleCount d s = 2 * d - 2 * min s (2 * d - s) := by
  have hcount := card_filter_add_card_filter_not (s := range (2 * d))
    (fun r => r < d ↔ (r + s) % (2 * d) < d)
  rw [noncollision_count d s hs, card_range] at hcount
  change halfCircleCount d s + 2 * min s (2 * d - s) = 2 * d at hcount
  omega

/-- The `j`th relative phase among the `d` roots is the shift by `2j` cells.
Its normalized half-circle collision count is the circular-distance formula. -/
theorem halfCircleProbability_eq (d j : ℕ) (hj : j < d) :
    (halfCircleCount d (2 * j) : ℝ) / (2 * (d : ℝ)) =
      1 - 2 * ((min j (d - j) : ℕ) : ℝ) / d := by
  have hmin : min (2 * j) (2 * d - 2 * j) = 2 * min j (d - j) := by
    rcases le_total j (d - j) with h | h
    · rw [min_eq_left h, min_eq_left (by omega)]
    · rw [min_eq_right h, min_eq_right (by omega)]
      omega
  have hbound : 2 * min j (d - j) ≤ d := by
    have h₁ := min_le_left j (d - j)
    have h₂ := min_le_right j (d - j)
    omega
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [halfCircleCount_eq d (2 * j) (by omega), hmin,
    Nat.cast_sub (by omega : 2 * (2 * min j (d - j)) ≤ 2 * d)]
  push_cast
  field_simp

/-- The uniform mean of the actual finite half-circle counts. -/
theorem collisionAverage_eq_grid_sum (d : ℕ) :
    collisionAverage d =
      (∑ j ∈ range d, (halfCircleCount d (2 * j) : ℝ) / (2 * (d : ℝ))) / d := by
  unfold collisionAverage
  congr 1
  exact sum_congr rfl fun j hj => (halfCircleProbability_eq d j (mem_range.mp hj)).symm

/-- The choices of relative phase and cut for which the two phases collide. -/
def gridCollisions (d : ℕ) : Finset (ℕ × ℕ) :=
  ((range d) ×ˢ (range (2 * d))).filter fun jr =>
    jr.2 < d ↔ (jr.2 + 2 * jr.1) % (2 * d) < d

/-- Counting joint collisions is the same as summing the cut count over the
possible relative phases. -/
theorem gridCollisions_card_eq (d : ℕ) :
    (gridCollisions d).card = ∑ j ∈ range d, halfCircleCount d (2 * j) := by
  simp only [gridCollisions, halfCircleCount, card_eq_sum_ones, sum_filter, sum_product]

/-- Uniform sampling of the product grid realizes the stated mean as a single
fraction of choices. -/
theorem collisionAverage_eq_grid_density (d : ℕ) :
    collisionAverage d = (gridCollisions d).card / (((range d) ×ˢ (range (2 * d))).card : ℝ) := by
  rw [collisionAverage_eq_grid_sum, ← sum_div, ← Nat.cast_sum, ← gridCollisions_card_eq,
    card_product, card_range, card_range, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, div_div,
    mul_comm (2 * (d : ℝ)) (d : ℝ)]

/-- The collision count satisfies the budget for a common uniform choice
of both a relative phase and a half-circle cut. -/
theorem gridCollisions_card_le (d : ℕ) (hd : 2 ≤ d) :
    ((gridCollisions d).card : ℝ) ≤
      (5 / 9) * (((range d) ×ˢ (range (2 * d))).card : ℝ) := by
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < (((range d) ×ˢ (range (2 * d))).card : ℝ) := by
    simp only [card_product, card_range, Nat.cast_mul, Nat.cast_ofNat]
    positivity
  rw [← div_le_iff₀ hpos, ← collisionAverage_eq_grid_density]
  exact collisionAverage_le_five_ninths d hd

end HalfCircleCollision

namespace TableCollisionBudget

/-- The mass of the witnesses that survive a common choice `b`. -/
def survivingMass {B I : Type*} (W : Finset I) (w : I → ℝ)
    (kept : B → I → Prop) [∀ b i, Decidable (kept b i)] (b : B) : ℝ :=
  ∑ i ∈ W.filter (kept b), w i

/-- Transpose the weighted average so that each witness is charged its own
survival probability. -/
theorem weighted_survivingMass_eq {B I : Type*} (F : Finset B) (W : Finset I)
    (μ : B → ℝ) (w : I → ℝ) (kept : B → I → Prop) [∀ b i, Decidable (kept b i)] :
    (∑ b ∈ F, μ b * survivingMass W w kept b) =
      ∑ i ∈ W, w i * ∑ b ∈ F.filter (fun b => kept b i), μ b := by
  simp only [survivingMass, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp only [mul_comm (μ _) (w _)]

/-- A single choice of positive probability achieves the common survival budget. -/
theorem exists_positive_choice_le {B I : Type*} (F : Finset B) (W : Finset I)
    (μ : B → ℝ) (w : I → ℝ) (kept : B → I → Prop) [∀ b i, Decidable (kept b i)]
    {ρ : ℝ} (hμ : ∀ b ∈ F, 0 ≤ μ b) (hμsum : (∑ b ∈ F, μ b) = 1)
    (hw : ∀ i ∈ W, 0 ≤ w i)
    (hkeep : ∀ i ∈ W, (∑ b ∈ F.filter (fun b => kept b i), μ b) ≤ ρ) :
    ∃ b ∈ F, 0 < μ b ∧ survivingMass W w kept b ≤ ρ * ∑ i ∈ W, w i := by
  let L := ρ * ∑ i ∈ W, w i
  have havg : (∑ b ∈ F, μ b * survivingMass W w kept b) ≤ L := by
    rw [weighted_survivingMass_eq, show L = (∑ i ∈ W, w i * ρ) by
      simp only [L, sum_mul, mul_comm ρ]]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hkeep i hi) (hw i hi)
  have hconst : (∑ b ∈ F, μ b * L) = L := by rw [← sum_mul, hμsum, one_mul]
  have hpos : ∃ b ∈ F, 0 < μ b := by
    by_contra hn
    have hsum : (∑ b ∈ F, μ b) ≤ 0 := sum_nonpos fun b hb =>
      le_of_not_gt fun h => hn ⟨b, hb, h⟩
    rw [hμsum] at hsum
    exact not_le_of_gt zero_lt_one hsum
  by_contra hn
  have hlt (b : B) (hb : b ∈ F) (hp : 0 < μ b) : L < survivingMass W w kept b :=
    lt_of_not_ge fun h => hn ⟨b, hb, hp, h⟩
  have hterm (b : B) (hb : b ∈ F) : μ b * L ≤ μ b * survivingMass W w kept b := by
    rcases (hμ b hb).eq_or_lt with h | h
    · simp only [← h, zero_mul, le_refl]
    · exact (mul_lt_mul_of_pos_left (hlt b hb h) h).le
  obtain ⟨b, hb, hp⟩ := hpos
  have hstrict := sum_lt_sum hterm ⟨b, hb, mul_lt_mul_of_pos_left (hlt b hb hp) hp⟩
  rw [hconst] at hstrict
  exact (not_lt_of_ge havg) hstrict

/-- For the uniform choice, each witness must survive at most `ρ` times the
number of choices. -/
theorem exists_uniform_choice_le {B I : Type*} (F : Finset B) (W : Finset I)
    (w : I → ℝ) (kept : B → I → Prop) [∀ b i, Decidable (kept b i)]
    {ρ : ℝ} (hF : F.Nonempty) (hw : ∀ i ∈ W, 0 ≤ w i)
    (hkeep : ∀ i ∈ W, ((F.filter (fun b => kept b i)).card : ℝ) ≤ ρ * F.card) :
    ∃ b ∈ F, survivingMass W w kept b ≤ ρ * ∑ i ∈ W, w i := by
  have hn : 0 < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hμ : (∑ _ ∈ F, (1 : ℝ) / F.card) = 1 := by
    simp only [sum_const, nsmul_eq_mul, one_div, mul_inv_cancel₀ hn.ne']
  obtain ⟨b, hb, _, hbound⟩ := exists_positive_choice_le F W (fun _ => 1 / F.card) w kept
    (fun _ _ => div_nonneg zero_le_one hn.le) hμ hw (fun i hi => by
      simp only [sum_const, nsmul_eq_mul, mul_one_div]
      exact (div_le_iff₀ hn).2 (hkeep i hi))
  exact ⟨b, hb, hbound⟩

/-- All rows can be included in the same choice, with dependent witness types. -/
theorem exists_positive_choice_rows_le {B R : Type*} {I : R → Type*}
    (F : Finset B) (rows : Finset R) (W : (r : R) → Finset (I r))
    (μ : B → ℝ) (w : (r : R) → I r → ℝ) (kept : B → (r : R) → I r → Prop)
    [∀ b r i, Decidable (kept b r i)] {ρ : ℝ}
    (hμ : ∀ b ∈ F, 0 ≤ μ b) (hμsum : (∑ b ∈ F, μ b) = 1)
    (hw : ∀ r ∈ rows, ∀ i ∈ W r, 0 ≤ w r i)
    (hkeep : ∀ r ∈ rows, ∀ i ∈ W r, (∑ b ∈ F.filter (fun b => kept b r i), μ b) ≤ ρ) :
    ∃ b ∈ F, 0 < μ b ∧
      (∑ r ∈ rows, ∑ i ∈ (W r).filter (kept b r), w r i) ≤
        ρ * ∑ r ∈ rows, ∑ i ∈ W r, w r i := by
  have h := exists_positive_choice_le F (rows.sigma W) μ (fun j => w j.1 j.2)
    (fun b j => kept b j.1 j.2) hμ hμsum
    (fun j hj => hw j.1 (mem_sigma.mp hj).1 j.2 (mem_sigma.mp hj).2)
    (fun j hj => hkeep j.1 (mem_sigma.mp hj).1 j.2 (mem_sigma.mp hj).2)
  simpa only [survivingMass, sum_filter, sum_sigma] using h

/-- Deleting witnesses or tightening the survival predicate only decreases the
surviving mass, provided the original weights are nonnegative. -/
theorem survivingMass_mono {B I : Type*} {W' W : Finset I} (w : I → ℝ)
    (kept' kept : B → I → Prop) [∀ b i, Decidable (kept' b i)] [∀ b i, Decidable (kept b i)]
    (b : B) (hsub : W' ⊆ W) (hkeep : ∀ i ∈ W', kept' b i → kept b i)
    (hw : ∀ i ∈ W, 0 ≤ w i) :
    survivingMass W' w kept' b ≤ survivingMass W w kept b := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hiW, hikept⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hsub hiW, hkeep i hiW hikept⟩
  · intro i hi _
    exact hw i (mem_filter.mp hi).1

end TableCollisionBudget

namespace SignedBucketBound

/-- Signed bucket product with an allowance for each ordered off-diagonal pair. -/
noncomputable def surrogate {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (x y : ι → ℂ) : ℝ :=
  ((∑ i ∈ S, x i) * (∑ j ∈ S, y j)).re + ∑ i ∈ S, ∑ j ∈ S.erase i, ‖x i‖ * ‖y j‖

/-- The gap at any off-diagonal pair is nonnegative. -/
theorem pair_gap_nonneg (z w : ℂ) : 0 ≤ ‖z‖ * ‖w‖ + (z * w).re := by
  have h : -(z * w).re ≤ ‖z‖ * ‖w‖ := by
    simpa only [Complex.neg_re, norm_neg, Complex.norm_mul] using Complex.re_le_norm (-(z * w))
  exact (neg_le_iff_add_nonneg.mp h)

/-- The exact gap sums the real signed product and norm product at each ordered
pair of distinct indices. -/
theorem gap_eq_sum_offDiagonal {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (x y : ι → ℂ) :
    surrogate S x y - (∑ i ∈ S, (x i * y i).re) =
      ∑ i ∈ S, ∑ j ∈ S.erase i, (‖x i‖ * ‖y j‖ + (x i * y j).re) := by
  have hsplit : (∑ i ∈ S, ∑ j ∈ S, (x i * y j).re) =
      ∑ i ∈ S, ((∑ j ∈ S.erase i, (x i * y j).re) + (x i * y i).re) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact (Finset.sum_erase_add S (fun j => (x i * y j).re) hi).symm
  unfold surrogate
  rw [Finset.sum_mul_sum]
  simp_rw [Complex.re_sum]
  rw [hsplit]
  simp only [Finset.sum_add_distrib]
  ring

/-- The surrogate is an upper bound for the true sum of diagonal real products. -/
theorem diagonal_le_surrogate {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (x y : ι → ℂ) : (∑ i ∈ S, (x i * y i).re) ≤ surrogate S x y := by
  rw [← sub_nonneg, gap_eq_sum_offDiagonal]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pair_gap_nonneg (x i) (y j)

end SignedBucketBound

/-- A common law can refine heterogeneous rows if the survival probability of each
old pair is bounded by the half-circle grid density for its relative order. -/
theorem exists_shared_cut {B R : Type*} {I : R → Type*}
    (choices : Finset B) (rows : Finset R) (pairs : (r : R) → Finset (I r))
    (μ : B → ℝ) (w : (r : R) → I r → ℝ) (kept : B → (r : R) → I r → Prop)
    [∀ b r i, Decidable (kept b r i)]
    (order : (r : R) → I r → ℕ)
    (hμ : ∀ b ∈ choices, 0 ≤ μ b) (hμsum : (∑ b ∈ choices, μ b) = 1)
    (hw : ∀ r ∈ rows, ∀ i ∈ pairs r, 0 ≤ w r i)
    (horder : ∀ r ∈ rows, ∀ i ∈ pairs r, 2 ≤ order r i)
    (hkeep : ∀ r ∈ rows, ∀ i ∈ pairs r,
      (∑ b ∈ choices.filter (fun b => kept b r i), μ b) ≤
        HalfCircleCollision.collisionAverage (order r i)) :
    ∃ b ∈ choices, 0 < μ b ∧
      (∑ r ∈ rows, ∑ i ∈ (pairs r).filter (kept b r), w r i) ≤
        (5 / 9 : ℝ) * ∑ r ∈ rows, ∑ i ∈ pairs r, w r i := by
  apply TableCollisionBudget.exists_positive_choice_rows_le choices rows pairs μ w kept hμ hμsum hw
  intro r hr i hi
  exact (hkeep r hr i hi).trans
    (HalfCircleCollision.collisionAverage_le_five_ninths _ (horder r hr i hi))

namespace FiniteGroupCut

/-- Two phases lie in the same half-open semicircle after translation by the cut. -/
def sameHalf {N : ℕ} (cut left right : ZMod (2 * N)) : Prop :=
  (left - cut).val < N ↔ (right - cut).val < N

instance {N : ℕ} (cut left right : ZMod (2 * N)) : Decidable (sameHalf cut left right) :=
  inferInstanceAs (Decidable (_ ↔ _))

private theorem subgroup_mesh {M : ℕ} [NeZero M] (H : AddSubgroup (ZMod M)) :
    ∃ k : ℕ, 0 < k ∧ 0 < Nat.card H ∧ k * Nat.card H = M ∧
      ∃ e : H ≃ Fin (Nat.card H), ∀ x : H, (x : ZMod M).val = k * (e x).val := by
  classical
  let d := Nat.card H
  have hd : 0 < d := Nat.card_pos
  have hdvd : d ∣ M := by simpa [d, Nat.card_zmod] using H.card_addSubgroup_dvd_card
  obtain ⟨k, hk⟩ := hdvd
  have hk' : 0 < k := by
    by_contra! h
    exact NeZero.ne M (by simpa [Nat.eq_zero_of_le_zero h] using hk)
  have hval (x : H) : k ∣ (x : ZMod M).val := by
    have hz : d • (x : ZMod M) = 0 := by
      simpa only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] using
        congrArg (fun y : H => (y : ZMod M)) (card_nsmul_eq_zero' (x := x))
    have hc : ((d * (x : ZMod M).val : ℕ) : ZMod M) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hz]
    have hm := (ZMod.natCast_eq_zero_iff _ _).mp hc
    exact Nat.dvd_of_mul_dvd_mul_left hd
      (Eq.mp (congrArg (fun m => m ∣ d * (x : ZMod M).val) hk) hm)
  let f (x : H) : Fin d :=
    ⟨(x : ZMod M).val / k, (Nat.div_lt_iff_lt_mul hk').mpr (hk ▸ ZMod.val_lt _)⟩
  have hf (x : H) : (x : ZMod M).val = k * (f x).val :=
    (Nat.mul_div_cancel' (hval x)).symm
  have hinj : Function.Injective f := by
    intro x y heq
    exact Subtype.ext (ZMod.val_injective M (by rw [hf x, hf y, heq]))
  let : Fintype H := Fintype.ofFinite H
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨hinj, by rw [Fintype.card_fin]; exact Nat.card_eq_fintype_card.symm⟩
  exact ⟨k, hk', hd, (mul_comm k d).trans hk.symm, Equiv.ofBijective f hbij, hf⟩

private theorem sum_surjective_phase {G H : Type*} [AddGroup G] [AddGroup H]
    [Fintype G] [Fintype H] (f : G →+ H) (hf : Function.Surjective f) (F : H → ℝ) :
    ∑ x : G, F (f x) = (Nat.card f.ker : ℝ) * ∑ y : H, F y := by
  classical
  change (∑ x : G, (F ∘ f) x) = _
  rw [← Fintype.sum_fiberwise f (F ∘ f), mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have hc : Fintype.card {x // f x = y} = Nat.card f.ker := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (f.fiberEquivKerOfSurjective hf y)
  calc
    ∑ x : {x // f x = y}, (F ∘ f) x =
        ∑ _x : {x // f x = y}, F y := by
      exact sum_congr rfl fun x _ => congrArg F x.property
    _ = _ := by simp [hc, nsmul_eq_mul]

private theorem mesh_probability (N d k j : ℕ) (hk : 0 < k) (hm : k * d = 2 * N)
    (hj : j < d) :
    (HalfCircleCollision.halfCircleCount N (k * j) : ℝ) / ((2 * N : ℕ) : ℝ) =
      1 - 2 * ((min j (d - j) : ℕ) : ℝ) / d := by
  have hs : k * j < 2 * N := hm ▸ (Nat.mul_lt_mul_left hk).2 hj
  have hmin : min (k * j) (2 * N - k * j) = k * min j (d - j) := by
    rw [← hm, ← Nat.mul_sub_left_distrib, Nat.mul_min_mul_left]
  have hbound : 2 * min (k * j) (2 * N - k * j) ≤ 2 * N := by
    have hl := min_le_left (k * j) (2 * N - k * j)
    have hr := min_le_right (k * j) (2 * N - k * j)
    omega
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [HalfCircleCollision.halfCircleCount_eq _ _ hs, Nat.cast_sub hbound, hmin, ← hm]
  push_cast
  field_simp

private theorem sum_cut_by_shift {N : ℕ} [NeZero (2 * N)] (a b : ZMod (2 * N)) :
    (∑ c : ZMod (2 * N), if sameHalf c a b then (1 : ℝ) else 0) =
      (HalfCircleCollision.halfCircleCount N (b - a).val : ℝ) := by
  classical
  let count (r : ℕ) : ℝ := if r < N ↔ (r + (b - a).val) % (2 * N) < N then 1 else 0
  have htranslate :
      (∑ c : ZMod (2 * N), if sameHalf c a b then (1 : ℝ) else 0) =
        ∑ r : ZMod (2 * N), count r.val := by
    apply Fintype.sum_equiv (Equiv.subLeft a)
    intro c
    have hb : b - c = (a - c) + (b - a) := by abel
    have hval : (b - c).val = ((a - c).val + (b - a).val) % (2 * N) :=
      (congrArg ZMod.val hb).trans (ZMod.val_add _ _)
    simp only [count, sameHalf, Equiv.subLeft_apply, hval]
  rw [htranslate]
  calc
    (∑ r : ZMod (2 * N), count r.val) = ∑ r : Fin (2 * N), count r.val := by
      symm
      exact Fintype.sum_equiv (ZMod.finEquiv _).toEquiv _ _ fun r => by
        cases N
        · exact (NeZero.ne (2 * 0 : ℕ) rfl).elim
        · rfl
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range]
      rw [HalfCircleCollision.halfCircleCount, card_eq_sum_ones]
      simp only [count, Nat.cast_sum, sum_filter, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- A uniform group element and an independent uniform cut give precisely the
half-circle collision average associated with the image of the relative phase. -/
theorem pair_collision_density {G : Type*} [AddGroup G] [Fintype G]
    {N : ℕ} [NeZero (2 * N)] (left right : G →+ ZMod (2 * N)) :
    ((univ.filter fun c : G × ZMod (2 * N) => sameHalf c.2 (left c.1) (right c.1)).card : ℝ) /
      Fintype.card (G × ZMod (2 * N)) =
      HalfCircleCollision.collisionAverage (Nat.card (right - left).range) := by
  classical
  let phase := right - left
  let d := Nat.card phase.range
  let : Fintype phase.range := Fintype.ofFinite phase.range
  let count (x : phase.range) : ℝ := HalfCircleCollision.halfCircleCount N (x : ZMod (2 * N)).val
  obtain ⟨k, hk, hd, hm, e, he⟩ := subgroup_mesh phase.range
  have hsum : (∑ x : phase.range, count x) =
      ∑ j : Fin d, (HalfCircleCollision.halfCircleCount N (k * j.val) : ℝ) := by
    exact Fintype.sum_equiv e _ _ fun x => by dsimp [count]; rw [he x]
  have hcard :
      ((univ.filter fun c : G × ZMod (2 * N) => sameHalf c.2 (left c.1) (right c.1)).card : ℝ) =
        (Nat.card phase.rangeRestrict.ker : ℝ) * ∑ x : phase.range, count x := by
    calc
      _ = ∑ c : G × ZMod (2 * N), if sameHalf c.2 (left c.1) (right c.1) then (1 : ℝ) else 0 := by
        rw [card_eq_sum_ones]
        simp only [Nat.cast_sum, sum_filter, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      _ = ∑ x : G, count (phase.rangeRestrict x) := by
        rw [Fintype.sum_prod_type]
        exact sum_congr rfl fun x _ => sum_cut_by_shift (left x) (right x)
      _ = _ := sum_surjective_phase _ phase.rangeRestrict_surjective count
  have hcardG : (Fintype.card G : ℝ) = (Nat.card phase.rangeRestrict.ker : ℝ) * (d : ℝ) := by
    simpa [d, Nat.card_eq_fintype_card, nsmul_eq_mul] using
      sum_surjective_phase _ phase.rangeRestrict_surjective (fun _ => (1 : ℝ))
  have hker : (Nat.card phase.rangeRestrict.ker : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hmesh : (((2 * N : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  calc
    _ = ((∑ j : Fin d, (HalfCircleCollision.halfCircleCount N (k * j.val) : ℝ)) /
        ((2 * N : ℕ) : ℝ)) / (d : ℝ) := by
      rw [hcard, hsum, Fintype.card_prod, ZMod.card, Nat.cast_mul, hcardG]
      field_simp
    _ = _ := by
      rw [sum_div]
      change (∑ j : Fin d, (HalfCircleCollision.halfCircleCount N (k * j.val) : ℝ) /
          ((2 * N : ℕ) : ℝ)) / (d : ℝ) = HalfCircleCollision.collisionAverage d
      rw [Fin.sum_univ_eq_sum_range
        (fun j : ℕ => (HalfCircleCollision.halfCircleCount N (k * j) : ℝ) / ((2 * N : ℕ) : ℝ)) d,
        HalfCircleCollision.collisionAverage]
      congr 1
      exact sum_congr rfl fun j hj => mesh_probability N d k j hk hm (mem_range.mp hj)

private theorem relative_order_ge_two {G : Type*} [AddGroup G] {M : ℕ}
    [NeZero M] {left right : G →+ ZMod M} (hne : left ≠ right) :
    2 ≤ Nat.card (right - left).range := by
  classical
  let phase := right - left
  have hn : phase ≠ 0 := sub_ne_zero.mpr hne.symm
  obtain ⟨x, hx⟩ : ∃ x : G, phase x ≠ 0 := by
    by_contra! h
    exact hn (DFunLike.ext _ _ h)
  let : Nontrivial phase.range :=
    ⟨⟨phase.rangeRestrict x, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
  exact Finite.one_lt_card (α := phase.range)

/-- One group element and one cut refine all rows on the common modular phase
grid. The phase maps may vary from pair to pair. -/
theorem exists_modular_cut {G R : Type*} [AddGroup G] [Fintype G] {I : R → Type*}
    {N : ℕ} [NeZero (2 * N)] (rows : Finset R) (pairs : (r : R) → Finset (I r))
    (w : (r : R) → I r → ℝ)
    (left right : (r : R) → I r → G →+ ZMod (2 * N))
    (hw : ∀ r ∈ rows, ∀ i ∈ pairs r, 0 ≤ w r i)
    (hne : ∀ r ∈ rows, ∀ i ∈ pairs r, left r i ≠ right r i) :
    ∃ c : G × ZMod (2 * N),
      (∑ r ∈ rows, ∑ i ∈ (pairs r).filter
        (fun i => sameHalf c.2 (left r i c.1) (right r i c.1)), w r i) ≤
        (5 / 9 : ℝ) * ∑ r ∈ rows, ∑ i ∈ pairs r, w r i := by
  classical
  let C := G × ZMod (2 * N)
  let kept (c : C) (r : R) (i : I r) := sameHalf c.2 (left r i c.1) (right r i c.1)
  let order (r : R) (i : I r) := Nat.card (right r i - left r i).range
  have hC : 0 < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let μ (_ : C) : ℝ := 1 / Fintype.card C
  obtain ⟨c, -, -, hc⟩ := exists_shared_cut univ rows pairs μ w kept order
      (fun _ _ => div_nonneg zero_le_one hC.le) (by simp [μ, nsmul_eq_mul, hC.ne'])
      hw (fun r hr i hi => relative_order_ge_two (hne r hr i hi)) (fun r _ i _ => by
        simp only [μ, sum_const, nsmul_eq_mul, mul_one_div]
        exact (pair_collision_density (left r i) (right r i)).le)
  exact ⟨c, hc⟩

private noncomputable def circleRootChart (M : ℕ) [NeZero M] :
    ZMod M ≃+ Additive (rootsOfUnity M Circle) :=
  AddEquiv.ofBijective (ZMod.rootsOfUnityAddChar M).toAddMonoidHom
    (bijective_rootsOfUnityAddChar M)

private noncomputable def characterRoots {G : Type*} [Group G] {M : ℕ}
    (hM : Monoid.exponent G ∣ M) (χ : G →* Circle) : G →* rootsOfUnity M Circle :=
  χ.toHomUnits.codRestrict _ fun g => by
    apply (mem_rootsOfUnity' M _).2
    change χ g ^ M = 1
    obtain ⟨k, rfl⟩ := hM
    rw [← map_pow, pow_mul, Monoid.pow_exponent_eq_one, one_pow, map_one]

/-- The exact phase of a finite-order character, in turns of size `1 / M`. -/
noncomputable def characterPhase {G : Type*} [Group G] {M : ℕ} [NeZero M]
    (hM : Monoid.exponent G ∣ M) (χ : G →* Circle) : Additive G →+ ZMod M :=
  (circleRootChart M).symm.toAddMonoidHom.comp (characterRoots hM χ).toAdditive

/-- The modular phase recovers the original character on the unit circle. -/
theorem toCircle_characterPhase {G : Type*} [Group G] {M : ℕ} [NeZero M]
    (hM : Monoid.exponent G ∣ M) (χ : G →* Circle) (g : G) :
    ZMod.toCircle (characterPhase hM χ (Additive.ofMul g)) = χ g := by
  exact congrArg (fun y : Additive (rootsOfUnity M Circle) => (y.toMul.val : Circle))
    ((circleRootChart M).apply_symm_apply ((characterRoots hM χ).toAdditive (Additive.ofMul g)))

/-- Subtracting the modular cut rotates a character by the inverse cut phase. -/
theorem toCircle_characterPhase_sub {G : Type*} [Group G] {M : ℕ} [NeZero M]
    (hM : Monoid.exponent G ∣ M) (χ : G →* Circle) (g : G) (cut : ZMod M) :
    ZMod.toCircle (characterPhase hM χ (Additive.ofMul g) - cut) =
      χ g / ZMod.toCircle cut := by
  rw [AddChar.map_sub_eq_div, toCircle_characterPhase]

/-- Distinct finite-order characters have distinct exact modular phase maps. -/
theorem characterPhase_injective {G : Type*} [Group G] {M : ℕ} [NeZero M]
    (hM : Monoid.exponent G ∣ M) : Function.Injective (characterPhase hM) := by
  intro χ ψ h
  ext g
  rw [← toCircle_characterPhase hM χ g, ← toCircle_characterPhase hM ψ g, h]

/-- One evaluation and one uniform-grid semicircle cut leave at most `5/9`
of the original combined mass of the pairs of distinct characters. -/
theorem exists_character_cut {G R : Type*} [Group G] [Fintype G] {I : R → Type*}
    {N : ℕ} [NeZero (2 * N)] (hN : Monoid.exponent G ∣ 2 * N)
    (rows : Finset R) (pairs : (r : R) → Finset (I r))
    (w : (r : R) → I r → ℝ) (left right : (r : R) → I r → G →* Circle)
    (hw : ∀ r ∈ rows, ∀ i ∈ pairs r, 0 ≤ w r i)
    (hne : ∀ r ∈ rows, ∀ i ∈ pairs r, left r i ≠ right r i) :
    ∃ c : G × ZMod (2 * N),
      (∑ r ∈ rows, ∑ i ∈ (pairs r).filter (fun i =>
        sameHalf c.2 (characterPhase hN (left r i) (Additive.ofMul c.1))
          (characterPhase hN (right r i) (Additive.ofMul c.1))), w r i) ≤
        (5 / 9 : ℝ) * ∑ r ∈ rows, ∑ i ∈ pairs r, w r i := by
  obtain ⟨⟨g, cut⟩, h⟩ := exists_modular_cut rows pairs w
    (fun r i => characterPhase hN (left r i)) (fun r i => characterPhase hN (right r i)) hw
    (fun r hr i hi => (characterPhase_injective hN).ne (hne r hr i hi))
  exact ⟨(g.toMul, cut), h⟩

/-- Rows can use different character groups when each row is reached by a
surjective homomorphism from the common evaluation group. -/
theorem exists_pulledBack_character_cut {G R : Type*} [Group G] [Fintype G]
    {H I : R → Type*} [∀ r, Group (H r)] {N : ℕ} [NeZero (2 * N)]
    (hN : Monoid.exponent G ∣ 2 * N)
    (rows : Finset R) (pairs : (r : R) → Finset (I r))
    (projection : (r : R) → G →* H r)
    (hsurj : ∀ r ∈ rows, Function.Surjective (projection r))
    (w : (r : R) → I r → ℝ) (left right : (r : R) → I r → H r →* Circle)
    (hw : ∀ r ∈ rows, ∀ i ∈ pairs r, 0 ≤ w r i)
    (hne : ∀ r ∈ rows, ∀ i ∈ pairs r, left r i ≠ right r i) :
    ∃ c : G × ZMod (2 * N),
      (∑ r ∈ rows, ∑ i ∈ (pairs r).filter (fun i =>
        sameHalf c.2
          (characterPhase hN ((left r i).comp (projection r)) (Additive.ofMul c.1))
          (characterPhase hN ((right r i).comp (projection r)) (Additive.ofMul c.1))), w r i) ≤
        (5 / 9 : ℝ) * ∑ r ∈ rows, ∑ i ∈ pairs r, w r i := by
  apply exists_character_cut hN rows pairs w
    (fun r i => (left r i).comp (projection r)) (fun r i => (right r i).comp (projection r)) hw
  intro r hr i hi he
  apply hne r hr i hi
  apply MonoidHom.ext
  intro y
  obtain ⟨x, rfl⟩ := hsurj r hr y
  exact DFunLike.congr_fun he x

end FiniteGroupCut

end GoldbachCircleToolkit.SharedHalfCircle
