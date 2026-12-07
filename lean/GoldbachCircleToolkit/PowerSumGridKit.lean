import Mathlib

/-!
Finite real power sums: degree-weighted Lipschitz control, nearest-grid
certificates on the unit interval, and cancellation before error budgeting.

Contributor: @sdasdwcccs. License: Apache-2.0.
Adapted from the contributor's independently developed generic auxiliary lemmas;
context and the boundary of the result are recorded in the attribution shard.
No problem-specific arithmetic hypotheses or conclusions occur in this module.
-/

namespace GoldbachCircleToolkit.PowerSumGrid

open scoped BigOperators

theorem abs_pow_sub_pow_le_degree {s t : ℝ}
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) (k : ℕ) :
    |t ^ k - s ^ k| ≤ (k : ℝ) * |t - s| := by
  have hmax : max |t| |s| ≤ 1 := max_le ht hs
  have hpow : max |t| |s| ^ (k - 1) ≤ 1 :=
    pow_le_one₀ (le_trans (abs_nonneg t) (le_max_left _ _)) hmax
  calc
    |t ^ k - s ^ k| ≤ |t - s| * (k : ℝ) * max |t| |s| ^ (k - 1) :=
      abs_pow_sub_pow_le t s k
    _ ≤ |t - s| * (k : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
    _ = (k : ℝ) * |t - s| := by ring

noncomputable def powerSum {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) (degree : ι → ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ S, c i * t ^ degree i

noncomputable def slopeBudget {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) (degree : ι → ℕ) : ℝ :=
  ∑ i ∈ S, |c i| * (degree i : ℝ)

theorem slopeBudget_nonneg {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) (degree : ι → ℕ) : 0 ≤ slopeBudget S c degree := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

theorem powerSum_sub_le {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) (degree : ι → ℕ) {s t : ℝ}
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    |powerSum S c degree t - powerSum S c degree s| ≤
      slopeBudget S c degree * |t - s| := by
  unfold powerSum slopeBudget
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le_degree hs ht _) (abs_nonneg _)

theorem powerSum_bound_of_nearby {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) (degree : ι → ℕ) {s t B δ : ℝ}
    (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (hnear : |t - s| ≤ δ) (hB : |powerSum S c degree s| ≤ B) :
    |powerSum S c degree t| ≤ B + slopeBudget S c degree * δ := by
  calc
    |powerSum S c degree t| =
        |(powerSum S c degree t - powerSum S c degree s) + powerSum S c degree s| := by
      congr 1
      ring
    _ ≤ |powerSum S c degree t - powerSum S c degree s| +
        |powerSum S c degree s| := abs_add_le _ _
    _ ≤ slopeBudget S c degree * δ + B := add_le_add
      ((powerSum_sub_le S c degree hs ht).trans
        (mul_le_mul_of_nonneg_left hnear (slopeBudget_nonneg S c degree))) hB
    _ = B + slopeBudget S c degree * δ := add_comm _ _

theorem nearest_grid_point {K : ℕ} (hK : 0 < K) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ j : ℕ, j ≤ K ∧ |t - (j : ℝ) / (K : ℝ)| ≤ 1 / (2 * (K : ℝ)) := by
  let j := ⌊t * (K : ℝ) + 1 / 2⌋₊
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hu0 : 0 ≤ t * (K : ℝ) + 1 / 2 := by positivity
  have hjlo : (j : ℝ) ≤ t * (K : ℝ) + 1 / 2 := Nat.floor_le hu0
  have hjhi : t * (K : ℝ) + 1 / 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hprod : t * (K : ℝ) ≤ K := by nlinarith
  have hjlt : (j : ℝ) < (K : ℝ) + 1 := by linarith
  have hjltN : j < K + 1 := by
    exact_mod_cast (show (j : ℝ) < ((K + 1 : ℕ) : ℝ) by simpa using hjlt)
  have hjK : j ≤ K := Nat.lt_succ_iff.mp hjltN
  refine ⟨j, hjK, ?_⟩
  have heq : t - (j : ℝ) / (K : ℝ) = (t * (K : ℝ) - (j : ℝ)) / (K : ℝ) := by
    rw [sub_div, mul_div_cancel_right₀ t (ne_of_gt hK0)]
  rw [heq, abs_div, abs_of_pos hK0]
  have habs : |t * (K : ℝ) - (j : ℝ)| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  calc
    |t * (K : ℝ) - (j : ℝ)| / (K : ℝ) ≤ (1 / 2) / (K : ℝ) :=
      div_le_div_of_nonneg_right habs hK0.le
    _ = 1 / (2 * (K : ℝ)) := by ring

theorem powerSum_bound_of_grid {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) (degree : ι → ℕ) {K : ℕ} (hK : 0 < K) (B : ℝ)
    (hgrid : ∀ j : ℕ, j ≤ K → |powerSum S c degree ((j : ℝ) / (K : ℝ))| ≤ B)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |powerSum S c degree t| ≤ B + slopeBudget S c degree / (2 * (K : ℝ)) := by
  obtain ⟨j, hjK, hnear⟩ := nearest_grid_point hK ht0 ht1
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hs0 : (0 : ℝ) ≤ (j : ℝ) / (K : ℝ) := by positivity
  have hs1 : (j : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hK0).mpr (by exact_mod_cast hjK)
  have hs : |(j : ℝ) / (K : ℝ)| ≤ 1 := by rwa [abs_of_nonneg hs0]
  have ht : |t| ≤ 1 := by rwa [abs_of_nonneg ht0]
  simpa only [div_eq_mul_inv, one_mul] using
    powerSum_bound_of_nearby S c degree hs ht hnear (hgrid j hjK)

open scoped BigOperators

noncomputable def groupedCoefficient {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) (degree : ι → ℕ) (k : ℕ) : ℝ :=
  ∑ i ∈ S with degree i = k, c i

theorem powerSum_grouped {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) (degree : ι → ℕ) (t : ℝ) :
    powerSum (S.image degree) (groupedCoefficient S c degree) id t =
      powerSum S c degree t := by
  classical
  unfold powerSum groupedCoefficient
  simp only [id_eq, Finset.sum_mul]
  calc
    (∑ k ∈ S.image degree, ∑ i ∈ S with degree i = k, c i * t ^ k) =
        ∑ k ∈ S.image degree, ∑ i ∈ S with degree i = k, c i * t ^ degree i := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    _ = ∑ i ∈ S, c i * t ^ degree i := Finset.sum_fiberwise_of_maps_to
      (fun i hi => Finset.mem_image_of_mem degree hi) _

theorem grouped_slopeBudget_le {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) (degree : ι → ℕ) :
    slopeBudget (S.image degree) (groupedCoefficient S c degree) id ≤
      slopeBudget S c degree := by
  classical
  unfold slopeBudget groupedCoefficient
  simp only [id_eq]
  calc
    (∑ k ∈ S.image degree, |∑ i ∈ S with degree i = k, c i| * (k : ℝ)) ≤
        ∑ k ∈ S.image degree, (∑ i ∈ S with degree i = k, |c i|) * (k : ℝ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    _ = ∑ k ∈ S.image degree, ∑ i ∈ S with degree i = k,
        |c i| * (degree i : ℝ) := by
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    _ = ∑ i ∈ S, |c i| * (degree i : ℝ) := Finset.sum_fiberwise_of_maps_to
      (fun i hi => Finset.mem_image_of_mem degree hi) _

theorem powerSum_bound_of_grouped_grid {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) (degree : ι → ℕ) {K : ℕ} (hK : 0 < K) (B : ℝ)
    (hgrid : ∀ j : ℕ, j ≤ K → |powerSum S c degree ((j : ℝ) / (K : ℝ))| ≤ B)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |powerSum S c degree t| ≤
      B + slopeBudget (S.image degree) (groupedCoefficient S c degree) id / (2 * (K : ℝ)) := by
  rw [← powerSum_grouped S c degree t]
  apply powerSum_bound_of_grid _ _ _ hK B _ ht0 ht1
  intro j hj
  rw [powerSum_grouped]
  exact hgrid j hj

/-- A strict grid certificate with the cancellation-aware interpolation cost. -/
theorem powerSum_lt_of_grouped_grid {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) (degree : ι → ℕ) {K : ℕ} (hK : 0 < K) (B T : ℝ)
    (hgrid : ∀ j : ℕ, j ≤ K → |powerSum S c degree ((j : ℝ) / (K : ℝ))| ≤ B)
    (hmargin : B + slopeBudget (S.image degree) (groupedCoefficient S c degree) id /
      (2 * (K : ℝ)) < T)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |powerSum S c degree t| < T :=
  (powerSum_bound_of_grouped_grid S c degree hK B hgrid ht0 ht1).trans_lt hmargin

end GoldbachCircleToolkit.PowerSumGrid
