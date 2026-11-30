/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 Vinogradov reciprocal-sum & separated-point packing toolkit on `AddCircle 1`.
Depends ONLY on Mathlib and `GoldbachCircleToolkit.AnalyticTricksKit`
(zero external axioms; strictly [propext, Classical.choice, Quot.sound]).

Attribution & Inspiration (see ATTRIBUTION.md for details):
  - Distilled and reorganized into pure Mathlib from the `AddCircle 1` separated-point packing
    and Vinogradov reciprocal-sum lemmas in `goldbach-proofs`
    (`Conjectures.Goldbach.PrimeSquareDenominatorCancellation` and
     `Conjectures.Goldbach.MangoldtDenominatorDecay`).
-/
import Mathlib
import GoldbachCircleToolkit.AnalyticTricksKit

section VinogradovReciprocalKitSection

open MeasureTheory AddCircle Finset
open scoped BigOperators

namespace GoldbachCircleToolkit

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ## Section 1: Circle Kernel Mass & Logarithmic Bound -/

/-- Continuity of the decay kernel `circleKernel δ t = 1 / (δ + ‖t‖)` on `AddCircle 1`. -/
theorem circleKernel_continuous {δ : ℝ} (hδ : 0 < δ) : Continuous (circleKernel δ) := by
  unfold circleKernel
  refine continuous_const.div (continuous_const.add continuous_norm) fun t => ?_
  have := norm_nonneg t
  exact (by positivity : (0 : ℝ) < δ + ‖t‖).ne'

/-- Every continuous real-valued function on `AddCircle 1` is integrable for `haarAddCircle`. -/
theorem addCircle_integrable_of_continuous {f : AddCircle (1 : ℝ) → ℝ} (hf : Continuous f) :
    Integrable f haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Total Haar mass `L(δ) = ∫ t, 1 / (δ + ‖t‖) ∂haarAddCircle`. -/
noncomputable def circleKernelMass (δ : ℝ) : ℝ :=
  ∫ t, circleKernel δ t ∂haarAddCircle

theorem circleKernelMass_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ circleKernelMass δ :=
  integral_nonneg fun t => (circleKernel_pos hδ t).le

theorem haarAddCircle_one_eq_volume :
    (haarAddCircle : Measure (AddCircle (1 : ℝ))) = volume := by
  have h := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  rw [h]
  simp

/-- Sharp logarithmic upper bound `∫_{AddCircle 1} 1 / (δ + ‖t‖) dt ≤ 2 * log (1 + 1 / δ)`. -/
theorem circleKernelMass_le {δ : ℝ} (hδ : 0 < δ) :
    circleKernelMass δ ≤ 2 * Real.log (1 + 1 / δ) := by
  unfold circleKernelMass
  rw [haarAddCircle_one_eq_volume, ← AddCircle.intervalIntegral_preimage (1 : ℝ) (-1 / 2) (circleKernel δ)]
  have hc : Continuous (fun x : ℝ => 1 / (δ + |x|)) :=
    continuous_const.div (continuous_const.add continuous_abs) fun x =>
      (by positivity : (0 : ℝ) < δ + |x|).ne'
  have e1 : (∫ a in (-1 / 2 : ℝ)..(-1 / 2 + 1), circleKernel δ (a : AddCircle (1 : ℝ))) =
      ∫ a in (-1 / 2 : ℝ)..(1 / 2), 1 / (δ + |a|) := by
    have hhalf : (-1 / 2 + 1 : ℝ) = 1 / 2 := by norm_num
    rw [hhalf]
    apply intervalIntegral.integral_congr
    intro a ha
    rw [Set.uIcc_of_le (by norm_num)] at ha
    have hh : ‖(a : AddCircle (1 : ℝ))‖ = |a| := by
      rw [AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero]
      rw [abs_le, abs_one]
      constructor <;> linarith [ha.1, ha.2]
    simp only [circleKernel, hh]
  rw [e1]
  have e2 : (∫ a in (0 : ℝ)..(1 / 2), 1 / (δ + |a|)) = Real.log ((δ + 1 / 2) / δ) := by
    have hcongr : (∫ a in (0 : ℝ)..(1 / 2), 1 / (δ + |a|)) =
        ∫ a in (0 : ℝ)..(1 / 2), (fun y => 1 / y) (δ + a) := by
      apply intervalIntegral.integral_congr
      intro a ha
      rw [Set.uIcc_of_le (by norm_num)] at ha
      simp only [abs_of_nonneg ha.1]
    rw [hcongr, intervalIntegral.integral_comp_add_left (fun y => 1 / y) δ,
      integral_one_div_of_pos (by linarith) (by linarith)]
    simp
  have e3 : (∫ a in (-1 / 2 : ℝ)..0, 1 / (δ + |a|)) =
      ∫ a in (0 : ℝ)..(1 / 2), 1 / (δ + |a|) := by
    have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1 / 2)
      (fun a : ℝ => 1 / (δ + |a|))
    simp only [abs_neg, neg_zero] at hneg
    rw [hneg]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), e3, e2]
  have hlog : Real.log ((δ + 1 / 2) / δ) ≤ Real.log (1 + 1 / δ) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hδ]
    have hmul : (1 + 1 / δ) * δ = δ + 1 := by field_simp
    rw [hmul]
    linarith
  linarith

/-! ## Section 2: Separated-Point Packing Bounds on `AddCircle 1` -/

/-- Packing bound for `s`-separated points on `AddCircle 1` bounded away from `0` by `s / 2`:
placing disjoint closed balls of radius `s / 4` yields `∑ 1 / ‖f i‖ ≤ 7 * circleKernelMass s / s`. -/
theorem separated_far_reciprocal_sum {ι : Type*} (J : Finset ι) (f : ι → AddCircle (1 : ℝ))
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → s ≤ ‖f i - f j‖)
    (hfar : ∀ i ∈ J, s / 2 ≤ ‖f i‖) :
    ∑ i ∈ J, 1 / ‖f i‖ ≤ 7 * circleKernelMass s / s := by
  classical
  let B := fun i => Metric.closedBall (f i) (s / 4)
  have hmeas (i : ι) : MeasurableSet (B i) := measurableSet_closedBall
  have hvol (i : ι) : haarAddCircle.real (B i) = s / 2 := by
    rw [haarAddCircle_one_eq_volume, Measure.real, AddCircle.volume_closedBall,
      min_eq_right (by linarith), ENNReal.toReal_ofReal (by linarith)]
    ring
  have hdisj : Set.PairwiseDisjoint (↑J : Set ι) B := by
    intro i hi j hj hij
    apply Metric.closedBall_disjoint_closedBall
    rw [dist_eq_norm]
    have := hsep i hi j hj hij
    linarith
  have hi (i : ι) (hiJ : i ∈ J) :
      1 / ‖f i‖ ≤ (7 / s) * ∫ t in B i, circleKernel s t ∂haarAddCircle := by
    have hf := hfar i hiJ
    have hf0 : 0 < ‖f i‖ := by linarith
    have hlow : (s / 2) * (2 / (7 * ‖f i‖)) ≤ ∫ t in B i, circleKernel s t ∂haarAddCircle := by
      have hconst : ∫ _t in B i, (2 / (7 * ‖f i‖)) ∂haarAddCircle =
          (s / 2) * (2 / (7 * ‖f i‖)) := by
        rw [setIntegral_const, hvol, smul_eq_mul]
      rw [← hconst]
      apply setIntegral_mono_on (integrable_const _).integrableOn
        (addCircle_integrable_of_continuous (circleKernel_continuous hs)).integrableOn (hmeas i)
      intro t ht
      have ht' : ‖t - f i‖ ≤ s / 4 := by rw [← dist_eq_norm]; exact ht
      have h1 : ‖t‖ ≤ ‖f i‖ + s / 4 := by
        calc ‖t‖ = ‖f i + (t - f i)‖ := by congr 1; abel
          _ ≤ ‖f i‖ + ‖t - f i‖ := norm_add_le _ _
          _ ≤ _ := by linarith
      unfold circleKernel
      have := norm_nonneg t
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc 1 / ‖f i‖ = (7 / s) * ((s / 2) * (2 / (7 * ‖f i‖))) := by field_simp
      _ ≤ _ := by gcongr
  calc ∑ i ∈ J, 1 / ‖f i‖
      ≤ ∑ i ∈ J, (7 / s) * ∫ t in B i, circleKernel s t ∂haarAddCircle := sum_le_sum hi
    _ = (7 / s) * ∑ i ∈ J, ∫ t in B i, circleKernel s t ∂haarAddCircle := by rw [mul_sum]
    _ = (7 / s) * ∫ t in ⋃ i ∈ J, B i, circleKernel s t ∂haarAddCircle := by
        rw [integral_biUnion_finset J (fun i _ => hmeas i) hdisj
          (fun i _ => (addCircle_integrable_of_continuous (circleKernel_continuous hs)).integrableOn)]
    _ ≤ (7 / s) * circleKernelMass s := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact setIntegral_le_integral
          (addCircle_integrable_of_continuous (circleKernel_continuous hs))
          (Filter.Eventually.of_forall fun t => (circleKernel_pos hs t).le)
    _ = _ := by ring

/-- Weighted packing bound for `s`-separated points on `AddCircle 1`: at most one point can lie in
`‖f i‖ < s / 2` (contributing `≤ D`), while all remaining points contribute `≤ 7 * L(s) / s`. -/
theorem separated_weighted_sum {ι : Type*} (J : Finset ι) (f : ι → AddCircle (1 : ℝ))
    (w : ι → ℝ) {s D : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → s ≤ ‖f i - f j‖)
    (hD : 0 ≤ D) (hw : ∀ i ∈ J, w i ≤ D)
    (hw' : ∀ i ∈ J, s / 2 ≤ ‖f i‖ → w i ≤ 1 / ‖f i‖) :
    ∑ i ∈ J, w i ≤ D + 7 * circleKernelMass s / s := by
  classical
  rw [← sum_filter_add_sum_filter_not J (fun i => ‖f i‖ < s / 2)]
  apply add_le_add
  · have hc : (J.filter (fun i => ‖f i‖ < s / 2)).card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      by_contra hab
      simp only [mem_filter] at ha hb
      have h1 := hsep a ha.1 b hb.1 hab
      have h2 := norm_sub_le (f a) (f b)
      linarith [ha.2, hb.2]
    calc ∑ i ∈ J.filter (fun i => ‖f i‖ < s / 2), w i
        ≤ (J.filter (fun i => ‖f i‖ < s / 2)).card • D :=
          sum_le_card_nsmul _ _ _ (fun i hi => hw i (mem_filter.mp hi).1)
      _ ≤ 1 • D := by
          rw [nsmul_eq_mul, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD
      _ = D := one_nsmul _
  · have hmem (i : ι) (hi : i ∈ J.filter (fun i => ¬ ‖f i‖ < s / 2)) :
        i ∈ J ∧ s / 2 ≤ ‖f i‖ := by
      simpa only [mem_filter, not_lt] using hi
    calc _ ≤ ∑ i ∈ J.filter (fun i => ¬ ‖f i‖ < s / 2), 1 / ‖f i‖ :=
          sum_le_sum (fun i hi => hw' i (hmem i hi).1 (hmem i hi).2)
      _ ≤ _ := separated_far_reciprocal_sum _ f hs hs1
          (fun i hi j hj => hsep i (hmem i hi).1 j (hmem j hj).1)
          (fun i hi => (hmem i hi).2)

/-! ## Section 3: Rational Separation, Row Sums & Vinogradov Reciprocal-Sum Lemma -/

/-- A non-integer rational point `n / q` on `AddCircle 1` has norm at least `1 / q`. -/
theorem addCircle_rational_norm_ge (n : ℤ) (q : ℕ) (hq : 0 < q) (hnd : ¬ (q : ℤ) ∣ n) :
    1 / (q : ℝ) ≤ ‖(((n : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [AddCircle.norm_eq]
  set k := round ((1 : ℝ)⁻¹ * ((n : ℝ) / (q : ℝ)))
  have he : (n : ℝ) / (q : ℝ) - (k : ℝ) * 1 = ((n - k * q : ℤ) : ℝ) / (q : ℝ) := by
    push_cast; field_simp
  rw [he, abs_div, abs_of_pos hq']
  apply div_le_div_of_nonneg_right _ hq'.le
  have hne : n - k * q ≠ 0 := by
    intro h0
    exact hnd ⟨k, by linarith⟩
  exact_mod_cast Int.one_le_abs hne

/-- Row-sum bound for `circleKernel` along the `m`-torsion coset `x - a / m` (`0 ≤ a < m`). -/
theorem circleKernel_row_sum (m : ℕ) (hm : 0 < m) (x : AddCircle (1 : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∑ a ∈ range m, circleKernel δ (x - (((a : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ))) ≤
      (m : ℝ) * (1 / ((m : ℝ) * δ + ‖m • x‖) + 7 * circleKernelMass (1 / (m : ℝ))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h := separated_weighted_sum (range m)
    (fun a => x - (((a : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)))
    (fun a => circleKernel δ (x - (((a : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ))))
    (s := 1 / (m : ℝ)) (D := (m : ℝ) * (1 / ((m : ℝ) * δ + ‖m • x‖)))
    (by positivity) (by rw [div_le_one hm']; exact hm1) ?_ (by positivity) ?_ ?_
  · refine h.trans (le_of_eq ?_)
    field_simp
  · intro a ha b hb hab
    have he : x - (((a : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
        (x - (((b : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ))) =
        ((((b : ℤ) - (a : ℤ) : ℤ) : ℝ) / (m : ℝ) : ℝ) := by
      push_cast
      rw [sub_div, AddCircle.coe_sub]
      abel
    rw [he]
    apply addCircle_rational_norm_ge _ m hm
    intro hd
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega
  · intro a _ha
    have hp : m • (x - (((a : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ))) = m • x := by
      rw [smul_sub, ← AddCircle.coe_nsmul, nsmul_eq_mul]
      have hmul : (m : ℝ) * ((a : ℝ) / (m : ℝ)) = ((a : ℤ) : ℝ) := by push_cast; field_simp
      rw [hmul]
      have hz : (((a : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]; exact ⟨(a : ℤ), by simp⟩
      rw [hz, sub_zero]
    have hn := norm_nsmul_le (n := m) (a := x - (((a : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)))
    rw [hp] at hn
    unfold circleKernel
    have h0 := norm_nonneg (x - (((a : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)))
    have h1 := norm_nonneg (m • x)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · intro a _ha hfar
    unfold circleKernel
    have : 0 < ‖x - (((a : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ :=
      lt_of_lt_of_le (by positivity) hfar
    apply one_div_le_one_div_of_le this
    linarith

/-- Under Dirichlet approximation `|x - a / q| ≤ 1 / q²` with `gcd(|a|, q) = 1`, every non-zero
integer multiple `n` with `2 |n| ≤ q` satisfies `‖n x‖ ≥ 1 / (2 q)` on `AddCircle 1`. -/
theorem addCircle_mul_dist_lower {x : ℝ} {a : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime a.natAbs q) (hx : |x - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (n : ℤ) (hn : n ≠ 0) (hnq : 2 * |n| ≤ q) :
    1 / (2 * (q : ℝ)) ≤ ‖(((n : ℝ) * x : ℝ) : AddCircle (1 : ℝ))‖ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hnd : ¬ (q : ℤ) ∣ n * a := by
    intro hd
    have hc : IsCoprime (q : ℤ) a := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hcop
    have hd' := hc.dvd_of_dvd_mul_right hd
    have hp := abs_pos.mpr hn
    exact hn (Int.eq_zero_of_abs_lt_dvd hd' (by omega))
  have h1 := addCircle_rational_norm_ge (n * a) q hq hnd
  have he : (((n : ℝ) * x : ℝ) : AddCircle (1 : ℝ)) =
      ((((n * a : ℤ) : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) +
        (((n : ℝ) * (x - (a : ℝ) / (q : ℝ)) : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_add]; congr 1; push_cast; ring
  have h2 : ‖(((n : ℝ) * (x - (a : ℝ) / (q : ℝ)) : ℝ) : AddCircle (1 : ℝ))‖ ≤ 1 / (2 * (q : ℝ)) := by
    have hle : ‖(((n : ℝ) * (x - (a : ℝ) / (q : ℝ)) : ℝ) : AddCircle (1 : ℝ))‖ ≤
        |(n : ℝ) * (x - (a : ℝ) / (q : ℝ))| := by
      rw [AddCircle.norm_eq]
      have := round_le ((1 : ℝ)⁻¹ * ((n : ℝ) * (x - (a : ℝ) / (q : ℝ)))) 0
      simpa using this
    refine hle.trans ?_
    rw [abs_mul]
    have hnr : |(n : ℝ)| ≤ (q : ℝ) / 2 := by
      have hZ : (2 * |n| : ℤ) ≤ q := hnq
      have hR : 2 * |(n : ℝ)| ≤ (q : ℝ) := by exact_mod_cast hZ
      linarith
    calc |(n : ℝ)| * |x - (a : ℝ) / (q : ℝ)|
        ≤ ((q : ℝ) / 2) * (1 / (q : ℝ) ^ 2) := by gcongr
      _ = _ := by field_simp
  rw [he]
  have h3 := norm_sub_le_norm_add
    ((((n * a : ℤ) : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))
    (((n : ℝ) * (x - (a : ℝ) / (q : ℝ)) : ℝ) : AddCircle (1 : ℝ))
  have hhalf : 1 / (q : ℝ) = 1 / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ)) := by field_simp; norm_num
  linarith

/-- **Vinogradov Reciprocal-Sum Lemma** on `AddCircle 1`:
Given `|x - a / q| ≤ 1 / q²` with `gcd(|a|, q) = 1`, for any `R : ℕ` and `δ > 0`,
`∑_{m=1}^R 1 / (m * δ + ‖m • x‖) ≤ 2 q + (2 / (q δ)) ∑_{s=1}^R 1/s + (2 R + q) * 14 * L(1 / (2 q))`. -/
theorem vinogradov_reciprocal_sum {x : ℝ} {a : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime a.natAbs q) (hx : |x - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (R : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∑ m ∈ Icc 1 R, 1 / ((m : ℝ) * δ + ‖m • (x : AddCircle (1 : ℝ))‖) ≤
      2 * (q : ℝ) + (2 / ((q : ℝ) * δ)) * ∑ s ∈ Icc 1 R, 1 / (s : ℝ) +
        (2 * (R : ℝ) + (q : ℝ)) * 14 * circleKernelMass (1 / (2 * (q : ℝ))) := by
  classical
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let h := (q + 1) / 2
  have hh : 0 < h := by dsimp [h]; omega
  have hhq : (q : ℝ) ≤ 2 * (h : ℝ) := by
    have : q ≤ 2 * h := by dsimp [h]; omega
    exact_mod_cast this
  have hσ0 : (0 : ℝ) < 1 / (2 * (q : ℝ)) := by positivity
  have hσ1 : 1 / (2 * (q : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  let D : ℕ → ℝ := fun s => if s = 0 then 2 * (q : ℝ) else 2 / ((q : ℝ) * δ) * (1 / (s : ℝ))
  have hD (s : ℕ) : 0 ≤ D s := by dsimp [D]; split_ifs <;> positivity
  have fib (s : ℕ) :
      ∑ m ∈ (Icc 1 R).filter (fun m => m / h = s),
          1 / ((m : ℝ) * δ + ‖m • (x : AddCircle (1 : ℝ))‖) ≤
        D s + 7 * circleKernelMass (1 / (2 * (q : ℝ))) / (1 / (2 * (q : ℝ))) := by
    apply separated_weighted_sum _ (fun m : ℕ => m • (x : AddCircle (1 : ℝ))) _ hσ0 hσ1 _ (hD s)
    · intro m hm
      simp only [mem_filter, mem_Icc] at hm
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.1.1
      have hnn := norm_nonneg (m • (x : AddCircle (1 : ℝ)))
      dsimp only [D]
      split_ifs with hs
      · have hlt : m < h := by
          have := hm.2
          rw [hs, Nat.div_eq_zero_iff] at this
          omega
        have hl := addCircle_mul_dist_lower hq hcop hx (m : ℤ) (by omega)
          (by rw [abs_of_nonneg (by omega)]; dsimp [h] at hlt; omega)
        have he : ((((m : ℤ) : ℝ) * x : ℝ) : AddCircle (1 : ℝ)) = m • (x : AddCircle (1 : ℝ)) := by
          rw [← AddCircle.coe_nsmul, nsmul_eq_mul]; push_cast; rfl
        rw [he] at hl
        calc 1 / ((m : ℝ) * δ + ‖m • (x : AddCircle (1 : ℝ))‖)
            ≤ 1 / (1 / (2 * (q : ℝ))) := by
              apply one_div_le_one_div_of_le hσ0
              have : 0 < (m : ℝ) * δ := by positivity
              linarith
          _ = _ := by field_simp
      · have hs' : 0 < s := Nat.pos_of_ne_zero hs
        have hsr : (0 : ℝ) < s := by exact_mod_cast hs'
        have hge : s * h ≤ m := by rw [← hm.2]; exact Nat.div_mul_le_self m h
        have hger : (s : ℝ) * (h : ℝ) ≤ m := by exact_mod_cast hge
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (q : ℝ) * (s : ℝ) ≤ 2 * (m : ℝ) := by nlinarith
        nlinarith
    · intro m hm hfar
      simp only [mem_filter, mem_Icc] at hm
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.1.1
      apply one_div_le_one_div_of_le (lt_of_lt_of_le (by positivity) hfar)
      have : 0 < (m : ℝ) * δ := by positivity
      linarith
    · intro m hm n hn hmn
      simp only [mem_filter, mem_Icc] at hm hn
      have hm2 := hm.2
      have hn2 := hn.2
      have he : m • (x : AddCircle (1 : ℝ)) - n • (x : AddCircle (1 : ℝ)) =
          (((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * x : ℝ) : AddCircle (1 : ℝ)) := by
        rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, ← AddCircle.coe_sub,
          nsmul_eq_mul, nsmul_eq_mul]
        congr 1; push_cast; ring
      rw [he]
      apply addCircle_mul_dist_lower hq hcop hx
      · omega
      · have a1 := Nat.div_add_mod m h
        have a2 := Nat.div_add_mod n h
        have b1 := Nat.mod_lt m hh
        have b2 := Nat.mod_lt n hh
        rw [hm2] at a1
        rw [hn2] at a2
        have hz : (m : ℤ) - n = ((m % h : ℕ) : ℤ) - ((n % h : ℕ) : ℤ) := by
          have c1 : (m : ℤ) = (h * s : ℕ) + (m % h : ℕ) := by exact_mod_cast a1.symm
          have c2 : (n : ℤ) = (h * s : ℕ) + (n % h : ℕ) := by exact_mod_cast a2.symm
          rw [c1, c2]; ring
        rw [hz]
        have : |((m % h : ℕ) : ℤ) - ((n % h : ℕ) : ℤ)| ≤ h - 1 := by
          rw [abs_le]; constructor <;> omega
        have : 2 * (h : ℤ) ≤ q + 1 := by dsimp [h]; omega
        omega
  have hmaps : ∀ m ∈ Icc 1 R, m / h ∈ range (R / h + 1) := by
    intro m hm
    rw [mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hm).2)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine (sum_le_sum fun s _ => fib s).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  apply add_le_add
  · rw [sum_range_succ']
    have hD0 : D 0 = 2 * (q : ℝ) := by simp [D]
    rw [hD0, add_comm]
    apply add_le_add le_rfl
    rw [mul_sum]
    have hRh : R / h ≤ R := Nat.div_le_self _ _
    calc ∑ s ∈ range (R / h), D (s + 1)
        ≤ ∑ s ∈ range R, D (s + 1) :=
          sum_le_sum_of_subset_of_nonneg (range_mono hRh) (fun s _ _ => hD _)
      _ = ∑ s ∈ Icc 1 R, 2 / ((q : ℝ) * δ) * (1 / (s : ℝ)) := by
          rw [range_eq_Ico, sum_Ico_add' (fun s => D s) 0 R 1]
          have : Ico (0 + 1) (R + 1) = Icc 1 R := by ext; simp
          rw [this]
          apply sum_congr rfl
          intro s hs
          have : s ≠ 0 := by have := (mem_Icc.mp hs).1; omega
          simp [D, this]
  · have hLn := circleKernelMass_nonneg hσ0
    have he : 7 * circleKernelMass (1 / (2 * (q : ℝ))) / (1 / (2 * (q : ℝ))) =
        14 * (q : ℝ) * circleKernelMass (1 / (2 * (q : ℝ))) := by
      generalize circleKernelMass (1 / (2 * (q : ℝ))) = z
      field_simp; ring
    rw [he]
    have hc : ((R / h + 1 : ℕ) : ℝ) * (q : ℝ) ≤ 2 * (R : ℝ) + (q : ℝ) := by
      have h1 : ((R / h : ℕ) : ℝ) * (h : ℝ) ≤ R := by exact_mod_cast Nat.div_mul_le_self R h
      have h2 : (0 : ℝ) ≤ ((R / h : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast
      nlinarith
    calc _ = (((R / h + 1 : ℕ) : ℝ) * (q : ℝ)) * (14 * circleKernelMass (1 / (2 * (q : ℝ)))) := by ring
      _ ≤ (2 * (R : ℝ) + (q : ℝ)) * (14 * circleKernelMass (1 / (2 * (q : ℝ)))) := by gcongr
      _ = _ := by ring

end GoldbachCircleToolkit

end VinogradovReciprocalKitSection
