import GoldbachCircleToolkit.ContinuousParsevalTrigKit

/-! The rank-one sampling operator and its expectation on a measurable frequency gate.
The probabilistic upper tail for a sum of independent operators is a separate step. -/

open MeasureTheory Set InnerProductSpace
open scoped BigOperators ComplexConjugate

namespace ClassMassSampling

open GoldbachCircleToolkit.ContinuousParseval

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The row in Euclidean coordinates. The input of the operator is the already
weighted vector with coordinates `√ℓᵢ zᵢ`. -/
def samplingRow (freq : ι → ℤ) (ℓ : ι → ℝ) (t : ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => (Real.sqrt (ℓ i / ∑ j, ℓ j) : ℂ) *
    conj (eChar ((freq i : ℝ) * t))

/-- `v(t) v(t)*/W` in Euclidean coordinates, with the factor `1/√W` in the row. -/
def samplingOperator (freq : ι → ℤ) (ℓ : ι → ℝ) (t : ℝ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  rankOne ℂ (samplingRow freq ℓ t) (samplingRow freq ℓ t)

theorem norm_samplingRow (freq : ι → ℤ) (ℓ : ι → ℝ) (t : ℝ)
    (hℓ : ∀ i, 0 ≤ ℓ i) (hW : 0 < ∑ i, ℓ i) :
    ‖samplingRow freq ℓ t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow, EuclideanSpace.norm_sq_eq]
  simp only [samplingRow, WithLp.ofLp_toLp, norm_mul, Complex.norm_conj, norm_eChar, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  simp_rw [Real.sq_sqrt (div_nonneg (hℓ _) hW.le)]
  rw [← Finset.sum_div, div_self hW.ne']

theorem norm_samplingOperator (freq : ι → ℤ) (ℓ : ι → ℝ) (t : ℝ)
    (hℓ : ∀ i, 0 ≤ ℓ i) (hW : 0 < ∑ i, ℓ i) :
    ‖samplingOperator freq ℓ t‖ = 1 := by
  rw [samplingOperator, norm_rankOne, norm_samplingRow freq ℓ t hℓ hW, mul_one]

theorem rank_samplingOperator (freq : ι → ℤ) (ℓ : ι → ℝ) (t : ℝ)
    (hℓ : ∀ i, 0 ≤ ℓ i) (hW : 0 < ∑ i, ℓ i) :
    (samplingOperator freq ℓ t).toLinearMap.rank = 1 := by
  have hrow : samplingRow freq ℓ t ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_samplingRow freq ℓ t hℓ hW]
    exact zero_lt_one
  exact rank_rankOne hrow hrow

theorem samplingOperator_nonneg (freq : ι → ℤ) (ℓ : ι → ℝ) (t : ℝ) :
    0 ≤ samplingOperator freq ℓ t :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_rankOne_self _)

theorem samplingOperator_le_one (freq : ι → ℤ) (ℓ : ι → ℝ) (t : ℝ)
    (hℓ : ∀ i, 0 ≤ ℓ i) (hW : 0 < ∑ i, ℓ i) :
    samplingOperator freq ℓ t ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg (samplingOperator freq ℓ t)
    (samplingOperator_nonneg freq ℓ t)).mp (norm_samplingOperator freq ℓ t hℓ hW).le

theorem samplingOperator_quadratic (freq : ι → ℤ) (ℓ : ι → ℝ) (t : ℝ)
    (x : EuclideanSpace ℂ ι) :
    ⟪samplingOperator freq ℓ t x, x⟫_ℂ = (‖⟪samplingRow freq ℓ t, x⟫_ℂ‖ ^ 2 : ℝ) := by
  rw [samplingOperator, rankOne_apply, inner_smul_left, Complex.conj_mul']
  exact (Complex.ofReal_pow _ _).symm

theorem samplingRow_inner (freq : ι → ℤ) (ℓ : ι → ℝ) (t : ℝ)
    (x : EuclideanSpace ℂ ι) :
    ⟪samplingRow freq ℓ t, x⟫_ℂ =
      ∑ i, ((Real.sqrt (ℓ i / ∑ j, ℓ j) : ℂ) * x i) * eChar ((freq i : ℝ) * t) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [RCLike.inner_apply, samplingRow, WithLp.ofLp_toLp, map_mul,
    Complex.conj_ofReal, Complex.conj_conj]
  ring

theorem continuous_samplingRow (freq : ι → ℤ) (ℓ : ι → ℝ) :
    Continuous (samplingRow freq ℓ) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun i => continuous_const.mul
    (Complex.continuous_conj.comp (continuous_eChar.comp (continuous_const.mul continuous_id)))

theorem continuous_samplingOperator (freq : ι → ℤ) (ℓ : ι → ℝ) :
    Continuous (samplingOperator freq ℓ) := by
  change Continuous (fun t =>
    (innerSL ℂ (samplingRow freq ℓ t)).smulRight (samplingRow freq ℓ t))
  exact (ContinuousLinearMap.smulRightL ℂ _ _).continuous₂.comp₂
    ((innerSL ℂ).continuous.comp (continuous_samplingRow freq ℓ)) (continuous_samplingRow freq ℓ)

/-- The full-circle integral is the weighted diagonal square form, by orthogonality. -/
theorem integral_unit_samplingRow (freq : ι → ℤ) (hf : Function.Injective freq)
    (ℓ : ι → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) (hW : 0 < ∑ i, ℓ i) (x : EuclideanSpace ℂ ι) :
    (∫ t in Ioc (0 : ℝ) 1, ‖⟪samplingRow freq ℓ t, x⟫_ℂ‖ ^ 2) =
      ∑ i, (ℓ i / ∑ j, ℓ j) * ‖x i‖ ^ 2 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [samplingRow_inner]
  rw [← zero_add (1 : ℝ), continuous_parseval_general 0 Finset.univ freq hf.injOn]
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg (hℓ i) hW.le)]

/-- Restrict the nonnegative Parseval integral to the gate. -/
theorem integral_gate_samplingRow_le (freq : ι → ℤ) (hf : Function.Injective freq)
    (ℓ : ι → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) (hW : 0 < ∑ i, ℓ i)
    (H : ℝ) (hH : ∀ i, ℓ i ≤ H) {G : Set ℝ} (hG : G ⊆ Ioc 0 1)
    (x : EuclideanSpace ℂ ι) :
    (∫ t in G, ‖⟪samplingRow freq ℓ t, x⟫_ℂ‖ ^ 2) ≤
      (H / ∑ i, ℓ i) * ‖x‖ ^ 2 := by
  have hcont : Continuous (fun t => ‖⟪samplingRow freq ℓ t, x⟫_ℂ‖ ^ 2) :=
    (((continuous_samplingRow freq ℓ).inner continuous_const).norm).pow _
  calc
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, ‖⟪samplingRow freq ℓ t, x⟫_ℂ‖ ^ 2 :=
      setIntegral_mono_set hcont.integrableOn_Ioc
        (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hG)
    _ = ∑ i, (ℓ i / ∑ j, ℓ j) * ‖x i‖ ^ 2 :=
      integral_unit_samplingRow freq hf ℓ hℓ hW x
    _ ≤ _ := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hH i) hW.le) (sq_nonneg _)

theorem setAverage_samplingOperator_quadratic (freq : ι → ℤ) (ℓ : ι → ℝ)
    {G : Set ℝ} (hG : G ⊆ Ioc 0 1) (x : EuclideanSpace ℂ ι) :
    ⟪(⨍ t in G, samplingOperator freq ℓ t) x, x⟫_ℂ =
      ((⨍ t in G, ‖⟪samplingRow freq ℓ t, x⟫_ℂ‖ ^ 2) : ℝ) := by
  have hT : IntegrableOn (samplingOperator freq ℓ) G :=
    (continuous_samplingOperator freq ℓ).integrableOn_Ioc.mono_set hG
  have hTx : IntegrableOn (fun t => samplingOperator freq ℓ t x) G :=
    ((continuous_samplingOperator freq ℓ).clm_apply continuous_const).integrableOn_Ioc.mono_set hG
  have hr (t : ℝ) :
      ⟪x, samplingOperator freq ℓ t x⟫_ℂ = (‖⟪samplingRow freq ℓ t, x⟫_ℂ‖ ^ 2 : ℝ) := by
    rw [← inner_conj_symm, samplingOperator_quadratic, Complex.conj_ofReal]
  have hint : ⟪x, (∫ t in G, samplingOperator freq ℓ t) x⟫_ℂ =
      ((∫ t in G, ‖⟪samplingRow freq ℓ t, x⟫_ℂ‖ ^ 2) : ℝ) := by
    rw [ContinuousLinearMap.integral_apply hT]
    change (innerSL ℂ x) (∫ t in G, samplingOperator freq ℓ t x) = _
    rw [← (innerSL ℂ x).integral_comp_comm hTx]
    simp_rw [innerSL_apply_apply, hr]
    exact integral_complex_ofReal
  rw [← inner_conj_symm]
  simp only [setAverage_eq, smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ) (E := EuclideanSpace ℂ ι),
    inner_smul_real_right, hint, Complex.real_smul, map_mul, Complex.conj_ofReal, smul_eq_mul,
    Complex.ofReal_mul]

private theorem fromReal_quadratic_nonneg (a : ℝ) :
    ((RCLike.re (a : ℂ) : ℂ) = (a : ℂ) ∧ 0 ≤ RCLike.re (a : ℂ)) ↔ 0 ≤ a := by
  change ((Complex.re (a : ℂ) : ℂ) = (a : ℂ) ∧ 0 ≤ Complex.re (a : ℂ)) ↔ 0 ≤ a
  simp

/-- For a gate of positive measure, the normalized gate average is the expectation for
a uniformly sampled center. The operator lies between zero and `H / (g W)` times the identity. -/
theorem setAverage_samplingOperator_bounds (freq : ι → ℤ) (hf : Function.Injective freq)
    (ℓ : ι → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) (hW : 0 < ∑ i, ℓ i)
    (H : ℝ) (hH : ∀ i, ℓ i ≤ H) {G : Set ℝ} (hG : G ⊆ Ioc 0 1) :
    0 ≤ (⨍ t in G, samplingOperator freq ℓ t) ∧
      (⨍ t in G, samplingOperator freq ℓ t) ≤
        (H / (volume.real G * ∑ i, ℓ i)) •
          (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := by
  constructor
  · rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro x
    rw [setAverage_samplingOperator_quadratic freq ℓ hG, fromReal_quadratic_nonneg,
      setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (integral_nonneg fun _ => sq_nonneg _)
  · rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
    intro x
    have hq := setAverage_samplingOperator_quadratic freq ℓ hG x
    let c := H / (volume.real G * ∑ i, ℓ i)
    have hi : ⟪(c • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) x, x⟫_ℂ =
        (c * ‖x‖ ^ 2 : ℝ) := by
      rw [smul_apply, one_apply_eq_self, RCLike.real_smul_eq_coe_smul (K := ℂ),
        inner_smul_real_left, inner_self_eq_norm_sq_to_K, Complex.real_smul]
      change (c : ℂ) * (‖x‖ : ℂ) ^ 2 = ((c * ‖x‖ ^ 2 : ℝ) : ℂ)
      norm_cast
    rw [sub_apply, inner_sub_left, hi, hq, ← Complex.ofReal_sub, fromReal_quadratic_nonneg,
      sub_nonneg, setAverage_eq, smul_eq_mul]
    calc
      _ ≤ (volume.real G)⁻¹ * ((H / ∑ i, ℓ i) * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (integral_gate_samplingRow_le freq hf ℓ hℓ hW H hH hG x)
          (inv_nonneg.mpr measureReal_nonneg)
      _ = _ := by
        dsimp [c]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring

/-- With the common gate law, the operator norm of the sum of the expectations is at most
`M H / (g W)`. This computation only uses the individual marginal expectations. -/
theorem norm_sum_samplingExpectation_le {J : Type*} (samples : Finset J)
    (freq : ι → ℤ) (hf : Function.Injective freq)
    (ℓ : ι → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) (hW : 0 < ∑ i, ℓ i)
    (H : ℝ) (hH₀ : 0 ≤ H) (hH : ∀ i, ℓ i ≤ H) {G : Set ℝ} (hG : G ⊆ Ioc 0 1) :
    ‖∑ _ ∈ samples, (⨍ t in G, samplingOperator freq ℓ t)‖ ≤
      samples.card * H / (volume.real G * ∑ i, ℓ i) := by
  obtain ⟨hn, hle⟩ := setAverage_samplingOperator_bounds freq hf ℓ hℓ hW H hH hG
  have hr : 0 ≤ H / (volume.real G * ∑ i, ℓ i) :=
    div_nonneg hH₀ (mul_nonneg measureReal_nonneg hW.le)
  have hop : ‖(⨍ t in G, samplingOperator freq ℓ t)‖ ≤ H / (volume.real G * ∑ i, ℓ i) :=
    (CStarAlgebra.norm_le_iff_le_algebraMap _ hr hn).mpr
      (by simpa only [Algebra.algebraMap_eq_smul_one] using hle)
  calc
    _ ≤ ∑ _ ∈ samples, ‖(⨍ t in G, samplingOperator freq ℓ t)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ samples, H / (volume.real G * ∑ i, ℓ i) := Finset.sum_le_sum fun _ _ => hop
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

end

end ClassMassSampling
