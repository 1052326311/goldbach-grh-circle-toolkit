import ClassMassSampling

/-! A deterministic operator-norm bound gives a simultaneous sampling inequality for
all weighted coefficient vectors and all real common offsets. -/

open MeasureTheory Set InnerProductSpace
open scoped BigOperators

namespace ClassMassSampling

open GoldbachCircleToolkit.ContinuousParseval

variable {ι J : Type*} [Fintype ι]

/-- The quadratic form of the sum of normalized rank-one sampling operators. -/
theorem sum_samplingRow_sq_le_of_norm (samples : Finset J)
    (freq : ι → ℤ) (ℓ : ι → ℝ) (center : J → ℝ) {A : ℝ}
    (hcap : ‖∑ j ∈ samples, samplingOperator freq ℓ (center j)‖ ≤ A)
    (x : EuclideanSpace ℂ ι) :
    (∑ j ∈ samples, ‖⟪samplingRow freq ℓ (center j), x⟫_ℂ‖ ^ 2) ≤ A * ‖x‖ ^ 2 := by
  let S := ∑ j ∈ samples, samplingOperator freq ℓ (center j)
  have hquadratic : ⟪S x, x⟫_ℂ =
      ((∑ j ∈ samples, ‖⟪samplingRow freq ℓ (center j), x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [S, sum_apply, sum_inner, samplingOperator_quadratic,
      Complex.ofReal_sum]
  have hnonneg : 0 ≤ ∑ j ∈ samples, ‖⟪samplingRow freq ℓ (center j), x⟫_ℂ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = ‖⟪S x, x⟫_ℂ‖ := by rw [hquadratic, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    _ ≤ ‖S x‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ (‖S‖ * ‖x‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (S.le_opNorm x) (norm_nonneg _)
    _ = ‖S‖ * ‖x‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcap (sq_nonneg _)

/-- The sum bound applies pointwise to any coefficient vector and common offset.
In particular neither the coefficient vector nor the offset has to be fixed before
the centers are selected. -/
theorem sum_weighted_fourier_sq_le_of_norm (samples : Finset J)
    (freq : ι → ℤ) (ℓ : ι → ℝ) (center : J → ℝ)
    (hℓ : ∀ i, 0 ≤ ℓ i) (hW : 0 < ∑ i, ℓ i) {A : ℝ}
    (hcap : ‖∑ j ∈ samples, samplingOperator freq ℓ (center j)‖ ≤ A)
    (z : ι → ℂ) (u : ℝ) :
    (∑ j ∈ samples, ‖∑ i, (ℓ i : ℂ) * z i *
        eChar ((freq i : ℝ) * (center j + u))‖ ^ 2) ≤
      A * (∑ i, ℓ i) * (∑ i, ℓ i * ‖z i‖ ^ 2) := by
  let W := ∑ i, ℓ i
  let x : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i =>
    (Real.sqrt (ℓ i) : ℂ) * z i * eChar ((freq i : ℝ) * u)
  have hx : ‖x‖ ^ 2 = ∑ i, ℓ i * ‖z i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    simp [x, norm_eChar, Complex.norm_real, Real.norm_eq_abs, mul_pow, Real.sq_sqrt (hℓ i)]
  have hroot (i : ι) : Real.sqrt W * Real.sqrt (ℓ i / W) = Real.sqrt (ℓ i) := by
    have hW' : 0 < W := hW
    rw [← Real.sqrt_mul hW'.le, ← mul_div_assoc, mul_div_cancel_left₀ _ hW'.ne']
  have hfourier (j : J) :
      (∑ i, (ℓ i : ℂ) * z i * eChar ((freq i : ℝ) * (center j + u))) =
        (Real.sqrt W : ℂ) * ⟪samplingRow freq ℓ (center j), x⟫_ℂ := by
    rw [samplingRow_inner, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hcast : (Real.sqrt W : ℂ) * (Real.sqrt (ℓ i / W) : ℂ) = Real.sqrt (ℓ i) := by
      exact_mod_cast hroot i
    have hsquare : (Real.sqrt (ℓ i) : ℂ) * (Real.sqrt (ℓ i) : ℂ) = ℓ i := by
      exact_mod_cast (Real.mul_self_sqrt (hℓ i))
    rw [mul_add, eChar_add]
    change _ = (Real.sqrt W : ℂ) * (((Real.sqrt (ℓ i / W) : ℂ) *
      ((Real.sqrt (ℓ i) : ℂ) * z i * eChar ((freq i : ℝ) * u))) *
      eChar ((freq i : ℝ) * center j))
    calc
      _ = ((Real.sqrt (ℓ i) : ℂ) * (Real.sqrt (ℓ i) : ℂ)) * z i *
          (eChar ((freq i : ℝ) * center j) * eChar ((freq i : ℝ) * u)) := by rw [hsquare]
      _ = _ := by rw [← hcast]; ring
  have hsquareW : ‖(Real.sqrt W : ℂ)‖ ^ 2 = W := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg W)]
    exact Real.sq_sqrt hW.le
  simp_rw [hfourier, norm_mul, mul_pow, hsquareW]
  rw [← Finset.mul_sum]
  calc
    _ ≤ W * (A * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_samplingRow_sq_le_of_norm samples freq ℓ center hcap x) hW.le
    _ = _ := by rw [hx]; change W * _ = A * W * _; ring

/-- The event used in the matrix upper tail is measurable for measurable center coordinates. -/
theorem measurableSet_samplingOperator_norm_tail {Ω : Type*} [MeasurableSpace Ω]
    (samples : Finset J) (freq : ι → ℤ) (ℓ : ι → ℝ)
    (center : J → Ω → ℝ) (hcenter : ∀ j ∈ samples, Measurable (center j)) (A : ℝ) :
    MeasurableSet {ω | A ≤ ‖∑ j ∈ samples, samplingOperator freq ℓ (center j ω)‖} := by
  refine measurableSet_le measurable_const (Measurable.norm ?_)
  exact Finset.measurable_sum samples fun j hj =>
    (continuous_samplingOperator freq ℓ).measurable.comp (hcenter j hj)

/-- The scalar upper envelope in matrix Chernoff is increasing in both the dimension
and the expectation norm. -/
theorem matrix_chernoff_envelope_le {d D m M A : ℝ}
    (hd : 0 ≤ d) (hdD : d ≤ D) (hm : 0 ≤ m) (hmM : m ≤ M) (hA : 0 < A) :
    d * (Real.exp 1 * m / A) ^ A ≤ D * (Real.exp 1 * M / A) ^ A := by
  have hbase : 0 ≤ Real.exp 1 * m / A :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le hm) hA.le
  have hbase_le : Real.exp 1 * m / A ≤ Real.exp 1 * M / A :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmM (Real.exp_pos _).le) hA.le
  exact mul_le_mul hdD (Real.rpow_le_rpow hbase hbase_le hA.le)
    (Real.rpow_nonneg hbase _) (hd.trans hdD)

end ClassMassSampling
