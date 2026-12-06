import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-! Random-sign clipping bounds for class-mass-preserving Fourier perturbations. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace GoldbachCircleToolkit.ClassMassRandomSigns

private def clip (B x : ℝ) : ℝ := max (-B) (min B x)

private theorem abs_clip_sub {B x : ℝ} (hB : 0 ≤ B) :
    |clip B x - x| = max 0 (|x| - B) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have hmin : -B ≤ min B x := le_min (by linarith) (by linarith)
    rw [clip, max_eq_right hmin, abs_of_nonpos (sub_nonpos.mpr (min_le_right _ _))]
    rcases le_or_gt x B with h | h
    · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_left h.le, max_eq_right (sub_nonneg.mpr h.le)]
      ring
  · rw [abs_of_neg hx, clip, min_eq_right (hx.le.trans hB)]
    rw [abs_of_nonneg (sub_nonneg.mpr (le_max_right _ _))]
    rcases le_or_gt (-B) x with h | h
    · rw [max_eq_right h, max_eq_left (by linarith : -x - B ≤ 0)]
      ring
    · rw [max_eq_left h.le, max_eq_right (by linarith : 0 ≤ -x - B)]
      ring

private theorem sq_clip_sub_le {B x s : ℝ} (hB : 0 ≤ B) (hs : 0 < s) :
    (clip B x - x) ^ 2 ≤
      (2 / s ^ 2 * Real.exp (-s * B)) * (Real.exp (s * x) + Real.exp (-s * x)) := by
  have hc : 0 ≤ 2 / s ^ 2 * Real.exp (-s * B) := by positivity
  rw [← sq_abs (clip B x - x), abs_clip_sub hB]
  rcases le_or_gt |x| B with hx | hx
  · rw [max_eq_left (sub_nonpos.mpr hx), zero_pow (by decide)]
    positivity
  rw [max_eq_right (sub_nonneg.mpr hx.le)]
  have hnonneg : 0 ≤ s * (|x| - B) := mul_nonneg hs.le (sub_nonneg.mpr hx.le)
  have hq : (s * (|x| - B)) ^ 2 / 2 ≤ Real.exp (s * (|x| - B)) := by
    linarith [Real.quadratic_le_exp_of_nonneg hnonneg]
  have hq' : (|x| - B) ^ 2 ≤ (2 / s ^ 2) * Real.exp (s * (|x| - B)) := by
    rw [mul_comm, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hs)]
    nlinarith only [hq]
  rw [show s * (|x| - B) = -s * B + s * |x| by ring, Real.exp_add, ← mul_assoc] at hq'
  refine hq'.trans (mul_le_mul_of_nonneg_left ?_ hc)
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
    linarith [Real.exp_pos (-s * x)]
  · rw [abs_of_neg h, mul_neg, ← neg_mul]
    linarith [Real.exp_pos (s * x)]

private theorem integrable_clip_error_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ)
    {B s : ℝ} (hB : 0 ≤ B) (hs : 0 < s) :
    Integrable (fun ω ↦ (clip B (X ω) - X ω) ^ 2) μ := by
  have hupper := ((hX.integrable_exp_mul s).add (hX.integrable_exp_mul (-s))).const_mul
    (2 / s ^ 2 * Real.exp (-s * B))
  have hXm := hX.aestronglyMeasurable
  apply hupper.mono' (by unfold clip; fun_prop)
  exact ae_of_all _ fun ω ↦ by
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using sq_clip_sub_le (x := X ω) hB hs

/-- A sub-Gaussian MGF controls the mean squared error of symmetric clipping. The estimate
uses the two exponential moments and works without a tail-integration argument. -/
theorem integral_clip_error_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ)
    {B s : ℝ} (hB : 0 ≤ B) (hs : 0 < s) :
    (∫ ω, (max (-B) (min B (X ω)) - X ω) ^ 2 ∂μ) ≤
      4 / s ^ 2 * Real.exp ((c : ℝ) * s ^ 2 / 2 - s * B) := by
  let C : ℝ := 2 / s ^ 2 * Real.exp (-s * B)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hplus := hX.integrable_exp_mul s
  have hminus := hX.integrable_exp_mul (-s)
  have hupper : Integrable (fun ω ↦ C * (Real.exp (s * X ω) + Real.exp (-s * X ω))) μ :=
    (hplus.add hminus).const_mul C
  have hpoint (ω : Ω) : (clip B (X ω) - X ω) ^ 2 ≤
      C * (Real.exp (s * X ω) + Real.exp (-s * X ω)) := sq_clip_sub_le hB hs
  have herr := integrable_clip_error_sq hX hB hs
  change (∫ ω, (clip B (X ω) - X ω) ^ 2 ∂μ) ≤ _
  calc
    _ ≤ ∫ ω, C * (Real.exp (s * X ω) + Real.exp (-s * X ω)) ∂μ :=
      integral_mono herr hupper hpoint
    _ = C * (mgf X μ s + mgf X μ (-s)) := by
      rw [integral_const_mul, integral_add hplus hminus]
      rfl
    _ ≤ C * (Real.exp ((c : ℝ) * s ^ 2 / 2) + Real.exp ((c : ℝ) * s ^ 2 / 2)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact add_le_add (hX.mgf_le s) (by simpa only [neg_sq] using hX.mgf_le (-s))
    _ = _ := by
      unfold C
      rw [show (c : ℝ) * s ^ 2 / 2 - s * B = -s * B + (c : ℝ) * s ^ 2 / 2 by ring,
        Real.exp_add]
      ring

/-- The signed sum with fixed coefficients has sub-Gaussian proxy `∑ i, a i ^ 2`.
The signs may be any independent centered random variables almost surely in `[-1,1]`. -/
theorem signed_sum_hasSubgaussianMGF {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : ι → Ω → ℝ} (hσ : iIndepFun σ μ) (S : Finset ι) (a : ι → ℝ)
    (hm : ∀ i, AEMeasurable (σ i) μ)
    (hbound : ∀ i ∈ S, ∀ᵐ ω ∂μ, σ i ω ∈ Set.Icc (-1 : ℝ) 1)
    (hzero : ∀ i ∈ S, (∫ ω, σ i ω ∂μ) = 0) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ S, a i * σ i ω) (∑ i ∈ S, ‖a i‖₊ ^ 2) μ := by
  have : IsProbabilityMeasure μ := hσ.isProbabilityMeasure
  have hscaled : iIndepFun (fun i ω ↦ a i * σ i ω) μ :=
    hσ.comp (fun i x ↦ a i * x) (fun _ ↦ by fun_prop)
  apply HasSubgaussianMGF.sum_of_iIndepFun hscaled
  intro i hi
  have hsign : HasSubgaussianMGF (σ i) 1 μ := by
    have heq : (‖(1 : ℝ) - -1‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
      apply NNReal.eq
      norm_num [Real.nnNorm_of_nonneg]
    rw [← heq]
    exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hm i) (hbound i hi) (hzero i hi)
  convert hsign.const_mul (a i) using 1
  apply NNReal.eq
  change |a i| ^ 2 = a i ^ 2 * 1
  rw [mul_one, sq_abs]

/-- A common variance proxy gives a weighted squared clipping error bound. Independence
between coordinates is unnecessary, so the same signs can be used at every coordinate. -/
theorem integral_weighted_clip_error_sq_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    {X : ι → Ω → ℝ} {c : ι → ℝ≥0} {v : ℝ}
    (hX : ∀ i ∈ S, HasSubgaussianMGF (X i) (c i) μ)
    (hv : ∀ i ∈ S, (c i : ℝ) ≤ v) {B s : ℝ} (hB : 0 ≤ B) (hs : 0 < s) :
    (∫ ω, ∑ i ∈ S, w i * (max (-B) (min B (X i ω)) - X i ω) ^ 2 ∂μ) ≤
      (∑ i ∈ S, w i) * (4 / s ^ 2 * Real.exp (v * s ^ 2 / 2 - s * B)) := by
  have hint (i : ι) (hi : i ∈ S) :
      Integrable (fun ω ↦ w i * (clip B (X i ω) - X i ω) ^ 2) μ :=
    (integrable_clip_error_sq (hX i hi) hB hs).const_mul (w i)
  change (∫ ω, ∑ i ∈ S, w i * (clip B (X i ω) - X i ω) ^ 2 ∂μ) ≤ _
  rw [integral_finsetSum S hint, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  exact (integral_clip_error_sq_le (hX i hi) hB hs).trans (by gcongr; exact hv i hi)

/-- After the sample centers are fixed, one family of signs can be used for every
coordinate. The common proxy `v` bounds each sum of squared coefficients. -/
theorem integral_weighted_signed_clip_error_sq_le {Ω ι κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : ι → Ω → ℝ} (hσ : iIndepFun σ μ) (S : Finset ι) (P : Finset κ)
    (a : κ → ι → ℝ) (w : κ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p)
    (hm : ∀ i, AEMeasurable (σ i) μ)
    (hbound : ∀ i ∈ S, ∀ᵐ ω ∂μ, σ i ω ∈ Set.Icc (-1 : ℝ) 1)
    (hzero : ∀ i ∈ S, (∫ ω, σ i ω ∂μ) = 0) {v B : ℝ}
    (hv : ∀ p ∈ P, (∑ i ∈ S, a p i ^ 2) ≤ v) (hvpos : 0 < v) (hB : 0 < B) :
    (∫ ω, ∑ p ∈ P, w p * (max (-B) (min B (∑ i ∈ S, a p i * σ i ω)) -
      (∑ i ∈ S, a p i * σ i ω)) ^ 2 ∂μ) ≤
      (∑ p ∈ P, w p) * (4 * v ^ 2 / B ^ 2 * Real.exp (-B ^ 2 / (2 * v))) := by
  have hproxy (p : κ) (hp : p ∈ P) : ((∑ i ∈ S, ‖a p i‖₊ ^ 2 : ℝ≥0) : ℝ) ≤ v := by
    simpa [Real.norm_eq_abs, sq_abs] using hv p hp
  have h := integral_weighted_clip_error_sq_le P w hw
    (fun p _ ↦ signed_sum_hasSubgaussianMGF hσ S (a p) hm hbound hzero)
    hproxy hB.le (div_pos hB hvpos)
  have hcoef : 4 / (B / v) ^ 2 = 4 * v ^ 2 / B ^ 2 := by
    field_simp [hB.ne', hvpos.ne']
  have hexp : v * (B / v) ^ 2 / 2 - B / v * B = -B ^ 2 / (2 * v) := by
    field_simp [hvpos.ne']
    ring
  rwa [hcoef, hexp] at h

private theorem rademacher_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hm : AEMeasurable X μ)
    (hsq : ∀ᵐ ω ∂μ, (X ω) ^ 2 = 1) : MemLp X 2 μ := by
  apply MemLp.of_bound hm.aestronglyMeasurable 1
  filter_upwards [hsq] with ω hω
  have happ : |X ω| = |(1 : ℝ)| := (sq_eq_sq_iff_abs_eq_abs _ _).1 (by simpa using hω)
  simp [Real.norm_eq_abs, happ]

/-- Cancellation of the cross terms in the real second moment of fixed coefficients
against independent Rademacher signs. The same formula allows a fixed additive signal. -/
theorem integral_signed_sum_add_sq {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : ι → Ω → ℝ} (hσ : iIndepFun σ μ) (S : Finset ι) (a : ι → ℝ) (b : ℝ)
    (hm : ∀ i, AEMeasurable (σ i) μ)
    (hsq : ∀ i ∈ S, ∀ᵐ ω ∂μ, (σ i ω) ^ 2 = 1)
    (hzero : ∀ i ∈ S, (∫ ω, σ i ω ∂μ) = 0) :
    (∫ ω, ((∑ i ∈ S, a i * σ i ω) + b) ^ 2 ∂μ) =
      (∑ i ∈ S, a i ^ 2) + b ^ 2 := by
  have : IsProbabilityMeasure μ := hσ.isProbabilityMeasure
  let X : ι → Ω → ℝ := fun i ω ↦ a i * σ i ω
  have hX_indep : iIndepFun X μ := hσ.comp (fun i x ↦ a i * x) (fun _ ↦ by fun_prop)
  have hX_lp (i : ι) (hi : i ∈ S) : MemLp (X i) 2 μ :=
    (rademacher_memLp_two (hm i) (hsq i hi)).const_mul _
  let Y : Ω → ℝ := fun ω ↦ ∑ i ∈ S, X i ω
  have hY_lp : MemLp Y 2 μ := memLp_finsetSum S hX_lp
  have hY_mean : (∫ ω, Y ω ∂μ) = 0 := by
    unfold Y
    rw [integral_finsetSum S (fun i hi ↦ (hX_lp i hi).integrable (by norm_num))]
    exact Finset.sum_eq_zero fun i hi ↦ by
      simp [X, integral_const_mul, hzero i hi]
  have hvar : variance Y μ = ∑ i ∈ S, a i ^ 2 := by
    have hpair : Set.Pairwise (↑S : Set ι) (fun i j ↦ IndepFun (X i) (X j) μ) :=
      fun _ _ _ _ hij ↦ hX_indep.indepFun hij
    have hY_eq : Y = ∑ i ∈ S, X i := by funext ω; simp [Y, Finset.sum_apply]
    rw [hY_eq, IndepFun.variance_sum hX_lp hpair]
    apply Finset.sum_congr rfl
    intro i hi
    unfold X
    rw [variance_const_mul, variance_eq_integral (hm i), hzero i hi]
    have hconst : (∫ ω, (σ i ω - 0) ^ 2 ∂μ) = 1 := by
      rw [show (∫ ω, (σ i ω - 0) ^ 2 ∂μ) = ∫ _ : Ω, (1 : ℝ) ∂μ by
        apply integral_congr_ae
        filter_upwards [hsq i hi] with ω hω using by simpa only [sub_zero] using hω]
      simp
    rw [hconst, mul_one]
  let Z : Ω → ℝ := fun ω ↦ Y ω + b
  have hZ_lp : MemLp Z 2 μ := hY_lp.add (memLp_const b)
  have hZ_mean : (∫ ω, Z ω ∂μ) = b := by
    unfold Z
    rw [integral_add (hY_lp.integrable (by norm_num)) (integrable_const b), hY_mean]
    simp
  have hfinal := variance_eq_sub hZ_lp
  change variance Z μ = (∫ ω, (Z ω) ^ 2 ∂μ) - (∫ ω, Z ω ∂μ) ^ 2 at hfinal
  rw [hZ_mean, show variance Z μ = variance Y μ from
    variance_add_const hY_lp.aestronglyMeasurable b, hvar] at hfinal
  change (∫ ω, (Z ω) ^ 2 ∂μ) = _
  linarith only [hfinal]

/-- Complex version of the exact second moment, for the Fourier signal plus signed noise. -/
theorem integral_signed_sum_add_norm_sq {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : ι → Ω → ℝ} (hσ : iIndepFun σ μ) (S : Finset ι) (a : ι → ℂ) (b : ℂ)
    (hm : ∀ i, AEMeasurable (σ i) μ)
    (hsq : ∀ i ∈ S, ∀ᵐ ω ∂μ, (σ i ω) ^ 2 = 1)
    (hzero : ∀ i ∈ S, (∫ ω, σ i ω ∂μ) = 0) :
    (∫ ω, ‖(∑ i ∈ S, a i * (σ i ω : ℂ)) + b‖ ^ 2 ∂μ) =
      (∑ i ∈ S, ‖a i‖ ^ 2) + ‖b‖ ^ 2 := by
  have : IsProbabilityMeasure μ := hσ.isProbabilityMeasure
  have hnorm (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
  have hint (c : ι → ℝ) (d : ℝ) :
      Integrable (fun ω ↦ ((∑ i ∈ S, c i * σ i ω) + d) ^ 2) μ := by
    apply MemLp.integrable_sq
    exact (memLp_finsetSum S (fun i hi ↦
      (rademacher_memLp_two (hm i) (hsq i hi)).const_mul (c i))).add (memLp_const d)
  simp only [hnorm, Complex.add_re, Complex.add_im, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, zero_add]
  rw [integral_add (hint (fun i ↦ (a i).re) b.re) (hint (fun i ↦ (a i).im) b.im),
    integral_signed_sum_add_sq hσ S (fun i ↦ (a i).re) b.re hm hsq hzero,
    integral_signed_sum_add_sq hσ S (fun i ↦ (a i).im) b.im hm hsq hzero,
    Finset.sum_add_distrib]
  ring

end GoldbachCircleToolkit.ClassMassRandomSigns
