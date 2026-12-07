import GoldbachCircleToolkit.KuznetsovJDecayKit
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Green's identity for the Maass J transform

On a positive window, integration by parts moves the Bessel differential
operator to the test function. Each iteration supplies a factor of the
spectral eigenvalue. For smooth tests supported away from zero, this yields
arbitrary polynomial decay of the positive-axis transform.
-/

open MeasureTheory Set
open scoped ContDiff

namespace GoldbachCircleToolkit.KuznetsovBesselTransforms

private theorem integral_second_order_transfer
    {f f₁ f₂ φ φ₁ φ₂ : ℝ → ℂ} {a b : ℝ}
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ uIcc a b, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : ContinuousOn f₂ (uIcc a b))
    (hφ : ∀ x ∈ uIcc a b, HasDerivAt φ (φ₁ x) x)
    (hφ₁ : ∀ x ∈ uIcc a b, HasDerivAt φ₁ (φ₂ x) x)
    (hφ₂ : ContinuousOn φ₂ (uIcc a b))
    (hφa : φ a = 0) (hφb : φ b = 0) (hφ₁a : φ₁ a = 0) (hφ₁b : φ₁ b = 0) :
    (∫ x in a..b, f x * (φ₁ x + (x : ℂ) * φ₂ x)) =
      ∫ x in a..b, (f₁ x + (x : ℂ) * f₂ x) * φ x := by
  have hX := fun x : ℝ ↦ (hasDerivAt_id x).ofReal_comp
  have hcf₁ : ContinuousOn f₁ (uIcc a b) :=
    fun x hx ↦ (hf₁ x hx).continuousAt.continuousWithinAt
  have hcφ₁ : ContinuousOn φ₁ (uIcc a b) :=
    fun x hx ↦ (hφ₁ x hx).continuousAt.continuousWithinAt
  have hmul {g g' : ℝ → ℂ} (hg : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x) :
      ∀ x ∈ uIcc a b, HasDerivAt (fun y : ℝ ↦ (y : ℂ) * g y)
        (g x + (x : ℂ) * g' x) x := by
    intro x hx
    exact ((hX x).mul (hg x hx)).congr_deriv (by simp)
  have hci {g g' : ℝ → ℂ} (hg : ContinuousOn g (uIcc a b))
      (hg' : ContinuousOn g' (uIcc a b)) :
      IntervalIntegrable (fun x ↦ g x + (x : ℂ) * g' x) volume a b :=
    (hg.add (Complex.continuous_ofReal.continuousOn.mul hg')).intervalIntegrable
  have hleft := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf (hmul hφ₁)
    hcf₁.intervalIntegrable (hci hcφ₁ hφ₂)
  have hright := intervalIntegral.integral_mul_deriv_eq_deriv_mul (hmul hf₁) hφ
    (hci hcf₁ hf₂) hcφ₁.intervalIntegrable
  simp only [hφ₁a, hφ₁b, mul_zero, sub_zero, zero_sub] at hleft
  simp only [hφa, hφb, mul_zero, sub_zero, zero_sub] at hright
  rw [hleft, ← intervalIntegral.integral_congr (show EqOn
    (fun x : ℝ ↦ (x : ℂ) * f₁ x * φ₁ x) (fun x : ℝ ↦ f₁ x * ((x : ℂ) * φ₁ x))
    (uIcc a b) from fun x _ ↦ by ring), hright, neg_neg]

/-- The test function produced by transferring the positive-axis Bessel
differential operator against the logarithmic measure. -/
noncomputable def maassJTestOperator (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ 2 * deriv (deriv φ) x + (x : ℂ) * deriv φ x + (x : ℂ) ^ 2 * φ x

private theorem intervalIntegral_bessel_operator_transfer
    {f f₁ f₂ φ : ℝ → ℂ} {a b : ℝ} {eigenvalue : ℂ}
    (hx0 : ∀ x ∈ uIcc a b, 0 < x)
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ uIcc a b, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : ContinuousOn f₂ (uIcc a b))
    (hode : ∀ x ∈ uIcc a b,
      (x : ℂ) ^ 2 * f₂ x + (x : ℂ) * f₁ x + (x : ℂ) ^ 2 * f x = eigenvalue * f x)
    (hφ : ContDiff ℝ 2 φ)
    (hφa : φ a = 0) (hφb : φ b = 0)
    (hφ₁a : deriv φ a = 0) (hφ₁b : deriv φ b = 0) :
    (∫ x in a..b, f x * maassJTestOperator φ x * (x : ℂ)⁻¹) =
      eigenvalue * ∫ x in a..b, f x * φ x * (x : ℂ)⁻¹ := by
  have hcφ₂ : Continuous (deriv (deriv φ)) :=
    (hφ.deriv' (n := 1)).continuous_deriv (by norm_num)
  have hcf : ContinuousOn f (uIcc a b) :=
    fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hcf₁ : ContinuousOn f₁ (uIcc a b) :=
    fun x hx ↦ (hf₁ x hx).continuousAt.continuousWithinAt
  have hcφ₁ := hφ.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hX : ContinuousOn (fun x : ℝ ↦ (x : ℂ)) (uIcc a b) :=
    Complex.continuous_ofReal.continuousOn
  have hparts := integral_second_order_transfer hf hf₁ hf₂
    (fun x _ ↦ (hφ.differentiable (by norm_num) x).hasDerivAt)
    (fun x _ ↦ (hφ.differentiable_deriv_two x).hasDerivAt)
    hcφ₂.continuousOn hφa hφb hφ₁a hφ₁b
  have hleft : EqOn
      (fun x : ℝ ↦ f x * maassJTestOperator φ x * (x : ℂ)⁻¹)
      (fun x : ℝ ↦ f x * (deriv φ x + (x : ℂ) * deriv (deriv φ) x) +
        f x * ((x : ℂ) * φ x)) (uIcc a b) := by
    intro x hx
    have hx' := Complex.ofReal_ne_zero.mpr (hx0 x hx).ne'
    dsimp [maassJTestOperator]
    field_simp
    ring
  have hright : EqOn
      (fun x : ℝ ↦ (f₁ x + (x : ℂ) * f₂ x) * φ x + f x * ((x : ℂ) * φ x))
      (fun x : ℝ ↦ eigenvalue * (f x * φ x * (x : ℂ)⁻¹)) (uIcc a b) := by
    intro x hx
    have hx' := Complex.ofReal_ne_zero.mpr (hx0 x hx).ne'
    dsimp only
    field_simp
    linear_combination φ x * hode x hx
  have hfirst : IntervalIntegrable
      (fun x ↦ f x * (deriv φ x + (x : ℂ) * deriv (deriv φ) x)) volume a b :=
    (hcf.mul (hcφ₁.continuousOn.add (hX.mul hcφ₂.continuousOn))).intervalIntegrable
  have hsecond : IntervalIntegrable (fun x ↦ f x * ((x : ℂ) * φ x)) volume a b :=
    (hcf.mul (hX.mul hφ.continuous.continuousOn)).intervalIntegrable
  have hthird : IntervalIntegrable (fun x ↦ (f₁ x + (x : ℂ) * f₂ x) * φ x) volume a b :=
    ((hcf₁.add (hX.mul hf₂)).mul hφ.continuous.continuousOn).intervalIntegrable
  rw [intervalIntegral.integral_congr hleft, intervalIntegral.integral_add hfirst hsecond,
    hparts, ← intervalIntegral.integral_add hthird hsecond,
    intervalIntegral.integral_congr hright, intervalIntegral.integral_const_mul]

private theorem intervalIntegral_maassJKernel_transfer
    {r a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hφa : φ a = 0) (hφb : φ b = 0)
    (hφ₁a : deriv φ a = 0) (hφ₁b : deriv φ b = 0) :
    (∫ x in a..b, maassJKernel r (maassJTestOperator φ) x) =
      (-(4 : ℂ) * (r : ℂ) ^ 2) * ∫ x in a..b, maassJKernel r φ x := by
  let νp : ℂ := 2 * Complex.I * r
  let νm : ℂ := -2 * Complex.I * r
  let C : ℂ := (2 * Complex.I)⁻¹
  let Jp := Complex.besselJ νp
  let Jm := Complex.besselJ νm
  let f (x : ℝ) := (Jp x - Jm x) * C
  let f₁ (x : ℝ) := (deriv Jp x - deriv Jm x) * C
  let f₂ (x : ℝ) := (deriv (deriv Jp) x - deriv (deriv Jm) x) * C
  have hx0 (x : ℝ) (hx : x ∈ uIcc a b) : 0 < x := by
    rw [uIcc_of_le hab] at hx
    exact ha.trans_le hx.1
  have han (ν : ℂ) (x : ℝ) (hx : x ∈ uIcc a b) : AnalyticAt ℂ (Complex.besselJ ν) (x : ℂ) :=
    Complex.analyticAt_besselJ ν (Complex.ofReal_mem_slitPlane.mpr (hx0 x hx))
  have hp (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt f (f₁ x) x := by
    exact ((((han νp x hx).differentiableAt.hasDerivAt).comp_ofReal).sub
      (((han νm x hx).differentiableAt.hasDerivAt).comp_ofReal)).mul_const C
  have hp₁ (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt f₁ (f₂ x) x := by
    exact ((((han νp x hx).deriv.differentiableAt.hasDerivAt).comp_ofReal).sub
      (((han νm x hx).deriv.differentiableAt.hasDerivAt).comp_ofReal)).mul_const C
  have hp₂ : ContinuousOn f₂ (uIcc a b) := by
    intro x hx
    refine (((((han νp x hx).deriv.deriv.continuousAt).comp
      Complex.continuous_ofReal.continuousAt).sub
      (((han νm x hx).deriv.deriv.continuousAt).comp
      Complex.continuous_ofReal.continuousAt)).mul continuousAt_const).continuousWithinAt
  have hsq (t : ℝ) : (Complex.I * (t : ℂ)) ^ 2 = -(t : ℂ) ^ 2 := by
    rw [mul_pow, Complex.I_sq, neg_one_mul]
  have hfreqp : νp = Complex.I * ((2 * r : ℝ) : ℂ) := by dsimp [νp]; push_cast; ring
  have hfreqm : νm = Complex.I * ((-(2 * r) : ℝ) : ℂ) := by dsimp [νm]; push_cast; ring
  have hsq₁ : νp ^ 2 = -(4 : ℂ) * (r : ℂ) ^ 2 := by
    rw [hfreqp, hsq]
    push_cast
    ring
  have hsq₂ : νm ^ 2 = -(4 : ℂ) * (r : ℂ) ^ 2 := by
    rw [hfreqm, hsq]
    push_cast
    ring
  have hregular (t : ℝ) (n : ℕ) : Complex.I * (t : ℂ) + 1 + (n : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hode (x : ℝ) (hx : x ∈ uIcc a b) :
      (x : ℂ) ^ 2 * f₂ x + (x : ℂ) * f₁ x + (x : ℂ) ^ 2 * f x =
        (-(4 : ℂ) * (r : ℂ) ^ 2) * f x := by
    have hslit := Complex.ofReal_mem_slitPlane.mpr (hx0 x hx)
    have hpODE := BesselJ.besselJ_complex_order_ode νp (x : ℂ) hslit (hfreqp ▸ hregular (2 * r))
    have hmODE := BesselJ.besselJ_complex_order_ode νm (x : ℂ) hslit (hfreqm ▸ hregular (-(2 * r)))
    rw [hsq₁] at hpODE
    rw [hsq₂] at hmODE
    change (x : ℂ) ^ 2 * deriv (deriv Jp) x + (x : ℂ) * deriv Jp x +
      ((x : ℂ) ^ 2 - (-(4 : ℂ) * (r : ℂ) ^ 2)) * Jp x = 0 at hpODE
    change (x : ℂ) ^ 2 * deriv (deriv Jm) x + (x : ℂ) * deriv Jm x +
      ((x : ℂ) ^ 2 - (-(4 : ℂ) * (r : ℂ) ^ 2)) * Jm x = 0 at hmODE
    dsimp only [f, f₁, f₂]
    linear_combination C * (hpODE - hmODE)
  simpa only [maassJKernel, Complex.ofReal_inv] using
    intervalIntegral_bessel_operator_transfer hx0 hp hp₁ hp₂ hode hφ hφa hφb hφ₁a hφ₁b

/-- Transferring the Bessel operator to the test function multiplies the
windowed Maass transform by the eigenvalue `-4r²`. -/
theorem maassJTransform_testOperator {r a b : ℝ} (hr : r ≠ 0) (ha : 0 < a)
    (hab : a ≤ b) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hφa : φ a = 0) (hφb : φ b = 0)
    (hφ₁a : deriv φ a = 0) (hφ₁b : deriv φ b = 0) :
    maassJTransform r hr (maassJTestOperator φ) a b =
      (-(4 : ℂ) * (r : ℂ) ^ 2) * maassJTransform r hr φ a b := by
  simp only [maassJTransform, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  rw [intervalIntegral_maassJKernel_transfer ha hab hφ hφa hφb hφ₁a hφ₁b]
  rw [← mul_smul_comm]

/-- One transfer produces two additional inverse powers of the spectral
parameter for a twice continuously differentiable test with vanishing boundary data. -/
theorem norm_maassJTransform_le_testOperator_div_spectral_sq {r a b : ℝ}
    (hr : 1 ≤ r) (hr0 : r ≠ 0) (ha : 0 < a) (hab : a ≤ b)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hφa : φ a = 0) (hφb : φ b = 0)
    (hφ₁a : deriv φ a = 0) (hφ₁b : deriv φ b = 0) :
    ‖maassJTransform r hr0 φ a b‖ ≤
      ((Real.pi * Real.exp ((b / 2) ^ 2) * √(2 / (Real.pi * r)) / a) *
        ∫ x in Icc a b, ‖maassJTestOperator φ x‖) / (4 * r ^ 2) := by
  have hcφ₁ := hφ.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hcφ₂ : Continuous (deriv (deriv φ)) :=
    (hφ.deriv' (n := 1)).continuous_deriv (by norm_num)
  have hc : Continuous (maassJTestOperator φ) := by
    unfold maassJTestOperator
    fun_prop
  have h := norm_maassJTransform_le_div_sqrt_spectral (b := b) hr hr0 ha hc
  rw [maassJTransform_testOperator hr0 ha hab hφ hφa hφb hφ₁a hφ₁b, norm_mul,
    norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (by linarith : 0 ≤ r)] at h
  exact (le_div_iff₀ (by positivity : 0 < 4 * r ^ 2)).mpr (by simpa [mul_comm] using h)

theorem tsupport_maassJTestOperator_subset (φ : ℝ → ℂ) :
    tsupport (maassJTestOperator φ) ⊆ tsupport φ := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra h
  have hφ : φ x = 0 := by
    by_contra hn
    exact h (subset_closure (show x ∈ Function.support φ from hn))
  have hφ₁ := deriv_of_notMem_tsupport h
  have hφ₂ := deriv_of_notMem_tsupport (fun hd ↦ h (tsupport_deriv_subset hd))
  exact hx (by simp [maassJTestOperator, hφ, hφ₁, hφ₂])

theorem contDiff_maassJTestOperator {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (maassJTestOperator φ) := by
  have hd := (contDiff_infty_iff_deriv.mp hφ).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  have hx : ContDiff ℝ ∞ (fun x : ℝ ↦ (x : ℂ)) :=
    Complex.ofRealCLM.contDiff
  unfold maassJTestOperator
  exact (((hx.pow 2).mul hdd).add (hx.mul hd)).add ((hx.pow 2).mul hφ)

/-- Every iterate of the Bessel test operator preserves smoothness. -/
theorem contDiff_iterate_maassJTestOperator {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (n : ℕ) :
    ContDiff ℝ ∞ ((maassJTestOperator^[n]) φ) := by
  induction n with
  | zero => exact hφ
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_maassJTestOperator ih

/-- Iterating the Bessel test operator does not enlarge the test's support. -/
theorem tsupport_iterate_maassJTestOperator_subset (φ : ℝ → ℂ) (n : ℕ) :
    tsupport ((maassJTestOperator^[n]) φ) ⊆ tsupport φ := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (tsupport_maassJTestOperator_subset _).trans ih

/-- For a smooth test supported strictly inside a positive window, arbitrary
iteration of the test operator transfers to powers of the spectral eigenvalue. -/
theorem maassJTransform_iterate_testOperator {r a b : ℝ} (hr : r ≠ 0)
    (ha : 0 < a) (hab : a ≤ b) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo a b) (n : ℕ) :
    maassJTransform r hr ((maassJTestOperator^[n]) φ) a b =
      (-(4 : ℂ) * (r : ℂ) ^ 2) ^ n * maassJTransform r hr φ a b := by
  induction n with
  | zero => simp
  | succ n ih =>
    let ψ := (maassJTestOperator^[n]) φ
    have hsup := (tsupport_iterate_maassJTestOperator_subset φ n).trans hsupp
    have hsa : a ∉ tsupport ψ := fun h ↦ lt_irrefl a (hsup h).1
    have hsb : b ∉ tsupport ψ := fun h ↦ lt_irrefl b (hsup h).2
    have hzero {x : ℝ} (h : x ∉ tsupport ψ) : ψ x = 0 := by
      by_contra hn
      exact h (subset_closure (show x ∈ Function.support ψ from hn))
    rw [Function.iterate_succ_apply', maassJTransform_testOperator hr ha hab
      ((contDiff_iterate_maassJTestOperator hφ n).of_le (by norm_num)) (hzero hsa) (hzero hsb)
      (deriv_of_notMem_tsupport hsa) (deriv_of_notMem_tsupport hsb), ih]
    rw [pow_succ' (-(4 : ℂ) * (r : ℂ) ^ 2) n]
    ring

/-- Every additional test-operator iterate contributes another factor
`1 / (4r²)` to the explicit spectral bound. -/
theorem norm_maassJTransform_le_iterate_testOperator {r a b : ℝ}
    (hr : 1 ≤ r) (hr0 : r ≠ 0) (ha : 0 < a) (hab : a ≤ b)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo a b) (n : ℕ) :
    ‖maassJTransform r hr0 φ a b‖ ≤
      ((Real.pi * Real.exp ((b / 2) ^ 2) * √(2 / (Real.pi * r)) / a) *
        ∫ x in Icc a b, ‖(maassJTestOperator^[n]) φ x‖) / (4 * r ^ 2) ^ n := by
  have hsmooth := contDiff_iterate_maassJTestOperator hφ n
  have h := norm_maassJTransform_le_div_sqrt_spectral (b := b) hr hr0 ha hsmooth.continuous
  rw [maassJTransform_iterate_testOperator hr0 ha hab hφ hsupp, norm_mul, norm_pow, norm_mul,
    norm_neg, Complex.norm_ofNat, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (by linarith : 0 ≤ r)] at h
  exact (le_div_iff₀ (by positivity : 0 < (4 * r ^ 2) ^ n)).mpr
    (by simpa only [mul_comm ‖maassJTransform r hr0 φ a b‖] using h)

/-- A test supported in a positive window has the same full and windowed
Maass transforms. -/
theorem maassJPositiveAxisTransform_eq_window {r a b : ℝ} (hr : r ≠ 0)
    (ha : 0 < a) {φ : ℝ → ℂ} (hsupp : Function.support φ ⊆ Icc a b) :
    maassJPositiveAxisTransform r hr φ = maassJTransform r hr φ a b := by
  have hsub : Icc a b ⊆ Ioi 0 := fun _ hx ↦ ha.trans_le hx.1
  have hker : Function.support (maassJKernel r φ) ⊆ Icc a b := by
    intro x hx
    apply hsupp
    by_contra h
    exact hx (by simp [maassJKernel, Function.notMem_support.mp h])
  unfold maassJPositiveAxisTransform maassJTransform
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
    (f := maassJKernel r φ) (μ := volume)
    (fun x hx ↦ Function.notMem_support.mp (fun h ↦ hx (hsub (hker h)))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b)
      (f := maassJKernel r φ) (μ := volume)
      (fun x hx ↦ Function.notMem_support.mp (fun h ↦ hx (hker h)))]

/-- Iterating Green's identity gives an explicit bound for the full DI (1.22)
transform on smooth tests supported strictly inside a positive window. -/
theorem norm_maassJPositiveAxisTransform_le_iterate_testOperator {r a b : ℝ}
    (hr : 1 ≤ |r|) (hr0 : r ≠ 0) (ha : 0 < a) (hab : a ≤ b)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo a b) (n : ℕ) :
    ‖maassJPositiveAxisTransform r hr0 φ‖ ≤
      ((Real.pi * Real.exp ((b / 2) ^ 2) * √(2 / (Real.pi * |r|)) / a) *
        ∫ x in Icc a b, ‖(maassJTestOperator^[n]) φ x‖) / (4 * |r| ^ 2) ^ n := by
  rw [maassJPositiveAxisTransform_eq_window hr0 ha
    (fun x hx ↦ let h := hsupp (subset_closure hx); ⟨h.1.le, h.2.le⟩)]
  rcases le_or_gt 0 r with h | h
  · rw [abs_of_nonneg h] at hr ⊢
    exact norm_maassJTransform_le_iterate_testOperator hr hr0 ha hab hφ hsupp n
  · rw [abs_of_neg h] at hr ⊢
    rw [← maassJTransform_neg r hr0]
    exact norm_maassJTransform_le_iterate_testOperator hr (neg_ne_zero.mpr hr0) ha hab hφ hsupp n

end GoldbachCircleToolkit.KuznetsovBesselTransforms
