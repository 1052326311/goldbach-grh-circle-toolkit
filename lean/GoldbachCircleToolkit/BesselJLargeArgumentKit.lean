import GoldbachCircleToolkit.BesselJAnalysisKit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Large-argument bounds for Bessel J at fixed imaginary order

On the positive axis, `u(x) = √x J_{it}(x)` satisfies
`u'' + (1 + (1/4 + t²)/x²) u = 0`.
The corresponding oscillator energy decreases, and its value at one
bounds the norm of `u` on `[1, ∞)`.
-/

namespace GoldbachCircleToolkit.BesselJ

open Set

private theorem hasDerivAt_normSq_real {u : ℝ → ℂ} {v : ℂ} {x : ℝ}
    (hu : HasDerivAt u v x) :
    HasDerivAt (fun y ↦ Complex.normSq (u y))
      (2 * ((u x).re * v.re + (u x).im * v.im)) x := by
  have hre : HasDerivAt (fun y ↦ (u y).re) v.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hu
  have him : HasDerivAt (fun y ↦ (u y).im) v.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hu
  simp only [Complex.normSq_apply]
  convert (hre.mul hre).add (him.mul him) using 1
  ring

private theorem antitoneOn_oscillator_energy {u v : ℝ → ℂ} {q dq : ℝ → ℝ}
    (hu : ∀ x > 0, HasDerivAt u (v x) x)
    (hv : ∀ x > 0, HasDerivAt v (-(q x : ℂ) * u x) x)
    (hq : ∀ x > 0, HasDerivAt q (dq x) x)
    (hdq : ∀ x > 0, dq x ≤ 0) :
    AntitoneOn (fun x ↦ Complex.normSq (v x) + q x * Complex.normSq (u x)) (Ioi 0) := by
  have hE (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun y ↦ Complex.normSq (v y) + q y * Complex.normSq (u y))
        (dq x * Complex.normSq (u x)) x := by
    convert (hasDerivAt_normSq_real (hv x hx)).add
      ((hq x hx).mul (hasDerivAt_normSq_real (hu x hx))) using 1
    simp only [neg_mul, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
  · exact fun x hx ↦ (hE x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun x hx ↦ (hE x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    rw [(hE x hx).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (hdq x hx) (Complex.normSq_nonneg _)

private theorem norm_le_sqrt_energy_div_sqrt
    {f v : ℝ → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ x > 0, HasDerivAt (fun y ↦ (√y : ℝ) * f y) (v x) x)
    (hv : ∀ x > 0, HasDerivAt v
      (-(Complex.ofReal (1 + c / x ^ 2)) * ((√x : ℝ) * f x)) x)
    {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) :
    ‖f x‖ ≤ √(Complex.normSq (v a) + (1 + c / a ^ 2) * (a * ‖f a‖ ^ 2)) / √x := by
  let q (y : ℝ) := 1 + c / y ^ 2
  let u (y : ℝ) := (√y : ℝ) * f y
  have hq (y : ℝ) (hy : 0 < y) :
      HasDerivAt q (-(2 * c) / y ^ 3) y := by
    have h := ((hasDerivAt_const y c).div ((hasDerivAt_id y).fun_pow 2)
      (pow_ne_zero _ hy.ne')).const_add 1
    simp only [id_eq, zero_mul, zero_sub] at h
    apply h.congr_deriv
    field_simp [hy.ne']
    ring
  have hE := antitoneOn_oscillator_energy (u := u) hu hv hq
    (fun y hy ↦ div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hx : 0 < x := ha.trans_le hax
  have hs (y : ℝ) (hy : 0 < y) : Complex.normSq (u y) = y * ‖f y‖ ^ 2 := by
    change Complex.normSq ((↑(√y) : ℂ) * f y) = _
    rw [Complex.normSq_mul, Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt hy.le,
      Complex.sq_norm]
  have he := hE (show a ∈ Ioi 0 from ha) (show x ∈ Ioi 0 from hx) hax
  change Complex.normSq (v x) + q x * Complex.normSq (u x) ≤
    Complex.normSq (v a) + q a * Complex.normSq (u a) at he
  rw [hs a ha, hs x hx] at he
  have hqpos : 1 ≤ q x := le_add_of_nonneg_right (div_nonneg hc (sq_nonneg _))
  have hxE : x * ‖f x‖ ^ 2 ≤
      Complex.normSq (v a) + q a * (a * ‖f a‖ ^ 2) := by
    calc
      _ ≤ q x * (x * ‖f x‖ ^ 2) :=
        le_mul_of_one_le_left (by positivity) hqpos
      _ ≤ Complex.normSq (v x) + q x * (x * ‖f x‖ ^ 2) :=
        le_add_of_nonneg_left (Complex.normSq_nonneg _)
      _ ≤ _ := he
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hx)).mpr
  calc
    ‖f x‖ * √x = √(x * ‖f x‖ ^ 2) := by
      rw [Real.sqrt_mul hx.le, Real.sqrt_sq (norm_nonneg _), mul_comm]
    _ ≤ _ := Real.sqrt_le_sqrt hxE

/-- The Bessel equation gives an `x⁻¹ᐟ²` bound for each fixed imaginary order. -/
theorem norm_besselJ_imaginary_order_le_div_sqrt (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖Complex.besselJ (Complex.I * (t : ℂ)) (x : ℂ)‖ ≤ C / √x := by
  let ν : ℂ := Complex.I * (t : ℂ)
  let F := Complex.besselJ ν
  let f (x : ℝ) := F (x : ℂ)
  let f₁ (x : ℝ) := deriv F (x : ℂ)
  let c : ℝ := 1 / 4 + t ^ 2
  let s (x : ℝ) : ℂ := (√x : ℝ)
  let w (x : ℝ) : ℂ := 1 / (2 * s x)
  let v (x : ℝ) := w x * f x + s x * f₁ x
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hν (k : ℕ) : (ν + 1) + (k : ℂ) ≠ 0 := by
    by_cases ht : t = 0
    · simp only [ν, ht, Complex.ofReal_zero, mul_zero, zero_add]
      exact_mod_cast (by omega : 1 + k ≠ 0)
    · exact one_add_imag_order_add_nat_ne_zero _ ht _
  have hslit (x : ℝ) (hx : 0 < x) : (x : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    exact Or.inl (by simpa using hx)
  have hF (x : ℝ) (hx : 0 < x) : HasDerivAt f (f₁ x) x := by
    have h := hasDerivAt_besselJ_complex_order ν (x : ℂ) (hslit x hx) hν
    exact (h.congr_deriv h.deriv.symm).comp_ofReal
  have hF₁ (x : ℝ) (hx : 0 < x) :
      HasDerivAt f₁ (deriv (deriv F) (x : ℂ)) x :=
    ((Complex.analyticAt_besselJ ν (hslit x hx)).deriv.differentiableAt.hasDerivAt).comp_ofReal
  have hs (x : ℝ) (hx : 0 < x) : HasDerivAt s (w x) x := by
    simpa [s, w] using (Real.hasDerivAt_sqrt hx.ne').ofReal_comp
  have hssq (x : ℝ) (hx : 0 < x) : s x ^ 2 = (x : ℂ) := by
    change (↑(√x) : ℂ) ^ 2 = _
    exact_mod_cast Real.sq_sqrt hx.le
  have hs0 (x : ℝ) (hx : 0 < x) : s x ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr hx).ne'
  have hu (x : ℝ) (hx : 0 < x) : HasDerivAt (fun y ↦ s y * f y) (v x) x := by
    exact (hs x hx).mul (hF x hx)
  have hv (x : ℝ) (hx : 0 < x) : HasDerivAt v
      (-(Complex.ofReal (1 + c / x ^ 2)) * (s x * f x)) x := by
    have hw : HasDerivAt w (-(1 / (4 * s x ^ 3))) x := by
      have h := (hasDerivAt_const x (1 : ℂ)).div ((hs x hx).const_mul 2)
        (mul_ne_zero (by norm_num) (hs0 x hx))
      convert h using 1
      dsimp [w]
      field_simp [hs0 x hx]
      ring
    have h := (hw.mul (hF x hx)).add ((hs x hx).mul (hF₁ x hx))
    have hode := besselJ_complex_order_ode ν (x : ℂ) (hslit x hx) hν
    change (x : ℂ) ^ 2 * deriv (deriv F) (x : ℂ) +
      (x : ℂ) * f₁ x + ((x : ℂ) ^ 2 - ν ^ 2) * f x = 0 at hode
    have hνsq : ν ^ 2 = -(t : ℂ) ^ 2 := by
      dsimp [ν]
      rw [mul_pow, Complex.I_sq, neg_one_mul]
    have hsx : (x : ℂ) = s x ^ 2 := (hssq x hx).symm
    apply h.congr_deriv
    generalize deriv (deriv F) (x : ℂ) = A at hode ⊢
    rw [hνsq, hsx] at hode
    dsimp [w, c]
    push_cast
    rw [hsx]
    field_simp [hs0 x hx]
    linear_combination 8 * hode
  refine ⟨√(Complex.normSq (v 1) + (1 + c / 1 ^ 2) * (1 * ‖f 1‖ ^ 2)),
    Real.sqrt_nonneg _, ?_⟩
  intro x hx
  exact norm_le_sqrt_energy_div_sqrt hc hu hv (by norm_num) hx

end GoldbachCircleToolkit.BesselJ
