import GoldbachCircleToolkit.KuznetsovBesselTransformsKit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Spectral bound for the Maass J transform

The Gamma reflection formula and the regularized Bessel series give a
pointwise bound for the hyperbolically normalized Bessel difference.
Integrating this estimate gives compact-window decay in the real
spectral parameter.
-/

open Complex

namespace GoldbachCircleToolkit.BesselJ

/-- Imaginary-axis Gamma identity with the exact hyperbolic normalization. -/
theorem sq_norm_Gamma_one_add_imaginary (t : ℝ) (ht : t ≠ 0) :
    ‖Gamma (1 + (t : ℂ) * I)‖ ^ 2 = Real.pi * t / Real.sinh (Real.pi * t) := by
  let z : ℂ := (t : ℂ) * I
  have hz0 : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ht) I_ne_zero
  have hconj : (starRingEnd ℂ) (1 + z) = 1 - z := by
    simp [z, sub_eq_add_neg]
  have hsin : sin ((Real.pi : ℂ) * z) = (Real.sinh (Real.pi * t) : ℂ) * I := by
    rw [show (Real.pi : ℂ) * z = ((Real.pi * t : ℝ) : ℂ) * I by push_cast; ring,
      sin_mul_I, ofReal_sinh]
  have hsh0 : Real.sinh (Real.pi * t) ≠ 0 := by
    exact fun h ↦ (mul_ne_zero Real.pi_ne_zero ht) (Real.sinh_eq_zero.mp h)
  have h := Gamma_mul_Gamma_one_sub z
  have hΓ : Gamma (1 + z) = z * Gamma z := by
    rw [add_comm, Gamma_add_one z hz0]
  have hprod : ((‖Gamma (1 + z)‖ ^ 2 : ℝ) : ℂ) =
      ((Real.pi * t / Real.sinh (Real.pi * t) : ℝ) : ℂ) := by
    have hstar : (starRingEnd ℂ) (Gamma (1 + z)) = Gamma (1 - z) := by
      rw [← Complex.Gamma_conj]
      exact congrArg Gamma hconj
    rw [Complex.sq_norm, ← Complex.mul_conj, hstar, hΓ, mul_assoc, h, hsin]
    push_cast
    dsimp [z]
    field_simp [ofReal_ne_zero.mpr hsh0, I_ne_zero]
  exact ofReal_injective hprod

/-- For positive real arguments, the exponential majorant is independent of
the imaginary order after scaling by the Gamma norm. -/
theorem norm_besselJ_imaginary_mul_norm_Gamma_le_exp (t x : ℝ) (hx : 0 < x) :
    ‖besselJ ((t : ℂ) * I) (x : ℂ)‖ * ‖Gamma (1 + (t : ℂ) * I)‖ ≤
      Real.exp ((x / 2) ^ 2) := by
  let z : ℂ := (t : ℂ) * I
  let w : ℂ := -((x : ℂ) / 2) ^ 2
  let b : ℝ := (x / 2) ^ 2
  let G : ℝ := ‖Gamma (1 + z)‖
  have hG : 0 < G := by
    apply norm_pos_iff.mpr
    apply Gamma_ne_zero_of_re_pos
    simp [z]
  have hb : 0 ≤ b := sq_nonneg _
  have hw : ‖w‖ = b := by
    simp [w, b, Real.norm_of_nonneg hx.le]
  have hpow : ‖((x : ℂ) / 2) ^ z‖ = 1 := by
    have h := norm_cpow_eq_rpow_re_of_pos (show 0 < x / 2 by positivity) z
    simpa [z] using h
  let a (n : ℕ) : ℂ := w ^ n * regularizedHGFunCoeff 0 {1 + z} n
  have hterm (n : ℕ) : ‖a n‖ ≤ (b ^ n / n.factorial) / G := by
    have hΓ := norm_Gamma_le_norm_Gamma_add_of_one_le_re
      (s := 1 + z) (by simp [z]) n
    have hfac : 0 < (n.factorial : ℝ) := by positivity
    have ha : ‖a n‖ = b ^ n / ((n.factorial : ℝ) * ‖Gamma (1 + z + n)‖) := by
      simp [a, regularizedHGFunCoeff, norm_pow, hw, div_eq_mul_inv, mul_comm]
    rw [ha, div_div]
    exact div_le_div_of_nonneg_left (pow_nonneg hb _) (mul_pos hfac hG)
      (mul_le_mul_of_nonneg_left hΓ hfac.le)
  have hexp : HasSum (fun n : ℕ ↦ (b ^ n / n.factorial) / G) (Real.exp b / G) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp b).div_const G
  have hsumNorm : Summable (fun n ↦ ‖a n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hexp.summable
  have hbessel : ‖besselJ z (x : ℂ)‖ = ‖∑' n, a n‖ := by
    rw [besselJ_def, norm_mul, hpow, one_mul]
    congr 1
    unfold regularizedHGFun regularizedHGFunSeries
    rw [← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalarsSum_eq_tsum]
    simp only [smul_eq_mul, a, w, add_comm z 1, mul_comm]
  rw [hbessel, ← le_div_iff₀ hG]
  exact (norm_tsum_le_tsum_norm hsumNorm).trans
    (hexp.tsum_eq ▸ hsumNorm.tsum_le_tsum hterm hexp.summable)

/-- Normalizing by the Kuznetsov factor gives a pointwise bound with explicit
dependence on positive spectral parameter `r` and positive argument `x`. -/
private theorem norm_besselJ_two_mul_imaginary_div_sinh_le {r x : ℝ}
    (negativeOrder : Bool)
    (hr : 0 < r) (hx : 0 < x) :
    ‖besselJ ((if negativeOrder then -(2 * r) else 2 * r : ℝ) * I) (x : ℂ)‖ /
      Real.sinh (Real.pi * r) ≤
      Real.exp ((x / 2) ^ 2) *
        √(Real.cosh (Real.pi * r) / (Real.pi * r * Real.sinh (Real.pi * r))) := by
  let s := Real.pi * r
  let t := if negativeOrder then -(2 * r) else 2 * r
  let g := ‖Gamma (1 + (t : ℂ) * I)‖
  let b := ‖besselJ ((t : ℂ) * I) (x : ℂ)‖
  let e := Real.exp ((x / 2) ^ 2)
  have hs : 0 < s := mul_pos Real.pi_pos hr
  have hsh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  have hch : 0 < Real.cosh s := Real.cosh_pos _
  have hg0 : 0 < g := by
    apply norm_pos_iff.mpr
    apply Gamma_ne_zero_of_re_pos
    simp
  have hg : g ^ 2 = s / (Real.sinh s * Real.cosh s) := by
    have ht : t ≠ 0 := by
      cases negativeOrder <;> simp [t, hr.ne']
    have h := sq_norm_Gamma_one_add_imaginary t ht
    have hg' : g ^ 2 = Real.pi * (2 * r) / Real.sinh (Real.pi * (2 * r)) := by
      cases negativeOrder <;> simpa [g, t, mul_neg, Real.sinh_neg] using h
    rw [show Real.pi * (2 * r) = 2 * s by dsimp [s]; ring, Real.sinh_two_mul] at hg'
    rw [hg']
    field_simp [hsh.ne', hch.ne']
  have hq : (1 / (g * Real.sinh s)) ^ 2 = Real.cosh s / (s * Real.sinh s) := by
    rw [div_pow, one_pow, mul_pow, hg]
    field_simp [hs.ne', hsh.ne', hch.ne']
  have hsqrt : √(Real.cosh s / (s * Real.sinh s)) = 1 / (g * Real.sinh s) := by
    rw [← hq, Real.sqrt_sq (by positivity)]
  have hb : b * g ≤ e := norm_besselJ_imaginary_mul_norm_Gamma_le_exp t x hx
  change b / Real.sinh s ≤ e * _
  rw [hsqrt, ← div_div, ← mul_div_assoc, mul_one_div]
  apply div_le_div_of_nonneg_right _ hsh.le
  exact (le_div_iff₀ hg0).mpr hb

/-- The two Bessel terms of the Maass kernel, with the normalization
`1 / (2 * sinh (π * r))`, decay at least as fast as `r⁻¹ᐟ²` on bounded
positive arguments. -/
theorem norm_besselJ_maass_difference_div_sinh_le {r x : ℝ}
    (hr : 1 ≤ r) (hx : 0 < x) :
    ‖besselJ ((2 * r : ℝ) * I) (x : ℂ) - besselJ ((-(2 * r) : ℝ) * I) (x : ℂ)‖ /
      (2 * Real.sinh (Real.pi * r)) ≤
      Real.exp ((x / 2) ^ 2) * √(2 / (Real.pi * r)) := by
  let s := Real.pi * r
  have hs : 1 ≤ s := by
    calc
      1 ≤ Real.pi := by linarith [Real.pi_gt_three]
      _ = Real.pi * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hr Real.pi_pos.le
  have hsh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr (by linarith)
  have hcosh : Real.cosh s ≤ 2 * Real.sinh s := by
    have he : 3 ≤ Real.exp (2 * s) := by
      linarith [Real.add_one_le_exp (2 * s)]
    have he' := mul_le_mul_of_nonneg_right he (Real.exp_pos (-s)).le
    rw [← Real.exp_add, show 2 * s + -s = s by ring] at he'
    rw [Real.cosh_eq, Real.sinh_eq]
    linarith
  have hquot : Real.cosh s / (s * Real.sinh s) ≤ 2 / s := by
    have hs' : 0 < s := by linarith
    apply (div_le_iff₀ (mul_pos hs' hsh)).mpr
    rw [← mul_assoc, div_mul_cancel₀ _ hs'.ne']
    exact hcosh
  have hr' : 0 < r := by linarith
  have hp := norm_besselJ_two_mul_imaginary_div_sinh_le false hr' hx
  have hm := norm_besselJ_two_mul_imaginary_div_sinh_le true hr' hx
  simp only [Bool.false_eq_true, ↓reduceIte] at hp
  simp only [↓reduceIte] at hm
  calc
    _ ≤ (‖besselJ ((2 * r : ℝ) * I) (x : ℂ)‖ +
          ‖besselJ ((-(2 * r) : ℝ) * I) (x : ℂ)‖) / (2 * Real.sinh s) :=
      div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)
    _ ≤ Real.exp ((x / 2) ^ 2) * √(Real.cosh s / (s * Real.sinh s)) := by
      rw [show 2 * Real.sinh s = Real.sinh s * 2 by ring, ← div_div, add_div]
      exact (div_le_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr (by linarith [add_le_add hp hm])
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hquot) (Real.exp_pos _).le

end GoldbachCircleToolkit.BesselJ

namespace GoldbachCircleToolkit.KuznetsovBesselTransforms

open MeasureTheory Set

/-- An explicit spectral estimate on each fixed positive compact window for
the Maass `J` transform with the Deshouillers–Iwaniec normalization. -/
theorem norm_maassJTransform_le_div_sqrt_spectral {r a b : ℝ} (hr : 1 ≤ r)
    (hr0 : r ≠ 0) (ha : 0 < a) {φ : ℝ → ℂ} (hφ : Continuous φ) :
    ‖maassJTransform r hr0 φ a b‖ ≤
      (Real.pi * Real.exp ((b / 2) ^ 2) * √(2 / (Real.pi * r)) / a) *
        ∫ x in Icc a b, ‖φ x‖ := by
  let C := Real.pi * Real.exp ((b / 2) ^ 2) * √(2 / (Real.pi * r)) / a
  let D := Real.pi / Real.sinh (Real.pi * r)
  have hD : 0 ≤ D := by
    apply div_nonneg Real.pi_pos.le
    exact (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos (by linarith))).le
  have hφC : IntegrableOn (fun x ↦ C * ‖φ x‖) (Icc a b) :=
    (continuous_const.mul hφ.norm).continuousOn.integrableOn_compact isCompact_Icc
  unfold maassJTransform
  change ‖D • ∫ x in Icc a b, maassJKernel r φ x‖ ≤ _
  rw [← integral_smul, ← integral_const_mul]
  apply norm_integral_le_of_norm_le hφC
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
  have hx0 := ha.trans_le hx.1
  have hsh : 0 < Real.sinh (Real.pi * r) := Real.sinh_pos_iff.mpr
    (mul_pos Real.pi_pos (by linarith))
  let Jp := Complex.besselJ ((↑(2 * r) : ℂ) * Complex.I) (x : ℂ)
  let Jm := Complex.besselJ ((↑(-(2 * r)) : ℂ) * Complex.I) (x : ℂ)
  have hK : ‖D • maassJKernel r φ x‖ =
      Real.pi * (‖Jp - Jm‖ / (2 * Real.sinh (Real.pi * r))) * ‖φ x‖ / x := by
    have hp : (2 : ℂ) * Complex.I * r = (↑(2 * r) : ℂ) * Complex.I := by push_cast; ring
    have hm : (-2 : ℂ) * Complex.I * r = (↑(-(2 * r)) : ℂ) * Complex.I := by push_cast; ring
    unfold maassJKernel
    rw [hp, hm, norm_smul, Real.norm_of_nonneg hD]
    simp only [Jp, Jm, norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hx0.le]
    dsimp [D]
    ring
  have hJ : ‖Jp - Jm‖ / (2 * Real.sinh (Real.pi * r)) ≤
      Real.exp ((b / 2) ^ 2) * √(2 / (Real.pi * r)) := by
    refine (BesselJ.norm_besselJ_maass_difference_div_sinh_le hr hx0).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact Real.exp_le_exp.mpr (by nlinarith [hx.2, hx0, sq_nonneg (b - x)])
  rw [hK]
  calc
    _ ≤ Real.pi * (Real.exp ((b / 2) ^ 2) * √(2 / (Real.pi * r))) * ‖φ x‖ / x := by
      gcongr
    _ ≤ C * ‖φ x‖ := by
      dsimp [C]
      rw [div_mul_eq_mul_div, ← mul_assoc Real.pi]
      apply div_le_div_of_nonneg_left _ ha hx.1
      positivity

end GoldbachCircleToolkit.KuznetsovBesselTransforms
