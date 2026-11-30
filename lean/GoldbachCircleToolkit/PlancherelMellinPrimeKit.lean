/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 Plancherel, Complex Mellin-Laplace, Vertical Gamma Energy,
and Prime-Power Trimming toolkit.
Depends ONLY on Mathlib (zero external axioms; strictly [propext, Classical.choice, Quot.sound]).

Attribution & Inspiration (see ATTRIBUTION.md for details):
  - Sections 1-2 (Plancherel on `L¹ ∩ L²`, Complex Mellin-Laplace Transform, Vertical Gamma
    Energy): distilled and made completely self-contained in pure Mathlib from
    `goldbach-proofs` (`Conjectures.Goldbach.WindowOneEighteenth`).
  - Section 3 (Prime-Power Trimming for von Mangoldt Convolutions): distilled into pure Mathlib
    from `goldbach-proofs` (`Conjectures.Goldbach.BinaryShiftSimultaneousRichness`).
-/
import Mathlib

section PlancherelMellinPrimeKitSection

open Complex Real Set Filter MeasureTheory FourierTransform Finset ArithmeticFunction
open scoped Topology ENNReal BigOperators

namespace GoldbachCircleToolkit

/-! ## Section 1: Plancherel Identity on `ℝ` (`L¹ ∩ L²`) -/

/-- Plancherel's identity for functions in `L¹(ℝ) ∩ L²(ℝ)`, bridging Mathlib's concrete
`VectorFourier.fourierIntegral` (`𝓕 f`) with the Hilbert-space isometry `Lp.norm_fourier_eq`. -/
theorem plancherel_L1_L2 (f : ℝ → ℂ) (h1 : Integrable f) (h2 : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ ∫ x, ‖𝓕 f x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  let F := h2.toLp f
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) h1
  have hLF : MemLp (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) 2 := Lp.memLp _
  have hae : 𝓕 f =ᵐ[volume] (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) := by
    apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
      (hLF.locallyIntegrable (by norm_num))
    intro g hg hgc
    have hg' : ContDiff ℝ (⊤ : ℕ∞) (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    have hgc' : HasCompactSupport (fun x => (g x : ℂ)) :=
      hgc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
    let G : SchwartzMap ℝ ℂ := hgc'.toSchwartzMap hg'
    have hGx (x : ℝ) : G x = (g x : ℂ) := rfl
    have e1 : ∫ x, g x • 𝓕 f x = ∫ x, f x * 𝓕 G x := by
      have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
        (L := innerₛₗ ℝ) (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (f := f) (g := fun x => G x)
        Real.continuous_fourierChar continuous_inner h1 G.integrable
      have h' : ∫ ξ, 𝓕 f ξ • G ξ = ∫ x, f x • 𝓕 (fun x => G x) x := by
        have hl (x : ℝ) :
            VectorFourier.fourierIntegral Real.fourierChar volume (innerₛₗ ℝ).flip
              (fun x => G x) x = 𝓕 (fun x => G x) x := by
          rw [Real.fourier_eq]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          change Real.fourierChar (-(inner ℝ x y)) • G y =
            Real.fourierChar (-(inner ℝ y x)) • G y
          rw [real_inner_comm]
        simp only [hl] at h
        exact h
      calc
        _ = ∫ ξ, 𝓕 f ξ • G ξ := by
          congr 1; ext x; rw [hGx, Complex.real_smul, smul_eq_mul, mul_comm]
        _ = _ := by rw [h']; rfl
    have e2 := congrArg (fun T => T G) (Lp.fourier_toTemperedDistribution_eq F)
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at e2
    rw [e1]
    have e3 : ∫ x, f x * 𝓕 G x = ∫ x, 𝓕 G x • F x := by
      apply integral_congr_ae
      filter_upwards [h2.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul, mul_comm]
    rw [e3, e2]
    congr 1
  have key (G : Lp ℂ 2 (volume : Measure ℝ)) : ∫ x, ‖G x‖ ^ 2 = ‖G‖ ^ 2 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) G
    rw [L2.inner_def] at h
    have hh : ∫ x, inner ℂ (G x) (G x) = ((∫ x, ‖G x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      congr 1; ext x
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hh] at h
    have h' := congrArg Complex.re h
    simpa [← Complex.ofReal_pow] using h'
  have n1 : ∫ x, ‖𝓕 f x‖ ^ 2 = ∫ x, ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    rw [hx]
  have n2 : ∫ x, ‖F x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  refine ⟨hLF.ae_eq hae.symm, ?_⟩
  rw [n1, key, Lp.norm_fourier_eq, ← key, n2]

/-! ## Section 2: Complex Mellin-Laplace Transform & Vertical Gamma Energy -/

/-- Complex Mellin-Laplace identity `∫_{0}^∞ t^{s-1} e^{-z t} dt = Γ(s) z^{-s}`
for `Re(s) > 0` and `Re(z) > 0`, proved by analytic continuation from `(0, ∞)`. -/
theorem complex_mellin_exp {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) :
    (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(z * (t : ℂ)))) =
      Complex.Gamma s * z ^ (-s) := by
  let F := fun (w : ℂ) (t : ℝ) => (t : ℂ) ^ (s - 1) * Complex.exp (-(w * (t : ℂ)))
  let D := fun (w : ℂ) (t : ℝ) => (t : ℂ) ^ (s - 1) * Complex.exp (-(w * (t : ℂ))) * (-(t : ℂ))
  let U := {w : ℂ | 0 < w.re}
  have hU : IsOpen U := continuous_re.isOpen_preimage (Ioi (0 : ℝ)) isOpen_Ioi
  have hlap (k : ℝ) (hk : -1 < k) {c : ℝ} (hc : 0 < c) :
      IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(c * t))) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := k) (b := c) hk zero_lt_one hc)
  have hnorm (w : ℂ) (t : ℝ) (ht : 0 < t) :
      ‖F w t‖ = t ^ (s.re - 1) * Real.exp (-(w.re * t)) := by
    simp only [F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re,
      Complex.norm_exp, neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have hmeas (w : ℂ) : Measurable (F w) := by dsimp [F]; fun_prop
  have hInt (w : ℂ) (hw : 0 < w.re) : IntegrableOn (F w) (Ioi 0) := by
    apply (hlap (s.re - 1) (by linarith) hw).mono' (hmeas w).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (hnorm w t ht).le
  have hAnal : AnalyticOnNhd ℂ (fun w => ∫ t in Ioi 0, F w t) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro w hw
    have hw' : 0 < w.re := hw
    have hm := (continuous_re.isOpen_preimage (Ioi (w.re / 2)) isOpen_Ioi).mem_nhds
      (show w.re / 2 < w.re by linarith)
    have hd (w : ℂ) (t : ℝ) : HasDerivAt (fun v => F v t) (D w t) w := by
      simpa [F, D, mul_assoc] using
        ((((hasDerivAt_id w).mul_const (t : ℂ)).neg.cexp).const_mul ((t : ℂ) ^ (s - 1)))
    have hDb : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ u ∈ {v : ℂ | w.re / 2 < v.re},
        ‖D u t‖ ≤ t ^ s.re * Real.exp (-(w.re / 2 * t)) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht u hu
      have ht' : 0 < t := ht
      change ‖F u t * -(t : ℂ)‖ ≤ _
      rw [norm_mul, hnorm u t ht, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      have he := Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right (le_of_lt hu : w.re / 2 ≤ u.re) ht'.le))
      have hpw : t ^ (s.re - 1) * t = t ^ s.re := by
        rw [← Real.rpow_add_one ht'.ne']; congr 1; ring
      calc
        _ = t ^ s.re * Real.exp (-(u.re * t)) := by rw [← hpw]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg ht'.le _)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hm
      (Eventually.of_forall fun v => (hmeas v).aestronglyMeasurable) (hInt w hw')
      (show AEStronglyMeasurable (D w) (volume.restrict (Ioi 0)) by dsimp [D]; fun_prop)
      hDb (hlap s.re (by linarith) (half_pos hw'))
      (Eventually.of_forall fun t u _ => hd u t)).2.differentiableAt.differentiableWithinAt
  have hRight : AnalyticOnNhd ℂ (fun w : ℂ => Complex.Gamma s * w ^ (-s)) U := by
    intro w hw
    exact analyticAt_const.mul (analyticAt_id.cpow analyticAt_const (Or.inl hw))
  have hreal {v : ℝ} (hv : 0 < v) :
      (∫ t in Ioi (0 : ℝ), F (v : ℂ) t) = Complex.Gamma s * (v : ℂ) ^ (-s) := by
    dsimp only [F]
    rw [integral_cpow_mul_exp_neg_mul_Ioi hs hv, one_div,
      inv_cpow_ofReal_nonneg hv.le, cpow_neg, mul_comm]
  have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (1 : ℂ), (∫ t in Ioi (0 : ℝ), F w t) =
      Complex.Gamma s * w ^ (-s) := by
    have hreal' : ∃ᶠ v : ℝ in 𝓝[≠] (1 : ℝ), 0 < v :=
      (show ∀ᶠ v : ℝ in 𝓝[≠] (1 : ℝ), 0 < v from
        nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)).frequently
    rw [frequently_iff_seq_forall] at hreal' ⊢
    obtain ⟨v, hv, h⟩ := hreal'
    refine ⟨fun n => (v n : ℂ), ?_, fun n => hreal (h n)⟩
    rw [tendsto_nhdsWithin_iff] at hv ⊢
    exact ⟨by simpa using tendsto_ofReal_iff.mpr hv.1, by simpa using hv.2⟩
  exact hAnal.eqOn_of_preconnected_of_frequently_eq hRight (convex_halfSpace_re_gt 0).isPreconnected
    (show (1 : ℂ) ∈ U by simp [U]) hfreq hz

/-- Pure exponential in logarithmic coordinates `v ↦ e^{σ v} exp(-w e^v)`. -/
noncomputable def expLog (σ : ℝ) (w : ℂ) (v : ℝ) : ℂ :=
  (Real.exp (σ * v) : ℂ) * Complex.exp (-(w * (Real.exp v : ℂ)))

/-- Vertical-line coordinate `σ + i t`. -/
noncomputable def verticalLine (σ t : ℝ) : ℂ :=
  (σ : ℂ) + (t : ℂ) * Complex.I

/-- Gamma-Mellin kernel `Γ(s) w^{-s}`. -/
noncomputable def gammaMellinKernel (w s : ℂ) : ℂ :=
  Complex.Gamma s * w ^ (-s)

theorem norm_expLog (σ : ℝ) (w : ℂ) (v : ℝ) :
    ‖expLog σ w v‖ = Real.exp (σ * v) * Real.exp (-(w.re * Real.exp v)) := by
  rw [expLog, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Complex.norm_exp]
  simp [Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im]

theorem gamma_exp_integral {σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c) :
    Integrable (fun v : ℝ => Real.exp (σ * v) * Real.exp (-(c * Real.exp v))) ∧
      ∫ v : ℝ, Real.exp (σ * v) * Real.exp (-(c * Real.exp v)) = c ^ (-σ) * Real.Gamma σ := by
  have himg : Real.exp '' univ = Set.Ioi 0 := by rw [image_univ, Real.range_exp]
  have hder : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp x) univ x :=
    fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
  let g := fun t : ℝ => t ^ (σ - 1) * Real.exp (-(c * t))
  have hg : IntegrableOn g (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := σ - 1) (b := c)
      (by linarith) zero_lt_one hc
    simpa only [Real.rpow_one, neg_mul] using h
  have hp (v : ℝ) :
      |Real.exp v| • g (Real.exp v) = Real.exp (σ * v) * Real.exp (-(c * Real.exp v)) := by
    dsimp only [g]
    rw [abs_of_pos (Real.exp_pos _), smul_eq_mul, ← mul_assoc, ← Real.exp_mul, ← Real.exp_add]
    congr 2; ring
  constructor
  · have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hder
      Real.exp_injective.injOn g).mp (by rwa [himg])
    rw [integrableOn_univ] at h
    exact h.congr (Eventually.of_forall hp)
  · have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hder
      Real.exp_injective.injOn g
    rw [himg, setIntegral_univ] at h
    simp_rw [hp] at h
    rw [← h]
    have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi hσ hc
    dsimp only [g]
    rw [hh, one_div, Real.inv_rpow hc.le, Real.rpow_neg hc.le]

theorem fourier_expLog {σ : ℝ} (hσ : 0 < σ) {w : ℂ} (hw : 0 < w.re) (x : ℝ) :
    FourierTransform.fourier (expLog σ w) x =
      gammaMellinKernel w (verticalLine σ (-(2 * Real.pi * x))) := by
  let s := verticalLine σ (-(2 * Real.pi * x))
  have hs : s.re = σ := by simp [s, verticalLine]
  rw [gammaMellinKernel, ← complex_mellin_exp (s := s) (by rw [hs]; exact hσ) hw]
  have hder : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp x) univ x :=
    fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
  have himg : Real.exp '' univ = Set.Ioi 0 := by rw [image_univ, Real.range_exp]
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hder
    Real.exp_injective.injOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(w * (t : ℂ))))
  rw [himg, setIntegral_univ] at h
  rw [h, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  ext v
  rw [abs_of_pos (Real.exp_pos _), Complex.real_smul, smul_eq_mul, expLog,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos v).ne'),
    ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [s, verticalLine]
  push_cast
  ring

/-- Exact `L²` energy of `Γ(σ + i t) w^{-(σ + i t)}` along a vertical line `Re(s) = σ > 0`,
obtained in one stroke from `plancherel_L1_L2` and `complex_mellin_exp`. -/
theorem gamma_vertical_energy {σ : ℝ} (hσ : 0 < σ) {w : ℂ} (hw : 0 < w.re) :
    Integrable (fun t : ℝ => ‖gammaMellinKernel w (verticalLine σ t)‖ ^ 2) ∧
      ∫ t : ℝ, ‖gammaMellinKernel w (verticalLine σ t)‖ ^ 2 =
        2 * Real.pi * ((2 * w.re) ^ (-(2 * σ)) * Real.Gamma (2 * σ)) := by
  have hc : Continuous (expLog σ w) := by unfold expLog; fun_prop
  have h1 := (gamma_exp_integral hσ hw).1
  have h2 := gamma_exp_integral (σ := 2 * σ) (c := 2 * w.re) (by linarith) (by linarith)
  have hi : Integrable (expLog σ w) := by
    apply h1.mono' hc.aestronglyMeasurable
    exact Eventually.of_forall fun v => (norm_expLog σ w v).le
  have hsq (v : ℝ) :
      ‖expLog σ w v‖ ^ 2 = Real.exp (2 * σ * v) * Real.exp (-(2 * w.re * Real.exp v)) := by
    rw [norm_expLog, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 2 <;> push_cast <;> ring
  have hm : MemLp (expLog σ w) 2 :=
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr (by simp_rw [hsq]; exact h2.1)
  obtain ⟨p1, p2⟩ := plancherel_L1_L2 _ hi hm
  have hF (x : ℝ) :
      FourierTransform.fourier (expLog σ w) x =
        gammaMellinKernel w (verticalLine σ ((-(2 * Real.pi)) * x)) := by
    rw [fourier_expLog hσ hw]
    congr 2
    ring
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hne : -(2 * Real.pi) ≠ 0 := (neg_neg_of_pos hp).ne
  let G := fun t : ℝ => ‖gammaMellinKernel w (verticalLine σ t)‖ ^ 2
  have hG : Integrable (fun x => G ((-(2 * Real.pi)) * x)) := by
    have h := (memLp_two_iff_integrable_sq_norm p1.aestronglyMeasurable).mp p1
    simpa only [hF] using h
  have hGi := (integrable_comp_mul_left_iff G hne).mp hG
  refine ⟨hGi, ?_⟩
  have hcv := Measure.integral_comp_mul_left G (-(2 * Real.pi))
  simp only [hF, hsq] at p2
  change ∫ x, G ((-(2 * Real.pi)) * x) = _ at p2
  rw [p2, h2.2, abs_inv, abs_neg, abs_of_pos hp, smul_eq_mul] at hcv
  change ∫ t, G t = _
  rw [hcv]
  field_simp

/-- Weighted vertical-line energy `∫ t² |Γ(σ + i t) w^{-(σ + i t)}|² dt` for unit `‖w‖ = 1`,
proved by shifting `σ ↦ σ + 1` via `Γ(s + 1) = s Γ(s)`. -/
theorem gamma_vertical_energy_sq {σ : ℝ} (hσ : 0 < σ) {w : ℂ} (hw : 0 < w.re) (hw1 : ‖w‖ = 1) :
    Integrable (fun t : ℝ => t ^ 2 * ‖gammaMellinKernel w (verticalLine σ t)‖ ^ 2) ∧
      ∫ t : ℝ, t ^ 2 * ‖gammaMellinKernel w (verticalLine σ t)‖ ^ 2 ≤
        2 * Real.pi * ((2 * w.re) ^ (-(2 * (σ + 1))) * Real.Gamma (2 * (σ + 1))) := by
  have h := gamma_vertical_energy (σ := σ + 1) (by linarith) hw
  have hwne : w ≠ 0 := by intro h0; simp [h0] at hw
  have hb (t : ℝ) :
      t ^ 2 * ‖gammaMellinKernel w (verticalLine σ t)‖ ^ 2 ≤
        ‖gammaMellinKernel w (verticalLine (σ + 1) t)‖ ^ 2 := by
    let s := verticalLine σ t
    have hsne : s ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp [s, verticalLine] at this
      linarith
    have hs1 : verticalLine (σ + 1) t = s + 1 := by simp [s, verticalLine]; ring
    have he : gammaMellinKernel w (verticalLine (σ + 1) t) = s * gammaMellinKernel w s * w⁻¹ := by
      rw [hs1, gammaMellinKernel, gammaMellinKernel, Complex.Gamma_add_one _ hsne, neg_add,
        Complex.cpow_add _ _ hwne, Complex.cpow_neg_one]
      ring
    rw [he, norm_mul, norm_mul, norm_inv, hw1, inv_one, mul_one, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have ht : |t| ≤ ‖s‖ := by simpa [s, verticalLine] using Complex.abs_im_le_norm s
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hc : Continuous (fun t : ℝ => gammaMellinKernel w (verticalLine σ t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hv : ContinuousAt (verticalLine σ) t := by unfold verticalLine; fun_prop
    have hgamma : ContinuousAt Complex.Gamma (verticalLine σ t) := by
      refine (Complex.differentiableAt_Gamma _ ?_).continuousAt
      intro m hm
      have hre := congrArg Complex.re hm
      simp [verticalLine] at hre
      linarith
    have hpow : ContinuousAt (fun s : ℂ => w ^ (-s)) (verticalLine σ t) :=
      (continuousAt_const.cpow continuousAt_neg (Or.inl hw))
    exact (hgamma.mul hpow).comp hv
  have hi : Integrable (fun t : ℝ => t ^ 2 * ‖gammaMellinKernel w (verticalLine σ t)‖ ^ 2) := by
    apply h.1.mono' ((continuous_id.pow 2).mul (hc.norm.pow 2)).aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    change ‖t ^ 2 * ‖gammaMellinKernel w (verticalLine σ t)‖ ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg _))]
    exact hb t
  exact ⟨hi, (integral_mono hi h.1 hb).trans_eq h.2⟩

/-! ## Section 3: Prime-Power Trimming for von Mangoldt Convolutions -/

/-- Non-prime part of the von Mangoldt function (`Λ(k)` on proper prime powers, `0` on primes). -/
noncomputable def nonPrimeMangoldt (k : ℕ) : ℝ :=
  if k.Prime then 0 else vonMangoldt k

theorem nonPrimeMangoldt_nonneg (k : ℕ) : 0 ≤ nonPrimeMangoldt k := by
  unfold nonPrimeMangoldt
  split_ifs
  · exact le_rfl
  · exact vonMangoldt_nonneg

/-- Total prime-power contribution to `ψ(n) - θ(n)` is at most `2 √n log n`. -/
theorem nonPrimeMangoldt_sum_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1), nonPrimeMangoldt k ≤ 2 * Real.sqrt n * Real.log n := by
  classical
  have h := Chebyshev.psi_sub_theta_le (x := (n : ℝ)) (by exact_mod_cast hn)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  refine le_trans (le_of_eq ?_) h
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
  have h0 : nonPrimeMangoldt 0 = 0 := by simp [nonPrimeMangoldt]
  rw [h0, zero_add, sum_filter]
  have hset : Finset.Ico (0 + 1) (n + 1) = Finset.Ioc 0 n := by ext; simp; omega
  rw [hset]
  apply sum_congr rfl
  intro k _
  unfold nonPrimeMangoldt
  by_cases hk : k.Prime <;> simp [hk]

/-- Number of ordered prime representations `p + q = n` (`p ∈ [2, n]`, both `p` and `n - p` prime). -/
def primePairCount (n : ℕ) : ℕ :=
  ((Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card

/-- Sharp prime-power trimming inequality:
`∑_{k=0}^n Λ(k) Λ(n - k) ≤ (log n)² · #{p + q = n} + 4 √n (log n)²`. -/
theorem mangoldtConv_le_primePairCount {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ range (n + 1), vonMangoldt k * vonMangoldt (n - k)) ≤
      (Real.log n) ^ 2 * (primePairCount n : ℝ) + 4 * Real.sqrt n * (Real.log n) ^ 2 := by
  classical
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn'
  have hΛ (j : ℕ) (hj : j ≤ n) : vonMangoldt j ≤ Real.log n := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h]; simpa using hl
    · exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hj))
  have ht : ∀ k ∈ range (n + 1), vonMangoldt k * vonMangoldt (n - k) ≤
      (if Nat.Prime k ∧ Nat.Prime (n - k) then (Real.log n) ^ 2 else 0) +
        (nonPrimeMangoldt k * Real.log n + nonPrimeMangoldt (n - k) * Real.log n) := by
    intro k hk
    have hkn : k ≤ n := by have := mem_range.mp hk; omega
    have a0 : 0 ≤ vonMangoldt k := vonMangoldt_nonneg
    have b0 : 0 ≤ vonMangoldt (n - k) := vonMangoldt_nonneg
    have a1 := hΛ k hkn
    have b1 := hΛ (n - k) (Nat.sub_le _ _)
    have n1 := mul_nonneg (nonPrimeMangoldt_nonneg k) hl
    have n2 := mul_nonneg (nonPrimeMangoldt_nonneg (n - k)) hl
    by_cases h1 : Nat.Prime k
    · by_cases h2 : Nat.Prime (n - k)
      · simp only [h1, h2, and_self, ↓reduceIte]
        nlinarith
      · have e2 : nonPrimeMangoldt (n - k) = vonMangoldt (n - k) := by
          simp [nonPrimeMangoldt, h2]
        simp only [h2, and_false, ↓reduceIte, e2]
        nlinarith
    · have e1 : nonPrimeMangoldt k = vonMangoldt k := by simp [nonPrimeMangoldt, h1]
      simp only [h1, false_and, ↓reduceIte]
      rw [e1] at n1 ⊢
      nlinarith
  refine (sum_le_sum ht).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  have hflip : ∑ k ∈ range (n + 1), nonPrimeMangoldt (n - k) * Real.log n =
      ∑ k ∈ range (n + 1), nonPrimeMangoldt k * Real.log n := by
    simpa only [Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun k => nonPrimeMangoldt k * Real.log n) (n + 1)
  rw [hflip, ← sum_mul]
  have hnp := mul_le_mul_of_nonneg_right (nonPrimeMangoldt_sum_le hn) hl
  have hc : ∑ k ∈ range (n + 1),
      (if Nat.Prime k ∧ Nat.Prime (n - k) then (Real.log n) ^ 2 else 0) ≤
      (Real.log n) ^ 2 * (primePairCount n : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold primePairCount
    norm_cast
    apply Finset.card_le_card
    intro k hk
    simp only [mem_filter, Finset.mem_range, Finset.mem_Icc] at hk ⊢
    exact ⟨⟨hk.2.1.two_le, by omega⟩, hk.2⟩
  nlinarith

/-- One-line Goldbach bridge: whenever the von Mangoldt convolution exceeds `4 √n (log n)²`,
`n` admits an actual representation as a sum of two primes `p + q = n`. -/
theorem exists_prime_pair_of_mangoldtConv_gt {n : ℕ} (hn : 1 ≤ n)
    (hgt : 4 * Real.sqrt n * (Real.log n) ^ 2 <
      ∑ k ∈ range (n + 1), vonMangoldt k * vonMangoldt (n - k)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  have hbound := mangoldtConv_le_primePairCount hn
  have hpos : 0 < (Real.log n) ^ 2 * (primePairCount n : ℝ) := by linarith
  have hcnt : 0 < primePairCount n := by
    by_contra h0
    have hz : primePairCount n = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz] at hpos
    simp at hpos
  unfold primePairCount at hcnt
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcnt
  simp only [mem_filter, Finset.mem_Icc] at hp
  exact ⟨p, n - p, hp.2.1, hp.2.2, Nat.add_sub_of_le hp.1.2⟩

end GoldbachCircleToolkit

end PlancherelMellinPrimeKitSection
