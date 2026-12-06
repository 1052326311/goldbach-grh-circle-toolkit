import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Ring

/-! Fourier identities for planting peaks by real signed cosine modulation. -/

open scoped BigOperators
open Finset

namespace ClassMassFourierPlanting

noncomputable section

def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private theorem phase_add_sub (t s : ℝ) :
    phase (t + s) + phase (t - s) = (2 * (Real.cos s : ℂ)) * phase t := by
  rw [sub_eq_add_neg, phase_add, phase_add, ← mul_add]
  have h : phase s + phase (-s) = 2 * (Real.cos s : ℂ) := by
    simpa only [phase, Complex.ofReal_neg, Complex.ofReal_cos] using
      (Complex.two_cos (x := (s : ℂ))).symm
  rw [h, mul_comm]

/-- Angular frequencies are arbitrary reals. The circle convention uses frequencies `2πp`. -/
def spectrum {I : Type*} (support : Finset I) (w ω : I → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ support, (w i : ℂ) * phase (ω i * t)

/-- A cosine modulation is exactly the sum of the two translated spectra. -/
theorem spectrum_cosine_modulation {I : Type*} (support : Finset I)
    (w ω : I → ℝ) (t center : ℝ) :
    spectrum support (fun i => w i * (2 * Real.cos (ω i * center))) ω t =
      spectrum support w ω (t + center) + spectrum support w ω (t - center) := by
  unfold spectrum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_add, mul_add (ω i) t center, mul_sub (ω i) t center, phase_add_sub]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Simultaneous modulation at every center gives a sum of translated spectra. -/
theorem spectrum_signed_planting {I J : Type*} (support : Finset I) (centers : Finset J)
    (w ω : I → ℝ) (t a : ℝ) (σ c : J → ℝ) :
    spectrum support
      (fun i => w i * (1 + a * ∑ j ∈ centers, σ j * (2 * Real.cos (ω i * c j)))) ω t =
      spectrum support w ω t + (a : ℂ) * ∑ j ∈ centers, (σ j : ℂ) *
        (spectrum support w ω (t + c j) + spectrum support w ω (t - c j)) := by
  simp_rw [← spectrum_cosine_modulation]
  unfold spectrum
  have hterm (i : I) :
      ((w i * (1 + a * ∑ j ∈ centers, σ j * (2 * Real.cos (ω i * c j))) : ℝ) : ℂ) *
        phase (ω i * t) = (w i : ℂ) * phase (ω i * t) +
          (a : ℂ) * ∑ j ∈ centers, (σ j : ℂ) *
            (((w i * (2 * Real.cos (ω i * c j)) : ℝ) : ℂ) * phase (ω i * t)) := by
    push_cast
    simp only [mul_add, add_mul, mul_one, mul_sum, sum_mul]
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [hterm]
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  congr 2
  apply sum_congr rfl
  intro j _
  rw [mul_sum]

/-- At one planted center, the self contribution separates into the peak at the offset and
a second term at the reflected center. The remaining terms retain their signed weights. -/
theorem spectrum_at_planted_center {I J : Type*} [DecidableEq J]
    (support : Finset I) (centers : Finset J) (w ω : I → ℝ)
    (a u : ℝ) (σ c : J → ℝ) {k : J} (hk : k ∈ centers) :
    spectrum support
      (fun i => w i * (1 + a * ∑ j ∈ centers, σ j * (2 * Real.cos (ω i * c j))))
        ω (c k + u) =
      (a : ℂ) * (σ k : ℂ) * spectrum support w ω u +
        (spectrum support w ω (c k + u) +
          (a : ℂ) * (σ k : ℂ) * spectrum support w ω (2 * c k + u) +
          (a : ℂ) * ∑ j ∈ centers.erase k, (σ j : ℂ) *
            (spectrum support w ω (c k + u + c j) +
              spectrum support w ω (c k + u - c j))) := by
  rw [spectrum_signed_planting, ← sum_erase_add centers _ hk]
  rw [show c k + u - c k = u by ring, show c k + u + c k = 2 * c k + u by ring]
  ring

/-- Nonnegative weights and a uniform angular-frequency cap give an explicit bound on
the variation of the unmodulated peak near the origin. -/
theorem norm_spectrum_sub_origin_le {I : Type*} (support : Finset I) (w ω : I → ℝ)
    (B t : ℝ) (hw : ∀ i ∈ support, 0 ≤ w i) (hω : ∀ i ∈ support, |ω i| ≤ B) :
    ‖spectrum support w ω t - spectrum support w ω 0‖ ≤
      B * |t| * ∑ i ∈ support, w i := by
  have hzero : phase 0 = 1 := by simp [phase]
  unfold spectrum
  simp only [mul_zero, hzero]
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hang : ‖phase (ω i * t) - 1‖ ≤ |ω i| * |t| := by
    simpa only [phase, mul_comm (_ : ℂ) Complex.I, Real.norm_eq_abs, abs_mul] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := ω i * t))
  calc
    ‖(w i : ℂ) * (phase (ω i * t) - 1)‖ =
        w i * ‖phase (ω i * t) - 1‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i hi)]
    _ ≤ w i * (|ω i| * |t|) := mul_le_mul_of_nonneg_left hang (hw i hi)
    _ ≤ w i * (B * |t|) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hω i hi) (abs_nonneg t)) (hw i hi)
    _ = B * |t| * w i := mul_comm _ _

/-- A uniform sampled-energy inequality at the centers extends to every common frequency
shift. The inequality still applies to coefficients chosen after observing the centers. -/
theorem sampling_bound_common_shift {I J : Type*}
    (support : Finset I) (centers : Finset J) (w ω : I → ℝ) (c : J → ℝ)
    (A : ℝ)
    (h : ∀ z : I → ℂ,
      (∑ j ∈ centers, ‖∑ i ∈ support, (w i : ℂ) * z i * phase (ω i * c j)‖ ^ 2) ≤
        A * ∑ i ∈ support, w i * ‖z i‖ ^ 2)
    (z : I → ℂ) (u : ℝ) :
    (∑ j ∈ centers, ‖∑ i ∈ support, (w i : ℂ) * z i * phase (ω i * (c j + u))‖ ^ 2) ≤
      A * ∑ i ∈ support, w i * ‖z i‖ ^ 2 := by
  have hf (j : J) :
      (∑ i ∈ support, (w i : ℂ) * z i * phase (ω i * (c j + u))) =
        ∑ i ∈ support, (w i : ℂ) * (z i * phase (ω i * u)) * phase (ω i * c j) := by
    apply sum_congr rfl
    intro i _
    rw [mul_add, phase_add]
    ring
  simp_rw [hf]
  simpa only [norm_mul, norm_phase, mul_one] using h (fun i => z i * phase (ω i * u))

end

end ClassMassFourierPlanting
