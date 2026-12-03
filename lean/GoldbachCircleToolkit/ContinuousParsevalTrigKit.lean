/-
Copyright (c) 2026 GoldbachCircleToolkit contributors.
Released under Apache 2.0 license as described in LICENSE.

Continuous Parseval for an arbitrary finite set of integer frequencies and complex weights.
The proof refactors the finite-range argument in FareySobolevKit into a pure-Mathlib interface.
-/
import Mathlib

open Filter Finset MeasureTheory
open scoped Interval Topology BigOperators ComplexConjugate Classical

namespace GoldbachCircleToolkit.ContinuousParsevalTrig

/-- The additive character `exp (2πix)`. -/
noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring


/-- A finite trigonometric polynomial with integer frequencies. -/
noncomputable def poly (s : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ s, a k * phase ((k : ℝ) * t)


theorem intervalIntegral_finset_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  have hint_sum : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert k u hk ih =>
      intro hu
      have h1 := hu k (Finset.mem_insert_self k u)
      have h2 := ih fun i hi => hu i (Finset.mem_insert_of_mem hi)
      simpa [Finset.sum_insert hk] using h1.add h2
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hfj : IntervalIntegrable (f j) volume a b := hf j (Finset.mem_insert_self j s)
    have hfs : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add hfj (hint_sum s hfs), ih hfs]

theorem mode_integral_unit (m : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m; simp [phase]
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : phase ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold phase c; congr 1; push_cast; ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]


/-- Continuous Parseval orthogonality on `[0, 1]`, for arbitrary finite integer frequencies. -/
theorem trigPoly_parseval (s : Finset ℤ) (a : ℤ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖poly s a t‖ ^ 2) = ∑ k ∈ s, ‖a k‖ ^ 2 := by
  have hphase_conj (x : ℝ) : conj (phase x) = phase (-x) := by
    unfold phase
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hcont_mode (j k : ℤ) :
      Continuous (fun t : ℝ => a j * conj (a k) * phase (((j - k : ℤ) : ℝ) * t)) := by
    unfold phase
    exact continuous_const.mul (by fun_prop)
  have hexpand (t : ℝ) : ((‖poly s a t‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ s, ∑ k ∈ s,
        a j * conj (a k) * phase (((j - k : ℤ) : ℝ) * t) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', poly, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, hphase_conj]
    have hmul : phase ((j : ℝ) * t) * phase (-((k : ℝ) * t)) =
        phase (((j - k : ℤ) : ℝ) * t) := by
      rw [← phase_add]
      congr 1
      push_cast
      ring
    calc
      a j * phase ((j : ℝ) * t) * (conj (a k) * phase (-((k : ℝ) * t)))
          = a j * conj (a k) * (phase ((j : ℝ) * t) * phase (-((k : ℝ) * t))) := by ring
      _ = a j * conj (a k) * phase (((j - k : ℤ) : ℝ) * t) := by rw [hmul]
  have hC : ((∫ t in (0 : ℝ)..1, ‖poly s a t‖ ^ 2 : ℝ) : ℂ) =
      ((∑ k ∈ s, ‖a k‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hexpand]
    rw [intervalIntegral_finset_sum fun j _ =>
      (continuous_finsetSum _ fun k _ => hcont_mode j k).intervalIntegrable 0 1]
    have hinner : ∀ j ∈ s,
        (∫ t in (0 : ℝ)..1, ∑ k ∈ s,
          a j * conj (a k) * phase (((j - k : ℤ) : ℝ) * t)) =
          ((‖a j‖ ^ 2 : ℝ) : ℂ) := by
      intro j hj
      rw [intervalIntegral_finset_sum fun k _ => (hcont_mode j k).intervalIntegrable 0 1]
      have hterm : ∀ k ∈ s,
          (∫ t in (0 : ℝ)..1,
            a j * conj (a k) * phase (((j - k : ℤ) : ℝ) * t)) =
            if k = j then ((‖a j‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro k _
        rw [intervalIntegral.integral_const_mul, mode_integral_unit (j - k)]
        by_cases hkj : k = j
        · subst hkj
          simp only [sub_self, ite_true, mul_one, Complex.mul_conj', Complex.ofReal_pow]
        · have hne : j - k ≠ 0 := by omega
          simp [hkj, hne]
      rw [Finset.sum_congr rfl hterm]
      simp [hj]
    rw [Finset.sum_congr rfl hinner, Complex.ofReal_sum]
  exact Complex.ofReal_injective hC

/-- The natural-frequency interface, obtained from the integer-frequency theorem. -/
theorem trigPoly_parseval_nat (s : Finset ℕ) (a : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖∑ k ∈ s, a k * phase ((k : ℝ) * t)‖ ^ 2) =
      ∑ k ∈ s, ‖a k‖ ^ 2 := by
  have hpoly (t : ℝ) :
      (∑ k ∈ s, a k * phase ((k : ℝ) * t)) =
        poly (s.image (fun k : ℕ => (k : ℤ))) (fun k : ℤ => a k.toNat) t := by
    simp [poly, Finset.sum_image]
  simp_rw [hpoly]
  rw [trigPoly_parseval]
  simp [Finset.sum_image]



end GoldbachCircleToolkit.ContinuousParsevalTrig
