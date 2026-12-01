import Mathlib
import Conjectures.Goldbach.FrontierType2B1B1PhaseQuadrupleExpansion
import Conjectures.Goldbach.FrontierType2B1B1WidearcsMeasurable

open scoped BigOperators
open MeasureTheory

namespace Conjectures.Goldbach

noncomputable section

def Q (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2

def Q₁ (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊

def H (n : ℕ) : ℕ := 256 * Q₁ n * Q n

def wideArcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}

def Jdeep (n : ℕ) (u v : ℕ → ℝ) : ℂ :=
  intervalIntegral (fun t => (wideArcs n)ᶜ.indicator
    (fun x => S n u x * S n v x * E (-(n : ℝ) * x)) t) (0 : ℝ) 1 MeasureTheory.volume

theorem wideArcs_measurable (n : ℕ) : MeasurableSet (wideArcs n) := by
  simpa only [wideArcs, H, Q, Q₁] using FrontierType2B1B1WidearcsMeasurable n

lemma norm_E (y : ℝ) : ‖E y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * y)

lemma continuous_E_phase (m : ℤ) : Continuous fun x : ℝ => E ((m : ℝ) * x) := by
  unfold E
  fun_prop

lemma intervalIntegrable_E_indicator (s : Set ℝ) (hs : MeasurableSet s) (m : ℤ) :
    IntervalIntegrable (fun t => s.indicator (fun x => E ((m : ℝ) * x)) t) volume (0 : ℝ) 1 := by
  have hcont : Continuous fun x : ℝ => E ((m : ℝ) * x) := continuous_E_phase m
  have hI : IntervalIntegrable (fun x : ℝ => E ((m : ℝ) * x)) volume (0 : ℝ) 1 :=
    hcont.intervalIntegrable 0 1
  exact ⟨hI.1.indicator hs, hI.2.indicator hs⟩

def arcIdx (n : ℕ) : Finset ℕ := Finset.Icc (U n + 1) (B1 n)

def runIdx (n a : ℕ) : Finset ℕ := Finset.Icc (U n + 1) (n / a)

def Lam (r : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt r : ℂ)

def coef (n a b r s : ℕ) : ℂ := (c n a : ℂ) * (c n b : ℂ) * (Lam r * Lam s)

def phase (n a b r s : ℕ) : ℤ := ((a * r : ℕ) : ℤ) + ((b * s : ℕ) : ℤ) - (n : ℤ)

lemma phase_cast (n a b r s : ℕ) :
    ((phase n a b r s : ℤ) : ℝ) = ((a * r : ℕ) : ℝ) + ((b * s : ℕ) : ℝ) - (n : ℝ) := by
  simp only [phase]
  push_cast
  ring

def quad (n : ℕ) (x : ℝ) : ℂ :=
  ∑ a ∈ arcIdx n, ∑ b ∈ arcIdx n, ∑ r ∈ runIdx n a, ∑ s ∈ runIdx n b,
    coef n a b r s * E (((phase n a b r s : ℤ) : ℝ) * x)

def integrand (n : ℕ) (x : ℝ) : ℂ :=
  ∑ a ∈ arcIdx n, ∑ b ∈ arcIdx n, ∑ r ∈ runIdx n a, ∑ s ∈ runIdx n b,
    coef n a b r s * (wideArcs n)ᶜ.indicator
      (fun y => E (((phase n a b r s : ℤ) : ℝ) * y)) x

lemma S_tau1_expand' (n : ℕ) (t : ℝ) :
    S n (tau1 n) t =
      ∑ a ∈ arcIdx n, (c n a : ℂ) *
        ∑ r ∈ runIdx n a, Lam r * E (((a * r : ℕ) : ℝ) * t) := by
  simpa only [arcIdx, runIdx, Lam, c] using S_tau1_expand n t

set_option maxHeartbeats 1000000 in
lemma integrand_quad (n : ℕ) (t : ℝ) :
    S n (tau1 n) t * S n (tau1 n) t * E (-(n : ℝ) * t) = quad n t := by
  rw [quad, S_sq_phase_expand]
  simp only [arcIdx, runIdx, coef, Lam]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [phase_cast]
  push_cast
  ring

lemma Jdeep_eq_integral (n : ℕ) :
    Jdeep n (tau1 n) (tau1 n) =
      ∫ t in (0 : ℝ)..1, (wideArcs n)ᶜ.indicator (fun x => quad n x) t := by
  unfold Jdeep
  apply intervalIntegral.integral_congr
  intro x _
  by_cases hx : x ∈ (wideArcs n)ᶜ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, integrand_quad]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

lemma indicator_quad (n : ℕ) :
    (wideArcs n)ᶜ.indicator (fun x => quad n x) = integrand n := by
  funext x
  by_cases hx : x ∈ (wideArcs n)ᶜ <;> simp [integrand, quad, hx]

lemma intervalIntegrable_sum_pi (s : Finset ℕ) (f : ℕ → ℝ → ℂ)
    (h : IntervalIntegrable (∑ i ∈ s, f i) volume (0 : ℝ) 1) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume (0 : ℝ) 1 := by
  convert h using 1
  ext x
  simp only [Finset.sum_apply]

set_option maxHeartbeats 1000000 in
lemma integral_integrand (n : ℕ) :
    (∫ t in (0 : ℝ)..1, integrand n t) =
      ∑ a ∈ arcIdx n, ∑ b ∈ arcIdx n, ∑ r ∈ runIdx n a, ∑ s ∈ runIdx n b,
        coef n a b r s *
          ∫ t in (0 : ℝ)..1, (wideArcs n)ᶜ.indicator
            (fun y => E (((phase n a b r s : ℤ) : ℝ) * y)) t := by
  unfold integrand
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro b hb
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro r hr
        rw [intervalIntegral.integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro s hs
          rw [intervalIntegral.integral_const_mul]
        · intro s hs
          exact (intervalIntegrable_E_indicator (wideArcs n)ᶜ (wideArcs_measurable n).compl
            (phase n a b r s)).const_mul (coef n a b r s)
      · intro r hr
        refine intervalIntegrable_sum_pi (runIdx n b)
          (fun s x => coef n a b r s * (wideArcs n)ᶜ.indicator
            (fun y => E (((phase n a b r s : ℤ) : ℝ) * y)) x) ?_
        exact IntervalIntegrable.sum (runIdx n b) (fun s hs =>
          (intervalIntegrable_E_indicator (wideArcs n)ᶜ (wideArcs_measurable n).compl
            (phase n a b r s)).const_mul (coef n a b r s))
    · intro b hb
      refine intervalIntegrable_sum_pi (runIdx n a)
        (fun r x => ∑ s ∈ runIdx n b, coef n a b r s * (wideArcs n)ᶜ.indicator
          (fun y => E (((phase n a b r s : ℤ) : ℝ) * y)) x) ?_
      refine IntervalIntegrable.sum (runIdx n a) (fun r hr => ?_)
      refine intervalIntegrable_sum_pi (runIdx n b)
        (fun s x => coef n a b r s * (wideArcs n)ᶜ.indicator
          (fun y => E (((phase n a b r s : ℤ) : ℝ) * y)) x) ?_
      exact IntervalIntegrable.sum (runIdx n b) (fun s hs =>
        (intervalIntegrable_E_indicator (wideArcs n)ᶜ (wideArcs_measurable n).compl
          (phase n a b r s)).const_mul (coef n a b r s))
  · intro a ha
    refine intervalIntegrable_sum_pi (arcIdx n)
      (fun b x => ∑ r ∈ runIdx n a, ∑ s ∈ runIdx n b, coef n a b r s *
        (wideArcs n)ᶜ.indicator (fun y => E (((phase n a b r s : ℤ) : ℝ) * y)) x) ?_
    refine IntervalIntegrable.sum (arcIdx n) (fun b hb => ?_)
    refine intervalIntegrable_sum_pi (runIdx n a)
      (fun r x => ∑ s ∈ runIdx n b, coef n a b r s *
        (wideArcs n)ᶜ.indicator (fun y => E (((phase n a b r s : ℤ) : ℝ) * y)) x) ?_
    refine IntervalIntegrable.sum (runIdx n a) (fun r hr => ?_)
    refine intervalIntegrable_sum_pi (runIdx n b)
      (fun s x => coef n a b r s * (wideArcs n)ᶜ.indicator
        (fun y => E (((phase n a b r s : ℤ) : ℝ) * y)) x) ?_
    exact IntervalIntegrable.sum (runIdx n b) (fun s hs =>
      (intervalIntegrable_E_indicator (wideArcs n)ᶜ (wideArcs_measurable n).compl
        (phase n a b r s)).const_mul (coef n a b r s))

lemma integral_E_int (m : ℤ) :
    (∫ x in (0 : ℝ)..1, E ((m : ℝ) * x)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [E, intervalIntegral.integral_const]
  · have hif : (if m = 0 then (1 : ℂ) else 0) = 0 := by simp [hm]
    rw [hif]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    have hc : ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) ≠ 0 := mul_ne_zero hmc h2
    have hpt : ∀ x : ℝ,
        E ((m : ℝ) * x) = Complex.exp (((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (x : ℂ)) := by
      intro x
      unfold E
      congr 1
      push_cast
      ring
    simp only [hpt]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have h0 : Complex.exp (((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * ((0 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [h1, h0]
    simp

lemma split_single (n a b r s : ℕ) :
    (∫ t in (0 : ℝ)..1, (wideArcs n)ᶜ.indicator
        (fun y => E (((phase n a b r s : ℤ) : ℝ) * y)) t)
      = (if phase n a b r s = 0 then 1 else 0) -
        ∫ t in (0 : ℝ)..1, (wideArcs n).indicator
          (fun y => E (((phase n a b r s : ℤ) : ℝ) * y)) t := by
  rw [Set.indicator_compl]
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub]
  · rw [integral_E_int]
  · exact (continuous_E_phase (phase n a b r s)).intervalIntegrable 0 1
  · exact intervalIntegrable_E_indicator (wideArcs n) (wideArcs_measurable n) (phase n a b r s)

def Rmain (n : ℕ) : ℂ :=
  ∑ a ∈ arcIdx n, ∑ b ∈ arcIdx n, ∑ r ∈ runIdx n a, ∑ s ∈ runIdx n b,
    if phase n a b r s = 0 then coef n a b r s else 0

def Warc (n : ℕ) : ℂ :=
  ∑ a ∈ arcIdx n, ∑ b ∈ arcIdx n, ∑ r ∈ runIdx n a, ∑ s ∈ runIdx n b,
    coef n a b r s *
      ∫ t in (0 : ℝ)..1, (wideArcs n).indicator
        (fun y => E (((phase n a b r s : ℤ) : ℝ) * y)) t

set_option maxHeartbeats 1000000 in
lemma Jdeep_eq_main_sub_major (n : ℕ) :
    Jdeep n (tau1 n) (tau1 n) = Rmain n - Warc n := by
  rw [Jdeep_eq_integral]
  rw [show (∫ t in (0 : ℝ)..1, (wideArcs n)ᶜ.indicator (fun x => quad n x) t)
        = ∫ t in (0 : ℝ)..1, integrand n t from by rw [indicator_quad]]
  rw [integral_integrand]
  simp only [Rmain, Warc]
  simp only [split_single]
  have hterm : ∀ a b r s : ℕ,
      coef n a b r s * ((if phase n a b r s = 0 then (1 : ℂ) else 0) -
        ∫ t in (0 : ℝ)..1, (wideArcs n).indicator
          (fun y => E (((phase n a b r s : ℤ) : ℝ) * y)) t)
      = (if phase n a b r s = 0 then coef n a b r s else 0) -
        coef n a b r s * ∫ t in (0 : ℝ)..1, (wideArcs n).indicator
          (fun y => E (((phase n a b r s : ℤ) : ℝ) * y)) t := by
    intro a b r s
    rw [mul_sub]
    congr 1
    by_cases h : phase n a b r s = 0 <;> simp [h]
  simp only [hterm]
  simp only [Finset.sum_sub_distrib]

lemma reduce_core (M : ℕ → ℂ)
    (h : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖Rmain n - M n‖ ≤ e / 2 * (n : ℝ) ∧ ‖Warc n - M n‖ ≤ e / 2 * (n : ℝ)) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖Jdeep n (tau1 n) (tau1 n)‖ ≤ e * (n : ℝ) := by
  intro e he
  obtain ⟨N, hN⟩ := h e he
  refine ⟨N, fun n hn ev => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn ev
  have hsub : Rmain n - Warc n = (Rmain n - M n) - (Warc n - M n) := by ring
  rw [Jdeep_eq_main_sub_major n, hsub]
  calc ‖(Rmain n - M n) - (Warc n - M n)‖
      ≤ ‖Rmain n - M n‖ + ‖Warc n - M n‖ := norm_sub_le _ _
    _ ≤ e / 2 * (n : ℝ) + e / 2 * (n : ℝ) := by linarith
    _ = e * (n : ℝ) := by ring

/-- Conditional reduction of the frozen `B1B1` target: it follows from two independent
asymptotic statements about an explicit main term `M` (the deep minor-arc integral is the
difference of the arithmetic count `Rmain` and the wide-arc integral `Warc`). -/
theorem reduce (M : ℕ → ℂ)
    (h : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖Rmain n - M n‖ ≤ e / 2 * (n : ℝ) ∧ ‖Warc n - M n‖ ≤ e / 2 * (n : ℝ)) :
    (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₁ n) (τ₁ n)‖ ≤ e * (n : ℝ)) := by
  change ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    ‖Jdeep n (tau1 n) (tau1 n)‖ ≤ e * (n : ℝ)
  exact reduce_core M h

end

end Conjectures.Goldbach

#print axioms Conjectures.Goldbach.reduce
#print axioms Conjectures.Goldbach.Jdeep_eq_main_sub_major

