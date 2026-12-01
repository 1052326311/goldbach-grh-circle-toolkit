import Mathlib

noncomputable section

open scoped BigOperators
open Finset MeasureTheory

namespace LabB

/-!
Scratch file for the (1,1) lattice, with the frozen goal's definitions spelled out.
-/

def E (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)

def S (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), (u k : ℂ) * E ((k:ℝ)*t)

def Qn (n : ℕ) : ℕ := (Nat.log 2 (n+2))^2

def Q1 (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/3:ℝ)⌋₊

def Hn (n : ℕ) : ℕ := 256 * Q1 n * Qn n

def wideArcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q1 n ∧ a≤q ∧ Nat.Coprime a q ∧
    |t-(a:ℝ)/(q:ℝ)| ≤ (Hn n:ℝ)/((q:ℝ)*(n:ℝ))}

def Uc (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/16:ℝ)⌋₊

def B1c (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/4:ℝ)⌋₊

def muR (d : ℕ) : ℝ := ((ArithmeticFunction.moebius d : ℤ) : ℝ)

def tau1 (n m : ℕ) : ℝ :=
  ∑ a ∈ (Nat.divisors m).filter (fun a => Uc n < a ∧ a ≤ B1c n ∧ Uc n < m / a),
    (∑ d ∈ (Nat.divisors a).filter (fun d => Uc n < d), muR d) *
      ArithmeticFunction.vonMangoldt (m / a)

def deep (n : ℕ) : Set ℝ := (wideArcs n)ᶜ

def Jdeep (n : ℕ) (u v : ℕ → ℝ) : ℂ :=
  intervalIntegral (fun t => (deep n).indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t)
    (0:ℝ) 1 MeasureTheory.volume

/-! ## 0. Measurability of the wide arcs (self-contained, mirrors the shipped module) -/

theorem wideArcs_measurable (n : ℕ) : MeasurableSet (wideArcs n) := by
  have hset : wideArcs n = ⋃ q : ℕ, ⋃ a : ℕ,
      {t : ℝ | 1≤q ∧ q≤Q1 n ∧ a≤q ∧ Nat.Coprime a q ∧
        |t-(a:ℝ)/(q:ℝ)| ≤ (Hn n:ℝ)/((q:ℝ)*(n:ℝ))} := by
    ext t
    simp only [wideArcs, Set.mem_iUnion, Set.mem_setOf_eq]
  rw [hset]
  refine MeasurableSet.iUnion (fun q => MeasurableSet.iUnion (fun a => ?_))
  by_cases h : 1 ≤ q ∧ q ≤ Q1 n ∧ a ≤ q ∧ Nat.Coprime a q
  · have heq : {t : ℝ | 1≤q ∧ q≤Q1 n ∧ a≤q ∧ Nat.Coprime a q ∧
        |t-(a:ℝ)/(q:ℝ)| ≤ (Hn n:ℝ)/((q:ℝ)*(n:ℝ))}
        = Set.Icc ((a:ℝ)/(q:ℝ) - (Hn n:ℝ)/((q:ℝ)*(n:ℝ)))
            ((a:ℝ)/(q:ℝ) + (Hn n:ℝ)/((q:ℝ)*(n:ℝ))) := by
      ext t
      constructor
      · intro ht
        obtain ⟨-, -, -, -, habs⟩ := ht
        obtain ⟨h1, h2⟩ := abs_le.mp habs
        exact ⟨by linarith, by linarith⟩
      · intro ht
        rw [Set.mem_Icc] at ht
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2,
          abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    rw [heq]
    exact measurableSet_Icc
  · have heq : {t : ℝ | 1≤q ∧ q≤Q1 n ∧ a≤q ∧ Nat.Coprime a q ∧
        |t-(a:ℝ)/(q:ℝ)| ≤ (Hn n:ℝ)/((q:ℝ)*(n:ℝ))} = ∅ := by
      ext t
      constructor
      · intro ht
        exact h ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1⟩
      · intro ht
        exact absurd ht (by simp)
    rw [heq]
    exact MeasurableSet.empty

theorem deep_measurable (n : ℕ) : MeasurableSet (deep n) :=
  (wideArcs_measurable n).compl

/-! ## 1. Basic facts about the phase -/

theorem norm_E (y : ℝ) : ‖E y‖ = 1 := by
  unfold E
  rw [Complex.norm_exp]
  have hre : (((2*Real.pi*y:ℝ):ℂ)*Complex.I).re = 0 := by simp
  rw [hre, Real.exp_zero]

theorem E_add (x y : ℝ) : E x * E y = E (x + y) := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ## 2. Sup bound for the exponential sum -/

theorem norm_S_le (n : ℕ) (u : ℕ → ℝ) (t : ℝ) :
    ‖S n u t‖ ≤ ∑ k ∈ Finset.range (n+1), |u k| := by
  unfold S
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro k hk
  rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-! ## 3. The elementary deep arc bound

`‖Jdeep n u v‖ ≤ (∑‖u‖)(∑‖v‖)`.  Combined with `∑_m ‖τ₁ m‖ ≪ n^{15/16} log² n`
this gives `n^{15/8}`, and combined with Parseval it gives `n log³ n`;
see ROUTE.md for why both stop short of `o(n)`. -/

set_option maxHeartbeats 800000 in
theorem norm_Jdeep_le (n : ℕ) (u v : ℕ → ℝ) :
    ‖Jdeep n u v‖ ≤
      (∑ k ∈ Finset.range (n+1), |u k|) * (∑ k ∈ Finset.range (n+1), |v k|) := by
  have hu := norm_S_le n u
  have hv := norm_S_le n v
  have hu0 : 0 ≤ ∑ k ∈ Finset.range (n+1), |u k| :=
    Finset.sum_nonneg (fun k _ => abs_nonneg _)
  have hv0 : 0 ≤ ∑ k ∈ Finset.range (n+1), |v k| :=
    Finset.sum_nonneg (fun k _ => abs_nonneg _)
  have hbound : ∀ x ∈ Set.uIoc (0:ℝ) 1,
      ‖(deep n).indicator (fun y => S n u y * S n v y * E (-(n:ℝ)*y)) x‖ ≤
        (∑ k ∈ Finset.range (n+1), |u k|) * (∑ k ∈ Finset.range (n+1), |v k|) := by
    intro x hx
    by_cases hxd : x ∈ deep n
    · rw [Set.indicator_of_mem hxd]
      simp only [norm_mul]
      rw [norm_E, mul_one]
      exact mul_le_mul (hu x) (hv x) (norm_nonneg _) hu0
    · rw [Set.indicator_of_notMem hxd]
      simp only [norm_zero]
      exact mul_nonneg hu0 hv0
  have hmain := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (C := (∑ k ∈ Finset.range (n+1), |u k|) *
      (∑ k ∈ Finset.range (n+1), |v k|)) hbound
  have h1 : |(1:ℝ) - 0| = 1 := by norm_num
  rw [h1, mul_one] at hmain
  exact hmain

/-! ## 4. Integrability of a single deep arc frequency term -/

theorem intervalIntegrable_indicator_phase (n : ℕ) (c : ℝ) :
    IntervalIntegrable (fun x : ℝ => (deep n).indicator (fun y => E (c*y)) x)
      volume 0 1 := by
  have hcont : Continuous (fun y : ℝ => E (c*y)) := by
    unfold E
    fun_prop
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
    (deep_measurable n)


end LabB
