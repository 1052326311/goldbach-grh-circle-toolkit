/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 implementation of Discussion #7134 Packet 2 core algebra
and Parseval infrastructure for L-goldbach-linnik-six-subpower-shift.

Contents:
  - Section 1: Exact circle orthogonality for `phase ((k : ℝ) * α)` on `[0, 1]`
    and Parseval identity `∫_0^1 ‖S(α)‖^2 Re(e(h α)) dα = diffCount N f h`
    (with ZERO diagonal term whenever `1 ≤ h`).
  - Section 2: Even/odd dyadic exponential sums `G₀, G₁`, strict positivity and
    evenness of all tuple shifts `dyadicTupleShift`, and the exact zero-diagonal
    Parseval theorem for `∫_0^1 ‖S(α)‖^2 Re(G₀(α)^a G₁(α)^b) dα`.
  - Section 3: Signed pointwise `L² + Re(H)` minor-arc majorant integration bridge
    (allowing `Re(H)` to take negative values pointwise) and direct upper-sieve
    plug-in yielding the zero-diagonal `((C₁ / 2) - 1)` minor-arc cost.

Depends ONLY on Mathlib and GoldbachCircleToolkit.FejerSamplingKit
(zero external axioms; strictly [propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib
import GoldbachCircleToolkit.FejerSamplingKit

section LinnikZeroDiagMajorantKitSection

open Finset Real MeasureTheory Set
open scoped ComplexConjugate BigOperators

namespace GoldbachCircleToolkit

/-! ## Section 1: Circle Orthogonality & Shifted Difference Parseval Identity -/

private theorem intervalIntegral_finset_sum_01 {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    (∫ α in (0 : ℝ)..1, ∑ i ∈ s, f i α) = ∑ i ∈ s, ∫ α in (0 : ℝ)..1, f i α := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun α => ∑ i ∈ insert a s, f i α) = fun α => f a α + ∑ i ∈ s, f i α := by
      ext α
      exact Finset.sum_insert ha
    have hs_int : IntervalIntegrable (fun α => ∑ i ∈ s, f i α) volume 0 1 := by
      have h0 : IntervalIntegrable (∑ i ∈ s, f i) volume 0 1 :=
        IntervalIntegrable.sum s fun i hi => hf i (mem_insert_of_mem hi)
      have heq : (∑ i ∈ s, f i) = fun α => ∑ i ∈ s, f i α := by
        ext α
        exact Finset.sum_apply α s f
      rwa [heq] at h0
    rw [hsum, intervalIntegral.integral_add (hf a (mem_insert_self a s)) hs_int,
      ih (fun i hi => hf i (mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Exact circle orthogonality: `∫_0^1 e(k α) dα = 1` if `k = 0`, else `0`. -/
theorem integral_phase_int (k : ℤ) :
    (∫ α in (0 : ℝ)..1, phase ((k : ℝ) * α)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [phase_zero]
  · simp only [hk, ↓reduceIte]
    set c : ℂ := ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp [c]
      refine mul_ne_zero ?_ Complex.I_ne_zero
      norm_cast
      refine mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_
      exact Int.cast_ne_zero.mpr hk
    have hfun : (fun α : ℝ => phase ((k : ℝ) * α)) = fun α : ℝ => Complex.exp (c * (α : ℂ)) := by
      ext α
      unfold phase
      dsimp [c]
      congr 1
      push_cast
      ring
    rw [hfun, integral_exp_mul_complex hc]
    have h1 : Complex.exp c = 1 := by
      have heq : c = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp [c]
        push_cast
        ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [h1]

/-- Real-weighted exponential polynomial `S(α) = ∑_{n ≤ N} f(n) e(n α)`. -/
noncomputable def expPoly (N : ℕ) (f : ℕ → ℝ) (α : ℝ) : ℂ :=
  ∑ n ∈ range (N + 1), (f n : ℂ) * phase ((n : ℝ) * α)

/-- Shifted difference correlation `∑_{n + h ≤ N} f(n + h) f(n)`. -/
noncomputable def diffCount (N : ℕ) (f : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑ n ∈ (range (N + 1)).filter (fun n => n + h ≤ N), f (n + h) * f n

theorem continuous_phase_mul (k : ℤ) : Continuous (fun α : ℝ => phase ((k : ℝ) * α)) := by
  unfold phase
  fun_prop

theorem continuous_expPoly (N : ℕ) (f : ℕ → ℝ) : Continuous (expPoly N f) := by
  unfold expPoly phase
  fun_prop

/-- Exact complex Parseval identity for `‖expPoly N f α‖^2 * e(h α)` on `[0, 1]`:
the integral equals `(diffCount N f h : ℂ)` for every shift `h : ℕ`. -/
theorem integral_normSq_expPoly_mul_phase (N h : ℕ) (f : ℕ → ℝ) :
    (∫ α in (0 : ℝ)..1, ((‖expPoly N f α‖ ^ 2 : ℝ) : ℂ) * phase ((h : ℝ) * α)) =
      (diffCount N f h : ℂ) := by
  have hexp : ∀ α : ℝ,
      ((‖expPoly N f α‖ ^ 2 : ℝ) : ℂ) * phase ((h : ℝ) * α) =
        ∑ x ∈ range (N + 1) ×ˢ range (N + 1),
          ((f x.1 * f x.2 : ℝ) : ℂ) * phase ((((x.1 : ℤ) - (x.2 : ℤ) + (h : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    unfold expPoly
    rw [map_sum, sum_mul_sum, ← sum_product', Finset.sum_mul]
    refine Finset.sum_congr rfl fun ⟨n₁, n₂⟩ _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← phase_neg]
    have hph : phase ((n₁ : ℝ) * α) * phase (-((n₂ : ℝ) * α)) * phase ((h : ℝ) * α) =
        phase ((((n₁ : ℤ) - (n₂ : ℤ) + (h : ℤ) : ℤ) : ℝ) * α) := by
      rw [← phase_add, ← phase_add]
      congr 1
      push_cast
      ring
    calc ((f n₁ : ℂ) * phase ((n₁ : ℝ) * α)) * ((f n₂ : ℂ) * phase (-((n₂ : ℝ) * α))) *
            phase ((h : ℝ) * α)
        = ((f n₁ : ℂ) * (f n₂ : ℂ)) *
            (phase ((n₁ : ℝ) * α) * phase (-((n₂ : ℝ) * α)) * phase ((h : ℝ) * α)) := by ring
      _ = ((f n₁ * f n₂ : ℝ) : ℂ) *
            phase ((((n₁ : ℤ) - (n₂ : ℤ) + (h : ℤ) : ℤ) : ℝ) * α) := by
          rw [hph, Complex.ofReal_mul]
  simp_rw [hexp]
  rw [intervalIntegral_finset_sum_01]
  · have hterm : ∀ x ∈ range (N + 1) ×ˢ range (N + 1),
        (∫ α in (0 : ℝ)..1,
          ((f x.1 * f x.2 : ℝ) : ℂ) *
            phase ((((x.1 : ℤ) - (x.2 : ℤ) + (h : ℤ) : ℤ) : ℝ) * α)) =
        if (x.1 : ℤ) - (x.2 : ℤ) + (h : ℤ) = 0 then ((f x.1 * f x.2 : ℝ) : ℂ) else 0 := by
      intro x _
      rw [intervalIntegral.integral_const_mul, integral_phase_int]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    unfold diffCount
    rw [Complex.ofReal_sum]
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro ⟨n₁, n₂⟩ hx
      simp only [mem_filter, mem_product, Finset.mem_range] at hx ⊢
      exact ⟨hx.1.1, by omega⟩
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      dsimp only at heq
      simp only [mem_filter, mem_product, Finset.mem_range] at h₁ h₂
      exact Prod.ext heq (by omega)
    · intro n hn
      simp only [mem_filter, Finset.mem_range] at hn
      refine ⟨(n, n + h), ?_, rfl⟩
      simp only [mem_filter, mem_product, Finset.mem_range]
      exact ⟨⟨hn.1, by omega⟩, by omega⟩
    · intro ⟨n₁, n₂⟩ hx
      simp only [mem_filter, mem_product, Finset.mem_range] at hx
      have heq : n₂ = n₁ + h := by omega
      rw [heq, mul_comm]
  · intro x _
    exact (continuous_const.mul (continuous_phase_mul _)).intervalIntegrable 0 1

/-- **Real-part Parseval Identity**:
`∫_0^1 ‖expPoly N f α‖^2 * Re(e(h α)) dα = diffCount N f h`.
When `1 ≤ h`, the right-hand side has ZERO diagonal (`n₁ = n₂`) contribution. -/
theorem integral_normSq_expPoly_mul_re_phase (N h : ℕ) (f : ℕ → ℝ) :
    (∫ α in (0 : ℝ)..1, ‖expPoly N f α‖ ^ 2 * (phase ((h : ℝ) * α)).re) =
      diffCount N f h := by
  have hcont : Continuous (fun α : ℝ => ((‖expPoly N f α‖ ^ 2 : ℝ) : ℂ) * phase ((h : ℝ) * α)) := by
    have h1 : Continuous (fun α : ℝ => ((‖expPoly N f α‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_expPoly N f).norm.pow 2)
    have h2 : Continuous (fun α : ℝ => phase (((h : ℤ) : ℝ) * α)) := continuous_phase_mul (h : ℤ)
    exact h1.mul (by simpa using h2)
  have hre : ∀ α : ℝ,
      ‖expPoly N f α‖ ^ 2 * (phase ((h : ℝ) * α)).re =
        Complex.reCLM (((‖expPoly N f α‖ ^ 2 : ℝ) : ℂ) * phase ((h : ℝ) * α)) := by
    intro α
    rw [Complex.reCLM_apply, Complex.re_ofReal_mul]
  simp_rw [hre]
  rw [Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 1),
    integral_normSq_expPoly_mul_phase]
  simp [Complex.reCLM_apply]

/-! ## Section 2: Dyadic Exponential Sums `G₀, G₁` & Zero-Diagonal Monomial Parseval -/

/-- Even-exponent dyadic exponential sum `G₀(α) = ∑_{j < L} e(2^{A + 2 j} α)`. -/
noncomputable def dyadicG0 (A L : ℕ) (α : ℝ) : ℂ :=
  ∑ j ∈ range L, phase (((2 ^ (A + 2 * j) : ℕ) : ℝ) * α)

/-- Odd-exponent dyadic exponential sum `G₁(α) = ∑_{j < L} e(2^{A + 2 j + 1} α)`. -/
noncomputable def dyadicG1 (A L : ℕ) (α : ℝ) : ℂ :=
  ∑ j ∈ range L, phase (((2 ^ (A + 2 * j + 1) : ℕ) : ℝ) * α)

theorem continuous_dyadicG0 (A L : ℕ) : Continuous (dyadicG0 A L) := by
  unfold dyadicG0 phase
  fun_prop

theorem continuous_dyadicG1 (A L : ℕ) : Continuous (dyadicG1 A L) := by
  unfold dyadicG1 phase
  fun_prop

/-- Shift frequency `∑_{i < a} 2^{A + 2 u_i} + ∑_{j < b} 2^{A + 2 v_j + 1}` of a monomial tuple. -/
def dyadicTupleShift (A a b : ℕ) (u : Fin a → ℕ) (v : Fin b → ℕ) : ℕ :=
  (∑ i : Fin a, 2 ^ (A + 2 * u i)) + (∑ j : Fin b, 2 ^ (A + 2 * v j + 1))

/-- Every monomial tuple shift with `a + b ≥ 1` is strictly positive (hence zero diagonal). -/
theorem dyadicTupleShift_pos {A a b : ℕ} (hab : 1 ≤ a + b) (u : Fin a → ℕ) (v : Fin b → ℕ) :
    1 ≤ dyadicTupleShift A a b u v := by
  unfold dyadicTupleShift
  by_cases ha : 0 < a
  · have hmem : (⟨0, ha⟩ : Fin a) ∈ (Finset.univ : Finset (Fin a)) := mem_univ _
    have h1 : 2 ^ (A + 2 * u ⟨0, ha⟩) ≤ ∑ i : Fin a, 2 ^ (A + 2 * u i) :=
      Finset.single_le_sum (f := fun i : Fin a => 2 ^ (A + 2 * u i))
        (fun _ _ => Nat.zero_le _) hmem
    have hpow : 1 ≤ 2 ^ (A + 2 * u ⟨0, ha⟩) := Nat.one_le_pow _ _ (by decide)
    omega
  · have hb : 0 < b := by omega
    have hmem : (⟨0, hb⟩ : Fin b) ∈ (Finset.univ : Finset (Fin b)) := mem_univ _
    have h1 : 2 ^ (A + 2 * v ⟨0, hb⟩ + 1) ≤ ∑ j : Fin b, 2 ^ (A + 2 * v j + 1) :=
      Finset.single_le_sum (f := fun j : Fin b => 2 ^ (A + 2 * v j + 1))
        (fun _ _ => Nat.zero_le _) hmem
    have hpow : 1 ≤ 2 ^ (A + 2 * v ⟨0, hb⟩ + 1) := Nat.one_le_pow _ _ (by decide)
    omega

/-- When `A ≥ 1` (all exponents `≥ 1`), every dyadic tuple shift is even. -/
theorem dyadicTupleShift_even {A a b : ℕ} (hA : 1 ≤ A) (u : Fin a → ℕ) (v : Fin b → ℕ) :
    Even (dyadicTupleShift A a b u v) := by
  rw [even_iff_two_dvd]
  unfold dyadicTupleShift
  refine dvd_add ?_ ?_
  · refine Finset.dvd_sum fun i _ => ?_
    exact (dvd_pow_self 2 (by omega : A ≠ 0)).trans (Nat.pow_dvd_pow 2 (by omega))
  · refine Finset.dvd_sum fun j _ => ?_
    exact (dvd_pow_self 2 (by omega : A ≠ 0)).trans (Nat.pow_dvd_pow 2 (by omega))

/-- Subpower shift cap for tuples inside `range L`:
`dyadicTupleShift A a b u v ≤ (a + 2 * b) * 2 ^ (A + 2 * L)`. -/
theorem dyadicTupleShift_le {A L a b : ℕ} (u : Fin a → ℕ) (v : Fin b → ℕ)
    (hu : ∀ i, u i < L) (hv : ∀ j, v j < L) :
    dyadicTupleShift A a b u v ≤ (a + 2 * b) * 2 ^ (A + 2 * L) := by
  unfold dyadicTupleShift
  have h1 : ∑ i : Fin a, 2 ^ (A + 2 * u i) ≤ a * 2 ^ (A + 2 * L) := by
    calc ∑ i : Fin a, 2 ^ (A + 2 * u i)
        ≤ ∑ _i : Fin a, 2 ^ (A + 2 * L) :=
          Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right (by decide) (by have := hu i; omega)
      _ = a * 2 ^ (A + 2 * L) := by simp
  have h2 : ∑ j : Fin b, 2 ^ (A + 2 * v j + 1) ≤ (2 * b) * 2 ^ (A + 2 * L) := by
    calc ∑ j : Fin b, 2 ^ (A + 2 * v j + 1)
        ≤ ∑ _j : Fin b, (2 * 2 ^ (A + 2 * L)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj := hv j
          calc 2 ^ (A + 2 * v j + 1)
              ≤ 2 ^ (A + 2 * L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            _ = 2 * 2 ^ (A + 2 * L) := by rw [pow_succ']
      _ = b * (2 * 2 ^ (A + 2 * L)) := by simp
      _ = (2 * b) * 2 ^ (A + 2 * L) := by ring
  linarith

private theorem prod_phase_eq_phase_sum {ι : Type*} (s : Finset ι) (g : ι → ℕ) (α : ℝ) :
    ∏ i ∈ s, phase ((g i : ℝ) * α) = phase (((∑ i ∈ s, g i : ℕ) : ℝ) * α) := by
  unfold phase
  rw [← Complex.exp_sum]
  congr 1
  rw [Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
  push_cast
  rw [Finset.sum_mul]

private theorem finset_sum_pow_phase (s : Finset ℕ) (g : ℕ → ℕ) (k : ℕ) (α : ℝ) :
    (∑ j ∈ s, phase ((g j : ℝ) * α)) ^ k =
      ∑ u ∈ Fintype.piFinset (fun _ : Fin k => s),
        phase (((∑ i : Fin k, g (u i) : ℕ) : ℝ) * α) := by
  have hpow : (∑ j ∈ s, phase ((g j : ℝ) * α)) ^ k =
      ∏ _i : Fin k, ∑ j ∈ s, phase ((g j : ℝ) * α) := by
    simp
  rw [hpow, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact prod_phase_eq_phase_sum Finset.univ (fun i => g (u i)) α

/-- Exact tuple-shift Fourier expansion of `(dyadicG0 A L α)^a * (dyadicG1 A L α)^b`. -/
theorem dyadicMonomial_eq_sum (A L a b : ℕ) (α : ℝ) :
    (dyadicG0 A L α) ^ a * (dyadicG1 A L α) ^ b =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin a => range L) ×ˢ
            Fintype.piFinset (fun _ : Fin b => range L),
        phase ((dyadicTupleShift A a b w.1 w.2 : ℝ) * α) := by
  unfold dyadicG0 dyadicG1
  rw [finset_sum_pow_phase (range L) (fun j => 2 ^ (A + 2 * j)) a α,
    finset_sum_pow_phase (range L) (fun j => 2 ^ (A + 2 * j + 1)) b α,
    sum_mul_sum, ← sum_product']
  refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => ?_
  rw [← phase_add]
  unfold dyadicTupleShift
  congr 1
  push_cast
  ring

/-- **Packet 2 Core Zero-Diagonal Parseval Theorem**:
For ANY real weights `f` on `[0, N]` and ANY dyadic monomial `G₀^a G₁^b`,
`∫_0^1 ‖expPoly N f α‖^2 * Re(G₀(α)^a G₁(α)^b) dα = ∑_{(u, v)} diffCount N f (dyadicTupleShift A a b u v)`.
Whenever `a + b ≥ 1`, every shift is strictly positive (zero diagonal) and, for `A ≥ 1`, even. -/
theorem integral_normSq_expPoly_mul_re_dyadicMonomial (N A L a b : ℕ) (f : ℕ → ℝ) :
    (∫ α in (0 : ℝ)..1,
      ‖expPoly N f α‖ ^ 2 * ((dyadicG0 A L α) ^ a * (dyadicG1 A L α) ^ b).re) =
    ∑ w ∈ Fintype.piFinset (fun _ : Fin a => range L) ×ˢ
          Fintype.piFinset (fun _ : Fin b => range L),
      diffCount N f (dyadicTupleShift A a b w.1 w.2) := by
  set W := Fintype.piFinset (fun _ : Fin a => range L) ×ˢ
           Fintype.piFinset (fun _ : Fin b => range L)
  have hexp : ∀ α : ℝ,
      ‖expPoly N f α‖ ^ 2 * ((dyadicG0 A L α) ^ a * (dyadicG1 A L α) ^ b).re =
        ∑ w ∈ W, ‖expPoly N f α‖ ^ 2 * (phase ((dyadicTupleShift A a b w.1 w.2 : ℝ) * α)).re := by
    intro α
    rw [dyadicMonomial_eq_sum A L a b α, Complex.re_sum, Finset.mul_sum]
  simp_rw [hexp]
  rw [intervalIntegral_finset_sum_01]
  · refine Finset.sum_congr rfl fun w _ => ?_
    exact integral_normSq_expPoly_mul_re_phase N (dyadicTupleShift A a b w.1 w.2) f
  · intro w _
    have hc1 : Continuous (fun α : ℝ => ‖expPoly N f α‖ ^ 2) := (continuous_expPoly N f).norm.pow 2
    have hc2 : Continuous (fun α : ℝ => (phase (((dyadicTupleShift A a b w.1 w.2 : ℤ) : ℝ) * α)).re) :=
      Complex.continuous_re.comp (continuous_phase_mul _)
    exact (hc1.mul (by simpa using hc2)).intervalIntegrable 0 1

/-- **Zero-Diagonal Upper-Sieve Corollary for `Re(G₀^a G₁^b)`**:
Given any upper-sieve bound `diffCount N f h ≤ (C₁ / 2) * sing h * N` on positive even shifts `h`,
the full-circle integral `∫_0^1 ‖S(α)‖^2 Re(G₀^a G₁^b) dα` is bounded by
`(C₁ / 2) * (∑_w sing (shift w)) * N` with ZERO diagonal cost. -/
theorem integral_re_dyadicMonomial_upper_sieve {N A L a b : ℕ}
    (hA : 1 ≤ A) (hab : 1 ≤ a + b) (f : ℕ → ℝ) (C₁ : ℝ) (sing : ℕ → ℝ)
    (hsieve : ∀ h : ℕ, 1 ≤ h → Even h → diffCount N f h ≤ (C₁ / 2) * sing h * (N : ℝ)) :
    (∫ α in (0 : ℝ)..1,
      ‖expPoly N f α‖ ^ 2 * ((dyadicG0 A L α) ^ a * (dyadicG1 A L α) ^ b).re) ≤
    (C₁ / 2) *
      (∑ w ∈ Fintype.piFinset (fun _ : Fin a => range L) ×ˢ
            Fintype.piFinset (fun _ : Fin b => range L),
        sing (dyadicTupleShift A a b w.1 w.2)) * (N : ℝ) := by
  rw [integral_normSq_expPoly_mul_re_dyadicMonomial]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  exact hsieve _ (dyadicTupleShift_pos hab w.1 w.2) (dyadicTupleShift_even hA w.1 w.2)

/-! ## Section 3: Signed Pointwise `L² + Re(H)` Minor-Arc Majorant Integration Bridge -/

private theorem setIntegral_minor_eq_sub_major {g : ℝ → ℝ} {m : Set ℝ}
    (hm : MeasurableSet m) (hsub : m ⊆ Icc (0 : ℝ) 1) (hg : IntegrableOn g (Icc (0 : ℝ) 1)) :
    (∫ α in m, g α) = (∫ α in Icc (0 : ℝ) 1, g α) - (∫ α in (Icc (0 : ℝ) 1) \ m, g α) := by
  have hunion : m ∪ ((Icc (0 : ℝ) 1) \ m) = Icc (0 : ℝ) 1 := Set.union_sdiff_cancel hsub
  have hdisj : Disjoint m ((Icc (0 : ℝ) 1) \ m) := disjoint_sdiff_self_right
  have hm_int : IntegrableOn g m := hg.mono_set hsub
  have hM_int : IntegrableOn g ((Icc (0 : ℝ) 1) \ m) := hg.mono_set Set.sdiff_subset
  have hM_meas : MeasurableSet ((Icc (0 : ℝ) 1) \ m) := measurableSet_Icc.diff hm
  have hadd : (∫ α in Icc (0 : ℝ) 1, g α) =
      (∫ α in m, g α) + (∫ α in (Icc (0 : ℝ) 1) \ m, g α) := by
    conv_lhs => rw [← hunion]
    exact MeasureTheory.setIntegral_union hdisj hM_meas hm_int hM_int
  linarith

private theorem integrableOn_finset_sum_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (S : Set ℝ) (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, IntegrableOn (g i) S) :
    IntegrableOn (fun α => ∑ i ∈ s, g i α) S := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hfun : (fun α => ∑ i ∈ insert a s, g i α) = fun α => g a α + ∑ i ∈ s, g i α := by
      ext α
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hg a (mem_insert_self a s)).add (ih fun i hi => hg i (mem_insert_of_mem hi))

private theorem setIntegral_finset_sum_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (S : Set ℝ) (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, IntegrableOn (g i) S) :
    (∫ α in S, ∑ i ∈ s, g i α) = ∑ i ∈ s, ∫ α in S, g i α := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun α => ∑ i ∈ insert a s, g i α) = fun α => g a α + ∑ i ∈ s, g i α := by
      ext α
      exact Finset.sum_insert ha
    rw [hfun, MeasureTheory.integral_add (hg a (mem_insert_self a s))
      (integrableOn_finset_sum_real s S g fun i hi => hg i (mem_insert_of_mem hi)),
      ih fun i hi => hg i (mem_insert_of_mem hi), Finset.sum_insert ha]

/-- **Packet 2 Signed Pointwise `L² + Re(H)` Minor-Arc Majorant Bridge**:
If on the minor-arc set `m ⊆ [0, 1]` a Linnik polynomial `P(α)` satisfies the pointwise
bound `‖P α‖ ≤ ∑ i, c i * ‖F i α‖^2 + ∑ j, d j * (H j α).re` with `c i ≥ 0`, `d j ≥ 0`
(crucially, `(H j α).re` is allowed to take negative values!), then `∫_m ‖S‖^2 ‖P‖` splits
cleanly into `full_circle - major_arc` for every `L²` term and every zero-diagonal `Re(H)` term. -/
theorem minor_arc_pointwise_majorant_bound {K₁ K₂ : ℕ} {m : Set ℝ}
    (hm : MeasurableSet m) (hsub : m ⊆ Icc (0 : ℝ) 1)
    (S P : ℝ → ℂ) (F : Fin K₁ → ℝ → ℂ) (H : Fin K₂ → ℝ → ℂ)
    (c : Fin K₁ → ℝ) (d : Fin K₂ → ℝ)
    (hS : Continuous S) (hP : Continuous P)
    (hF : ∀ i, Continuous (F i)) (hH : ∀ j, Continuous (H j))
    (hpw : ∀ α ∈ m, ‖P α‖ ≤ (∑ i : Fin K₁, c i * ‖F i α‖ ^ 2) + ∑ j : Fin K₂, d j * (H j α).re) :
    (∫ α in m, ‖S α‖ ^ 2 * ‖P α‖) ≤
      (∑ i : Fin K₁, c i *
        ((∫ α in Icc (0 : ℝ) 1, ‖S α‖ ^ 2 * ‖F i α‖ ^ 2) -
         (∫ α in (Icc (0 : ℝ) 1) \ m, ‖S α‖ ^ 2 * ‖F i α‖ ^ 2))) +
      (∑ j : Fin K₂, d j *
        ((∫ α in Icc (0 : ℝ) 1, ‖S α‖ ^ 2 * (H j α).re) -
         (∫ α in (Icc (0 : ℝ) 1) \ m, ‖S α‖ ^ 2 * (H j α).re))) := by
  have hIcc_compact : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hint_lhs : IntegrableOn (fun α => ‖S α‖ ^ 2 * ‖P α‖) (Icc (0 : ℝ) 1) :=
    ((hS.norm.pow 2).mul hP.norm).continuousOn.integrableOn_compact hIcc_compact
  have hint_F : ∀ i : Fin K₁, IntegrableOn (fun α => ‖S α‖ ^ 2 * ‖F i α‖ ^ 2) (Icc (0 : ℝ) 1) :=
    fun i => ((hS.norm.pow 2).mul ((hF i).norm.pow 2)).continuousOn.integrableOn_compact hIcc_compact
  have hint_H : ∀ j : Fin K₂, IntegrableOn (fun α => ‖S α‖ ^ 2 * (H j α).re) (Icc (0 : ℝ) 1) :=
    fun j => ((hS.norm.pow 2).mul (Complex.continuous_re.comp (hH j))).continuousOn.integrableOn_compact hIcc_compact
  set rhs : ℝ → ℝ := fun α =>
    (∑ i : Fin K₁, c i * (‖S α‖ ^ 2 * ‖F i α‖ ^ 2)) +
    (∑ j : Fin K₂, d j * (‖S α‖ ^ 2 * (H j α).re))
  have hint_rhs : IntegrableOn rhs (Icc (0 : ℝ) 1) := by
    refine IntegrableOn.add ?_ ?_
    · exact integrableOn_finset_sum_real Finset.univ (Icc (0 : ℝ) 1)
        (fun i α => c i * (‖S α‖ ^ 2 * ‖F i α‖ ^ 2)) fun i _ => (hint_F i).const_mul (c i)
    · exact integrableOn_finset_sum_real Finset.univ (Icc (0 : ℝ) 1)
        (fun j α => d j * (‖S α‖ ^ 2 * (H j α).re)) fun j _ => (hint_H j).const_mul (d j)
  have hle_pt : ∀ α ∈ m, ‖S α‖ ^ 2 * ‖P α‖ ≤ rhs α := by
    intro α hα
    have h1 := mul_le_mul_of_nonneg_left (hpw α hα) (sq_nonneg ‖S α‖)
    dsimp only [rhs]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum] at h1
    have h2 : ∑ i : Fin K₁, ‖S α‖ ^ 2 * (c i * ‖F i α‖ ^ 2) =
        ∑ i : Fin K₁, c i * (‖S α‖ ^ 2 * ‖F i α‖ ^ 2) :=
      Finset.sum_congr rfl fun i _ => by ring
    have h3 : ∑ j : Fin K₂, ‖S α‖ ^ 2 * (d j * (H j α).re) =
        ∑ j : Fin K₂, d j * (‖S α‖ ^ 2 * (H j α).re) :=
      Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hmono : (∫ α in m, ‖S α‖ ^ 2 * ‖P α‖) ≤ ∫ α in m, rhs α :=
    MeasureTheory.setIntegral_mono_on (hint_lhs.mono_set hsub) (hint_rhs.mono_set hsub) hm hle_pt
  have hrhs_eq : (∫ α in m, rhs α) =
      (∑ i : Fin K₁, c i * (∫ α in m, ‖S α‖ ^ 2 * ‖F i α‖ ^ 2)) +
      (∑ j : Fin K₂, d j * (∫ α in m, ‖S α‖ ^ 2 * (H j α).re)) := by
    dsimp only [rhs]
    rw [MeasureTheory.integral_add
      (integrableOn_finset_sum_real Finset.univ m
        (fun i α => c i * (‖S α‖ ^ 2 * ‖F i α‖ ^ 2)) fun i _ => ((hint_F i).mono_set hsub).const_mul (c i))
      (integrableOn_finset_sum_real Finset.univ m
        (fun j α => d j * (‖S α‖ ^ 2 * (H j α).re)) fun j _ => ((hint_H j).mono_set hsub).const_mul (d j))]
    rw [setIntegral_finset_sum_real Finset.univ m
      (fun i α => c i * (‖S α‖ ^ 2 * ‖F i α‖ ^ 2)) fun i _ => ((hint_F i).mono_set hsub).const_mul (c i)]
    rw [setIntegral_finset_sum_real Finset.univ m
      (fun j α => d j * (‖S α‖ ^ 2 * (H j α).re)) fun j _ => ((hint_H j).mono_set hsub).const_mul (d j)]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => MeasureTheory.integral_const_mul _ _
    · exact Finset.sum_congr rfl fun j _ => MeasureTheory.integral_const_mul _ _
  have hsplit_F : ∀ i : Fin K₁,
      (∫ α in m, ‖S α‖ ^ 2 * ‖F i α‖ ^ 2) =
        (∫ α in Icc (0 : ℝ) 1, ‖S α‖ ^ 2 * ‖F i α‖ ^ 2) -
        (∫ α in (Icc (0 : ℝ) 1) \ m, ‖S α‖ ^ 2 * ‖F i α‖ ^ 2) :=
    fun i => setIntegral_minor_eq_sub_major hm hsub (hint_F i)
  have hsplit_H : ∀ j : Fin K₂,
      (∫ α in m, ‖S α‖ ^ 2 * (H j α).re) =
        (∫ α in Icc (0 : ℝ) 1, ‖S α‖ ^ 2 * (H j α).re) -
        (∫ α in (Icc (0 : ℝ) 1) \ m, ‖S α‖ ^ 2 * (H j α).re) :=
    fun j => setIntegral_minor_eq_sub_major hm hsub (hint_H j)
  rw [hrhs_eq] at hmono
  simp_rw [hsplit_F, hsplit_H] at hmono
  exact hmono

end GoldbachCircleToolkit

end LinnikZeroDiagMajorantKitSection
