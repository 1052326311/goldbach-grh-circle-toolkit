/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 toolkit for q-congruence circle-method variance,
principal-fiber Ramanujan-sum DFT inversion, pointwise q-fiber minor-arc
sup-times-L1 energy bounds, and three-regime parameter balancing for binary
Goldbach variances on arbitrary arithmetic progressions m = c0 (mod q).

Contents:
  - Section 1: Exact q-congruence Fourier slice, modular orthogonality, and
    exact congruence-class Parseval identity on [0, 1].
  - Section 2: Pointwise q-fiber energy identity equating the q-shifted average
    of |S((beta + j) / q)|^2 to the sum of residue-class squared norms.
  - Section 3: Exact principal-fiber DFT = Ramanujan sum identity, non-coprime
    vanishing, and the exact Holder-Ramanujan formula via FiberGaussCircleKit.
  - Section 4: Master q-congruence minor-arc sup-times-L1 energy inequality
    (exact interval subdivision over j / q .. (j + 1) / q).
  - Section 5: Three-regime parameter balancing (X^(1/3) <= q <= X saving q^(1/2),
    and X^(1/8) <= q <= X^(1/3) saving q^(4/5) / X^(1/10)) plus CORE-1
    congruence-fiber cardinality compression.

Depends ONLY on Mathlib and GoldbachCircleToolkit modules
(zero external axioms; strictly [propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib
import GoldbachCircleToolkit.FiberGaussCircleKit
import GoldbachCircleToolkit.LinnikZeroDiagMajorantKit

section CongruenceVarianceCircleKitSection

open Finset Real MeasureTheory Set AddCircle ArithmeticFunction
open scoped BigOperators Classical ComplexConjugate

namespace GoldbachCircleToolkit

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ## Section 1: Exact `q`-Congruence Fourier Slice & Congruence-Class Parseval -/

/-- The `q`-congruence Fourier slice projecting a periodic function `F` onto frequencies
congruent to `c₀` modulo `q`:
`congruenceSlice q c₀ F β = (1 / q) * ∑_{j < q} F((β + j) / q) * e(-c₀ * j / q)`. -/
noncomputable def congruenceSlice (q c₀ : ℕ) (F : ℝ → ℂ) (β : ℝ) : ℂ :=
  ((q : ℝ)⁻¹ : ℂ) *
    ∑ j ∈ range q, F ((β + (j : ℝ)) / (q : ℝ)) * phase (-((c₀ : ℝ) * (j : ℝ) / (q : ℝ)))

/-- Complex exponential polynomial with arbitrary complex weights `f : ℕ → ℂ`. -/
noncomputable def expPolyC (N : ℕ) (f : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ range (N + 1), f n * phase ((n : ℝ) * α)

theorem phase_mul_nat (x : ℝ) (j : ℕ) : phase ((j : ℝ) * x) = phase x ^ j := by
  induction j with
  | zero => simp [phase_zero]
  | succ m ih =>
    rw [pow_succ, ← ih, ← phase_add]
    congr 1
    push_cast
    ring

/-- Modular phase orthogonality on `range q`:
`∑_{j < q} e(k * j / q) = q` if `q ∣ k`, and `0` otherwise. -/
theorem modOrthogonality_sum {q : ℕ} (hq : 1 ≤ q) (k : ℤ) :
    (∑ j ∈ range q, phase ((k : ℝ) * (j : ℝ) / (q : ℝ))) =
      if (q : ℤ) ∣ k then (q : ℂ) else 0 := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  by_cases hdvd : (q : ℤ) ∣ k
  · rw [ite_eq_left hdvd]
    obtain ⟨m, rfl⟩ := hdvd
    have hterm : ∀ j ∈ range q, phase ((((q : ℤ) * m : ℤ) : ℝ) * (j : ℝ) / (q : ℝ)) = 1 := by
      intro j _
      have harg : (((q : ℤ) * m : ℤ) : ℝ) * (j : ℝ) / (q : ℝ) = ((m * (j : ℤ) : ℤ) : ℝ) := by
        push_cast
        field_simp [hqR]
      rw [harg]
      exact phase_int (m * (j : ℤ))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hdvd]
    set ζ : ℂ := phase ((k : ℝ) / (q : ℝ))
    have hpow : ∀ j : ℕ, phase ((k : ℝ) * (j : ℝ) / (q : ℝ)) = ζ ^ j := by
      intro j
      have harg : (k : ℝ) * (j : ℝ) / (q : ℝ) = (j : ℝ) * ((k : ℝ) / (q : ℝ)) := by ring
      rw [harg, phase_mul_nat]
    simp_rw [hpow]
    have hζq : ζ ^ q = 1 := by
      rw [← phase_mul_nat]
      have harg : (q : ℝ) * ((k : ℝ) / (q : ℝ)) = (k : ℝ) := by field_simp [hqR]
      rw [harg]
      exact phase_int k
    have hζne : ζ ≠ 1 := by
      intro h1
      dsimp only [ζ, phase] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
      have hcast : ((k : ℝ) / (q : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        have hL : (((2 * Real.pi * ((k : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) =
            ((k : ℝ) / (q : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast
          ring
        rw [← hL, hm]
      have hdivC : ((k : ℝ) / (q : ℝ) : ℂ) = (m : ℂ) := mul_right_cancel₀ h2piI hcast
      have hdivR : (k : ℝ) / (q : ℝ) = (m : ℝ) := by exact_mod_cast hdivC
      have hkR : (k : ℝ) = (q : ℝ) * (m : ℝ) := by
        have := (div_eq_iff hqR).mp hdivR
        linarith
      have hkZ : k = (q : ℤ) * m := by exact_mod_cast hkR
      exact hdvd ⟨m, hkZ⟩
    have hgeom : (∑ j ∈ range q, ζ ^ j) * (ζ - 1) = ζ ^ q - 1 := geom_sum_mul ζ q
    rw [hζq, sub_self] at hgeom
    rcases mul_eq_zero.mp hgeom with hsum | hsub
    · exact hsum
    · exact absurd (sub_eq_zero.mp hsub) hζne

private theorem integral_finset_sum_01 {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    (∫ x in (0 : ℝ)..1, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in (0 : ℝ)..1, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    have hs_int : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume 0 1 := by
      have h0 : IntervalIntegrable (∑ i ∈ s, f i) volume 0 1 :=
        IntervalIntegrable.sum s fun i hi => hf i (mem_insert_of_mem hi)
      have heq : (∑ i ∈ s, f i) = fun x => ∑ i ∈ s, f i x := by
        ext x
        exact Finset.sum_apply x s f
      rwa [heq] at h0
    rw [hsum, intervalIntegral.integral_add (hf a (mem_insert_self a s)) hs_int,
      ih (fun i hi => hf i (mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Exact action of `congruenceSlice` on an exponential polynomial:
keeps strictly those frequencies `n` with `q ∣ (n - c₀)`. -/
theorem congruenceSlice_expPolyC {q : ℕ} (hq : 1 ≤ q) (c₀ N : ℕ) (f : ℕ → ℂ) (β : ℝ) :
    congruenceSlice q c₀ (expPolyC N f) β =
      ∑ n ∈ (range (N + 1)).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - (c₀ : ℤ))),
        f n * phase ((n : ℝ) * β / (q : ℝ)) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  unfold congruenceSlice expPolyC
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ n ∈ range (N + 1),
      ((q : ℝ)⁻¹ : ℂ) *
        (∑ j ∈ range q,
          f n * phase ((n : ℝ) * ((β + (j : ℝ)) / (q : ℝ))) *
            phase (-((c₀ : ℝ) * (j : ℝ) / (q : ℝ)))) =
      if (q : ℤ) ∣ ((n : ℤ) - (c₀ : ℤ)) then f n * phase ((n : ℝ) * β / (q : ℝ)) else 0 := by
    intro n _
    have hsplit : ∀ j ∈ range q,
        f n * phase ((n : ℝ) * ((β + (j : ℝ)) / (q : ℝ))) *
          phase (-((c₀ : ℝ) * (j : ℝ) / (q : ℝ))) =
        (f n * phase ((n : ℝ) * β / (q : ℝ))) *
          phase ((((n : ℤ) - (c₀ : ℤ) : ℤ) : ℝ) * (j : ℝ) / (q : ℝ)) := by
      intro j _
      rw [mul_assoc, mul_assoc, ← phase_add, ← phase_add]
      congr 2
      push_cast
      ring
    rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum, modOrthogonality_sum hq]
    by_cases hd : (q : ℤ) ∣ ((n : ℤ) - (c₀ : ℤ))
    · rw [ite_eq_left hd, ite_eq_left hd]
      have hinv : ((q : ℝ)⁻¹ : ℂ) = (q : ℂ)⁻¹ := by simp
      rw [hinv]
      field_simp [hqC]
    · rw [ite_eq_right hd, ite_eq_right hd, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]

/-- **Exact Congruence-Class Parseval Identity**:
`∫_0^1 ‖congruenceSlice q c₀ (expPolyC N f) β‖^2 dβ = ∑_{n ≤ N, n ≡ c₀ (mod q)} ‖f n‖^2`. -/
theorem integral_normSq_congruenceSlice_expPolyC {q : ℕ} (hq : 1 ≤ q) (c₀ N : ℕ) (f : ℕ → ℂ) :
    (∫ β in (0 : ℝ)..1, ‖congruenceSlice q c₀ (expPolyC N f) β‖ ^ 2) =
      ∑ n ∈ (range (N + 1)).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - (c₀ : ℤ))), ‖f n‖ ^ 2 := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  set S : Finset ℕ := (range (N + 1)).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - (c₀ : ℤ)))
  have hcont : ∀ p ∈ S ×ˢ S,
      Continuous (fun β : ℝ =>
        f p.1 * star (f p.2) * phase ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * β / (q : ℝ))) := by
    intro p _
    unfold phase
    fun_prop
  have hexp : ∀ β : ℝ,
      ((‖congruenceSlice q c₀ (expPolyC N f) β‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ S ×ˢ S,
          f p.1 * star (f p.2) * phase ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * β / (q : ℝ)) := by
    intro β
    rw [congruenceSlice_expPolyC hq, Complex.ofReal_pow, ← Complex.mul_conj']
    rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun (p : ℕ × ℕ) _ => ?_
    rcases p with ⟨n₁, n₂⟩
    dsimp only
    rw [map_mul, ← phase_neg]
    have hph : phase ((n₁ : ℝ) * β / (q : ℝ)) * phase (-((n₂ : ℝ) * β / (q : ℝ))) =
        phase ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * β / (q : ℝ)) := by
      rw [← phase_add]
      congr 1
      push_cast
      ring
    calc (f n₁ * phase ((n₁ : ℝ) * β / (q : ℝ))) *
          (starRingEnd ℂ (f n₂) * phase (-((n₂ : ℝ) * β / (q : ℝ))))
        = f n₁ * star (f n₂) *
            (phase ((n₁ : ℝ) * β / (q : ℝ)) * phase (-((n₂ : ℝ) * β / (q : ℝ)))) := by
            rw [RCLike.star_def]
            ring
      _ = f n₁ * star (f n₂) * phase ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * β / (q : ℝ)) := by
            rw [hph]
  have hC : ((∫ β in (0 : ℝ)..1, ‖congruenceSlice q c₀ (expPolyC N f) β‖ ^ 2 : ℝ) : ℂ) =
      ((∑ n ∈ S, ‖f n‖ ^ 2 : ℝ) : ℂ) := by
    have hofReal : ((∫ β in (0 : ℝ)..1, ‖congruenceSlice q c₀ (expPolyC N f) β‖ ^ 2 : ℝ) : ℂ) =
        ∫ β in (0 : ℝ)..1, ((‖congruenceSlice q c₀ (expPolyC N f) β‖ ^ 2 : ℝ) : ℂ) := by
      exact (intervalIntegral.integral_ofReal).symm
    rw [hofReal]
    simp_rw [hexp]
    rw [integral_finset_sum_01 (S ×ˢ S) _ fun p hp => (hcont p hp).intervalIntegrable 0 1]
    have hterm : ∀ p ∈ S ×ˢ S,
        (∫ β in (0 : ℝ)..1,
          f p.1 * star (f p.2) * phase ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * β / (q : ℝ))) =
        if p.1 = p.2 then f p.1 * star (f p.2) else 0 := by
      intro ⟨n₁, n₂⟩ hp
      have h1 : (q : ℤ) ∣ ((n₁ : ℤ) - (c₀ : ℤ)) := (mem_filter.mp (mem_product.mp hp).1).2
      have h2 : (q : ℤ) ∣ ((n₂ : ℤ) - (c₀ : ℤ)) := (mem_filter.mp (mem_product.mp hp).2).2
      have hdiff : (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) := by
        have hsub : (n₁ : ℤ) - (n₂ : ℤ) = ((n₁ : ℤ) - (c₀ : ℤ)) - ((n₂ : ℤ) - (c₀ : ℤ)) := by ring
        rw [hsub]
        exact dvd_sub h1 h2
      obtain ⟨m, hm⟩ := hdiff
      have harg : ∀ β : ℝ,
          ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * β / (q : ℝ)) = (m : ℝ) * β := by
        intro β
        have hmR : (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hm
        rw [hmR]
        field_simp [hqR]
      simp_rw [harg]
      rw [intervalIntegral.integral_const_mul, integral_phase_int]
      have hm0 : m = 0 ↔ n₁ = n₂ := by
        constructor
        · intro h0
          rw [h0, mul_zero] at hm
          omega
        · intro heq
          subst heq
          have : (q : ℤ) * m = 0 := by omega
          rcases mul_eq_zero.mp this with hq0 | hm0
          · omega
          · exact hm0
      by_cases heq : n₁ = n₂
      · have h0 : m = 0 := hm0.mpr heq
        simp [heq, h0]
      · have hne : m ≠ 0 := fun h0 => heq (hm0.mp h0)
        simp [heq, hne]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hdiag : (S ×ˢ S).filter (fun p => p.1 = p.2) = S.image (fun n => (n, n)) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, _⟩, rfl⟩
        exact ⟨a, ha, rfl⟩
      · rintro ⟨n, hn, hEq⟩
        cases hEq
        exact ⟨⟨hn, hn⟩, rfl⟩
    rw [hdiag, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [RCLike.star_def, Complex.mul_conj']
  exact_mod_cast hC

/-! ## Section 2: Pointwise `q`-Fiber Energy Identity -/

/-- Weighted exponential sum restricted to the residue class `n ≡ a (mod q)`. -/
noncomputable def apWeightedSum (q a N : ℕ) (w : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ (range (N + 1)).filter (fun n => Nat.mod n q = a), w n * phase ((n : ℝ) * α)

/-- **Pointwise `q`-Fiber Energy Identity**:
for every modulus `q ≥ 1`, every weight `w : ℕ → ℂ`, and every real shift `β : ℝ`,
`(1 / q) * ∑_{j < q} ‖expPolyC N w ((β + j) / q)‖^2 = ∑_{a < q} ‖apWeightedSum q a N w (β / q)‖^2`. -/
theorem qFiber_energy_identity {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (w : ℕ → ℂ) (β : ℝ) :
    (q : ℝ)⁻¹ * (∑ j ∈ range q, ‖expPolyC N w ((β + (j : ℝ)) / (q : ℝ))‖ ^ 2) =
      ∑ a ∈ range q, ‖apWeightedSum q a N w (β / (q : ℝ))‖ ^ 2 := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hC : (((q : ℝ)⁻¹ * (∑ j ∈ range q, ‖expPolyC N w ((β + (j : ℝ)) / (q : ℝ))‖ ^ 2) : ℝ) : ℂ) =
      ((∑ a ∈ range q, ‖apWeightedSum q a N w (β / (q : ℝ))‖ ^ 2 : ℝ) : ℂ) := by
    have hsq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z => by
      rw [RCLike.star_def, Complex.mul_conj']
    push_cast
    simp_rw [hsq]
    have hLHS :
        (q : ℂ)⁻¹ *
          ∑ j ∈ range q,
            expPolyC N w ((β + (j : ℝ)) / (q : ℝ)) *
              star (expPolyC N w ((β + (j : ℝ)) / (q : ℝ))) =
        ∑ p ∈ (range (N + 1) ×ˢ range (N + 1)).filter
            (fun p => Nat.mod p.1 q = Nat.mod p.2 q),
          w p.1 * star (w p.2) * phase ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * β / (q : ℝ)) := by
      have hexp : ∀ j ∈ range q,
          expPolyC N w ((β + (j : ℝ)) / (q : ℝ)) *
            star (expPolyC N w ((β + (j : ℝ)) / (q : ℝ))) =
          ∑ p ∈ range (N + 1) ×ˢ range (N + 1),
            (w p.1 * star (w p.2) * phase ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * β / (q : ℝ))) *
              phase ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * (j : ℝ) / (q : ℝ)) := by
        intro j _
        unfold expPolyC
        rw [star_sum, Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_congr rfl fun ⟨n₁, n₂⟩ _ => ?_
        rw [star_mul', RCLike.star_def, ← phase_neg, ← RCLike.star_def]
        have hph :
            phase ((n₁ : ℝ) * ((β + (j : ℝ)) / (q : ℝ))) *
              phase (-((n₂ : ℝ) * ((β + (j : ℝ)) / (q : ℝ)))) =
            phase ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * β / (q : ℝ)) *
              phase ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * (j : ℝ) / (q : ℝ)) := by
          rw [← phase_add, ← phase_add]
          congr 1
          push_cast
          ring
        calc (w n₁ * phase ((n₁ : ℝ) * ((β + (j : ℝ)) / (q : ℝ)))) *
              (star (w n₂) * phase (-((n₂ : ℝ) * ((β + (j : ℝ)) / (q : ℝ)))))
            = (w n₁ * star (w n₂)) *
                (phase ((n₁ : ℝ) * ((β + (j : ℝ)) / (q : ℝ))) *
                  phase (-((n₂ : ℝ) * ((β + (j : ℝ)) / (q : ℝ))))) := by ring
          _ = (w n₁ * star (w n₂) * phase ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * β / (q : ℝ))) *
                phase ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * (j : ℝ) / (q : ℝ)) := by
                rw [hph]
                ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm, Finset.mul_sum]
      have hinner : ∀ p ∈ range (N + 1) ×ˢ range (N + 1),
          (q : ℂ)⁻¹ *
            ∑ j ∈ range q,
              (w p.1 * star (w p.2) * phase ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * β / (q : ℝ))) *
                phase ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * (j : ℝ) / (q : ℝ)) =
          if Nat.mod p.1 q = Nat.mod p.2 q then
            w p.1 * star (w p.2) * phase ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * β / (q : ℝ))
          else 0 := by
        intro ⟨n₁, n₂⟩ _
        rw [← Finset.mul_sum, modOrthogonality_sum hq]
        have hiff : (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ↔ Nat.mod n₁ q = Nat.mod n₂ q := by
          have h1 : (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ↔ (n₁ : ℤ) ≡ (n₂ : ℤ) [ZMOD (q : ℤ)] := by
            rw [Int.modEq_iff_dvd, dvd_sub_comm]
          rw [h1, Int.natCast_modEq_iff]
          rfl
        by_cases hmod : Nat.mod n₁ q = Nat.mod n₂ q
        · have hd : (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) := hiff.mpr hmod
          rw [ite_eq_left hd, ite_eq_left hmod]
          field_simp [hqC]
        · have hnd : ¬ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) := fun hd => hmod (hiff.mp hd)
          rw [ite_eq_right hnd, ite_eq_right hmod, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hRHS :
        (∑ a ∈ range q,
          apWeightedSum q a N w (β / (q : ℝ)) * star (apWeightedSum q a N w (β / (q : ℝ)))) =
        ∑ p ∈ (range (N + 1) ×ˢ range (N + 1)).filter
            (fun p => Nat.mod p.1 q = Nat.mod p.2 q),
          w p.1 * star (w p.2) * phase ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * β / (q : ℝ)) := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (range (N + 1) ×ˢ range (N + 1)).filter (fun p => Nat.mod p.1 q = Nat.mod p.2 q))
        (t := range q)
        (g := fun p : ℕ × ℕ => Nat.mod p.1 q)
        (f := fun p : ℕ × ℕ =>
          w p.1 * star (w p.2) * phase ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * β / (q : ℝ)))
        (fun p _ => mem_range.mpr (Nat.mod_lt p.1 (by omega)))
      rw [← hfib]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold apWeightedSum
      rw [star_sum, Finset.sum_mul_sum, ← Finset.sum_product']
      have hset :
          ((range (N + 1)).filter (fun n => Nat.mod n q = a)) ×ˢ
              ((range (N + 1)).filter (fun n => Nat.mod n q = a)) =
          ((range (N + 1) ×ˢ range (N + 1)).filter
            (fun p => Nat.mod p.1 q = Nat.mod p.2 q)).filter (fun p => Nat.mod p.1 q = a) := by
        ext ⟨n₁, n₂⟩
        simp only [mem_product, mem_filter]
        constructor
        · rintro ⟨⟨h1, hm1⟩, ⟨h2, hm2⟩⟩
          exact ⟨⟨⟨h1, h2⟩, hm1.trans hm2.symm⟩, hm1⟩
        · rintro ⟨⟨⟨h1, h2⟩, h12⟩, hm1⟩
          exact ⟨⟨h1, hm1⟩, ⟨h2, h12.symm.trans hm1⟩⟩
      rw [hset]
      refine Finset.sum_congr rfl fun ⟨n₁, n₂⟩ _ => ?_
      rw [star_mul', RCLike.star_def, ← phase_neg, ← RCLike.star_def]
      have hph :
          phase ((n₁ : ℝ) * (β / (q : ℝ))) * phase (-((n₂ : ℝ) * (β / (q : ℝ)))) =
          phase ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * β / (q : ℝ)) := by
        rw [← phase_add]
        congr 1
        push_cast
        ring
      calc (w n₁ * phase ((n₁ : ℝ) * (β / (q : ℝ)))) *
            (star (w n₂) * phase (-((n₂ : ℝ) * (β / (q : ℝ)))))
          = (w n₁ * star (w n₂)) *
              (phase ((n₁ : ℝ) * (β / (q : ℝ))) * phase (-((n₂ : ℝ) * (β / (q : ℝ))))) := by ring
        _ = w n₁ * star (w n₂) * phase ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * β / (q : ℝ)) := by
              rw [hph]
    rw [hLHS, hRHS]
  exact_mod_cast hC

/-! ## Section 3: Principal-Fiber DFT = Ramanujan Sum & Exact Hölder–Ramanujan Formula -/

/-- Classical Ramanujan sum `c_D(k) = ∑_{x ∈ (ZMod D)ˣ} e(k * x / D)`. -/
noncomputable def ramanujanSum (D : ℕ) [NeZero D] (k : ℤ) : ℂ :=
  ∑ x : (ZMod D)ˣ, modPhase D k (x : ZMod D)

/-- **Exact Principal-Fiber DFT = Ramanujan Sum Identity**:
taking the discrete Fourier transform over `a ∈ (ZMod q)ˣ` of the principal-character
fiber Gauss sum `G_{q,a}(1; u, r₁)` recovers the exact Ramanujan sum `c_{r₁ q}(u + r₁ j)`. -/
theorem principalFiberGaussSum_dft_eq_ramanujanSum (q r₁ : ℕ) [NeZero q] [NeZero r₁] (u j : ℤ) :
    letI : NeZero (r₁ * q) := ⟨mul_ne_zero (NeZero.ne r₁) (NeZero.ne q)⟩
    (∑ a : (ZMod q)ˣ,
      fiberGaussSum q r₁ u a (1 : DirichletCharacter ℂ (r₁ * q)) *
        modPhase q j (a : ZMod q)) =
      ramanujanSum (r₁ * q) (u + (r₁ : ℤ) * j) := by
  have : NeZero (r₁ * q) := ⟨mul_ne_zero (NeZero.ne r₁) (NeZero.ne q)⟩
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hrR : (r₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r₁)
  have hterm : ∀ a : (ZMod q)ˣ,
      fiberGaussSum q r₁ u a (1 : DirichletCharacter ℂ (r₁ * q)) * modPhase q j (a : ZMod q) =
        ∑ x ∈ unitFiber q r₁ a, modPhase (r₁ * q) (u + (r₁ : ℤ) * j) (x : ZMod (r₁ * q)) := by
    intro a
    unfold fiberGaussSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [MulChar.one_apply x.isUnit, star_one, one_mul]
    have hxEq : ZMod.unitsMap (dvd_mul_left q r₁) x = a := (mem_filter.mp hx).2
    have hcast : (((x : ZMod (r₁ * q)).val : ℕ) : ZMod q) = (a : ZMod q) := by
      have h1 := congrArg (fun z : (ZMod q)ˣ => (z : ZMod q)) hxEq
      simpa only [ZMod.unitsMap_val, ZMod.cast_eq_val] using h1
    have hphase_a :
        modPhase q j (a : ZMod q) =
          modPhase (r₁ * q) ((r₁ : ℤ) * j) (x : ZMod (r₁ * q)) := by
      rw [← hcast, modPhase_natCast]
      unfold modPhase
      congr 2
      push_cast
      field_simp [hqR, hrR]
    rw [hphase_a]
    unfold modPhase
    have hsplit :
        ((((u + (r₁ : ℤ) * j : ℤ) : ℝ) * ((x : ZMod (r₁ * q)).val : ℝ) / ((r₁ * q : ℕ) : ℝ) : ℝ) :
          AddCircle (1 : ℝ)) =
        ((((u : ℝ) * ((x : ZMod (r₁ * q)).val : ℝ) / ((r₁ * q : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ))) +
        (((((r₁ : ℤ) * j : ℤ) : ℝ) * ((x : ZMod (r₁ * q)).val : ℝ) / ((r₁ * q : ℕ) : ℝ) : ℝ) :
          AddCircle (1 : ℝ)) := by
      rw [← AddCircle.coe_add]
      congr 1
      push_cast
      ring
    rw [hsplit]
    simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul]
  rw [Finset.sum_congr rfl fun a _ => hterm a]
  unfold ramanujanSum
  simpa [unitFiber] using
    (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (ZMod (r₁ * q))ˣ))
      (t := (Finset.univ : Finset (ZMod q)ˣ))
      (g := ZMod.unitsMap (dvd_mul_left q r₁))
      (f := fun x : (ZMod (r₁ * q))ˣ =>
        modPhase (r₁ * q) (u + (r₁ : ℤ) * j) (x : ZMod (r₁ * q)))
      (fun _ _ => mem_univ _))

/-- Immediate corollary: whenever `gcd(r₁, q) > 1` and `gcd(u, r₁) = 1`, the Ramanujan sum
`c_{r₁ q}(u + r₁ j)` vanishes identically for EVERY shift `j : ℤ`. -/
theorem ramanujanSum_eq_zero_of_not_coprime_shift (q r₁ : ℕ) [NeZero q] [NeZero r₁]
    {u : ℤ} (hcop : Nat.Coprime u.natAbs r₁) (hg : 1 < Nat.gcd r₁ q) (j : ℤ) :
    letI : NeZero (r₁ * q) := ⟨mul_ne_zero (NeZero.ne r₁) (NeZero.ne q)⟩
    ramanujanSum (r₁ * q) (u + (r₁ : ℤ) * j) = 0 := by
  have : NeZero (r₁ * q) := ⟨mul_ne_zero (NeZero.ne r₁) (NeZero.ne q)⟩
  rw [← principalFiberGaussSum_dft_eq_ramanujanSum q r₁ u j]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [fiberGaussSum_principal_eq_zero_of_not_coprime q r₁ hcop hg a, zero_mul]

/-- Scaling invariance of Ramanujan sums: for `D = g * d` and `k = g * k'`,
`φ(d) · c_{g d}(g k') = φ(g d) · c_d(k')`. -/
theorem totient_mul_ramanujanSum_mul (g d : ℕ) [NeZero g] [NeZero d] (k' : ℤ) :
    letI : NeZero (g * d) := ⟨mul_ne_zero (NeZero.ne g) (NeZero.ne d)⟩
    (d.totient : ℂ) * ramanujanSum (g * d) ((g : ℤ) * k') =
      ((g * d).totient : ℂ) * ramanujanSum d k' := by
  have : NeZero (g * d) := ⟨mul_ne_zero (NeZero.ne g) (NeZero.ne d)⟩
  have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne g)
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hfib :
      ramanujanSum (g * d) ((g : ℤ) * k') =
        ∑ y : (ZMod d)ˣ,
          ∑ x ∈ unitFiber d g y, modPhase (g * d) ((g : ℤ) * k') (x : ZMod (g * d)) := by
    unfold ramanujanSum
    simpa [unitFiber] using
      (Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (ZMod (g * d))ˣ))
        (t := (Finset.univ : Finset (ZMod d)ˣ))
        (g := ZMod.unitsMap (dvd_mul_left d g))
        (f := fun x : (ZMod (g * d))ˣ => modPhase (g * d) ((g : ℤ) * k') (x : ZMod (g * d)))
        (fun _ _ => mem_univ _)).symm
  have hconst : ∀ y : (ZMod d)ˣ,
      (∑ x ∈ unitFiber d g y, modPhase (g * d) ((g : ℤ) * k') (x : ZMod (g * d))) =
        ((unitFiber d g y).card : ℂ) * modPhase d k' (y : ZMod d) := by
    intro y
    have hpt : ∀ x ∈ unitFiber d g y,
        modPhase (g * d) ((g : ℤ) * k') (x : ZMod (g * d)) = modPhase d k' (y : ZMod d) := by
      intro x hx
      have hxEq : ZMod.unitsMap (dvd_mul_left d g) x = y := (mem_filter.mp hx).2
      have hcast : (((x : ZMod (g * d)).val : ℕ) : ZMod d) = (y : ZMod d) := by
        have h1 := congrArg (fun z : (ZMod d)ˣ => (z : ZMod d)) hxEq
        simpa only [ZMod.unitsMap_val, ZMod.cast_eq_val] using h1
      rw [← hcast, modPhase_natCast]
      unfold modPhase
      congr 2
      push_cast
      field_simp [hgR, hdR]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
  rw [hfib, Finset.sum_congr rfl fun y _ => hconst y, Finset.mul_sum]
  unfold ramanujanSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hcard : (d.totient : ℂ) * ((unitFiber d g y).card : ℂ) = ((g * d).totient : ℂ) := by
    exact_mod_cast totient_mul_unitFiber_card d g y
  calc (d.totient : ℂ) * (((unitFiber d g y).card : ℂ) * modPhase d k' (y : ZMod d))
      = ((d.totient : ℂ) * ((unitFiber d g y).card : ℂ)) * modPhase d k' (y : ZMod d) := by ring
    _ = ((g * d).totient : ℂ) * modPhase d k' (y : ZMod d) := by rw [hcard]

/-- Coprime Ramanujan sum equals the Möbius function:
for `d ≥ 1` and `Nat.Coprime k.natAbs d`, `ramanujanSum d k = (moebius d : ℂ)`. -/
theorem ramanujanSum_coprime_eq_moebius :
    ∀ d : ℕ, [NeZero d] → ∀ k : ℤ, Nat.Coprime k.natAbs d →
      ramanujanSum d k = ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hneD k hcop
    have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
    have hsum_all : (∑ x ∈ range d, modPhase d k (x : ZMod d)) = if d = 1 then 1 else 0 := by
      have hconv : ∀ x ∈ range d,
          modPhase d k (x : ZMod d) = phase ((k : ℝ) * (x : ℝ) / (d : ℝ)) := by
        intro x _
        rw [modPhase_natCast]
        unfold phase
        rw [fourier_coe_apply]
        congr 1
        push_cast
        ring
      rw [Finset.sum_congr rfl hconv, modOrthogonality_sum hd k]
      by_cases hd1 : d = 1
      · subst hd1
        simp
      · have hndvd : ¬ (d : ℤ) ∣ k := by
          intro hdv
          have hdvNat : d ∣ k.natAbs := Int.natCast_dvd.mp hdv
          have hg : d ∣ Nat.gcd k.natAbs d := Nat.dvd_gcd hdvNat dvd_rfl
          rw [hcop.gcd_eq_one] at hg
          have := Nat.le_of_dvd (by decide) hg
          omega
        simp [hd1, hndvd]
    have hpart :
        (∑ x ∈ range d, modPhase d k (x : ZMod d)) =
          ∑ t ∈ d.divisors, if ht : t = 0 then 0 else
            letI : NeZero t := ⟨ht⟩
            ramanujanSum t k := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := range d) (t := d.divisors)
        (g := fun x : ℕ => d / Nat.gcd x d)
        (f := fun x : ℕ => modPhase d k (x : ZMod d))
        (fun x _ => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right x d), by omega⟩)
      rw [← hfib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht_dvd : t ∣ d := (Nat.mem_divisors.mp ht).1
      have ht_pos : 1 ≤ t := Nat.pos_of_dvd_of_pos ht_dvd (by omega)
      have ht_ne : t ≠ 0 := by omega
      rw [dite_eq_right ht_ne]
      have : NeZero t := ⟨ht_ne⟩
      set g : ℕ := d / t
      have hg_pos : 1 ≤ g := Nat.div_pos (Nat.le_of_dvd (by omega) ht_dvd) ht_pos
      have hgt : g * t = d := Nat.div_mul_cancel ht_dvd
      have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
      have htR : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
      unfold ramanujanSum
      refine Finset.sum_bij (fun x hx =>
        letI : NeZero t := ⟨by omega⟩
        ((ZMod.isUnit_iff_coprime (x / g) t).2 (by
          have hmem := (mem_filter.mp hx).2
          have hgEq : Nat.gcd x d = g := by
            have h1 : Nat.gcd x d * t = d := by
              rw [← hmem]
              exact Nat.mul_div_cancel' (Nat.gcd_dvd_right x d)
            have h2 : Nat.gcd x d * t = g * t := h1.trans hgt.symm
            exact Nat.eq_of_mul_eq_mul_right ht_pos h2
          have hgx : g ∣ x := hgEq ▸ Nat.gcd_dvd_left x d
          have hcop' : Nat.Coprime (x / g) (d / g) := by
            have := Nat.coprime_div_gcd_div_gcd (m := x) (n := d) (by omega)
            rwa [hgEq] at this
          have hdg : d / g = t := by
            have := Nat.mul_div_cancel_left t hg_pos
            rwa [hgt] at this
          rwa [hdg] at hcop')).unit)
        (fun _ _ => mem_univ _) ?_ ?_ ?_
      · intro x₁ hx₁ x₂ hx₂ hEq
        have hm₁ := mem_filter.mp hx₁
        have hm₂ := mem_filter.mp hx₂
        have hg1 : Nat.gcd x₁ d = g := by
          have h1 : Nat.gcd x₁ d * t = g * t :=
            (hm₁.2 ▸ Nat.mul_div_cancel' (Nat.gcd_dvd_right x₁ d)).trans hgt.symm
          exact Nat.eq_of_mul_eq_mul_right ht_pos h1
        have hg2 : Nat.gcd x₂ d = g := by
          have h1 : Nat.gcd x₂ d * t = g * t :=
            (hm₂.2 ▸ Nat.mul_div_cancel' (Nat.gcd_dvd_right x₂ d)).trans hgt.symm
          exact Nat.eq_of_mul_eq_mul_right ht_pos h1
        have hgx1 : g ∣ x₁ := hg1 ▸ Nat.gcd_dvd_left x₁ d
        have hgx2 : g ∣ x₂ := hg2 ▸ Nat.gcd_dvd_left x₂ d
        have hv := congrArg (fun u : (ZMod t)ˣ => (u : ZMod t).val) hEq
        have hlt1 : x₁ / g < t := by
          have := mem_range.mp hm₁.1
          exact (Nat.div_lt_iff_lt_mul hg_pos).mpr (by rw [mul_comm, hgt]; exact this)
        have hlt2 : x₂ / g < t := by
          have := mem_range.mp hm₂.1
          exact (Nat.div_lt_iff_lt_mul hg_pos).mpr (by rw [mul_comm, hgt]; exact this)
        simp only [IsUnit.unit_spec, ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
        calc x₁ = g * (x₁ / g) := (Nat.mul_div_cancel' hgx1).symm
          _ = g * (x₂ / g) := by rw [hv]
          _ = x₂ := Nat.mul_div_cancel' hgx2
      · intro y _
        refine ⟨g * (y : ZMod t).val, ?_, ?_⟩
        · simp only [mem_filter, Finset.mem_range]
          have hylt : (y : ZMod t).val < t := ZMod.val_lt _
          have hycop : Nat.Coprime (y : ZMod t).val t := ZMod.val_coe_unit_coprime y
          have hgcd : Nat.gcd (g * (y : ZMod t).val) d = g := by
            rw [← hgt, Nat.gcd_mul_left, hycop.gcd_eq_one, mul_one]
          refine ⟨?_, ?_⟩
          · calc g * (y : ZMod t).val < g * t := Nat.mul_lt_mul_of_pos_left hylt hg_pos
              _ = d := hgt
          · rw [hgcd, ← hgt, Nat.mul_div_cancel_left t hg_pos]
        · apply Units.ext
          simp only [IsUnit.unit_spec, Nat.mul_div_cancel_left _ hg_pos, ZMod.natCast_zmod_val]
      · intro x hx
        have hm := mem_filter.mp hx
        have hgEq : Nat.gcd x d = g := by
          have h1 : Nat.gcd x d * t = g * t :=
            (hm.2 ▸ Nat.mul_div_cancel' (Nat.gcd_dvd_right x d)).trans hgt.symm
          exact Nat.eq_of_mul_eq_mul_right ht_pos h1
        have hgx : g ∣ x := hgEq ▸ Nat.gcd_dvd_left x d
        rw [modPhase_natCast]
        simp only [IsUnit.unit_spec]
        rw [modPhase_natCast]
        congr 2
        have hxEq : (x : ℝ) = (g : ℝ) * ((x / g : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hgx).symm
        have hdEq : (d : ℝ) = (g : ℝ) * (t : ℝ) := by exact_mod_cast hgt.symm
        rw [hxEq, hdEq]
        field_simp [hgR, htR]
    have hmoeb : (∑ t ∈ d.divisors, ((ArithmeticFunction.moebius t : ℤ) : ℂ)) =
        if d = 1 then 1 else 0 := by
      by_cases hd1 : d = 1
      · subst hd1
        simp
      · rw [ite_eq_right hd1]
        have h0 : (∑ t ∈ d.divisors, ArithmeticFunction.moebius t) = 0 := by
          have := @ArithmeticFunction.coe_mul_zeta_apply ℤ _ ArithmeticFunction.moebius d
          rw [ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne hd1] at this
          simpa using this.symm
        exact_mod_cast h0
    have hsplit_self : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    have hrest : ∀ t ∈ d.divisors.erase d,
        (if ht : t = 0 then 0 else
          letI : NeZero t := ⟨ht⟩
          ramanujanSum t k) = ((ArithmeticFunction.moebius t : ℤ) : ℂ) := by
      intro t ht
      have hne : t ≠ d := (mem_erase.mp ht).1
      have htd : t ∣ d := (Nat.mem_divisors.mp (mem_erase.mp ht).2).1
      have hlt : t < d := lt_of_le_of_ne (Nat.le_of_dvd (by omega) htd) hne
      have htpos : 1 ≤ t := Nat.pos_of_dvd_of_pos htd (by omega)
      have htne : t ≠ 0 := by omega
      rw [dite_eq_right htne]
      have : NeZero t := ⟨htne⟩
      exact ih t hlt k (hcop.coprime_dvd_right htd)
    have heq1 : (∑ t ∈ d.divisors, if ht : t = 0 then 0 else
          letI : NeZero t := ⟨ht⟩
          ramanujanSum t k) =
        ∑ t ∈ d.divisors, ((ArithmeticFunction.moebius t : ℤ) : ℂ) := by
      rw [← hpart, hsum_all, hmoeb]
    rw [← Finset.add_sum_erase _ _ hsplit_self, ← Finset.add_sum_erase _ _ hsplit_self] at heq1
    rw [Finset.sum_congr rfl hrest] at heq1
    have hself := add_right_cancel heq1
    have hdne : d ≠ 0 := NeZero.ne d
    rw [dite_eq_right hdne] at hself
    exact hself

private theorem ramanujanSum_congr {D₁ D₂ : ℕ} [NeZero D₁] [NeZero D₂] {k₁ k₂ : ℤ}
    (hD : D₁ = D₂) (hk : k₁ = k₂) : ramanujanSum D₁ k₁ = ramanujanSum D₂ k₂ := by
  subst hD
  subst hk
  rfl

/-- **Exact Hölder–Ramanujan Formula**:
for ALL `D ≥ 1` and ALL `k : ℤ`, putting `d = D / gcd(|k|, D)`,
`φ(d) · c_D(k) = φ(D) · μ(d)`. -/
theorem ramanujanSum_eq_moebius_mul_totient_div {D : ℕ} [NeZero D] (k : ℤ) :
    (((D / Nat.gcd k.natAbs D).totient : ℕ) : ℂ) * ramanujanSum D k =
      (D.totient : ℂ) * ((ArithmeticFunction.moebius (D / Nat.gcd k.natAbs D) : ℤ) : ℂ) := by
  have hD : 1 ≤ D := Nat.pos_of_ne_zero (NeZero.ne D)
  set g := Nat.gcd k.natAbs D
  set d := D / g
  have hgPos : 1 ≤ g := Nat.gcd_pos_of_pos_right k.natAbs (by omega)
  have hgd : g * d = D := Nat.mul_div_cancel' (Nat.gcd_dvd_right k.natAbs D)
  have hdPos : 1 ≤ d := Nat.pos_of_mul_pos_left (a := g) (by rw [hgd]; omega)
  have : NeZero g := ⟨by omega⟩
  have : NeZero d := ⟨by omega⟩
  have : NeZero (g * d) := ⟨mul_ne_zero (NeZero.ne g) (NeZero.ne d)⟩
  have hgkZ : (g : ℤ) ∣ k := Int.natCast_dvd.mpr (Nat.gcd_dvd_left k.natAbs D)
  obtain ⟨k', hk'⟩ := hgkZ
  have hk'abs : k'.natAbs = k.natAbs / g := by
    have h1 : k.natAbs = g * k'.natAbs := by
      rw [hk', Int.natAbs_mul, Int.natAbs_natCast]
    rw [h1, Nat.mul_div_cancel_left _ (by omega : 0 < g)]
  have hcop : Nat.Coprime k'.natAbs d := by
    rw [hk'abs]
    exact Nat.coprime_div_gcd_div_gcd (by omega : 0 < g)
  have hscale := totient_mul_ramanujanSum_mul g d k'
  have hEq : ramanujanSum D k = ramanujanSum (g * d) ((g : ℤ) * k') :=
    ramanujanSum_congr hgd.symm hk'
  rw [hEq, hscale, hgd, ramanujanSum_coprime_eq_moebius d k' hcop]

/-- Exact norm bound on normalized Ramanujan sums:
`‖c_D(k)‖ / φ(D) ≤ 1 / φ(D / gcd(|k|, D))` for all `D ≥ 1`, `k : ℤ`. -/
theorem ramanujanSum_norm_div_totient_le {D : ℕ} [NeZero D] (k : ℤ) :
    ‖ramanujanSum D k‖ / (D.totient : ℝ) ≤ 1 / (((D / Nat.gcd k.natAbs D).totient : ℕ) : ℝ) := by
  have hD : 1 ≤ D := Nat.pos_of_ne_zero (NeZero.ne D)
  set g := Nat.gcd k.natAbs D
  set d := D / g
  have hgPos : 1 ≤ g := Nat.gcd_pos_of_pos_right k.natAbs (by omega)
  have hgd : g * d = D := Nat.mul_div_cancel' (Nat.gcd_dvd_right k.natAbs D)
  have hdPos : 1 ≤ d := Nat.pos_of_mul_pos_left (a := g) (by rw [hgd]; omega)
  have hDphi : (0 : ℝ) < (D.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hdphi : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hnorm := congrArg norm (ramanujanSum_eq_moebius_mul_totient_div (D := D) k)
  simp only [norm_mul, Complex.norm_natCast, Complex.norm_intCast] at hnorm
  have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    have hZ : |ArithmeticFunction.moebius d| ≤ 1 := by
      by_cases hsq : Squarefree d
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow]
        simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp
    exact_mod_cast hZ
  have hle : (d.totient : ℝ) * ‖ramanujanSum D k‖ ≤ (D.totient : ℝ) * 1 := by
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left hmu hDphi.le
  rw [div_le_div_iff₀ hDphi hdphi]
  linarith

/-! ## Section 4: Master `q`-Congruence Minor-Arc Sup × `L¹` Energy Inequality -/

/-- Exact `q`-subdivision integral identity on `[0, 1]`:
`∫_0^1 (1 / q) * ∑_{j < q} h((β + j) / q) dβ = ∫_0^1 h(α) dα` for any integrable `h` on `[0, 1]`. -/
theorem integral_qShift_avg_eq {q : ℕ} (hq : 1 ≤ q) (h : ℝ → ℝ)
    (hh : IntegrableOn h (Set.uIcc (0 : ℝ) 1) volume) :
    (∫ β in (0 : ℝ)..1, (q : ℝ)⁻¹ * ∑ j ∈ range q, h ((β + (j : ℝ)) / (q : ℝ))) =
      ∫ α in (0 : ℝ)..1, h α := by
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have htermInt : ∀ j ∈ range q,
      IntervalIntegrable (fun β : ℝ => h ((β + (j : ℝ)) / (q : ℝ))) volume 0 1 := by
    intro j hj
    have hjlt : j < q := mem_range.mp hj
    have hsub : Set.uIcc ((j : ℝ) / (q : ℝ)) (((j : ℝ) + 1) / (q : ℝ)) ⊆ Set.uIcc (0 : ℝ) 1 := by
      have ha : (0 : ℝ) ≤ (j : ℝ) / (q : ℝ) := by positivity
      have hb : ((j : ℝ) + 1) / (q : ℝ) ≤ 1 := by
        rw [div_le_one hqPos]
        exact_mod_cast (by omega : j + 1 ≤ q)
      have hab : (j : ℝ) / (q : ℝ) ≤ ((j : ℝ) + 1) / (q : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hqPos.le
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Set.Icc_subset_Icc ha hb
    have hpiece : IntervalIntegrable h volume ((j : ℝ) / (q : ℝ)) (((j : ℝ) + 1) / (q : ℝ)) :=
      (hh.mono_set hsub).intervalIntegrable
    have hcomp := hpiece.comp_mul_left (c := (q : ℝ)⁻¹)
    have hshift := hcomp.comp_add_right (c := (j : ℝ))
    have hrew : (fun β : ℝ => h ((q : ℝ)⁻¹ * (β + (j : ℝ)))) =
        fun β : ℝ => h ((β + (j : ℝ)) / (q : ℝ)) := by
      ext β
      rw [div_eq_inv_mul]
    rw [← hrew]
    have hlo : (j : ℝ) / (q : ℝ) / (q : ℝ)⁻¹ - (j : ℝ) = 0 := by field_simp [hqPos.ne']; ring
    have hhi : ((j : ℝ) + 1) / (q : ℝ) / (q : ℝ)⁻¹ - (j : ℝ) = 1 := by field_simp [hqPos.ne']; ring
    simpa only [hlo, hhi] using hshift
  rw [intervalIntegral.integral_const_mul,
    integral_finset_sum_01 (range q) _ htermInt, Finset.mul_sum]
  have hpiece_eq : ∀ j ∈ range q,
      (q : ℝ)⁻¹ * (∫ β in (0 : ℝ)..1, h ((β + (j : ℝ)) / (q : ℝ))) =
        ∫ α in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), h α := by
    intro j _
    have hrew : (fun β : ℝ => h ((β + (j : ℝ)) / (q : ℝ))) =
        fun β : ℝ => h ((q : ℝ)⁻¹ * (β + (j : ℝ))) := by
      ext β
      rw [div_eq_inv_mul]
    rw [hrew, intervalIntegral.integral_comp_add_right (fun x => h ((q : ℝ)⁻¹ * x)) (j : ℝ)]
    have hdiv := intervalIntegral.integral_comp_mul_left h (a := (0 : ℝ) + (j : ℝ))
      (b := (1 : ℝ) + (j : ℝ)) (c := (q : ℝ)⁻¹) (inv_ne_zero hqPos.ne')
    have hmul : (q : ℝ)⁻¹ * (∫ x in ((0 : ℝ) + (j : ℝ))..((1 : ℝ) + (j : ℝ)), h ((q : ℝ)⁻¹ * x)) =
        ∫ u in ((q : ℝ)⁻¹ * ((0 : ℝ) + (j : ℝ)))..((q : ℝ)⁻¹ * ((1 : ℝ) + (j : ℝ))), h u := by
      have := congrArg (fun z => (q : ℝ)⁻¹ * z) hdiv
      simp only [smul_eq_mul, inv_inv] at this
      have hqne : (q : ℝ) ≠ 0 := hqPos.ne'
      calc (q : ℝ)⁻¹ * (∫ x in ((0 : ℝ) + (j : ℝ))..((1 : ℝ) + (j : ℝ)), h ((q : ℝ)⁻¹ * x))
          = (q : ℝ)⁻¹ * ((q : ℝ) *
              ∫ u in ((q : ℝ)⁻¹ * ((0 : ℝ) + (j : ℝ)))..((q : ℝ)⁻¹ * ((1 : ℝ) + (j : ℝ))), h u) :=
            this
        _ = ∫ u in ((q : ℝ)⁻¹ * ((0 : ℝ) + (j : ℝ)))..((q : ℝ)⁻¹ * ((1 : ℝ) + (j : ℝ))), h u := by
            field_simp [hqne]
    rw [hmul]
    congr 1 <;> push_cast <;> ring
  rw [Finset.sum_congr rfl hpiece_eq]
  have hadj : ∀ k : ℕ, k ≤ q →
      (∑ j ∈ range k, ∫ α in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), h α) =
        ∫ α in (0 : ℝ)..((k : ℝ) / (q : ℝ)), h α := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hsub1 : Set.uIcc (0 : ℝ) ((m : ℝ) / (q : ℝ)) ⊆ Set.uIcc (0 : ℝ) 1 := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) / (q : ℝ) := by positivity
        have hm1 : (m : ℝ) / (q : ℝ) ≤ 1 := by
          rw [div_le_one hqPos]
          exact_mod_cast (by omega : m ≤ q)
        rw [Set.uIcc_of_le hm0, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact Set.Icc_subset_Icc le_rfl hm1
      have hsub2 : Set.uIcc ((m : ℝ) / (q : ℝ)) (((m + 1 : ℕ) : ℝ) / (q : ℝ)) ⊆
          Set.uIcc (0 : ℝ) 1 := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) / (q : ℝ) := by positivity
        have hm1 : (((m + 1 : ℕ) : ℝ) / (q : ℝ)) ≤ 1 := by
          rw [div_le_one hqPos]
          exact_mod_cast hk
        have hle : (m : ℝ) / (q : ℝ) ≤ (((m + 1 : ℕ) : ℝ) / (q : ℝ)) := by
          apply div_le_div_of_nonneg_right _ hqPos.le
          exact_mod_cast (by omega : m ≤ m + 1)
        rw [Set.uIcc_of_le hle, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact Set.Icc_subset_Icc hm0 hm1
      exact intervalIntegral.integral_add_adjacent_intervals
        ((hh.mono_set hsub1).intervalIntegrable)
        ((hh.mono_set hsub2).intervalIntegrable)
  rw [hadj q le_rfl, div_self hqPos.ne']

/-- **Master `q`-Congruence Minor-Arc Sup × `L¹` Energy Inequality**:
whenever the pointwise `q`-fiber minor-arc average satisfies
`(1 / q) * ∑_{j < q} 1_{mArc}((β + j) / q) * ‖S((β + j) / q)‖^2 ≤ Msup` on `[0, 1]`,
the `L²`-squared energy of the `q`-congruence minor-arc slice of `S^2` is bounded by
`Msup * ∫_0^1 1_{mArc}(α) * ‖S(α)‖^2 dα`. -/
theorem qCongruence_minorArc_l2_le_sup_mul_l1 {q : ℕ} (hq : 1 ≤ q) (c₀ : ℕ)
    (mArc : Set ℝ) (S : ℝ → ℂ) {Msup : ℝ}
    (hIntLHS : IntervalIntegrable
      (fun β : ℝ => ‖congruenceSlice q c₀ (mArc.indicator (fun α => S α ^ 2)) β‖ ^ 2) volume 0 1)
    (hIntEnergy : IntegrableOn (mArc.indicator (fun α => ‖S α‖ ^ 2)) (Set.uIcc (0 : ℝ) 1) volume)
    (hFiberSup : ∀ β ∈ Set.Icc (0 : ℝ) 1,
      (q : ℝ)⁻¹ * ∑ j ∈ range q,
        mArc.indicator (fun α => ‖S α‖ ^ 2) ((β + (j : ℝ)) / (q : ℝ)) ≤ Msup) :
    (∫ β in (0 : ℝ)..1,
      ‖congruenceSlice q c₀ (mArc.indicator (fun α => S α ^ 2)) β‖ ^ 2) ≤
    Msup * (∫ α in (0 : ℝ)..1, mArc.indicator (fun α => ‖S α‖ ^ 2) α) := by
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let g : ℝ → ℝ := fun β =>
    (q : ℝ)⁻¹ * ∑ j ∈ range q, mArc.indicator (fun α => ‖S α‖ ^ 2) ((β + (j : ℝ)) / (q : ℝ))
  have hgInt : IntervalIntegrable g volume 0 1 := by
    have hsumInt : IntervalIntegrable
        (fun β : ℝ => ∑ j ∈ range q, mArc.indicator (fun α => ‖S α‖ ^ 2) ((β + (j : ℝ)) / (q : ℝ)))
        volume 0 1 := by
      have h0 : IntervalIntegrable
          (∑ j ∈ range q, fun β : ℝ => mArc.indicator (fun α => ‖S α‖ ^ 2) ((β + (j : ℝ)) / (q : ℝ)))
          volume 0 1 := by
        refine IntervalIntegrable.sum (range q) fun j hj => ?_
        have hjlt : j < q := mem_range.mp hj
        have hsub : Set.uIcc ((j : ℝ) / (q : ℝ)) (((j : ℝ) + 1) / (q : ℝ)) ⊆ Set.uIcc (0 : ℝ) 1 := by
          have ha : (0 : ℝ) ≤ (j : ℝ) / (q : ℝ) := by positivity
          have hb : ((j : ℝ) + 1) / (q : ℝ) ≤ 1 := by
            rw [div_le_one hqPos]
            exact_mod_cast (by omega : j + 1 ≤ q)
          have hab : (j : ℝ) / (q : ℝ) ≤ ((j : ℝ) + 1) / (q : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hqPos.le
          rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          exact Set.Icc_subset_Icc ha hb
        have hpiece := (hIntEnergy.mono_set hsub).intervalIntegrable
        have hshift := (hpiece.comp_mul_left (c := (q : ℝ)⁻¹)).comp_add_right (c := (j : ℝ))
        have hrew : (fun β : ℝ => mArc.indicator (fun α => ‖S α‖ ^ 2) ((q : ℝ)⁻¹ * (β + (j : ℝ)))) =
            fun β : ℝ => mArc.indicator (fun α => ‖S α‖ ^ 2) ((β + (j : ℝ)) / (q : ℝ)) := by
          ext β
          rw [div_eq_inv_mul]
        rw [← hrew]
        have hlo : (j : ℝ) / (q : ℝ) / (q : ℝ)⁻¹ - (j : ℝ) = 0 := by field_simp [hqPos.ne']; ring
        have hhi : ((j : ℝ) + 1) / (q : ℝ) / (q : ℝ)⁻¹ - (j : ℝ) = 1 := by field_simp [hqPos.ne']; ring
        simpa only [hlo, hhi] using hshift
      have heq : (∑ j ∈ range q, fun β : ℝ => mArc.indicator (fun α => ‖S α‖ ^ 2) ((β + (j : ℝ)) / (q : ℝ))) =
          fun β : ℝ => ∑ j ∈ range q, mArc.indicator (fun α => ‖S α‖ ^ 2) ((β + (j : ℝ)) / (q : ℝ)) := by
        ext β
        exact Finset.sum_apply β (range q) _
      rwa [heq] at h0
    exact hsumInt.const_mul (q : ℝ)⁻¹
  have hpt : ∀ β ∈ Set.Icc (0 : ℝ) 1,
      ‖congruenceSlice q c₀ (mArc.indicator (fun α => S α ^ 2)) β‖ ^ 2 ≤ Msup * g β := by
    intro β hβ
    have hle_g : ‖congruenceSlice q c₀ (mArc.indicator (fun α => S α ^ 2)) β‖ ≤ g β := by
      unfold congruenceSlice
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hqPos.le]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hqPos.le)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_phase, mul_one]
      by_cases hm : ((β + (j : ℝ)) / (q : ℝ)) ∈ mArc
      · simp [Set.indicator_of_mem hm]
      · simp [Set.indicator_of_notMem hm]
    have hg_le : g β ≤ Msup := hFiberSup β hβ
    have hnn : 0 ≤ ‖congruenceSlice q c₀ (mArc.indicator (fun α => S α ^ 2)) β‖ := norm_nonneg _
    have hgnn : 0 ≤ g β := hnn.trans hle_g
    calc ‖congruenceSlice q c₀ (mArc.indicator (fun α => S α ^ 2)) β‖ ^ 2
        ≤ g β ^ 2 := pow_le_pow_left₀ hnn hle_g 2
      _ = g β * g β := sq (g β)
      _ ≤ Msup * g β := mul_le_mul_of_nonneg_right hg_le hgnn
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    hIntLHS (hgInt.const_mul Msup) hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have havg := integral_qShift_avg_eq hq (mArc.indicator (fun α => ‖S α‖ ^ 2)) hIntEnergy
  exact hmono.trans_eq (by rw [havg])

/-! ## Section 5: Three-Regime Parameter Balance & CORE-1 Congruence-Fiber Compression -/

/-- **High-Modulus Regime (`X^(1/3) ≤ q ≤ X`) Six-Term Balance**:
setting `Q = X^(1/2) / q^(1/2)` and `W = X^(2/5) / q^(1/5)` ensures major-arc disjointness
`Q * W ≤ X` and bounds all 6 circle-method error terms simultaneously by `X^(5/2) / q^(1/2)`
(a full `q^(1/2)` saving over classical GRH `X^(5/2)`). -/
theorem qCongruence_sixTerm_balance_high {X q : ℝ} (hX : 1 ≤ X) (hq1 : 1 ≤ q)
    (hlo : X ^ (1 / 3 : ℝ) ≤ q) (hhi : q ≤ X) :
    let Q := X ^ (1 / 2 : ℝ) / q ^ (1 / 2 : ℝ)
    let W := X ^ (2 / 5 : ℝ) / q ^ (1 / 5 : ℝ)
    let B := X ^ (5 / 2 : ℝ) / q ^ (1 / 2 : ℝ)
    Q * W ≤ X ∧
    X ^ 3 / (q * Q) ≤ B ∧
    X ^ 3 * Q / (q * W ^ 2) ≤ B ∧
    Q * X ^ 2 ≤ B ∧
    Q * W ^ 3 * X ≤ B ∧
    X ^ 3 / (q * Q ^ 2) ≤ B := by
  intro Q W B
  have hXpos : 0 < X := by linarith
  have hqpos : 0 < q := by linarith
  have hQp : 0 < Q := by dsimp [Q]; positivity
  have hWp : 0 < W := by dsimp [W]; positivity
  have hXp : ∀ a : ℝ, 0 < X ^ a := fun a => Real.rpow_pos_of_pos hXpos a
  have hqp : ∀ a : ℝ, 0 < q ^ a := fun a => Real.rpow_pos_of_pos hqpos a
  have hpowX : ∀ a b : ℝ, X ^ a * X ^ b = X ^ (a + b) := fun a b => (Real.rpow_add hXpos a b).symm
  have hpowq : ∀ a b : ℝ, q ^ a * q ^ b = q ^ (a + b) := fun a b => (Real.rpow_add hqpos a b).symm
  have hX13_q : X ^ (1 / 5 : ℝ) ≤ q ^ (3 / 5 : ℝ) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hlo (by norm_num : (0 : ℝ) ≤ 3 / 5)
    rw [← Real.rpow_mul hXpos.le, show (1 / 3 : ℝ) * (3 / 5 : ℝ) = 1 / 5 by norm_num] at h1
    exact h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Q * W = X^(9/10) / q^(7/10) <= X
    have h1 : Q * W = X ^ (9 / 10 : ℝ) / q ^ (7 / 10 : ℝ) := by
      dsimp only [Q, W]
      rw [div_mul_div_comm, hpowX, hpowq]
      norm_num
    rw [h1, div_le_iff₀ (hqp _)]
    have hX9 : X ^ (9 / 10 : ℝ) ≤ X ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    have hq7 : (1 : ℝ) ≤ q ^ (7 / 10 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
    rw [Real.rpow_one] at hX9
    nlinarith
  · -- X^3 / (q * Q) = B
    dsimp only [Q, B]
    have hEq : X ^ 3 / (q * (X ^ (1 / 2 : ℝ) / q ^ (1 / 2 : ℝ))) =
        X ^ (5 / 2 : ℝ) / q ^ (1 / 2 : ℝ) := by
      have h1 : X ^ (5 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X ^ 3 := by rw [hpowX]; norm_num
      have h2 : q ^ (1 / 2 : ℝ) * q ^ (1 / 2 : ℝ) = q := by rw [hpowq]; norm_num
      field_simp [(hXp _).ne', (hqp _).ne', hqpos.ne']
      rw [sq, h2, ← h1]
      ring
    exact le_of_eq hEq
  · -- X^3 * Q / (q * W^2) = X^(27/10) / q^(11/10) <= B
    have h1 : X ^ 3 * Q / (q * W ^ 2) = X ^ (27 / 10 : ℝ) / q ^ (11 / 10 : ℝ) := by
      dsimp only [Q, W]
      rw [div_pow, ← Real.rpow_natCast (X ^ (2 / 5 : ℝ)) 2,
        ← Real.rpow_natCast (q ^ (1 / 5 : ℝ)) 2,
        ← Real.rpow_mul hXpos.le, ← Real.rpow_mul hqpos.le]
      have hX3 : X ^ (3 : ℕ) = X ^ (3 : ℝ) := (Real.rpow_natCast X 3).symm
      rw [hX3]
      norm_num
      field_simp [(hXp _).ne', (hqp _).ne', hqpos.ne']
      have hXid : X ^ 3 * X ^ (1 / 2 : ℝ) = X ^ (4 / 5 : ℝ) * X ^ (27 / 10 : ℝ) := by
        rw [← Real.rpow_natCast X 3, hpowX, hpowX]; norm_num
      have hqid : q ^ (2 / 5 : ℝ) * q ^ (11 / 10 : ℝ) = q ^ (1 / 2 : ℝ) * q := by
        calc q ^ (2 / 5 : ℝ) * q ^ (11 / 10 : ℝ)
            = q ^ ((2 / 5 : ℝ) + 11 / 10) := hpowq _ _
          _ = q ^ ((1 / 2 : ℝ) + 1) := by norm_num
          _ = q ^ (1 / 2 : ℝ) * q ^ (1 : ℝ) := (hpowq _ _).symm
          _ = q ^ (1 / 2 : ℝ) * q := by rw [Real.rpow_one]
      calc X ^ 3 * X ^ (1 / 2 : ℝ) * q ^ (2 / 5 : ℝ) * q ^ (11 / 10 : ℝ)
          = (X ^ 3 * X ^ (1 / 2 : ℝ)) * (q ^ (2 / 5 : ℝ) * q ^ (11 / 10 : ℝ)) := by ring
        _ = (X ^ (4 / 5 : ℝ) * X ^ (27 / 10 : ℝ)) * (q ^ (1 / 2 : ℝ) * q) := by rw [hXid, hqid]
        _ = q ^ (1 / 2 : ℝ) * q * X ^ (4 / 5 : ℝ) * X ^ (27 / 10 : ℝ) := by ring
    rw [h1]
    dsimp only [B]
    rw [div_le_div_iff₀ (hqp _) (hqp _)]
    have hL : X ^ (27 / 10 : ℝ) * q ^ (1 / 2 : ℝ) =
        (X ^ (5 / 2 : ℝ) * q ^ (1 / 2 : ℝ)) * X ^ (1 / 5 : ℝ) := by
      have hXid : X ^ (5 / 2 : ℝ) * X ^ (1 / 5 : ℝ) = X ^ (27 / 10 : ℝ) := by rw [hpowX]; norm_num
      rw [← hXid]; ring
    have hR : X ^ (5 / 2 : ℝ) * q ^ (11 / 10 : ℝ) =
        (X ^ (5 / 2 : ℝ) * q ^ (1 / 2 : ℝ)) * q ^ (3 / 5 : ℝ) := by
      have hqid : q ^ (1 / 2 : ℝ) * q ^ (3 / 5 : ℝ) = q ^ (11 / 10 : ℝ) := by rw [hpowq]; norm_num
      rw [← hqid]; ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hX13_q (by positivity)
  · -- Q * X^2 = B
    dsimp only [Q, B]
    have hEq : X ^ (1 / 2 : ℝ) / q ^ (1 / 2 : ℝ) * X ^ 2 = X ^ (5 / 2 : ℝ) / q ^ (1 / 2 : ℝ) := by
      rw [div_mul_eq_mul_div]
      congr 1
      have hX2 : X ^ (2 : ℕ) = X ^ (2 : ℝ) := (Real.rpow_natCast X 2).symm
      rw [hX2, hpowX]
      norm_num
    exact le_of_eq hEq
  · -- Q * W^3 * X = X^(27/10) / q^(11/10) <= B
    have h1 : Q * W ^ 3 * X = X ^ (27 / 10 : ℝ) / q ^ (11 / 10 : ℝ) := by
      dsimp only [Q, W]
      rw [div_pow, ← Real.rpow_natCast (X ^ (2 / 5 : ℝ)) 3,
        ← Real.rpow_natCast (q ^ (1 / 5 : ℝ)) 3,
        ← Real.rpow_mul hXpos.le, ← Real.rpow_mul hqpos.le,
        div_mul_div_comm, div_mul_eq_mul_div, hpowX, hpowq]
      have hXid : X ^ ((1 / 2 : ℝ) + (2 / 5 : ℝ) * (3 : ℕ)) * X = X ^ (27 / 10 : ℝ) := by
        calc X ^ ((1 / 2 : ℝ) + (2 / 5 : ℝ) * (3 : ℕ)) * X
            = X ^ ((1 / 2 : ℝ) + (2 / 5 : ℝ) * (3 : ℕ)) * X ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = X ^ (((1 / 2 : ℝ) + (2 / 5 : ℝ) * (3 : ℕ)) + 1) := hpowX _ _
          _ = X ^ (27 / 10 : ℝ) := by norm_num
      rw [hXid]
      norm_num
    rw [h1]
    dsimp only [B]
    rw [div_le_div_iff₀ (hqp _) (hqp _)]
    have hL : X ^ (27 / 10 : ℝ) * q ^ (1 / 2 : ℝ) =
        (X ^ (5 / 2 : ℝ) * q ^ (1 / 2 : ℝ)) * X ^ (1 / 5 : ℝ) := by
      have hXid : X ^ (5 / 2 : ℝ) * X ^ (1 / 5 : ℝ) = X ^ (27 / 10 : ℝ) := by rw [hpowX]; norm_num
      rw [← hXid]; ring
    have hR : X ^ (5 / 2 : ℝ) * q ^ (11 / 10 : ℝ) =
        (X ^ (5 / 2 : ℝ) * q ^ (1 / 2 : ℝ)) * q ^ (3 / 5 : ℝ) := by
      have hqid : q ^ (1 / 2 : ℝ) * q ^ (3 / 5 : ℝ) = q ^ (11 / 10 : ℝ) := by rw [hpowq]; norm_num
      rw [← hqid]; ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hX13_q (by positivity)
  · -- X^3 / (q * Q^2) = X^2 <= X^(5/2) / q^(1/2)
    have h1 : X ^ 3 / (q * Q ^ 2) = X ^ 2 := by
      dsimp only [Q]
      rw [div_pow, ← Real.rpow_natCast (X ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_natCast (q ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul hXpos.le, ← Real.rpow_mul hqpos.le]
      norm_num
      field_simp [hXpos.ne', hqpos.ne']
    rw [h1]
    dsimp only [B]
    rw [le_div_iff₀ (hqp _)]
    have hq12 : q ^ (1 / 2 : ℝ) ≤ X ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hqpos.le hhi (by norm_num)
    have hX52 : X ^ 2 * X ^ (1 / 2 : ℝ) = X ^ (5 / 2 : ℝ) := by
      have hX2 : X ^ (2 : ℕ) = X ^ (2 : ℝ) := (Real.rpow_natCast X 2).symm
      rw [hX2, hpowX]
      norm_num
    nlinarith [sq_nonneg X]

/-- **Mid-Modulus Regime (`X^(1/8) ≤ q ≤ X^(1/3)`) Six-Term Balance**:
setting `Q = W = X^(2/5) / q^(1/5)` ensures `Q * W ≤ X` and bounds all 6 error terms by
`X^(13/5) / q^(4/5) ≤ X^(5/2)` (strictly beating classical GRH `X^(5/2)` for every `q > X^(1/8)`). -/
theorem qCongruence_sixTerm_balance_mid {X q : ℝ} (hX : 1 ≤ X) (hq1 : 1 ≤ q)
    (hlo : X ^ (1 / 8 : ℝ) ≤ q) (hhi : q ≤ X ^ (1 / 3 : ℝ)) :
    let Q := X ^ (2 / 5 : ℝ) / q ^ (1 / 5 : ℝ)
    let B := X ^ (13 / 5 : ℝ) / q ^ (4 / 5 : ℝ)
    Q * Q ≤ X ∧
    B ≤ X ^ (5 / 2 : ℝ) ∧
    X ^ (5 / 2 : ℝ) / q ^ (1 / 2 : ℝ) ≤ B ∧
    X ^ 3 / (q * Q) ≤ B ∧
    Q * X ^ 2 ≤ B ∧
    Q ^ 4 * X ≤ B := by
  intro Q B
  have hXpos : 0 < X := by linarith
  have hqpos : 0 < q := by linarith
  have hXp : ∀ a : ℝ, 0 < X ^ a := fun a => Real.rpow_pos_of_pos hXpos a
  have hqp : ∀ a : ℝ, 0 < q ^ a := fun a => Real.rpow_pos_of_pos hqpos a
  have hpowX : ∀ a b : ℝ, X ^ a * X ^ b = X ^ (a + b) := fun a b => (Real.rpow_add hXpos a b).symm
  have hpowq : ∀ a b : ℝ, q ^ a * q ^ b = q ^ (a + b) := fun a b => (Real.rpow_add hqpos a b).symm
  have hq310 : q ^ (3 / 10 : ℝ) ≤ X ^ (1 / 10 : ℝ) := by
    have h1 := Real.rpow_le_rpow hqpos.le hhi (by norm_num : (0 : ℝ) ≤ 3 / 10)
    rw [← Real.rpow_mul hXpos.le, show (1 / 3 : ℝ) * (3 / 10 : ℝ) = 1 / 10 by norm_num] at h1
    exact h1
  have hq35 : q ^ (3 / 5 : ℝ) ≤ X ^ (1 / 5 : ℝ) := by
    have h1 := Real.rpow_le_rpow hqpos.le hhi (by norm_num : (0 : ℝ) ≤ 3 / 5)
    rw [← Real.rpow_mul hXpos.le, show (1 / 3 : ℝ) * (3 / 5 : ℝ) = 1 / 5 by norm_num] at h1
    exact h1
  have hX10 : X ^ (1 / 10 : ℝ) ≤ q ^ (4 / 5 : ℝ) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hlo (by norm_num : (0 : ℝ) ≤ 4 / 5)
    rw [← Real.rpow_mul hXpos.le, show (1 / 8 : ℝ) * (4 / 5 : ℝ) = 1 / 10 by norm_num] at h1
    exact h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Q * Q = X^(4/5) / q^(2/5) <= X
    have h1 : Q * Q = X ^ (4 / 5 : ℝ) / q ^ (2 / 5 : ℝ) := by
      dsimp only [Q]
      rw [div_mul_div_comm, hpowX, hpowq]
      norm_num
    rw [h1, div_le_iff₀ (hqp _)]
    have hX45 : X ^ (4 / 5 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    have hq25 : (1 : ℝ) ≤ q ^ (2 / 5 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
    rw [Real.rpow_one] at hX45
    nlinarith
  · -- B <= X^(5/2)
    dsimp only [B]
    rw [div_le_iff₀ (hqp _)]
    have hXeq : X ^ (13 / 5 : ℝ) = X ^ (5 / 2 : ℝ) * X ^ (1 / 10 : ℝ) := by
      rw [hpowX]; norm_num
    rw [hXeq]
    exact mul_le_mul_of_nonneg_left hX10 (hXp _).le
  · -- X^(5/2) / q^(1/2) <= B
    dsimp only [B]
    rw [div_le_div_iff₀ (hqp _) (hqp _)]
    have hL : X ^ (5 / 2 : ℝ) * q ^ (4 / 5 : ℝ) =
        (X ^ (5 / 2 : ℝ) * q ^ (1 / 2 : ℝ)) * q ^ (3 / 10 : ℝ) := by
      have hqid : q ^ (1 / 2 : ℝ) * q ^ (3 / 10 : ℝ) = q ^ (4 / 5 : ℝ) := by rw [hpowq]; norm_num
      rw [← hqid]; ring
    have hR : X ^ (13 / 5 : ℝ) * q ^ (1 / 2 : ℝ) =
        (X ^ (5 / 2 : ℝ) * q ^ (1 / 2 : ℝ)) * X ^ (1 / 10 : ℝ) := by
      have hXid : X ^ (5 / 2 : ℝ) * X ^ (1 / 10 : ℝ) = X ^ (13 / 5 : ℝ) := by rw [hpowX]; norm_num
      rw [← hXid]; ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hq310 (by positivity)
  · -- X^3 / (q * Q) = B
    dsimp only [Q, B]
    have hEq : X ^ 3 / (q * (X ^ (2 / 5 : ℝ) / q ^ (1 / 5 : ℝ))) =
        X ^ (13 / 5 : ℝ) / q ^ (4 / 5 : ℝ) := by
      have h1 : X ^ (13 / 5 : ℝ) * X ^ (2 / 5 : ℝ) = X ^ 3 := by rw [hpowX]; norm_num
      have h2 : q ^ (4 / 5 : ℝ) * q ^ (1 / 5 : ℝ) = q := by rw [hpowq]; norm_num
      field_simp [(hXp _).ne', (hqp _).ne', hqpos.ne']
      calc X ^ 3 * q ^ (1 / 5 : ℝ) * q ^ (4 / 5 : ℝ)
          = X ^ 3 * (q ^ (4 / 5 : ℝ) * q ^ (1 / 5 : ℝ)) := by ring
        _ = (X ^ (13 / 5 : ℝ) * X ^ (2 / 5 : ℝ)) * q := by rw [h1, h2]
        _ = q * X ^ (2 / 5 : ℝ) * X ^ (13 / 5 : ℝ) := by ring
    exact le_of_eq hEq
  · -- Q * X^2 = X^(12/5) / q^(1/5) <= B
    have h1 : Q * X ^ 2 = X ^ (12 / 5 : ℝ) / q ^ (1 / 5 : ℝ) := by
      dsimp only [Q]
      rw [div_mul_eq_mul_div]
      congr 1
      have hX2 : X ^ (2 : ℕ) = X ^ (2 : ℝ) := (Real.rpow_natCast X 2).symm
      rw [hX2, hpowX]
      norm_num
    rw [h1]
    dsimp only [B]
    rw [div_le_div_iff₀ (hqp _) (hqp _)]
    have hL : X ^ (12 / 5 : ℝ) * q ^ (4 / 5 : ℝ) =
        (X ^ (12 / 5 : ℝ) * q ^ (1 / 5 : ℝ)) * q ^ (3 / 5 : ℝ) := by
      have hqid : q ^ (1 / 5 : ℝ) * q ^ (3 / 5 : ℝ) = q ^ (4 / 5 : ℝ) := by rw [hpowq]; norm_num
      rw [← hqid]; ring
    have hR : X ^ (13 / 5 : ℝ) * q ^ (1 / 5 : ℝ) =
        (X ^ (12 / 5 : ℝ) * q ^ (1 / 5 : ℝ)) * X ^ (1 / 5 : ℝ) := by
      have hXid : X ^ (12 / 5 : ℝ) * X ^ (1 / 5 : ℝ) = X ^ (13 / 5 : ℝ) := by rw [hpowX]; norm_num
      rw [← hXid]; ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hq35 (by positivity)
  · -- Q^4 * X = B
    dsimp only [Q, B]
    have hEq : (X ^ (2 / 5 : ℝ) / q ^ (1 / 5 : ℝ)) ^ 4 * X =
        X ^ (13 / 5 : ℝ) / q ^ (4 / 5 : ℝ) := by
      rw [div_pow, ← Real.rpow_natCast (X ^ (2 / 5 : ℝ)) 4,
        ← Real.rpow_natCast (q ^ (1 / 5 : ℝ)) 4,
        ← Real.rpow_mul hXpos.le, ← Real.rpow_mul hqpos.le, div_mul_eq_mul_div]
      have hXid : X ^ ((2 / 5 : ℝ) * (4 : ℕ)) * X = X ^ (13 / 5 : ℝ) := by
        calc X ^ ((2 / 5 : ℝ) * (4 : ℕ)) * X
            = X ^ ((2 / 5 : ℝ) * (4 : ℕ)) * X ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = X ^ (((2 / 5 : ℝ) * (4 : ℕ)) + 1) := hpowX _ _
          _ = X ^ (13 / 5 : ℝ) := by norm_num
      rw [hXid]
      norm_num
    exact le_of_eq hEq

/-- **CORE-1 High-Regime Fiber-Size Compression (`L^(4/3) × L^4` Hölder)**:
from `F * N^2 ≤ (C1 * N^2)^(1/2) * (C2 * N^(5/2) / q^(1/4))^(1/2) * (Ce2 * F^2)^(1/4)`,
deduces directly `F ≤ C1 * C2 * Ce2^(1/2) * N^(1/2) / q^(1/4)`.
In particular, on a scaled AP `A_d` (`q = d^2`) at `d = N^(4/7)`, this crushes `|A_d|`
from `N^(3/7)` all the way down to `N^(3/14 + ε)`. -/
theorem core1_congruence_fiber_card_bound {F N q C1 C2 Ce2 : ℝ}
    (hF : 0 ≤ F) (hN : 0 < N) (hq : 0 < q) (hC1 : 0 < C1) (hC2 : 0 < C2) (hCe2 : 0 < Ce2)
    (hholder : F * N ^ 2 ≤
      (C1 * N ^ 2) ^ (1 / 2 : ℝ) * (C2 * N ^ (5 / 2 : ℝ) / q ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) *
        (Ce2 * F ^ 2) ^ (1 / 4 : ℝ)) :
    F ≤ C1 * C2 * Ce2 ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) / q ^ (1 / 4 : ℝ) := by
  by_cases hF0 : F = 0
  · rw [hF0]
    positivity
  have hFpos : 0 < F := lt_of_le_of_ne hF (Ne.symm hF0)
  have h4 := Real.rpow_le_rpow (by positivity) hholder (by norm_num : (0 : ℝ) ≤ 4)
  have hL : (F * N ^ 2) ^ (4 : ℝ) = F ^ 4 * N ^ 8 := by
    rw [Real.rpow_ofNat, mul_pow, ← pow_mul]
  have hR :
      ((C1 * N ^ 2) ^ (1 / 2 : ℝ) * (C2 * N ^ (5 / 2 : ℝ) / q ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) *
        (Ce2 * F ^ 2) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) =
      (C1 * C2) ^ 2 * Ce2 * N ^ 9 / q ^ (1 / 2 : ℝ) * F ^ 2 := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity)]
    norm_num
    rw [mul_pow, div_pow, mul_pow, ← pow_mul,
      ← Real.rpow_natCast (N ^ (5 / 2 : ℝ)) 2, ← Real.rpow_natCast (q ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul hN.le, ← Real.rpow_mul hq.le]
    norm_num
    ring
  rw [hL, hR] at h4
  have hF2le : F ^ 2 ≤ (C1 * C2) ^ 2 * Ce2 * N / q ^ (1 / 2 : ℝ) := by
    have hsplitL : F ^ 4 * N ^ 8 = F ^ 2 * (F ^ 2 * N ^ 8) := by ring
    have hsplitR : (C1 * C2) ^ 2 * Ce2 * N ^ 9 / q ^ (1 / 2 : ℝ) * F ^ 2 =
        ((C1 * C2) ^ 2 * Ce2 * N / q ^ (1 / 2 : ℝ)) * (F ^ 2 * N ^ 8) := by ring
    rw [hsplitL, hsplitR] at h4
    exact le_of_mul_le_mul_right h4 (by positivity)
  have hhalf := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ F ^ 2) hF2le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hLH : (F ^ 2) ^ (1 / 2 : ℝ) = F := by
    rw [← Real.rpow_natCast F 2, ← Real.rpow_mul hFpos.le]
    norm_num
  have hRH : ((C1 * C2) ^ 2 * Ce2 * N / q ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) =
      C1 * C2 * Ce2 ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) / q ^ (1 / 4 : ℝ) := by
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hN.le,
      Real.mul_rpow (by positivity) hCe2.le,
      ← Real.rpow_natCast (C1 * C2) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hq.le]
    norm_num
  rw [hLH, hRH] at hhalf
  exact hhalf

/-- **CORE-1 Mid-Regime Fiber-Size Compression (`X^(1/8) ≤ q ≤ X^(1/3)`)**:
from `F * N^2 ≤ (C1 * N^2)^(1/2) * (C2 * N^(13/5) / q^(2/5))^(1/2) * (Ce2 * F^2)^(1/4)`,
deduces `F ≤ C1 * C2 * Ce2^(1/2) * N^(3/5) / q^(2/5)`. -/
theorem core1_congruence_fiber_card_bound_mid {F N q C1 C2 Ce2 : ℝ}
    (hF : 0 ≤ F) (hN : 0 < N) (hq : 0 < q) (hC1 : 0 < C1) (hC2 : 0 < C2) (hCe2 : 0 < Ce2)
    (hholder : F * N ^ 2 ≤
      (C1 * N ^ 2) ^ (1 / 2 : ℝ) * (C2 * N ^ (13 / 5 : ℝ) / q ^ (2 / 5 : ℝ)) ^ (1 / 2 : ℝ) *
        (Ce2 * F ^ 2) ^ (1 / 4 : ℝ)) :
    F ≤ C1 * C2 * Ce2 ^ (1 / 2 : ℝ) * N ^ (3 / 5 : ℝ) / q ^ (2 / 5 : ℝ) := by
  by_cases hF0 : F = 0
  · rw [hF0]
    positivity
  have hFpos : 0 < F := lt_of_le_of_ne hF (Ne.symm hF0)
  have h4 := Real.rpow_le_rpow (by positivity) hholder (by norm_num : (0 : ℝ) ≤ 4)
  have hL : (F * N ^ 2) ^ (4 : ℝ) = F ^ 4 * N ^ 8 := by
    rw [Real.rpow_ofNat, mul_pow, ← pow_mul]
  have hR :
      ((C1 * N ^ 2) ^ (1 / 2 : ℝ) * (C2 * N ^ (13 / 5 : ℝ) / q ^ (2 / 5 : ℝ)) ^ (1 / 2 : ℝ) *
        (Ce2 * F ^ 2) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) =
      (C1 * C2) ^ 2 * Ce2 * N ^ (46 / 5 : ℝ) / q ^ (4 / 5 : ℝ) * F ^ 2 := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity)]
    norm_num
    rw [mul_pow, div_pow, mul_pow, ← pow_mul,
      ← Real.rpow_natCast (N ^ (13 / 5 : ℝ)) 2, ← Real.rpow_natCast (q ^ (2 / 5 : ℝ)) 2,
      ← Real.rpow_mul hN.le, ← Real.rpow_mul hq.le]
    norm_num
    have hN46 : N ^ 4 * N ^ (26 / 5 : ℝ) = N ^ (46 / 5 : ℝ) := by
      rw [← Real.rpow_natCast N 4, ← Real.rpow_add hN]; norm_num
    have hq45 : q ^ (4 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
    field_simp [hq45]
    rw [← hN46]
  rw [hL, hR] at h4
  have hF2le : F ^ 2 ≤ (C1 * C2) ^ 2 * Ce2 * N ^ (6 / 5 : ℝ) / q ^ (4 / 5 : ℝ) := by
    have hsplitL : F ^ 4 * N ^ 8 = F ^ 2 * (F ^ 2 * N ^ 8) := by ring
    have hsplitR : (C1 * C2) ^ 2 * Ce2 * N ^ (46 / 5 : ℝ) / q ^ (4 / 5 : ℝ) * F ^ 2 =
        ((C1 * C2) ^ 2 * Ce2 * N ^ (6 / 5 : ℝ) / q ^ (4 / 5 : ℝ)) * (F ^ 2 * N ^ 8) := by
      have hN46 : N ^ (46 / 5 : ℝ) = N ^ (6 / 5 : ℝ) * N ^ 8 := by
        rw [← Real.rpow_natCast N 8, ← Real.rpow_add hN]; norm_num
      rw [hN46]
      ring
    rw [hsplitL, hsplitR] at h4
    exact le_of_mul_le_mul_right h4 (by positivity)
  have hhalf := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ F ^ 2) hF2le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hLH : (F ^ 2) ^ (1 / 2 : ℝ) = F := by
    rw [← Real.rpow_natCast F 2, ← Real.rpow_mul hFpos.le]
    norm_num
  have hRH : ((C1 * C2) ^ 2 * Ce2 * N ^ (6 / 5 : ℝ) / q ^ (4 / 5 : ℝ)) ^ (1 / 2 : ℝ) =
      C1 * C2 * Ce2 ^ (1 / 2 : ℝ) * N ^ (3 / 5 : ℝ) / q ^ (2 / 5 : ℝ) := by
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hCe2.le,
      ← Real.rpow_natCast (C1 * C2) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hN.le, ← Real.rpow_mul hq.le]
    norm_num
  rw [hLH, hRH] at hhalf
  exact hhalf

end GoldbachCircleToolkit

end CongruenceVarianceCircleKitSection
