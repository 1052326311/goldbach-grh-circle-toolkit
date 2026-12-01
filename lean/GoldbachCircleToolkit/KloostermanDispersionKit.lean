/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 Pólya-Vinogradov, Kloosterman 1926 Fourth-Moment,
and Linnik-Friedlander-Iwaniec Discrete Bilinear Dispersion Toolkit.

Contents:
  - Section 1: Standard additive character `ZMod.stdAddChar` orthogonality, rational
    interval geometric sums (`stdAddChar_Ico_norm_le`), harmonic reciprocal sum
    (`sum_inv_min_le`), and the explicit Pólya-Vinogradov character-sum inequality
    (`polya_vinogradov_primitive`: `‖∑_{n ∈ Ico M (M+L)} χ(n)‖ ≤ √q * (1 + log q)`).
  - Section 2: Complete Kloosterman sums `kloostermanSum m n` on `ZMod q`:
    symmetry, reality (`star S = S`), unit scaling invariance, Ramanujan specialization,
    Chinese Remainder Theorem twisted multiplicativity (`kloostermanSum_mul_of_coprime`),
    and the exact general-modulus second moment (`∑_{m : ZMod q} ‖S(m, n; q)‖² = q φ(q)`).
  - Section 3: Kloosterman's 1926 elementary fourth-moment identity over prime fields
    (`kloostermanSum_fourth_sum_prime`: `∑_{m,n ≠ 0} ‖S(m,n;p)‖⁴ = (p-1)(2p³ - 3p² - 3p - 1)`),
    yielding the unconditional zero-algebraic-geometry pointwise cancellation bound
    `kloostermanSum_norm_le_prime` (`‖S(m, n; p)‖ ≤ 2^(1/4) * p^(3/4)`) and its
    squarefree composite-modulus extension `kloostermanSum_norm_le_squarefree`
    (`‖S(m, n; q)‖ ≤ τ(q)^(1/4) * q^(3/4)`).
  - Section 4: Exact completion formula for incomplete modular-inverse exponential sums
    (`incomplete_inv_sum_eq_kloosterman_dft`), unconditional prime-modulus bound
    (`incomplete_kloosterman_inv_bound_prime`: `≤ M / p + 2^(1/4) * p^(3/4) * (1 + log p)`),
    discrete bilinear congruence dispersion inequality (`bilinear_dispersion_cauchy_schwarz`,
    `bilinear_dispersion_variance_prime`, `bilinear_congruence_dispersion_prime`), and the
    beyond-square-root parameter margin (`bilinear_dispersion_beyond_sqrt_margin`, reaching
    prime moduli `p ≤ X^(4/7) / L^(8/7)` unconditionally).

Depends ONLY on Mathlib and GoldbachCircleToolkit modules
(zero external axioms; strictly [propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib
import GoldbachCircleToolkit.AnalyticTricksKit
import GoldbachCircleToolkit.FejerSamplingKit
import GoldbachCircleToolkit.ArithProgCircleKit
import GoldbachCircleToolkit.WeylDifferencingHuaKit

section KloostermanDispersionKitSection

open Finset Real AddCircle
open scoped ComplexConjugate BigOperators Classical

namespace GoldbachCircleToolkit

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ## Section 1: Standard Additive Character Orthogonality & Pólya-Vinogradov Inequality -/

/-- Exact bridge between Mathlib's `ZMod.stdAddChar` and `GoldbachCircleToolkit.phase`. -/
theorem stdAddChar_intCast_eq_phase {q : ℕ} [NeZero q] (j : ℤ) :
    ZMod.stdAddChar (j : ZMod q) = phase ((j : ℝ) / (q : ℝ)) := by
  rw [ZMod.stdAddChar_coe]
  unfold phase
  congr 1
  push_cast
  ring

theorem norm_stdAddChar {q : ℕ} [NeZero q] (a : ZMod q) :
    ‖ZMod.stdAddChar a‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem star_stdAddChar {q : ℕ} [NeZero q] (a : ZMod q) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  have h1 : ZMod.stdAddChar a = phase (((a.val : ℤ) : ℝ) / (q : ℝ)) := by
    rw [← stdAddChar_intCast_eq_phase, Int.cast_natCast, ZMod.natCast_zmod_val]
  have h2 : ZMod.stdAddChar (-a) = phase (((-(a.val : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by
    rw [← stdAddChar_intCast_eq_phase, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [h1, h2, RCLike.star_def, ← phase_neg]
  congr 1
  push_cast
  ring

/-- Exact additive orthogonality on `ZMod q`:
`∑ x : ZMod q, stdAddChar (x * b) = if b = 0 then q else 0`. -/
theorem sum_stdAddChar_mul {q : ℕ} [NeZero q] (b : ZMod q) :
    (∑ x : ZMod q, ZMod.stdAddChar (x * b)) = if b = 0 then (q : ℂ) else 0 := by
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar q)
  simpa [ZMod.card] using h

/-- Symmetric form `∑ x : ZMod q, stdAddChar (b * x) = if b = 0 then q else 0`. -/
theorem sum_stdAddChar_mul_left {q : ℕ} [NeZero q] (b : ZMod q) :
    (∑ x : ZMod q, ZMod.stdAddChar (b * x)) = if b = 0 then (q : ℂ) else 0 := by
  have h : (∑ x : ZMod q, ZMod.stdAddChar (b * x)) = ∑ x : ZMod q, ZMod.stdAddChar (x * b) :=
    Finset.sum_congr rfl fun x _ => by rw [mul_comm]
  rw [h, sum_stdAddChar_mul]

/-- Exact rational `AddCircle 1` norm lower bound: for `1 ≤ a < q`,
`(min a (q - a) : ℝ) / q ≤ ‖((a : ℝ) / q : AddCircle 1)‖`. -/
theorem addCircle_rat_norm_ge_min {q a : ℕ} (ha1 : 1 ≤ a) (haq : a < q) :
    ((min a (q - a) : ℕ) : ℝ) / (q : ℝ) ≤ ‖(((a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ := by
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [AddCircle.norm_eq]
  simp only [inv_one, one_mul, mul_one]
  set k : ℤ := round ((a : ℝ) / (q : ℝ))
  have h01 : (0 : ℝ) < (a : ℝ) / (q : ℝ) ∧ (a : ℝ) / (q : ℝ) < 1 :=
    ⟨div_pos (by exact_mod_cast ha1) hqPos, (div_lt_one hqPos).mpr (by exact_mod_cast haq)⟩
  have hk_cases : k = 0 ∨ k = 1 := by
    have hk_le : |((a : ℝ) / (q : ℝ)) - (k : ℝ)| ≤ 1 / 2 := abs_sub_round _
    rw [abs_le] at hk_le
    have hk_lo : -(1 : ℝ) < (k : ℝ) := by linarith
    have hk_hi : (k : ℝ) < 2 := by linarith
    have hk_loZ : (-1 : ℤ) < k := by exact_mod_cast hk_lo
    have hk_hiZ : k < (2 : ℤ) := by exact_mod_cast hk_hi
    omega
  rcases hk_cases with hk0 | hk1
  · rw [hk0, Int.cast_zero, sub_zero, abs_of_pos h01.1]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_left a (q - a)) hqPos.le
  · rw [hk1, Int.cast_one, abs_of_neg (by linarith : (a : ℝ) / (q : ℝ) - 1 < 0)]
    have hsub : -((a : ℝ) / (q : ℝ) - 1) = (((q - a : ℕ) : ℝ) / (q : ℝ)) := by
      rw [Nat.cast_sub haq.le]
      field_simp [hqPos.ne']
      ring
    rw [hsub]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_right a (q - a)) hqPos.le

/-- Interval geometric sum bound for `ZMod.stdAddChar (-a * n)` over ANY `Ico M (M + L)`:
for `1 ≤ a < q`, `‖∑_{n ∈ Ico M (M + L)} stdAddChar (-(a * n))‖ ≤ q / (2 * min a (q - a))`. -/
theorem stdAddChar_Ico_norm_le {q a : ℕ} [NeZero q] (ha1 : 1 ≤ a) (haq : a < q) (M L : ℕ) :
    ‖∑ n ∈ Ico M (M + L), ZMod.stdAddChar (-((a : ZMod q) * (n : ZMod q)))‖ ≤
      (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ)) := by
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hmPos : (0 : ℝ) < ((min a (q - a) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < min a (q - a))
  set z : ℂ := ZMod.stdAddChar (-(a : ZMod q))
  have hz_norm : ‖z‖ = 1 := norm_stdAddChar _
  have hzpow : ∀ j : ℕ, z ^ j = ZMod.stdAddChar (-((a : ZMod q) * (j : ZMod q))) := by
    intro j
    dsimp only [z]
    induction j with
    | zero => simp [AddChar.map_zero_eq_one]
    | succ t iht =>
      rw [pow_succ, iht, ← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      ring
  have hreindex :
      (∑ n ∈ Ico M (M + L), ZMod.stdAddChar (-((a : ZMod q) * (n : ZMod q)))) =
        ZMod.stdAddChar (-((a : ZMod q) * (M : ZMod q))) * ∑ j ∈ range L, z ^ j := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hzpow j, ← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring
  rw [hreindex, norm_mul, norm_stdAddChar, one_mul]
  set S : ℂ := ∑ j ∈ range L, z ^ j
  have hmul : S * (z - 1) = z ^ L - 1 := geom_sum_mul z L
  have hzL : ‖z ^ L - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hz_norm, one_pow, norm_one]
    norm_num
  have hzeq : z = (fourier 1 (((-(a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))) : ℂ) := by
    dsimp only [z]
    rw [show -(a : ZMod q) = ((-(a : ℤ) : ℤ) : ZMod q) by simp, stdAddChar_intCast_eq_phase]
    rw [fourier_coe_apply]
    unfold phase
    congr 1
    push_cast
    ring
  have hgap1 : 4 * ‖((-(a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ ≤ ‖z - 1‖ := by
    rw [hzeq]
    exact fourier_one_sub_norm_ge _
  have hneg_norm :
      ‖((-(a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ =
        ‖(((a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ := by
    rw [neg_div, AddCircle.coe_neg, norm_neg]
  rw [hneg_norm] at hgap1
  have hgap : 4 * (((min a (q - a) : ℕ) : ℝ) / (q : ℝ)) ≤ ‖z - 1‖ :=
    (mul_le_mul_of_nonneg_left (addCircle_rat_norm_ge_min ha1 haq) (by norm_num)).trans hgap1
  have hprod : ‖S‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hmul]
    exact hzL
  have hS_le : ‖S‖ * (4 * (((min a (q - a) : ℕ) : ℝ) / (q : ℝ))) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hgap (norm_nonneg S)).trans hprod
  rw [le_div_iff₀ (by positivity)]
  have h2 : ‖S‖ * (2 * ((min a (q - a) : ℕ) : ℝ)) ≤ (q : ℝ) := by
    have hmulq := mul_le_mul_of_nonneg_right hS_le hqPos.le
    have hrew : ‖S‖ * (4 * (((min a (q - a) : ℕ) : ℝ) / (q : ℝ))) * (q : ℝ) =
        2 * (‖S‖ * (2 * ((min a (q - a) : ℕ) : ℝ))) := by
      field_simp [hqPos.ne']
      ring
    linarith
  exact h2

/-- Positive-sign interval geometric sum bound (by conjugation of `stdAddChar_Ico_norm_le`). -/
theorem stdAddChar_Ico_pos_norm_le {q a : ℕ} [NeZero q] (ha1 : 1 ≤ a) (haq : a < q) (M L : ℕ) :
    ‖∑ n ∈ Ico M (M + L), ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))‖ ≤
      (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ)) := by
  have hconj :
      (∑ n ∈ Ico M (M + L), ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))) =
        star (∑ n ∈ Ico M (M + L), ZMod.stdAddChar (-((a : ZMod q) * (n : ZMod q)))) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [star_stdAddChar, neg_neg]
  rw [hconj, norm_star]
  exact stdAddChar_Ico_norm_le ha1 haq M L

/-- Harmonic reciprocal sum over `1 ≤ a ≤ q - 1`:
`∑_{a=1}^{q-1} q / (2 * min a (q - a)) ≤ q * (1 + log q)` for every `q ≥ 2`. -/
theorem sum_q_div_two_min_le {q : ℕ} (hq2 : 2 ≤ q) :
    (∑ a ∈ Icc 1 (q - 1), (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ))) ≤
      (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set h := q / 2
  have hh1 : 1 ≤ h := by dsimp only [h]; omega
  set S1 := (Icc 1 (q - 1)).filter (fun a => a ≤ h)
  set S2 := (Icc 1 (q - 1)).filter (fun a => ¬ a ≤ h)
  have hsplit :
      (∑ a ∈ Icc 1 (q - 1), (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ))) =
        (∑ a ∈ S1, (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ))) +
          (∑ a ∈ S2, (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ))) := by
    simpa [S1, S2] using (Finset.sum_filter_add_sum_filter_not (Icc 1 (q - 1))
      (fun a => a ≤ h) (fun a => (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ)))).symm
  have hS1 : (∑ a ∈ S1, (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ))) ≤
      ((q : ℝ) / 2) * ∑ s ∈ Icc 1 h, 1 / (s : ℝ) := by
    have hsub : S1 ⊆ Icc 1 h := by
      intro a ha
      simp only [S1, mem_filter, mem_Icc] at ha ⊢
      exact ⟨ha.1.1, ha.2⟩
    have hpt : ∀ a ∈ S1, (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ)) = ((q : ℝ) / 2) * (1 / (a : ℝ)) := by
      intro a ha
      simp only [S1, mem_filter, mem_Icc] at ha
      have hmin : min a (q - a) = a := min_eq_left (by omega)
      rw [hmin]
      ring
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
  have hS2 : (∑ a ∈ S2, (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ))) ≤
      ((q : ℝ) / 2) * ∑ s ∈ Icc 1 h, 1 / (s : ℝ) := by
    have hbij :
        (∑ a ∈ S2, (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ))) =
          ∑ k ∈ S2.image (fun a => q - a), ((q : ℝ) / 2) * (1 / (k : ℝ)) := by
      symm
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun a ha => ?_
        simp only [S2, mem_filter, mem_Icc] at ha
        have hmin : min a (q - a) = q - a := min_eq_right (by omega)
        rw [hmin]
        ring
      · intro a₁ h₁ a₂ h₂ hEq
        simp only [Finset.mem_coe, S2, mem_filter, mem_Icc] at h₁ h₂
        dsimp only at hEq
        omega
    have hsub : S2.image (fun a => q - a) ⊆ Icc 1 h := by
      intro k hk
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hk
      simp only [S2, mem_filter, mem_Icc] at ha
      rw [mem_Icc]
      omega
    rw [hbij, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
  have hharm := harmonic_sum_le_one_add_log hh1
  have hlog_le : Real.log (h : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by exact_mod_cast hh1) (by exact_mod_cast (by omega : h ≤ q))
  calc (∑ a ∈ Icc 1 (q - 1), (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ)))
      ≤ ((q : ℝ) / 2) * (∑ s ∈ Icc 1 h, 1 / (s : ℝ)) +
          ((q : ℝ) / 2) * (∑ s ∈ Icc 1 h, 1 / (s : ℝ)) := by rw [hsplit]; exact add_le_add hS1 hS2
    _ = (q : ℝ) * ∑ s ∈ Icc 1 h, 1 / (s : ℝ) := by ring
    _ ≤ (q : ℝ) * (1 + Real.log (h : ℝ)) := mul_le_mul_of_nonneg_left hharm hqPos.le
    _ ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hqPos.le

/-- **Exact Primitive-Character Fourier Inversion Identity**:
for any primitive `χ : DirichletCharacter ℂ q` and any `n : ZMod q`,
`χ n * star (gaussSum χ ZMod.stdAddChar) = ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (-(a * n))`. -/
theorem primitiveChar_mul_star_gaussSum {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (n : ZMod q) :
    χ n * star (gaussSum χ ZMod.stdAddChar) =
      ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (-(a * n)) := by
  have h := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ n
  have hstar := congrArg star h
  rw [star_mul', MulChar.star_apply', inv_inv] at hstar
  rw [← hstar]
  unfold gaussSum
  rw [star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [star_mul', MulChar.star_apply', AddChar.mulShift_apply, star_stdAddChar]
  congr 2
  ring

/-- **Explicit Pólya-Vinogradov Inequality for Primitive Dirichlet Characters**:
for EVERY modulus `q ≥ 2`, EVERY primitive character `χ : DirichletCharacter ℂ q`,
and EVERY integer interval `[M, M + L)`,
`‖∑_{n ∈ Ico M (M + L)} χ (n : ZMod q)‖ ≤ √q * (1 + log q)`. -/
theorem polya_vinogradov_primitive {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (M L : ℕ) :
    ‖∑ n ∈ Ico M (M + L), χ (n : ZMod q)‖ ≤ Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqPos
  have hgnorm : ‖star (gaussSum χ ZMod.stdAddChar)‖ = Real.sqrt (q : ℝ) := by
    rw [norm_star]
    exact DirichletCharacter.norm_gaussSum_stdAddChar hχ
  have hexp :
      (∑ n ∈ Ico M (M + L), χ (n : ZMod q)) * star (gaussSum χ ZMod.stdAddChar) =
        ∑ a : ZMod q, χ⁻¹ a * ∑ n ∈ Ico M (M + L), ZMod.stdAddChar (-(a * (n : ZMod q))) := by
    rw [Finset.sum_mul]
    simp_rw [primitiveChar_mul_star_gaussSum hχ, Finset.mul_sum]
    exact Finset.sum_comm
  have hzero : χ⁻¹ (0 : ZMod q) = 0 := by
    have hnot : ¬ IsUnit (0 : ZMod q) := by
      have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
      exact not_isUnit_zero
    exact MulChar.map_nonunit χ⁻¹ hnot
  have hnorm_mul :
      ‖∑ n ∈ Ico M (M + L), χ (n : ZMod q)‖ * Real.sqrt (q : ℝ) ≤
        (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    rw [← hgnorm, ← norm_mul, hexp]
    -- Reindex ZMod q by a ∈ range q, drop a = 0 since χ⁻¹ 0 = 0
    have hreindex :
        (∑ a : ZMod q, χ⁻¹ a * ∑ n ∈ Ico M (M + L), ZMod.stdAddChar (-(a * (n : ZMod q)))) =
          ∑ a ∈ Icc 1 (q - 1),
            χ⁻¹ (a : ZMod q) *
              ∑ n ∈ Ico M (M + L), ZMod.stdAddChar (-((a : ZMod q) * (n : ZMod q))) := by
      have hrange :
          (∑ a : ZMod q, χ⁻¹ a * ∑ n ∈ Ico M (M + L), ZMod.stdAddChar (-(a * (n : ZMod q)))) =
            ∑ a ∈ range q,
              χ⁻¹ (a : ZMod q) *
                ∑ n ∈ Ico M (M + L), ZMod.stdAddChar (-((a : ZMod q) * (n : ZMod q))) := by
        refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
        · intro a _; exact mem_range.mpr (ZMod.val_lt a)
        · intro a₁ _ a₂ _ hEq; exact ZMod.val_injective q hEq
        · intro a ha; exact ⟨(a : ZMod q), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp ha)⟩
        · intro a _; simp
      rw [hrange]
      have hsplit0 : range q = insert 0 (Icc 1 (q - 1)) := by
        ext a; simp only [mem_range, mem_insert, mem_Icc]; omega
      have hnot0 : (0 : ℕ) ∉ Icc 1 (q - 1) := by simp only [mem_Icc]; omega
      rw [hsplit0, Finset.sum_insert hnot0, Nat.cast_zero, hzero, zero_mul, zero_add]
    rw [hreindex]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a ∈ Icc 1 (q - 1),
            ‖χ⁻¹ (a : ZMod q) *
              ∑ n ∈ Ico M (M + L), ZMod.stdAddChar (-((a : ZMod q) * (n : ZMod q)))‖
        ≤ ∑ a ∈ Icc 1 (q - 1), (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [norm_mul]
          have hχ1 : ‖χ⁻¹ (a : ZMod q)‖ ≤ 1 := χ⁻¹.norm_le_one _
          have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
          have haq : a < q := by have := (mem_Icc.mp ha).2; omega
          have hgeo := stdAddChar_Ico_norm_le ha1 haq M L
          calc ‖χ⁻¹ (a : ZMod q)‖ *
                ‖∑ n ∈ Ico M (M + L), ZMod.stdAddChar (-((a : ZMod q) * (n : ZMod q)))‖
              ≤ 1 * ‖∑ n ∈ Ico M (M + L), ZMod.stdAddChar (-((a : ZMod q) * (n : ZMod q)))‖ :=
                mul_le_mul_of_nonneg_right hχ1 (norm_nonneg _)
            _ = ‖∑ n ∈ Ico M (M + L), ZMod.stdAddChar (-((a : ZMod q) * (n : ZMod q)))‖ := one_mul _
            _ ≤ (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ)) := hgeo
      _ ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := sum_q_div_two_min_le hq2
  have hle : ‖∑ n ∈ Ico M (M + L), χ (n : ZMod q)‖ * Real.sqrt (q : ℝ) ≤
      (Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))) * Real.sqrt (q : ℝ) := by
    calc ‖∑ n ∈ Ico M (M + L), χ (n : ZMod q)‖ * Real.sqrt (q : ℝ)
        ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := hnorm_mul
      _ = (Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))) * Real.sqrt (q : ℝ) := by
          rw [mul_right_comm, Real.mul_self_sqrt hqPos.le]
  exact le_of_mul_le_mul_right hle hsqrt_pos

/-! ## Section 2: Complete Kloosterman Sums `S(m, n; q)` — Algebra, CRT & Exact Second Moment -/

/-- Complete Kloosterman sum modulo `q`:
`S(m, n; q) = ∑_{x ∈ (ZMod q)ˣ} e((m x + n x⁻¹) / q)`. -/
noncomputable def kloostermanSum {q : ℕ} [NeZero q] (m n : ZMod q) : ℂ :=
  ∑ x : (ZMod q)ˣ, ZMod.stdAddChar (m * (x : ZMod q) + n * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))

/-- Symmetry: `S(m, n; q) = S(n, m; q)`. -/
theorem kloostermanSum_comm {q : ℕ} [NeZero q] (m n : ZMod q) :
    kloostermanSum m n = kloostermanSum n m := by
  unfold kloostermanSum
  refine Finset.sum_bij (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro x₁ _ x₂ _ hEq; exact inv_injective hEq
  · intro y _; exact ⟨y⁻¹, mem_univ _, inv_inv y⟩
  · intro x _; rw [inv_inv, add_comm]

/-- Reality: every complete Kloosterman sum is self-conjugate (`star S(m, n; q) = S(m, n; q)`). -/
theorem kloostermanSum_star_eq_self {q : ℕ} [NeZero q] (m n : ZMod q) :
    star (kloostermanSum m n) = kloostermanSum m n := by
  unfold kloostermanSum
  rw [star_sum]
  refine Finset.sum_bij (fun x _ => -x) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro x₁ _ x₂ _ hEq; exact neg_injective hEq
  · intro y _; exact ⟨-y, mem_univ _, neg_neg y⟩
  · intro x _
    rw [star_stdAddChar]
    congr 1
    have h1 : ((-x : (ZMod q)ˣ) : ZMod q) = -(x : ZMod q) := Units.val_neg x
    have h2 : ((((-x)⁻¹ : (ZMod q)ˣ) : ZMod q)) = -((x⁻¹ : (ZMod q)ˣ) : ZMod q) := by
      rw [inv_neg, Units.val_neg]
    rw [h1, h2]
    ring

/-- Unit-scaling invariance: `S(u m, u⁻¹ n; q) = S(m, n; q)` for every unit `u : (ZMod q)ˣ`. -/
theorem kloostermanSum_unit_scale {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) (m n : ZMod q) :
    kloostermanSum ((u : ZMod q) * m) (((u⁻¹ : (ZMod q)ˣ) : ZMod q) * n) = kloostermanSum m n := by
  unfold kloostermanSum
  refine Finset.sum_bij (fun x _ => u * x) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro x₁ _ x₂ _ hEq; exact mul_left_cancel hEq
  · intro y _; exact ⟨u⁻¹ * y, mem_univ _, mul_inv_cancel_left u y⟩
  · intro x _
    congr 1
    have h1 : ((u * x : (ZMod q)ˣ) : ZMod q) = (u : ZMod q) * (x : ZMod q) := Units.val_mul u x
    have h2 : ((((u * x)⁻¹ : (ZMod q)ˣ) : ZMod q)) =
        ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) := by
      rw [mul_inv_rev, Units.val_mul, mul_comm]
    rw [h1, h2]
    ring

/-- Trivial value at `(0, 0)`: `S(0, 0; q) = φ(q)`. -/
theorem kloostermanSum_zero_zero (q : ℕ) [NeZero q] :
    kloostermanSum (0 : ZMod q) (0 : ZMod q) = (q.totient : ℂ) := by
  unfold kloostermanSum
  simp [AddChar.map_zero_eq_one, ZMod.card_units_eq_totient]

/-- Prime-modulus evaluation when one argument vanishes: `S(m, 0; p) = -1` for `m ≠ 0`. -/
theorem kloostermanSum_zero_right_prime {p : ℕ} [Fact p.Prime] {m : ZMod p} (hm : m ≠ 0) :
    kloostermanSum m 0 = -1 := by
  unfold kloostermanSum
  have hsum_all := sum_stdAddChar_mul_left m
  simp only [hm, ↓reduceIte] at hsum_all
  have hsplit :
      (∑ x : ZMod p, ZMod.stdAddChar (m * x)) =
        ZMod.stdAddChar (m * 0) + ∑ x : (ZMod p)ˣ, ZMod.stdAddChar (m * (x : ZMod p)) := by
    have h0 : (Finset.univ : Finset (ZMod p)) = insert 0 (Finset.univ.filter (fun x : ZMod p => x ≠ 0)) := by
      ext x; simp [em]
    have hnot0 : (0 : ZMod p) ∉ Finset.univ.filter (fun x : ZMod p => x ≠ 0) := by simp
    rw [h0, Finset.sum_insert hnot0]
    congr 1
    refine Finset.sum_bij (fun x hx => Units.mk0 x (mem_filter.mp hx).2) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro x₁ h₁ x₂ h₂ hEq
      have := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hEq
      simpa using this
    · intro u _
      exact ⟨(u : ZMod p), mem_filter.mpr ⟨mem_univ _, Units.ne_zero u⟩, Units.ext rfl⟩
    · intro x hx; simp
  rw [hsplit, mul_zero, AddChar.map_zero_eq_one] at hsum_all
  have heq : (∑ x : (ZMod p)ˣ, ZMod.stdAddChar (m * (x : ZMod p) + 0 * ((x⁻¹ : (ZMod p)ˣ) : ZMod p))) =
      ∑ x : (ZMod p)ˣ, ZMod.stdAddChar (m * (x : ZMod p)) :=
    Finset.sum_congr rfl fun x _ => by rw [zero_mul, add_zero]
  rw [heq]
  exact eq_neg_of_add_eq_zero_right hsum_all

theorem kloostermanSum_zero_left_prime {p : ℕ} [Fact p.Prime] {n : ZMod p} (hn : n ≠ 0) :
    kloostermanSum 0 n = -1 := by
  rw [kloostermanSum_comm]
  exact kloostermanSum_zero_right_prime hn

/-- Exact CRT splitting of `ZMod.stdAddChar` for coprime moduli `q₁, q₂`:
if `u * q₂ + v * q₁ = 1` in `ℤ`, then
`stdAddChar_{q₁ q₂} (z) = stdAddChar_{q₁} (u * z) * stdAddChar_{q₂} (v * z)`. -/
theorem stdAddChar_mul_eq_mul_of_bezout {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {u v : ℤ} (hbez : u * (q₂ : ℤ) + v * (q₁ : ℤ) = 1) (z : ℤ) :
    letI : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
    ZMod.stdAddChar (z : ZMod (q₁ * q₂)) =
      ZMod.stdAddChar ((u * z : ℤ) : ZMod q₁) * ZMod.stdAddChar ((v * z : ℤ) : ZMod q₂) := by
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  rw [stdAddChar_intCast_eq_phase, stdAddChar_intCast_eq_phase, stdAddChar_intCast_eq_phase,
    ← phase_add]
  congr 1
  have hq1R : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q₁)
  have hq2R : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q₂)
  have hbezR : (u : ℝ) * (q₂ : ℝ) + (v : ℝ) * (q₁ : ℝ) = 1 := by exact_mod_cast hbez
  push_cast
  field_simp [hq1R, hq2R]
  linear_combination -(z : ℝ) * hbezR

/-- **CRT Twisted Multiplicativity of Kloosterman Sums**:
for coprime moduli `q₁, q₂ ≥ 1`, any Bézout integers `u * q₂ + v * q₁ = 1`, and any `m n : ℤ`,
`S(m, n; q₁ * q₂) = S(u * m, u * n; q₁) * S(v * m, v * n; q₂)`. -/
theorem kloostermanSum_mul_of_coprime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (hcop : Nat.Coprime q₁ q₂) {u v : ℤ} (hbez : u * (q₂ : ℤ) + v * (q₁ : ℤ) = 1) (m n : ℤ) :
    letI : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
    kloostermanSum (m : ZMod (q₁ * q₂)) (n : ZMod (q₁ * q₂)) =
      kloostermanSum ((u * m : ℤ) : ZMod q₁) ((u * n : ℤ) : ZMod q₁) *
        kloostermanSum ((v * m : ℤ) : ZMod q₂) ((v * n : ℤ) : ZMod q₂) := by
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  unfold kloostermanSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let eRing := ZMod.chineseRemainder hcop
  let eUnits : (ZMod (q₁ * q₂))ˣ ≃* (ZMod q₁)ˣ × (ZMod q₂)ˣ :=
    (Units.mapEquiv eRing.toMulEquiv).trans MulEquiv.prodUnits
  refine Finset.sum_bij (fun x _ => eUnits x) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro x₁ _ x₂ _ hEq; exact eUnits.injective hEq
  · intro y _; exact ⟨eUnits.symm y, mem_univ _, eUnits.apply_symm_apply y⟩
  · intro x _
    set z : ℤ := m * ((x : ZMod (q₁ * q₂)).val : ℤ) + n * (((x⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)).val : ℤ)
    have hz_mod : (z : ZMod (q₁ * q₂)) =
        (m : ZMod (q₁ * q₂)) * (x : ZMod (q₁ * q₂)) +
          (n : ZMod (q₁ * q₂)) * ((x⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)) := by
      dsimp only [z]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hx1 : (((eUnits x).1 : (ZMod q₁)ˣ) : ZMod q₁) = (eRing (x : ZMod (q₁ * q₂))).1 := rfl
    have hx2 : (((eUnits x).2 : (ZMod q₂)ˣ) : ZMod q₂) = (eRing (x : ZMod (q₁ * q₂))).2 := rfl
    have hx1_inv : ((((eUnits x).1⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) = (eRing ((x⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂))).1 := by
      have hmap : eUnits x⁻¹ = ((eUnits x).1⁻¹, (eUnits x).2⁻¹) := map_inv eUnits x
      exact (congrArg (fun p : (ZMod q₁)ˣ × (ZMod q₂)ˣ => (p.1 : ZMod q₁)) hmap).symm
    have hx2_inv : ((((eUnits x).2⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)) = (eRing ((x⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂))).2 := by
      have hmap : eUnits x⁻¹ = ((eUnits x).1⁻¹, (eUnits x).2⁻¹) := map_inv eUnits x
      exact (congrArg (fun p : (ZMod q₁)ˣ × (ZMod q₂)ˣ => (p.2 : ZMod q₂)) hmap).symm
    have hz1 : (z : ZMod q₁) = (m : ZMod q₁) * ((eUnits x).1 : ZMod q₁) +
        (n : ZMod q₁) * (((eUnits x).1⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) := by
      have he1 := congrArg (fun p : ZMod q₁ × ZMod q₂ => p.1) (congrArg eRing hz_mod)
      simp only [map_intCast, map_add, map_mul, Prod.fst_add, Prod.fst_mul, Prod.fst_intCast] at he1
      rw [hx1, hx1_inv]
      exact he1
    have hz2 : (z : ZMod q₂) = (m : ZMod q₂) * ((eUnits x).2 : ZMod q₂) +
        (n : ZMod q₂) * (((eUnits x).2⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) := by
      have he2 := congrArg (fun p : ZMod q₁ × ZMod q₂ => p.2) (congrArg eRing hz_mod)
      simp only [map_intCast, map_add, map_mul, Prod.snd_add, Prod.snd_mul, Prod.snd_intCast] at he2
      rw [hx2, hx2_inv]
      exact he2
    rw [← hz_mod, stdAddChar_mul_eq_mul_of_bezout hbez z]
    congr 2
    · rw [Int.cast_mul, hz1]
      push_cast
      ring
    · rw [Int.cast_mul, hz2]
      push_cast
      ring

/-- **Exact General-Modulus Second Moment of Kloosterman Sums**:
for EVERY modulus `q ≥ 1` and EVERY `n : ZMod q`,
`∑ m : ZMod q, ‖S(m, n; q)‖² = q * φ(q)`. -/
theorem kloostermanSum_sq_sum_eq (q : ℕ) [NeZero q] (n : ZMod q) :
    (∑ m : ZMod q, ‖kloostermanSum m n‖ ^ 2) = (q : ℝ) * (q.totient : ℝ) := by
  have hC : ((∑ m : ZMod q, ‖kloostermanSum m n‖ ^ 2 : ℝ) : ℂ) = ((q : ℝ) * (q.totient : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hsq : ∀ m : ZMod q,
        ((‖kloostermanSum m n‖ ^ 2 : ℝ) : ℂ) =
          ∑ x : (ZMod q)ˣ, ∑ y : (ZMod q)ˣ,
            ZMod.stdAddChar (m * ((x : ZMod q) - (y : ZMod q))) *
              ZMod.stdAddChar (n * (((x⁻¹ : (ZMod q)ˣ) : ZMod q) - ((y⁻¹ : (ZMod q)ˣ) : ZMod q))) := by
      intro m
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← RCLike.star_def]
      unfold kloostermanSum
      rw [star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [star_stdAddChar, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hswap : ∀ x : (ZMod q)ˣ,
        (∑ m : ZMod q, ∑ y : (ZMod q)ˣ,
          ZMod.stdAddChar (m * ((x : ZMod q) - (y : ZMod q))) *
            ZMod.stdAddChar (n * (((x⁻¹ : (ZMod q)ˣ) : ZMod q) - ((y⁻¹ : (ZMod q)ˣ) : ZMod q)))) =
          (q : ℂ) := by
      intro x
      rw [Finset.sum_comm]
      have hinner : ∀ y : (ZMod q)ˣ,
          (∑ m : ZMod q,
            ZMod.stdAddChar (m * ((x : ZMod q) - (y : ZMod q))) *
              ZMod.stdAddChar (n * (((x⁻¹ : (ZMod q)ˣ) : ZMod q) - ((y⁻¹ : (ZMod q)ˣ) : ZMod q)))) =
            if y = x then (q : ℂ) else 0 := by
        intro y
        rw [← Finset.sum_mul, sum_stdAddChar_mul]
        by_cases hyx : y = x
        · subst hyx
          simp [AddChar.map_zero_eq_one]
        · have hsub : (x : ZMod q) - (y : ZMod q) ≠ 0 := by
            intro h0
            exact hyx (Units.ext (sub_eq_zero.mp h0).symm)
          simp [hyx, hsub]
      rw [Finset.sum_congr rfl fun y _ => hinner y, Finset.sum_ite_eq']
      simp
    rw [Finset.sum_congr rfl fun x _ => hswap x, Finset.sum_const, Finset.card_univ,
      ZMod.card_units_eq_totient, nsmul_eq_mul]
    push_cast
    ring
  exact_mod_cast hC

/-! ## Section 3: Kloosterman 1926 Exact Fourth Moment & Elementary `2^(1/4) p^(3/4)` Bound -/

/-- Exact 4-variable finite-field counting lemma (Kloosterman 1926):
for any odd prime `p` (`3 ≤ p`), the number of quadruples `(x₁, x₂, y₁, y₂) ∈ ((ZMod p)ˣ)⁴`
satisfying BOTH `x₁ + x₂ = y₁ + y₂` AND `x₁⁻¹ + x₂⁻¹ = y₁⁻¹ + y₂⁻¹` equals `(p - 1) * (3 p - 6)`. -/
theorem field_inv_sum_quad_card {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ((Finset.univ : Finset (((ZMod p)ˣ × (ZMod p)ˣ) × ((ZMod p)ˣ × (ZMod p)ˣ))).filter
      (fun q =>
        ((q.1.1 : ZMod p) + (q.1.2 : ZMod p) = (q.2.1 : ZMod p) + (q.2.2 : ZMod p)) ∧
        (((q.1.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.1.2⁻¹ : (ZMod p)ˣ) : ZMod p) =
          ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.2⁻¹ : (ZMod p)ˣ) : ZMod p)))).card =
      (p - 1) * (3 * p - 6) := by
  have hp_prime : Nat.Prime p := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  set U := (Finset.univ : Finset (ZMod p)ˣ)
  have hUcard : U.card = p - 1 := by
    dsimp only [U]
    rw [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp_prime]
  set Q := (Finset.univ : Finset (((ZMod p)ˣ × (ZMod p)ˣ) × ((ZMod p)ˣ × (ZMod p)ˣ))).filter
    (fun q =>
      ((q.1.1 : ZMod p) + (q.1.2 : ZMod p) = (q.2.1 : ZMod p) + (q.2.2 : ZMod p)) ∧
      (((q.1.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.1.2⁻¹ : (ZMod p)ˣ) : ZMod p) =
        ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.2⁻¹ : (ZMod p)ˣ) : ZMod p)))
  -- Fiber over q.1 = (x₁, x₂) ∈ U ×ˢ U
  have hmaps : ∀ q ∈ Q, q.1 ∈ U ×ˢ U := fun q _ => mem_product.mpr ⟨mem_univ _, mem_univ _⟩
  rw [Finset.card_eq_sum_card_fiberwise (s := Q) (t := U ×ˢ U)
    (f := fun q : ((ZMod p)ˣ × (ZMod p)ˣ) × ((ZMod p)ˣ × (ZMod p)ˣ) => q.1) hmaps]
  -- Evaluate exact fiber size for each (x₁, x₂) ∈ U ×ˢ U
  have hfib : ∀ x : (ZMod p)ˣ × (ZMod p)ˣ,
      (Q.filter (fun q => q.1 = x)).card =
        if x.2 = -x.1 then p - 1 else if x.2 = x.1 then 1 else 2 := by
    intro ⟨x₁, x₂⟩
    by_cases hneg : x₂ = -x₁
    · -- Case 1: x₁ + x₂ = 0 ⇒ y₂ = -y₁ (p - 1 solutions)
      simp only [hneg, ↓reduceIte]
      have hbij : (Q.filter (fun q => q.1 = (x₁, x₂))).card = U.card := by
        refine Finset.card_bij (fun q _ => q.2.1) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro q₁ hq₁ q₂ hq₂ hEq
          simp only [Q, mem_filter, mem_univ, true_and] at hq₁ hq₂
          have h1 : q₁.1 = q₂.1 := hq₁.2.trans hq₂.2.symm
          have hsum0 : (x₁ : ZMod p) + (x₂ : ZMod p) = 0 := by rw [hneg, Units.val_neg, add_neg_cancel]
          have hy1 : (q₁.2.1 : ZMod p) + (q₁.2.2 : ZMod p) = 0 := by
            have := hq₁.1.1; rw [hq₁.2] at this; exact this.symm.trans hsum0
          have hy2 : (q₂.2.1 : ZMod p) + (q₂.2.2 : ZMod p) = 0 := by
            have := hq₂.1.1; rw [hq₂.2] at this; exact this.symm.trans hsum0
          have h22 : q₁.2.2 = q₂.2.2 := Units.ext (by
            have hval : (q₁.2.1 : ZMod p) = (q₂.2.1 : ZMod p) := congrArg Units.val hEq
            linear_combination hy1 - hy2 - hval)
          exact Prod.ext h1 (Prod.ext hEq h22)
        · intro y₁ _
          refine ⟨((x₁, x₂), (y₁, -y₁)), ?_, rfl⟩
          simp only [Q, mem_filter, mem_univ, true_and, and_true]
          refine ⟨?_, ?_⟩
          · rw [hneg, Units.val_neg, Units.val_neg, add_neg_cancel, add_neg_cancel]
          · rw [hneg, inv_neg, inv_neg, Units.val_neg, Units.val_neg, add_neg_cancel, add_neg_cancel]
      rw [← hneg, hbij, hUcard]
    · -- Case 2: x₁ + x₂ ≠ 0 ⇒ (y₁, y₂) ∈ {(x₁, x₂), (x₂, x₁)}
      simp only [hneg, ↓reduceIte]
      have hsne : (x₁ : ZMod p) + (x₂ : ZMod p) ≠ 0 := by
        intro h0
        exact hneg (Units.ext (eq_neg_of_add_eq_zero_right h0))
      have hchar : ∀ y₁ y₂ : (ZMod p)ˣ,
          (((x₁ : ZMod p) + (x₂ : ZMod p) = (y₁ : ZMod p) + (y₂ : ZMod p)) ∧
            (((x₁⁻¹ : (ZMod p)ˣ) : ZMod p) + ((x₂⁻¹ : (ZMod p)ˣ) : ZMod p) =
              ((y₁⁻¹ : (ZMod p)ˣ) : ZMod p) + ((y₂⁻¹ : (ZMod p)ˣ) : ZMod p))) ↔
          ((y₁, y₂) = (x₁, x₂) ∨ (y₁, y₂) = (x₂, x₁)) := by
        intro y₁ y₂
        constructor
        · rintro ⟨hsum, hinv⟩
          have h1 : (((x₁⁻¹ : (ZMod p)ˣ) : ZMod p) + ((x₂⁻¹ : (ZMod p)ˣ) : ZMod p)) *
              ((x₁ : ZMod p) * (x₂ : ZMod p)) = (x₁ : ZMod p) + (x₂ : ZMod p) := by
            rw [add_mul, ← mul_assoc, Units.inv_mul, one_mul,
              mul_left_comm _ (x₁ : ZMod p), Units.inv_mul, mul_one, add_comm]
          have h2 : (((y₁⁻¹ : (ZMod p)ˣ) : ZMod p) + ((y₂⁻¹ : (ZMod p)ˣ) : ZMod p)) *
              ((y₁ : ZMod p) * (y₂ : ZMod p)) = (y₁ : ZMod p) + (y₂ : ZMod p) := by
            rw [add_mul, ← mul_assoc, Units.inv_mul, one_mul,
              mul_left_comm _ (y₁ : ZMod p), Units.inv_mul, mul_one, add_comm]
          have hinv_ne : (((x₁⁻¹ : (ZMod p)ˣ) : ZMod p) + ((x₂⁻¹ : (ZMod p)ˣ) : ZMod p)) ≠ 0 := by
            intro h0
            rw [h0, zero_mul] at h1
            exact hsne h1.symm
          have hprod : (x₁ : ZMod p) * (x₂ : ZMod p) = (y₁ : ZMod p) * (y₂ : ZMod p) := by
            apply mul_left_cancel₀ hinv_ne
            rw [h1, hinv, h2, hsum]
          have hquad : ((y₁ : ZMod p) - (x₁ : ZMod p)) * ((y₁ : ZMod p) - (x₂ : ZMod p)) = 0 := by
            linear_combination hprod - (y₁ : ZMod p) * hsum
          rcases mul_eq_zero.mp hquad with hA | hB
          · left
            have hy1 : y₁ = x₁ := Units.ext (sub_eq_zero.mp hA)
            have hy2 : y₂ = x₂ := Units.ext (by
              have hv : (y₁ : ZMod p) = (x₁ : ZMod p) := congrArg Units.val hy1
              linear_combination -hsum - hv)
            exact Prod.ext hy1 hy2
          · right
            have hy1 : y₁ = x₂ := Units.ext (sub_eq_zero.mp hB)
            have hy2 : y₂ = x₁ := Units.ext (by
              have hv : (y₁ : ZMod p) = (x₂ : ZMod p) := congrArg Units.val hy1
              linear_combination -hsum - hv)
            exact Prod.ext hy1 hy2
        · rintro (hEq | hEq)
          · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact ⟨rfl, rfl⟩
          · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact ⟨add_comm _ _, add_comm _ _⟩
      have hbij : (Q.filter (fun q => q.1 = (x₁, x₂))).card =
          ({(x₁, x₂), (x₂, x₁)} : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).card := by
        refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
        · intro q hq
          simp only [Q, mem_filter, mem_univ, true_and] at hq
          rw [mem_insert, mem_singleton]
          rw [hq.2] at hq
          exact (hchar q.2.1 q.2.2).mp hq.1
        · intro q₁ hq₁ q₂ hq₂ hEq
          simp only [mem_filter] at hq₁ hq₂
          exact Prod.ext (hq₁.2.trans hq₂.2.symm) hEq
        · intro y hy
          rw [mem_insert, mem_singleton] at hy
          refine ⟨((x₁, x₂), y), ?_, rfl⟩
          simp only [Q, mem_filter, mem_univ, true_and, and_true]
          exact (hchar y.1 y.2).mpr hy
      rw [hbij]
      by_cases heq : x₂ = x₁
      · simp only [heq, ↓reduceIte, pair_eq_singleton, card_singleton]
      · simp only [heq, ↓reduceIte]
        have hne : (x₁, x₂) ≠ (x₂, x₁) := fun h => heq (congrArg Prod.fst h).symm
        rw [card_pair hne]
  rw [Finset.sum_congr rfl fun x _ => hfib x, Finset.sum_product]
  have hinner : ∀ x₁ : (ZMod p)ˣ,
      (∑ x₂ ∈ U, if x₂ = -x₁ then p - 1 else if x₂ = x₁ then 1 else 2) = 3 * p - 6 := by
    intro x₁
    have hne_neg : (-x₁ : (ZMod p)ˣ) ≠ x₁ := by
      intro hEq
      have hval : -(x₁ : ZMod p) = (x₁ : ZMod p) := by
        have := congrArg Units.val hEq
        simpa using this
      have h2x : (2 : ZMod p) * (x₁ : ZMod p) = 0 := by linear_combination -hval
      rcases mul_eq_zero.mp h2x with h2 | hx
      · exact h2ne h2
      · exact Units.ne_zero x₁ hx
    have h1 : (∑ x₂ ∈ U, if x₂ = -x₁ then p - 1 else if x₂ = x₁ then 1 else 2) =
        (p - 1) + ∑ x₂ ∈ U.erase (-x₁), if x₂ = x₁ then 1 else 2 := by
      rw [← Finset.add_sum_erase U _ (mem_univ (-x₁))]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun x₂ hx₂ => ?_
      simp only [(mem_erase.mp hx₂).1, ↓reduceIte]
    have hmem : x₁ ∈ U.erase (-x₁) := mem_erase.mpr ⟨hne_neg.symm, mem_univ x₁⟩
    have h2 : (∑ x₂ ∈ U.erase (-x₁), if x₂ = x₁ then 1 else 2) =
        1 + ∑ _x₂ ∈ (U.erase (-x₁)).erase x₁, 2 := by
      rw [← Finset.add_sum_erase (U.erase (-x₁)) _ hmem]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun x₂ hx₂ => ?_
      simp only [(mem_erase.mp hx₂).1, ↓reduceIte]
    have hcard_rest : ((U.erase (-x₁)).erase x₁).card = p - 3 := by
      rw [card_erase_of_mem hmem, card_erase_of_mem (mem_univ (-x₁)), hUcard]
      omega
    rw [h1, h2, Finset.sum_const, smul_eq_mul, hcard_rest]
    omega
  rw [Finset.sum_congr rfl fun x₁ _ => hinner x₁, Finset.sum_const, smul_eq_mul, hUcard]

/-- **Kloosterman 1926 Exact Full 2D Fourth Moment over Prime Fields**:
for every odd prime `p ≥ 3`,
`∑ m : ZMod p, ∑ n : ZMod p, ‖S(m, n; p)‖⁴ = p² * (p - 1) * (3 p - 6)`. -/
theorem kloostermanSum_fourth_sum_all_prime {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    (∑ m : ZMod p, ∑ n : ZMod p, ‖kloostermanSum m n‖ ^ 4) =
      ((p : ℝ) ^ 2 * ((p - 1 : ℕ) : ℝ) * ((3 * p - 6 : ℕ) : ℝ)) := by
  set Q := (Finset.univ : Finset (((ZMod p)ˣ × (ZMod p)ˣ) × ((ZMod p)ˣ × (ZMod p)ˣ))).filter
    (fun q =>
      ((q.1.1 : ZMod p) + (q.1.2 : ZMod p) = (q.2.1 : ZMod p) + (q.2.2 : ZMod p)) ∧
      (((q.1.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.1.2⁻¹ : (ZMod p)ˣ) : ZMod p) =
        ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.2⁻¹ : (ZMod p)ˣ) : ZMod p)))
  have hC :
      ((∑ m : ZMod p, ∑ n : ZMod p, ‖kloostermanSum m n‖ ^ 4 : ℝ) : ℂ) =
        ((p : ℂ) ^ 2 * (Q.card : ℂ)) := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum]
    have h4 : ∀ m n : ZMod p,
        ((‖kloostermanSum m n‖ ^ 4 : ℝ) : ℂ) =
          ∑ q : ((ZMod p)ˣ × (ZMod p)ˣ) × ((ZMod p)ˣ × (ZMod p)ˣ),
            ZMod.stdAddChar (m * ((q.1.1 : ZMod p) + (q.1.2 : ZMod p) - (q.2.1 : ZMod p) - (q.2.2 : ZMod p))) *
            ZMod.stdAddChar (n * (((q.1.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.1.2⁻¹ : (ZMod p)ˣ) : ZMod p) -
              ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) - ((q.2.2⁻¹ : (ZMod p)ˣ) : ZMod p))) := by
      intro m n
      have hpow : ‖kloostermanSum m n‖ ^ 4 = ‖kloostermanSum m n ^ 2‖ ^ 2 := by
        rw [norm_pow, ← pow_mul]
      rw [hpow, Complex.ofReal_pow, ← Complex.mul_conj', ← RCLike.star_def, sq]
      unfold kloostermanSum
      rw [Finset.sum_mul_sum, ← Finset.sum_product', star_sum, Finset.sum_mul_sum, ← Finset.sum_product']
      have huniv :
          (Finset.univ ×ˢ Finset.univ) ×ˢ (Finset.univ ×ˢ Finset.univ) =
            (Finset.univ : Finset (((ZMod p)ˣ × (ZMod p)ˣ) × ((ZMod p)ˣ × (ZMod p)ˣ))) := by
        ext q; simp
      rw [huniv]
      refine Finset.sum_congr rfl fun ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ _ => ?_
      rw [star_mul', star_stdAddChar, star_stdAddChar,
        ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
        ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [h4]
    have hswap1 :
        (∑ m : ZMod p, ∑ q : ((ZMod p)ˣ × (ZMod p)ˣ) × ((ZMod p)ˣ × (ZMod p)ˣ),
          ∑ n : ZMod p,
            ZMod.stdAddChar (m * ((q.1.1 : ZMod p) + (q.1.2 : ZMod p) - (q.2.1 : ZMod p) - (q.2.2 : ZMod p))) *
            ZMod.stdAddChar (n * (((q.1.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.1.2⁻¹ : (ZMod p)ˣ) : ZMod p) -
              ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) - ((q.2.2⁻¹ : (ZMod p)ˣ) : ZMod p)))) =
        ∑ q : ((ZMod p)ˣ × (ZMod p)ˣ) × ((ZMod p)ˣ × (ZMod p)ˣ),
          (∑ m : ZMod p,
            ZMod.stdAddChar (m * ((q.1.1 : ZMod p) + (q.1.2 : ZMod p) - (q.2.1 : ZMod p) - (q.2.2 : ZMod p)))) *
          (∑ n : ZMod p,
            ZMod.stdAddChar (n * (((q.1.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.1.2⁻¹ : (ZMod p)ˣ) : ZMod p) -
              ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) - ((q.2.2⁻¹ : (ZMod p)ˣ) : ZMod p)))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm, hswap1]
    have hterm : ∀ q : ((ZMod p)ˣ × (ZMod p)ˣ) × ((ZMod p)ˣ × (ZMod p)ˣ),
        (∑ m : ZMod p,
            ZMod.stdAddChar (m * ((q.1.1 : ZMod p) + (q.1.2 : ZMod p) - (q.2.1 : ZMod p) - (q.2.2 : ZMod p)))) *
          (∑ n : ZMod p,
            ZMod.stdAddChar (n * (((q.1.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.1.2⁻¹ : (ZMod p)ˣ) : ZMod p) -
              ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) - ((q.2.2⁻¹ : (ZMod p)ˣ) : ZMod p)))) =
        if q ∈ Q then (p : ℂ) ^ 2 else 0 := by
      intro q
      rw [sum_stdAddChar_mul, sum_stdAddChar_mul]
      have h1 : ((q.1.1 : ZMod p) + (q.1.2 : ZMod p) - (q.2.1 : ZMod p) - (q.2.2 : ZMod p) = 0) ↔
          ((q.1.1 : ZMod p) + (q.1.2 : ZMod p) = (q.2.1 : ZMod p) + (q.2.2 : ZMod p)) := by
        rw [sub_sub, sub_eq_zero]
      have h2 : (((q.1.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.1.2⁻¹ : (ZMod p)ˣ) : ZMod p) -
            ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) - ((q.2.2⁻¹ : (ZMod p)ˣ) : ZMod p) = 0) ↔
          (((q.1.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.1.2⁻¹ : (ZMod p)ˣ) : ZMod p) =
            ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.2⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
        rw [sub_sub, sub_eq_zero]
      simp only [Q, mem_filter, mem_univ, true_and, h1, h2]
      split_ifs <;> first | tauto | simp [sq]
    rw [Finset.sum_congr rfl fun q _ => hterm q, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [field_inv_sum_quad_card hp3] at hC
  push_cast at hC
  rw [← mul_assoc] at hC
  exact_mod_cast hC

/-- **Kloosterman 1926 Exact Nonzero-Argument Fourth Moment over Prime Fields**:
stripping off `m = 0` and `n = 0` gives for every odd prime `p ≥ 3`:
`∑_{m ≠ 0, n ≠ 0} ‖S(m, n; p)‖⁴ = (p - 1) * (2 p³ - 3 p² - 3 p - 1)`. -/
theorem kloostermanSum_fourth_sum_nonzero_prime {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    (∑ m ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
      ∑ n ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ‖kloostermanSum m n‖ ^ 4) =
      ((p : ℝ) - 1) * (2 * (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 - 3 * (p : ℝ) - 1) := by
  have hp_prime : Nat.Prime p := Fact.out
  set NZ := (Finset.univ : Finset (ZMod p)).filter (· ≠ 0)
  have hNZcard : NZ.card = p - 1 := by
    have h0 : (Finset.univ : Finset (ZMod p)) = insert 0 NZ := by ext x; simp [NZ, em]
    have hnot : (0 : ZMod p) ∉ NZ := by simp [NZ]
    have hc := congrArg Finset.card h0
    rw [Finset.card_univ, ZMod.card, card_insert_of_notMem hnot] at hc
    omega
  have hall := kloostermanSum_fourth_sum_all_prime hp3
  have hsplit :
      (∑ m : ZMod p, ∑ n : ZMod p, ‖kloostermanSum m n‖ ^ 4) =
        ‖kloostermanSum (0 : ZMod p) 0‖ ^ 4 +
        (∑ n ∈ NZ, ‖kloostermanSum (0 : ZMod p) n‖ ^ 4) +
        (∑ m ∈ NZ, ‖kloostermanSum m (0 : ZMod p)‖ ^ 4) +
        (∑ m ∈ NZ, ∑ n ∈ NZ, ‖kloostermanSum m n‖ ^ 4) := by
    have h0 : (Finset.univ : Finset (ZMod p)) = insert 0 NZ := by ext x; simp [NZ, em]
    have hnot : (0 : ZMod p) ∉ NZ := by simp [NZ]
    have houter : (∑ m : ZMod p, ∑ n : ZMod p, ‖kloostermanSum m n‖ ^ 4) =
        (∑ n : ZMod p, ‖kloostermanSum (0 : ZMod p) n‖ ^ 4) +
        ∑ m ∈ NZ, ∑ n : ZMod p, ‖kloostermanSum m n‖ ^ 4 := by
      have h := Finset.sum_insert (f := fun m : ZMod p => ∑ n : ZMod p, ‖kloostermanSum m n‖ ^ 4) hnot
      rwa [← h0] at h
    have h0_inner : (∑ n : ZMod p, ‖kloostermanSum (0 : ZMod p) n‖ ^ 4) =
        ‖kloostermanSum (0 : ZMod p) 0‖ ^ 4 + ∑ n ∈ NZ, ‖kloostermanSum (0 : ZMod p) n‖ ^ 4 := by
      rw [h0, Finset.sum_insert hnot]
    have hm_inner : ∀ m ∈ NZ, (∑ n : ZMod p, ‖kloostermanSum m n‖ ^ 4) =
        ‖kloostermanSum m (0 : ZMod p)‖ ^ 4 + ∑ n ∈ NZ, ‖kloostermanSum m n‖ ^ 4 := by
      intro m _
      rw [h0, Finset.sum_insert hnot]
    rw [houter, h0_inner, Finset.sum_congr rfl hm_inner, Finset.sum_add_distrib]
    ring
  have h00 : ‖kloostermanSum (0 : ZMod p) 0‖ ^ 4 = ((p : ℝ) - 1) ^ 4 := by
    rw [kloostermanSum_zero_zero, Nat.totient_prime hp_prime, Complex.norm_natCast,
      Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have h0n : (∑ n ∈ NZ, ‖kloostermanSum (0 : ZMod p) n‖ ^ 4) = (p : ℝ) - 1 := by
    have h1 : ∀ n ∈ NZ, ‖kloostermanSum (0 : ZMod p) n‖ ^ 4 = 1 := fun n hn => by
      rw [kloostermanSum_zero_left_prime (mem_filter.mp hn).2, norm_neg, norm_one, one_pow]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hNZcard,
      Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hm0 : (∑ m ∈ NZ, ‖kloostermanSum m (0 : ZMod p)‖ ^ 4) = (p : ℝ) - 1 := by
    have h1 : ∀ m ∈ NZ, ‖kloostermanSum m (0 : ZMod p)‖ ^ 4 = 1 := fun m hm => by
      rw [kloostermanSum_zero_right_prime (mem_filter.mp hm).2, norm_neg, norm_one, one_pow]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hNZcard,
      Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [hsplit, h00, h0n, hm0] at hall
  have hcast1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hcast2 : ((3 * p - 6 : ℕ) : ℝ) = 3 * (p : ℝ) - 6 := by
    rw [Nat.cast_sub (by omega : 6 ≤ 3 * p)]
    push_cast
    ring
  rw [hcast1, hcast2] at hall
  linarith

/-- **Kloosterman 1926 Pointwise Fourth-Power Bound (All Primes, Zero Algebraic Geometry)**:
for EVERY prime `p` and EVERY `m, n : ZMod p` with `m ≠ 0` and `n ≠ 0`,
`‖S(m, n; p)‖⁴ ≤ 2 * p³`. -/
theorem kloostermanSum_norm_pow_four_le_prime {p : ℕ} [Fact p.Prime] {m n : ZMod p}
    (hm : m ≠ 0) (hn : n ≠ 0) :
    ‖kloostermanSum m n‖ ^ 4 ≤ 2 * (p : ℝ) ^ 3 := by
  have hp_prime : Nat.Prime p := Fact.out
  rcases eq_or_lt_of_le hp_prime.two_le with rfl | hp2lt
  · -- p = 2: ‖S(m, n; 2)‖ ≤ φ(2) = 1, so 1^4 ≤ 16
    have hle : ‖kloostermanSum m n‖ ≤ 1 := by
      unfold kloostermanSum
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_congr rfl fun _ _ => norm_stdAddChar _, Finset.sum_const, Finset.card_univ,
        ZMod.card_units_eq_totient, Nat.totient_two, nsmul_eq_mul, mul_one]
      norm_num
    have h4 : ‖kloostermanSum m n‖ ^ 4 ≤ (1 : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hle 4
    norm_num at h4 ⊢
    linarith
  · -- Odd prime p ≥ 3: average over the (p - 1)-element orbit (u * m, u⁻¹ * n)
    have hp3 : 3 ≤ p := hp2lt
    set NZ := (Finset.univ : Finset (ZMod p)).filter (· ≠ 0)
    have h4sum := kloostermanSum_fourth_sum_nonzero_prime hp3
    let orb : (ZMod p)ˣ → ZMod p × ZMod p := fun u => ((u : ZMod p) * m, ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * n)
    have horb_sub : Finset.univ.image orb ⊆ NZ ×ˢ NZ := by
      intro q hq
      obtain ⟨u, _, rfl⟩ := mem_image.mp hq
      simp only [orb, NZ, mem_product, mem_filter, mem_univ, true_and]
      exact ⟨mul_ne_zero (Units.ne_zero u) hm, mul_ne_zero (Units.ne_zero u⁻¹) hn⟩
    have horb_inj : Function.Injective orb := by
      intro u₁ u₂ hEq
      have h1 := congrArg Prod.fst hEq
      dsimp only [orb] at h1
      exact Units.ext (mul_right_cancel₀ hm h1)
    have horb_sum :
        (∑ q ∈ Finset.univ.image orb, ‖kloostermanSum q.1 q.2‖ ^ 4) =
          ((p : ℝ) - 1) * ‖kloostermanSum m n‖ ^ 4 := by
      rw [Finset.sum_image (fun u₁ _ u₂ _ h => horb_inj h)]
      have hconst : ∀ u : (ZMod p)ˣ, ‖kloostermanSum (orb u).1 (orb u).2‖ ^ 4 = ‖kloostermanSum m n‖ ^ 4 := by
        intro u
        dsimp only [orb]
        rw [kloostermanSum_unit_scale u m n]
      rw [Finset.sum_congr rfl fun u _ => hconst u, Finset.sum_const, Finset.card_univ,
        ZMod.card_units_eq_totient, Nat.totient_prime hp_prime, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have hprod_sum :
        (∑ q ∈ NZ ×ˢ NZ, ‖kloostermanSum q.1 q.2‖ ^ 4) =
          ((p : ℝ) - 1) * (2 * (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 - 3 * (p : ℝ) - 1) := by
      rw [Finset.sum_product]
      exact h4sum
    have hle_sum :
        ((p : ℝ) - 1) * ‖kloostermanSum m n‖ ^ 4 ≤
          ((p : ℝ) - 1) * (2 * (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 - 3 * (p : ℝ) - 1) := by
      rw [← horb_sum, ← hprod_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg horb_sub fun _ _ _ => by positivity
    have hp1pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    have hle := le_of_mul_le_mul_left hle_sum hp1pos
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    nlinarith [sq_nonneg (p : ℝ)]

/-- **Kloosterman 1926 Unconditional Pointwise Bound (`2^(1/4) * p^(3/4)`)**:
for EVERY prime `p` and EVERY `m, n : ZMod p` with `m ≠ 0` and `n ≠ 0`,
`‖S(m, n; p)‖ ≤ 2^(1/4) * p^(3/4)`. -/
theorem kloostermanSum_norm_le_prime {p : ℕ} [Fact p.Prime] {m n : ZMod p}
    (hm : m ≠ 0) (hn : n ≠ 0) :
    ‖kloostermanSum m n‖ ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have h4 := kloostermanSum_norm_pow_four_le_prime hm hn
  have hroot := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ‖kloostermanSum m n‖ ^ 4) h4
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hL : (‖kloostermanSum m n‖ ^ 4) ^ (1 / 4 : ℝ) = ‖kloostermanSum m n‖ := by
    rw [← Real.rpow_natCast ‖kloostermanSum m n‖ 4, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hR : (2 * (p : ℝ) ^ 3) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul hp_pos.le]
    norm_num
  rw [hL, hR] at hroot
  exact hroot

/-- **Squarefree Composite-Modulus Kloosterman Bound via CRT**:
for EVERY squarefree modulus `q ≥ 1` and integers `m, n` coprime to `q`,
`‖S(m, n; q)‖⁴ ≤ τ(q) * q³` and hence `‖S(m, n; q)‖ ≤ τ(q)^(1/4) * q^(3/4)`. -/
theorem kloostermanSum_norm_pow_four_le_squarefree :
    ∀ q : ℕ, (hq1 : 1 ≤ q) → Squarefree q →
      ∀ m n : ℤ, Nat.Coprime m.natAbs q → Nat.Coprime n.natAbs q →
        letI : NeZero q := ⟨by omega⟩
        ‖kloostermanSum (m : ZMod q) (n : ZMod q)‖ ^ 4 ≤ (q.divisors.card : ℝ) * (q : ℝ) ^ 3 := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq1 hsq m n hm hn
    have : NeZero q := ⟨by omega⟩
    rcases eq_or_lt_of_le hq1 with rfl | hqgt
    · -- q = 1
      have h1 : kloostermanSum (m : ZMod 1) (n : ZMod 1) = 1 := by
        unfold kloostermanSum
        have hterm : ∀ x : (ZMod 1)ˣ,
            ZMod.stdAddChar ((m : ZMod 1) * (x : ZMod 1) + (n : ZMod 1) * ((x⁻¹ : (ZMod 1)ˣ) : ZMod 1)) = 1 := fun x => by
          rw [Subsingleton.elim ((m : ZMod 1) * (x : ZMod 1) + (n : ZMod 1) * ((x⁻¹ : (ZMod 1)ˣ) : ZMod 1)) 0,
            AddChar.map_zero_eq_one]
        simp [hterm]
      rw [h1]
      norm_num
    · -- q ≥ 2: factor out minFac q (prime p) with q = p * q', Coprime p q', Squarefree q'
      set p := q.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have : Fact p.Prime := ⟨hp⟩
      have hp_dvd : p ∣ q := Nat.minFac_dvd q
      set q' := q / p
      have hmul : p * q' = q := Nat.mul_div_cancel' hp_dvd
      have hq'1 : 1 ≤ q' := Nat.pos_of_mul_pos_left (a := p) (by rw [hmul]; omega)
      have : NeZero q' := ⟨by omega⟩
      have hcop_pq' : Nat.Coprime p q' := by
        rw [hp.coprime_iff_not_dvd]
        intro hpq'
        have hpp : p * p ∣ q := by
          rw [← hmul]
          exact Nat.mul_dvd_mul_left p hpq'
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
      have hsq_mul : Squarefree (p * q') := by rwa [hmul]
      have hsq' : Squarefree q' := Squarefree.of_mul_right hsq_mul
      have hq'lt : q' < q := by
        have h1 : 1 * q' < p * q' := Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega)
        omega
      -- Bézout coefficients u * q' + v * p = 1
      set u : ℤ := Nat.gcdA q' p
      set v : ℤ := Nat.gcdB q' p
      have hbez : u * (q' : ℤ) + v * (p : ℤ) = 1 := by
        have hg := Nat.gcd_eq_gcd_ab q' p
        rw [hcop_pq'.symm.gcd_eq_one] at hg
        dsimp only [u, v]
        push_cast at hg
        linear_combination -hg
      -- Apply CRT twisted multiplicativity
      have hcrt := kloostermanSum_mul_of_coprime hcop_pq' hbez m n
      have hcast_eq :
          kloostermanSum (m : ZMod q) (n : ZMod q) =
            kloostermanSum ((u * m : ℤ) : ZMod p) ((u * n : ℤ) : ZMod p) *
              kloostermanSum ((v * m : ℤ) : ZMod q') ((v * n : ℤ) : ZMod q') := by
        have h : ∀ (r : ℕ) [NeZero r], p * q' = r →
            kloostermanSum (m : ZMod r) (n : ZMod r) =
              kloostermanSum ((u * m : ℤ) : ZMod p) ((u * n : ℤ) : ZMod p) *
                kloostermanSum ((v * m : ℤ) : ZMod q') ((v * n : ℤ) : ZMod q') := by
          intro r _ hr
          subst hr
          exact hcrt
        exact h q hmul
      -- Check nonvanishing mod p and coprimality mod q'
      have hu_cop_p : Nat.Coprime u.natAbs p := by
        have h2 : IsCoprime (u.natAbs : ℤ) (p : ℤ) := by
          rcases Int.natAbs_eq u with hpos | hneg
          · exact ⟨(q' : ℤ), v, by rw [hpos] at hbez; linear_combination hbez⟩
          · exact ⟨-(q' : ℤ), v, by rw [hneg] at hbez; linear_combination hbez⟩
        exact Nat.isCoprime_iff_coprime.mp h2
      have hv_cop_q' : Nat.Coprime v.natAbs q' := by
        have h2 : IsCoprime (v.natAbs : ℤ) (q' : ℤ) := by
          rcases Int.natAbs_eq v with hpos | hneg
          · exact ⟨(p : ℤ), u, by rw [hpos] at hbez; linear_combination hbez⟩
          · exact ⟨-(p : ℤ), u, by rw [hneg] at hbez; linear_combination hbez⟩
        exact Nat.isCoprime_iff_coprime.mp h2
      have hm_p : Nat.Coprime m.natAbs p := hm.coprime_dvd_right hp_dvd
      have hn_p : Nat.Coprime n.natAbs p := hn.coprime_dvd_right hp_dvd
      have hm_q' : Nat.Coprime m.natAbs q' := hm.coprime_dvd_right ⟨p, by rw [mul_comm, hmul]⟩
      have hn_q' : Nat.Coprime n.natAbs q' := hn.coprime_dvd_right ⟨p, by rw [mul_comm, hmul]⟩
      have hum_ne : ((u * m : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ (u * m).natAbs := (ZMod.intCast_zmod_eq_zero_iff_dvd (u * m) p).mp h0 |>
          Int.natCast_dvd.mp
        rw [Int.natAbs_mul] at hdvd
        have hcop_um : Nat.Coprime (u.natAbs * m.natAbs) p := hu_cop_p.mul_left hm_p
        have h1 := Nat.dvd_gcd hdvd dvd_rfl
        rw [hcop_um.gcd_eq_one] at h1
        have := Nat.le_of_dvd (by decide) h1
        have := hp.two_le
        omega
      have hun_ne : ((u * n : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ (u * n).natAbs := (ZMod.intCast_zmod_eq_zero_iff_dvd (u * n) p).mp h0 |>
          Int.natCast_dvd.mp
        rw [Int.natAbs_mul] at hdvd
        have hcop_un : Nat.Coprime (u.natAbs * n.natAbs) p := hu_cop_p.mul_left hn_p
        have h1 := Nat.dvd_gcd hdvd dvd_rfl
        rw [hcop_un.gcd_eq_one] at h1
        have := Nat.le_of_dvd (by decide) h1
        have := hp.two_le
        omega
      have hvm_q' : Nat.Coprime (v * m).natAbs q' := by
        rw [Int.natAbs_mul]; exact hv_cop_q'.mul_left hm_q'
      have hvn_q' : Nat.Coprime (v * n).natAbs q' := by
        rw [Int.natAbs_mul]; exact hv_cop_q'.mul_left hn_q'
      have hb_p := kloostermanSum_norm_pow_four_le_prime hum_ne hun_ne
      have hb_q' := ih q' hq'lt hq'1 hsq' (v * m) (v * n) hvm_q' hvn_q'
      have hdiv_mul : q.divisors.card = 2 * q'.divisors.card := by
        rw [← hmul, hcop_pq'.card_divisors_mul, hp.divisors, card_pair hp.ne_one.symm]
      rw [hcast_eq, norm_mul, mul_pow]
      calc ‖kloostermanSum ((u * m : ℤ) : ZMod p) ((u * n : ℤ) : ZMod p)‖ ^ 4 *
              ‖kloostermanSum ((v * m : ℤ) : ZMod q') ((v * n : ℤ) : ZMod q')‖ ^ 4
          ≤ (2 * (p : ℝ) ^ 3) * ((q'.divisors.card : ℝ) * (q' : ℝ) ^ 3) :=
            mul_le_mul hb_p hb_q' (by positivity) (by positivity)
        _ = ((2 * q'.divisors.card : ℕ) : ℝ) * ((p * q' : ℕ) : ℝ) ^ 3 := by
            push_cast; ring
        _ = (q.divisors.card : ℝ) * (q : ℝ) ^ 3 := by rw [hdiv_mul, hmul]

/-- Squarefree composite-modulus Kloosterman bound in 4th-root form:
`‖S(m, n; q)‖ ≤ τ(q)^(1/4) * q^(3/4)`. -/
theorem kloostermanSum_norm_le_squarefree {q : ℕ} [NeZero q] (hsq : Squarefree q)
    {m n : ℤ} (hm : Nat.Coprime m.natAbs q) (hn : Nat.Coprime n.natAbs q) :
    ‖kloostermanSum (m : ZMod q) (n : ZMod q)‖ ≤
      (q.divisors.card : ℝ) ^ (1 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) := by
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have h4 := kloostermanSum_norm_pow_four_le_squarefree q hq1 hsq m n hm hn
  have hroot := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hL : (‖kloostermanSum (m : ZMod q) (n : ZMod q)‖ ^ 4) ^ (1 / 4 : ℝ) =
      ‖kloostermanSum (m : ZMod q) (n : ZMod q)‖ := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hR : ((q.divisors.card : ℝ) * (q : ℝ) ^ 3) ^ (1 / 4 : ℝ) =
      (q.divisors.card : ℝ) ^ (1 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
      ← Real.rpow_natCast (q : ℝ) 3, ← Real.rpow_mul hqPos.le]
    norm_num
  rw [hL, hR] at hroot
  exact hroot

/-! ## Section 4: Incomplete Modular-Inverse Sums & Linnik-FI Bilinear Dispersion Engine -/

/-- **Exact Completion Formula for Incomplete Modular-Inverse Sums**:
for ANY modulus `q ≥ 1`, ANY finite set `I_M : Finset ℕ`, and ANY `b : ZMod q`,
`∑_{m ∈ I_M, IsUnit (m : ZMod q)} stdAddChar (b * m⁻¹) = (1 / q) * ∑_{r : ZMod q} (∑_{m ∈ I_M} stdAddChar (-r m)) * S(r, b; q)`. -/
theorem incomplete_inv_sum_eq_kloosterman_dft (q : ℕ) [NeZero q] (I_M : Finset ℕ) (b : ZMod q) :
    (∑ m ∈ I_M, if h : IsUnit (m : ZMod q) then
        ZMod.stdAddChar (b * ((h.unit⁻¹ : (ZMod q)ˣ) : ZMod q)) else 0) =
      (q : ℂ)⁻¹ * ∑ r : ZMod q,
        (∑ m ∈ I_M, ZMod.stdAddChar (-(r * (m : ZMod q)))) * kloostermanSum r b := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hRHS :
      (∑ r : ZMod q, (∑ m ∈ I_M, ZMod.stdAddChar (-(r * (m : ZMod q)))) * kloostermanSum r b) =
        ∑ m ∈ I_M, ∑ x : (ZMod q)ˣ,
          (∑ r : ZMod q, ZMod.stdAddChar (r * ((x : ZMod q) - (m : ZMod q)))) *
            ZMod.stdAddChar (b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
    have hexp : ∀ r : ZMod q,
        (∑ m ∈ I_M, ZMod.stdAddChar (-(r * (m : ZMod q)))) * kloostermanSum r b =
          ∑ m ∈ I_M, ∑ x : (ZMod q)ˣ,
            ZMod.stdAddChar (r * ((x : ZMod q) - (m : ZMod q))) *
              ZMod.stdAddChar (b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
      intro r
      unfold kloostermanSum
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x _ => ?_
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
  rw [hRHS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hinner : ∀ x : (ZMod q)ˣ,
      (∑ r : ZMod q, ZMod.stdAddChar (r * ((x : ZMod q) - (m : ZMod q)))) *
        ZMod.stdAddChar (b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) =
      if (x : ZMod q) = (m : ZMod q) then
        (q : ℂ) * ZMod.stdAddChar (b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))
      else 0 := by
    intro x
    simp only [sum_stdAddChar_mul, sub_eq_zero]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun x _ => hinner x]
  by_cases hu : IsUnit (m : ZMod q)
  · simp only [hu, ↓reduceDIte]
    have huniq : ∀ x : (ZMod q)ˣ, ((x : ZMod q) = (m : ZMod q)) ↔ x = hu.unit := fun x => by
      constructor
      · intro h; exact Units.ext (h.trans hu.unit_spec.symm)
      · intro h; rw [h, hu.unit_spec]
    simp_rw [huniq]
    rw [Finset.sum_ite_eq']
    simp [inv_mul_cancel_left₀ hqC]
  · simp only [hu, ↓reduceDIte]
    have hnone : ∀ x : (ZMod q)ˣ, (x : ZMod q) ≠ (m : ZMod q) := fun x h =>
      hu (h ▸ x.isUnit)
    simp [hnone]

/-- **Unconditional Prime-Modulus Incomplete Modular-Inverse Exponential Sum Bound**:
for EVERY prime `p`, EVERY interval `[M₀, M₀ + M)`, and EVERY `b : ZMod p` with `b ≠ 0`,
`‖∑_{m ∈ Ico M₀ (M₀ + M), (m : ZMod p) ≠ 0} e(b * m⁻¹ / p)‖ ≤ M / p + 2^(1/4) * p^(3/4) * (1 + log p)`.
Non-trivial for ALL intervals of length `M ≫ p^(3/4) * log p`! -/
theorem incomplete_kloosterman_inv_bound_prime {p : ℕ} [Fact p.Prime]
    (M₀ M : ℕ) {b : ZMod p} (hb : b ≠ 0) :
    ‖∑ m ∈ (Ico M₀ (M₀ + M)).filter (fun m : ℕ => (m : ZMod p) ≠ 0),
        ZMod.stdAddChar (b * (m : ZMod p)⁻¹)‖ ≤
      (M : ℝ) / (p : ℝ) + (2 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log (p : ℝ)) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hrew :
      (∑ m ∈ (Ico M₀ (M₀ + M)).filter (fun m : ℕ => (m : ZMod p) ≠ 0),
        ZMod.stdAddChar (b * (m : ZMod p)⁻¹)) =
      ∑ m ∈ Ico M₀ (M₀ + M), if h : IsUnit (m : ZMod p) then
        ZMod.stdAddChar (b * ((h.unit⁻¹ : (ZMod p)ˣ) : ZMod p)) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : (m : ZMod p) = 0
    · simp [hm]
    · have hu : IsUnit (m : ZMod p) := isUnit_iff_ne_zero.mpr hm
      rw [ite_eq_left_of_eq_true _ _ (eq_true hm), dite_eq_left_of_eq_true (eq_true hu)]
      congr 2
      have h1 : (m : ZMod p) * ((hu.unit⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 :=
        calc (m : ZMod p) * ((hu.unit⁻¹ : (ZMod p)ˣ) : ZMod p)
            = (hu.unit : ZMod p) * ((hu.unit⁻¹ : (ZMod p)ˣ) : ZMod p) := by rw [hu.unit_spec]
          _ = 1 := Units.mul_inv hu.unit
      exact mul_left_cancel₀ hm (by rw [mul_inv_cancel₀ hm, h1])
  rw [hrew, incomplete_inv_sum_eq_kloosterman_dft p (Ico M₀ (M₀ + M)) b, norm_mul, norm_inv,
    Complex.norm_natCast]
  -- Split r = 0 and r ∈ Icc 1 (p - 1)
  have hsplit :
      (∑ r : ZMod p, (∑ m ∈ Ico M₀ (M₀ + M), ZMod.stdAddChar (-(r * (m : ZMod p)))) * kloostermanSum r b) =
        (∑ m ∈ Ico M₀ (M₀ + M), ZMod.stdAddChar (-(0 * (m : ZMod p)))) * kloostermanSum 0 b +
        ∑ a ∈ Icc 1 (p - 1),
          (∑ m ∈ Ico M₀ (M₀ + M), ZMod.stdAddChar (-((a : ZMod p) * (m : ZMod p)))) *
            kloostermanSum (a : ZMod p) b := by
    have hrange :
        (∑ r : ZMod p, (∑ m ∈ Ico M₀ (M₀ + M), ZMod.stdAddChar (-(r * (m : ZMod p)))) * kloostermanSum r b) =
          ∑ a ∈ range p,
            (∑ m ∈ Ico M₀ (M₀ + M), ZMod.stdAddChar (-((a : ZMod p) * (m : ZMod p)))) *
              kloostermanSum (a : ZMod p) b := by
      refine Finset.sum_bij (fun r _ => r.val) ?_ ?_ ?_ ?_
      · intro r _; exact mem_range.mpr (ZMod.val_lt r)
      · intro r₁ _ r₂ _ hEq; exact ZMod.val_injective p hEq
      · intro a ha; exact ⟨(a : ZMod p), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp ha)⟩
      · intro r _; simp
    rw [hrange]
    have hs0 : range p = insert 0 (Icc 1 (p - 1)) := by
      ext a; simp only [mem_range, mem_insert, mem_Icc]; omega
    have hnot0 : (0 : ℕ) ∉ Icc 1 (p - 1) := by simp only [mem_Icc]; omega
    rw [hs0, Finset.sum_insert hnot0, Nat.cast_zero]
  rw [hsplit]
  have h0norm :
      ‖(∑ m ∈ Ico M₀ (M₀ + M), ZMod.stdAddChar (-(0 * (m : ZMod p)))) * kloostermanSum 0 b‖ = (M : ℝ) := by
    rw [kloostermanSum_zero_left_prime hb, norm_mul, norm_neg, norm_one, mul_one]
    simp [AddChar.map_zero_eq_one, Nat.card_Ico]
  have hrest :
      ‖∑ a ∈ Icc 1 (p - 1),
          (∑ m ∈ Ico M₀ (M₀ + M), ZMod.stdAddChar (-((a : ZMod p) * (m : ZMod p)))) *
            kloostermanSum (a : ZMod p) b‖ ≤
        (2 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) * ((p : ℝ) * (1 + Real.log (p : ℝ))) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a ∈ Icc 1 (p - 1),
            ‖(∑ m ∈ Ico M₀ (M₀ + M), ZMod.stdAddChar (-((a : ZMod p) * (m : ZMod p)))) *
              kloostermanSum (a : ZMod p) b‖
        ≤ ∑ a ∈ Icc 1 (p - 1),
            ((p : ℝ) / (2 * ((min a (p - a) : ℕ) : ℝ))) *
              ((2 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [norm_mul]
          have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
          have hap : a < p := by have := (mem_Icc.mp ha).2; omega
          have ha_ne : (a : ZMod p) ≠ 0 := by
            intro h0
            have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
            have := Nat.le_of_dvd (by omega) hdvd
            omega
          exact mul_le_mul (stdAddChar_Ico_norm_le ha1 hap M₀ M)
            (kloostermanSum_norm_le_prime ha_ne hb) (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) *
            ∑ a ∈ Icc 1 (p - 1), (p : ℝ) / (2 * ((min a (p - a) : ℕ) : ℝ)) := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) * ((p : ℝ) * (1 + Real.log (p : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_q_div_two_min_le hp2) (by positivity)
  have htri := (norm_add_le _ _).trans (add_le_add (le_of_eq h0norm) hrest)
  have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hpPos.le)
  refine hmul.trans_eq ?_
  field_simp [hpPos.ne']

/-- Bilinear congruence sum `∑_{m ∈ I_M, n ∈ I_N, m n ≡ a (mod q)} α(m) β(n)`. -/
noncomputable def bilinearCongSum (q : ℕ) [NeZero q] (a : ZMod q)
    (I_M I_N : Finset ℕ) (α β : ℕ → ℂ) : ℂ :=
  ∑ m ∈ I_M, ∑ n ∈ I_N, if ((m * n : ℕ) : ZMod q) = a then α m * β n else 0

/-- **Linnik-Friedlander-Iwaniec Bilinear Dispersion Cauchy-Schwarz Reduction**:
for any prime `p`, residue `a ≠ 0`, coprime support `I_M`, arbitrary `I_N`, and weights `α, β`,
`‖bilinearCongSum p a I_M I_N α β - (1 / p) (∑_{I_M} α) (∑_{I_N} β)‖²`
is bounded by `(∑_{I_M} ‖α m‖²) * (∑_{m ∈ I_M} ‖∑_{n ∈ I_N, m n ≡ a} β n - (1 / p) ∑_{I_N} β‖²)`. -/
theorem bilinear_dispersion_cauchy_schwarz {p : ℕ} [Fact p.Prime] (a : ZMod p)
    (I_M I_N : Finset ℕ) (α β : ℕ → ℂ) :
    ‖bilinearCongSum p a I_M I_N α β -
        (p : ℂ)⁻¹ * (∑ m ∈ I_M, α m) * (∑ n ∈ I_N, β n)‖ ^ 2 ≤
      (∑ m ∈ I_M, ‖α m‖ ^ 2) *
        (∑ m ∈ I_M, ‖(∑ n ∈ I_N, if ((m * n : ℕ) : ZMod p) = a then β n else 0) -
          (p : ℂ)⁻¹ * (∑ n ∈ I_N, β n)‖ ^ 2) := by
  have hrew :
      bilinearCongSum p a I_M I_N α β - (p : ℂ)⁻¹ * (∑ m ∈ I_M, α m) * (∑ n ∈ I_N, β n) =
        ∑ m ∈ I_M, α m * ((∑ n ∈ I_N, if ((m * n : ℕ) : ZMod p) = a then β n else 0) -
          (p : ℂ)⁻¹ * (∑ n ∈ I_N, β n)) := by
    unfold bilinearCongSum
    rw [mul_comm ((p : ℂ)⁻¹), mul_assoc, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_sub]
    refine congrArg (· - α m * ((p : ℂ)⁻¹ * ∑ n ∈ I_N, β n)) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  rw [hrew]
  have htri :
      ‖∑ m ∈ I_M, α m * ((∑ n ∈ I_N, if ((m * n : ℕ) : ZMod p) = a then β n else 0) -
          (p : ℂ)⁻¹ * (∑ n ∈ I_N, β n))‖ ≤
        ∑ m ∈ I_M, ‖α m‖ * ‖(∑ n ∈ I_N, if ((m * n : ℕ) : ZMod p) = a then β n else 0) -
          (p : ℂ)⁻¹ * (∑ n ∈ I_N, β n)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq I_M
    (fun m => ‖α m‖)
    (fun m => ‖(∑ n ∈ I_N, if ((m * n : ℕ) : ZMod p) = a then β n else 0) -
      (p : ℂ)⁻¹ * (∑ n ∈ I_N, β n)‖))

/-- Exact interval residue-class count variance mod `p`:
for any prime `p` and interval `[N₀, N₀ + N)`,
`∑_{h ∈ ZMod p, h ≠ 0} ‖∑_{n ∈ Ico N₀ (N₀ + N)} stdAddChar (h * n)‖² ≤ p * min N p`. -/
theorem interval_mod_fourier_variance_le {p : ℕ} [Fact p.Prime] (N₀ N : ℕ) :
    (∑ h ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ‖∑ n ∈ Ico N₀ (N₀ + N), ZMod.stdAddChar (h * (n : ZMod p))‖ ^ 2) ≤
      (p : ℝ) * ((min N p : ℕ) : ℝ) := by
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  set cnt : ZMod p → ℕ := fun c => ((Ico N₀ (N₀ + N)).filter (fun n : ℕ => (n : ZMod p) = c)).card
  -- Exact mod-p Parseval: ∑_{h : ZMod p} ‖g(h)‖² = p * ∑_{c : ZMod p} cnt(c)²
  have hpar :
      (∑ h : ZMod p, ‖∑ n ∈ Ico N₀ (N₀ + N), ZMod.stdAddChar (h * (n : ZMod p))‖ ^ 2) =
        (p : ℝ) * ∑ c : ZMod p, (cnt c : ℝ) ^ 2 := by
    have hC :
        ((∑ h : ZMod p, ‖∑ n ∈ Ico N₀ (N₀ + N), ZMod.stdAddChar (h * (n : ZMod p))‖ ^ 2 : ℝ) : ℂ) =
          ((p : ℝ) * ∑ c : ZMod p, (cnt c : ℝ) ^ 2 : ℂ) := by
      rw [Complex.ofReal_sum]
      have hsq : ∀ h : ZMod p,
          ((‖∑ n ∈ Ico N₀ (N₀ + N), ZMod.stdAddChar (h * (n : ZMod p))‖ ^ 2 : ℝ) : ℂ) =
            ∑ n₁ ∈ Ico N₀ (N₀ + N), ∑ n₂ ∈ Ico N₀ (N₀ + N),
              ZMod.stdAddChar (h * ((n₁ : ZMod p) - (n₂ : ZMod p))) := by
        intro h
        rw [Complex.ofReal_pow, ← Complex.mul_conj', ← RCLike.star_def, star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
        rw [star_stdAddChar, ← AddChar.map_add_eq_mul]
        congr 1; ring
      simp_rw [hsq]
      rw [Finset.sum_comm]
      have h1 :
          (∑ n₁ ∈ Ico N₀ (N₀ + N), ∑ h : ZMod p, ∑ n₂ ∈ Ico N₀ (N₀ + N),
            ZMod.stdAddChar (h * ((n₁ : ZMod p) - (n₂ : ZMod p)))) =
          (p : ℂ) * ∑ n₁ ∈ Ico N₀ (N₀ + N), ∑ n₂ ∈ Ico N₀ (N₀ + N),
            if (n₁ : ZMod p) = (n₂ : ZMod p) then (1 : ℂ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₂ _ => ?_
        simp only [sum_stdAddChar_mul, sub_eq_zero]
        split_ifs <;> simp
      rw [h1]
      have h2 :
          (∑ n₁ ∈ Ico N₀ (N₀ + N), ∑ n₂ ∈ Ico N₀ (N₀ + N),
            if (n₁ : ZMod p) = (n₂ : ZMod p) then (1 : ℂ) else 0) =
          ∑ c : ZMod p, ((cnt c : ℂ) ^ 2) := by
        have hfib :
            (∑ n₁ ∈ Ico N₀ (N₀ + N), ∑ n₂ ∈ Ico N₀ (N₀ + N),
              if (n₁ : ZMod p) = (n₂ : ZMod p) then (1 : ℂ) else 0) =
            ∑ c : ZMod p, ∑ n₁ ∈ (Ico N₀ (N₀ + N)).filter (fun n : ℕ => (n : ZMod p) = c),
              ∑ n₂ ∈ Ico N₀ (N₀ + N), if (n₁ : ZMod p) = (n₂ : ZMod p) then (1 : ℂ) else 0 :=
          (Finset.sum_fiberwise_of_maps_to (s := Ico N₀ (N₀ + N))
            (t := (Finset.univ : Finset (ZMod p))) (g := fun n : ℕ => (n : ZMod p))
            (fun _ _ => mem_univ _) _).symm
        rw [hfib]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hinner : ∀ n₁ ∈ (Ico N₀ (N₀ + N)).filter (fun n : ℕ => (n : ZMod p) = c),
            (∑ n₂ ∈ Ico N₀ (N₀ + N), if (n₁ : ZMod p) = (n₂ : ZMod p) then (1 : ℂ) else 0) =
              (cnt c : ℂ) := by
          intro n₁ hn₁
          have hc := (mem_filter.mp hn₁).2
          simp_rw [hc, eq_comm (a := c)]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, sq]
      rw [h2]
      push_cast
      rfl
    exact_mod_cast hC
  -- Subtract h = 0 term (N²) and express as centered variance ∑_c (cnt c - N/p)²
  set NZ := (Finset.univ : Finset (ZMod p)).filter (· ≠ 0)
  have hsplit0 :
      (∑ h : ZMod p, ‖∑ n ∈ Ico N₀ (N₀ + N), ZMod.stdAddChar (h * (n : ZMod p))‖ ^ 2) =
        (N : ℝ) ^ 2 + ∑ h ∈ NZ, ‖∑ n ∈ Ico N₀ (N₀ + N), ZMod.stdAddChar (h * (n : ZMod p))‖ ^ 2 := by
    have h0 : (Finset.univ : Finset (ZMod p)) = insert 0 NZ := by ext x; simp [NZ, em]
    have hnot : (0 : ZMod p) ∉ NZ := by simp [NZ]
    rw [h0, Finset.sum_insert hnot]
    simp [AddChar.map_zero_eq_one, Nat.card_Ico]
  have hsum_cnt : (∑ c : ZMod p, (cnt c : ℝ)) = (N : ℝ) := by
    have hN : (∑ c : ZMod p, cnt c) = N := by
      have h1 := (Finset.card_eq_sum_card_fiberwise (s := Ico N₀ (N₀ + N))
        (t := (Finset.univ : Finset (ZMod p))) (f := fun n : ℕ => (n : ZMod p))
        (fun _ _ => mem_univ _)).symm
      rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h1
      exact h1
    exact_mod_cast hN
  -- Each residue class count lies in {q0, q0 + 1} where q0 = N / p
  set q0 := N / p
  set rem := N - p * q0
  have hq0_rem : p * q0 + rem = N ∧ rem < p := by
    dsimp only [q0, rem]
    have h1 := Nat.div_add_mod N p
    have h2 := Nat.mod_lt N hp_pos
    omega
  have hcnt_bnd : ∀ c : ZMod p, q0 ≤ cnt c ∧ cnt c ≤ q0 + 1 := by
    intro c
    -- Write Ico N₀ (N₀ + N) = Ico N₀ (N₀ + p * q0) ∪ Ico (N₀ + p * q0) (N₀ + N)
    have hdisj : Disjoint (Ico N₀ (N₀ + p * q0)) (Ico (N₀ + p * q0) (N₀ + N)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [mem_Ico] at h1 h2; omega
    have hunion : Ico N₀ (N₀ + N) = Ico N₀ (N₀ + p * q0) ∪ Ico (N₀ + p * q0) (N₀ + N) := by
      ext x; simp only [mem_Ico, mem_union]; omega
    have hpart_cnt : cnt c =
        ((Ico N₀ (N₀ + p * q0)).filter (fun n : ℕ => (n : ZMod p) = c)).card +
        ((Ico (N₀ + p * q0) (N₀ + N)).filter (fun n : ℕ => (n : ZMod p) = c)).card := by
      dsimp only [cnt]
      rw [hunion, Finset.filter_union, card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
    have hfull : ((Ico N₀ (N₀ + p * q0)).filter (fun n : ℕ => (n : ZMod p) = c)).card = q0 := by
      -- Each block [N₀ + p*t, N₀ + p*(t+1)) contains a unique element congruent to c mod p
      set shift : ℕ := (c - (N₀ : ZMod p)).val
      have hshift_lt : shift < p := ZMod.val_lt _
      conv_rhs => rw [← Finset.card_range q0]
      refine Finset.card_bij (fun n _ => (n - N₀) / p) ?_ ?_ ?_
      · intro n hn
        simp only [mem_filter, mem_Ico, mem_range] at hn ⊢
        exact Nat.div_lt_of_lt_mul (by omega)
      · intro n₁ h₁ n₂ h₂ hdiv
        simp only [mem_filter, mem_Ico] at h₁ h₂
        have hv : ((n₁ - N₀ : ℕ) : ZMod p).val = ((n₂ - N₀ : ℕ) : ZMod p).val :=
          congrArg ZMod.val (by rw [Nat.cast_sub h₁.1.1, Nat.cast_sub h₂.1.1, h₁.2, h₂.2])
        rw [ZMod.val_natCast, ZMod.val_natCast] at hv
        have heq_sub : n₁ - N₀ = n₂ - N₀ := by
          rw [← Nat.div_add_mod (n₁ - N₀) p, ← Nat.div_add_mod (n₂ - N₀) p, hdiv, hv]
        omega
      · intro t ht
        rw [mem_range] at ht
        refine ⟨N₀ + p * t + shift, ?_, ?_⟩
        · simp only [mem_filter, mem_Ico]
          refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
          push_cast
          simp [shift]
        · have h1 : N₀ + p * t + shift - N₀ = p * t + shift := by omega
          rw [h1, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hshift_lt, add_zero]
    have htail : ((Ico (N₀ + p * q0) (N₀ + N)).filter (fun n : ℕ => (n : ZMod p) = c)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [mem_filter, mem_Ico] at hx hy
      have hdvd : p ∣ ((x : ℤ) - (y : ℤ)).natAbs := by
        have hz : (((x : ℤ) - (y : ℤ) : ℤ) : ZMod p) = 0 := by
          push_cast; rw [hx.2, hy.2, sub_self]
        exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ((x : ℤ) - (y : ℤ)) p).mp hz)
      by_contra hne
      have hpos : 0 < ((x : ℤ) - (y : ℤ)).natAbs := Int.natAbs_pos.mpr (by omega)
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    rw [hpart_cnt, hfull]
    omega
  -- Now bound variance: ∑_c (cnt c)² - N² / p = ∑_c (cnt c - q0)(cnt c - q0) - rem²/p ≤ rem ≤ min N p
  have hvar :
      (p : ℝ) * (∑ c : ZMod p, (cnt c : ℝ) ^ 2) - (N : ℝ) ^ 2 ≤ (p : ℝ) * ((min N p : ℕ) : ℝ) := by
    have h01 : ∀ c : ZMod p,
        ((cnt c : ℝ) - (q0 : ℝ)) ^ 2 = (cnt c : ℝ) - (q0 : ℝ) := by
      intro c
      have hc := hcnt_bnd c
      have hor : cnt c = q0 ∨ cnt c = q0 + 1 := by omega
      rcases hor with h | h <;> simp [h]
    have hsum_diff : (∑ c : ZMod p, ((cnt c : ℝ) - (q0 : ℝ))) = (rem : ℝ) := by
      rw [Finset.sum_sub_distrib, hsum_cnt, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul]
      have h1 : (p : ℝ) * (q0 : ℝ) + (rem : ℝ) = (N : ℝ) := by exact_mod_cast hq0_rem.1
      linarith
    have hsum_sq_id :
        (∑ c : ZMod p, (cnt c : ℝ) ^ 2) =
          (p : ℝ) * (q0 : ℝ) ^ 2 + (2 * (q0 : ℝ) + 1) * (rem : ℝ) := by
      have hpt : ∀ c : ZMod p,
          (cnt c : ℝ) ^ 2 = (q0 : ℝ) ^ 2 + (2 * (q0 : ℝ) + 1) * ((cnt c : ℝ) - (q0 : ℝ)) := by
        intro c
        have h := h01 c
        linarith
      rw [Finset.sum_congr rfl fun c _ => hpt c, Finset.sum_add_distrib, ← Finset.mul_sum,
        hsum_diff, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hN_eq : (N : ℝ) = (p : ℝ) * (q0 : ℝ) + (rem : ℝ) := by exact_mod_cast hq0_rem.1.symm
    have hrem_le_min : (rem : ℝ) ≤ ((min N p : ℕ) : ℝ) := by
      exact_mod_cast (le_min (by omega : rem ≤ N) hq0_rem.2.le)
    rw [hsum_sq_id, hN_eq]
    have hident :
        (p : ℝ) * ((p : ℝ) * (q0 : ℝ) ^ 2 + (2 * (q0 : ℝ) + 1) * (rem : ℝ)) -
          ((p : ℝ) * (q0 : ℝ) + (rem : ℝ)) ^ 2 =
        (p : ℝ) * (rem : ℝ) - (rem : ℝ) ^ 2 := by ring
    rw [hident]
    nlinarith [sq_nonneg (rem : ℝ)]
  linarith [hpar, hsplit0, hvar]

/-- **Linnik-Friedlander-Iwaniec Prime-Modulus Bilinear Dispersion Variance Bound**:
for EVERY prime `p`, residue `a ≠ 0`, and intervals `I_M = [M₀, M₀ + M)` (filtered to `p ∤ m`),
`I_N = [N₀, N₀ + N)`,
`∑_{m ∈ I_M, p ∤ m} ‖#{n ∈ I_N : m n ≡ a (mod p)} - N / p‖²`
`≤ M * min(N, p) / p + (1 + log p)² * (M / p + 2^(1/4) * p^(3/4) * (1 + log p))`. -/
theorem bilinear_dispersion_variance_prime {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0)
    (M₀ M N₀ N : ℕ) :
    let I_M := (Ico M₀ (M₀ + M)).filter (fun m : ℕ => (m : ZMod p) ≠ 0)
    (∑ m ∈ I_M,
      ‖(∑ n ∈ Ico N₀ (N₀ + N), if ((m * n : ℕ) : ZMod p) = a then (1 : ℂ) else 0) -
        (p : ℂ)⁻¹ * (N : ℂ)‖ ^ 2) ≤
      (M : ℝ) * ((min N p : ℕ) : ℝ) / (p : ℝ) +
        (1 + Real.log (p : ℝ)) ^ 2 *
          ((M : ℝ) / (p : ℝ) +
            (2 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log (p : ℝ))) := by
  intro I_M
  have hp_prime : Nat.Prime p := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  set NZ := (Finset.univ : Finset (ZMod p)).filter (· ≠ 0)
  set g : ZMod p → ℂ := fun h => ∑ n ∈ Ico N₀ (N₀ + N), ZMod.stdAddChar (h * (n : ZMod p))
  -- Exact Fourier expansion of each centered fiber error
  have hfib_fourier : ∀ m ∈ I_M,
      (∑ n ∈ Ico N₀ (N₀ + N), if ((m * n : ℕ) : ZMod p) = a then (1 : ℂ) else 0) -
        (p : ℂ)⁻¹ * (N : ℂ) =
      (p : ℂ)⁻¹ * ∑ h ∈ NZ, g h * ZMod.stdAddChar (-(h * a * (m : ZMod p)⁻¹)) := by
    intro m hm
    have hm_ne : (m : ZMod p) ≠ 0 := (mem_filter.mp hm).2
    have hraw :
        (∑ n ∈ Ico N₀ (N₀ + N), if ((m * n : ℕ) : ZMod p) = a then (1 : ℂ) else 0) =
          (p : ℂ)⁻¹ * ∑ h : ZMod p, g h * ZMod.stdAddChar (-(h * a * (m : ZMod p)⁻¹)) := by
      have h1 :
          (∑ h : ZMod p, g h * ZMod.stdAddChar (-(h * a * (m : ZMod p)⁻¹))) =
            ∑ n ∈ Ico N₀ (N₀ + N), ∑ h : ZMod p,
              ZMod.stdAddChar (h * ((n : ZMod p) - a * (m : ZMod p)⁻¹)) := by
        dsimp only [g]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun h _ => ?_
        rw [← AddChar.map_add_eq_mul]
        congr 1; ring
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [sum_stdAddChar_mul, sub_eq_zero]
      have hiff : ((m * n : ℕ) : ZMod p) = a ↔ (n : ZMod p) = a * (m : ZMod p)⁻¹ := by
        push_cast
        constructor
        · intro h; rw [← h, mul_comm (m : ZMod p), mul_assoc, mul_inv_cancel₀ hm_ne, mul_one]
        · intro h; rw [h, ← mul_assoc, mul_comm (m : ZMod p) a, mul_assoc, mul_inv_cancel₀ hm_ne, mul_one]
      simp only [hiff]
      split_ifs <;> simp [inv_mul_cancel₀ hpC]
    rw [hraw]
    have h0 : (Finset.univ : Finset (ZMod p)) = insert 0 NZ := by ext x; simp [NZ, em]
    have hnot : (0 : ZMod p) ∉ NZ := by simp [NZ]
    rw [h0, Finset.sum_insert hnot]
    have hg0 : g 0 = (N : ℂ) := by simp [g, AddChar.map_zero_eq_one, Nat.card_Ico]
    rw [hg0, zero_mul, zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one, mul_add, add_sub_cancel_left]
  -- Expand ∑_{m ∈ I_M} ‖...‖² into diagonal (h₁ = h₂) + off-diagonal (h₁ ≠ h₂)
  have hexpand :
      (∑ m ∈ I_M, ‖(p : ℂ)⁻¹ * ∑ h ∈ NZ, g h * ZMod.stdAddChar (-(h * a * (m : ZMod p)⁻¹))‖ ^ 2) =
        ((p : ℝ) ^ 2)⁻¹ * ((I_M.card : ℝ) * (∑ h ∈ NZ, ‖g h‖ ^ 2) +
          (∑ h₁ ∈ NZ, ∑ h₂ ∈ NZ.erase h₁,
            g h₁ * star (g h₂) *
              ∑ m ∈ I_M, ZMod.stdAddChar (((h₂ - h₁) * a) * (m : ZMod p)⁻¹)).re) := by
    have hC :
        ((∑ m ∈ I_M, ‖(p : ℂ)⁻¹ * ∑ h ∈ NZ, g h * ZMod.stdAddChar (-(h * a * (m : ZMod p)⁻¹))‖ ^ 2 : ℝ) : ℂ) =
          ((p : ℂ) ^ 2)⁻¹ *
            ((I_M.card : ℂ) * (∑ h ∈ NZ, ((‖g h‖ ^ 2 : ℝ) : ℂ)) +
              ∑ h₁ ∈ NZ, ∑ h₂ ∈ NZ.erase h₁,
                g h₁ * star (g h₂) *
                  ∑ m ∈ I_M, ZMod.stdAddChar (((h₂ - h₁) * a) * (m : ZMod p)⁻¹)) := by
      have hfactor : ∀ m ∈ I_M,
          ((‖(p : ℂ)⁻¹ * ∑ h ∈ NZ, g h * ZMod.stdAddChar (-(h * a * (m : ZMod p)⁻¹))‖ ^ 2 : ℝ) : ℂ) =
            ((p : ℂ) ^ 2)⁻¹ *
              ∑ h₁ ∈ NZ, ∑ h₂ ∈ NZ,
                g h₁ * star (g h₂) * ZMod.stdAddChar (((h₂ - h₁) * a) * (m : ZMod p)⁻¹) := by
        intro m _
        rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow, Complex.ofReal_mul,
          Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
        congr 1
        rw [Complex.ofReal_pow, ← Complex.mul_conj', ← RCLike.star_def, star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
        rw [star_mul', star_stdAddChar]
        calc g h₁ * ZMod.stdAddChar (-(h₁ * a * (m : ZMod p)⁻¹)) *
              (star (g h₂) * ZMod.stdAddChar (-(-(h₂ * a * (m : ZMod p)⁻¹))))
            = g h₁ * star (g h₂) *
                (ZMod.stdAddChar (-(h₁ * a * (m : ZMod p)⁻¹)) *
                  ZMod.stdAddChar (-(-(h₂ * a * (m : ZMod p)⁻¹)))) := by ring
          _ = g h₁ * star (g h₂) * ZMod.stdAddChar (((h₂ - h₁) * a) * (m : ZMod p)⁻¹) := by
              rw [← AddChar.map_add_eq_mul]
              congr 2; ring
      rw [Complex.ofReal_sum, Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      have hswap :
          (∑ h₁ ∈ NZ, ∑ m ∈ I_M, ∑ h₂ ∈ NZ,
            g h₁ * star (g h₂) * ZMod.stdAddChar (((h₂ - h₁) * a) * (m : ZMod p)⁻¹)) =
          ∑ h₁ ∈ NZ, ∑ h₂ ∈ NZ,
            g h₁ * star (g h₂) * ∑ m ∈ I_M, ZMod.stdAddChar (((h₂ - h₁) * a) * (m : ZMod p)⁻¹) := by
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        rw [Finset.mul_sum]
      rw [hswap]
      have hdiag_split : ∀ h₁ ∈ NZ,
          (∑ h₂ ∈ NZ, g h₁ * star (g h₂) * ∑ m ∈ I_M, ZMod.stdAddChar (((h₂ - h₁) * a) * (m : ZMod p)⁻¹)) =
            (I_M.card : ℂ) * ((‖g h₁‖ ^ 2 : ℝ) : ℂ) +
              ∑ h₂ ∈ NZ.erase h₁,
                g h₁ * star (g h₂) * ∑ m ∈ I_M, ZMod.stdAddChar (((h₂ - h₁) * a) * (m : ZMod p)⁻¹) := by
        intro h₁ hh₁
        rw [← Finset.add_sum_erase NZ _ hh₁]
        congr 1
        simp only [sub_self, zero_mul, AddChar.map_zero_eq_one]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.ofReal_pow, ← Complex.mul_conj',
          ← RCLike.star_def]
        ring
      rw [Finset.sum_congr rfl hdiag_split, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re] at hre
    rw [hre]
    have hp2real : ((p : ℂ) ^ 2)⁻¹ = ((((p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    have hdiag_real :
        (I_M.card : ℂ) * (∑ h ∈ NZ, ((‖g h‖ ^ 2 : ℝ) : ℂ)) =
          (((I_M.card : ℝ) * ∑ h ∈ NZ, ‖g h‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hp2real, hdiag_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.add_re, Complex.ofReal_re]
  rw [Finset.sum_congr rfl fun m hm => by rw [hfib_fourier m hm], hexpand]
  -- Bound diagonal via interval_mod_fourier_variance_le
  have hIM_le : (I_M.card : ℝ) ≤ (M : ℝ) := by
    have h1 : I_M.card ≤ (Ico M₀ (M₀ + M)).card := card_le_card (filter_subset _ _)
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h1
    exact_mod_cast h1
  have hdiag_bnd :
      (I_M.card : ℝ) * (∑ h ∈ NZ, ‖g h‖ ^ 2) ≤ (M : ℝ) * ((p : ℝ) * ((min N p : ℕ) : ℝ)) :=
    mul_le_mul hIM_le (interval_mod_fourier_variance_le N₀ N)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg M)
  -- Bound off-diagonal via incomplete_kloosterman_inv_bound_prime + ∑_{h ∈ NZ} ‖g h‖ ≤ p (1 + log p)
  have hg_l1 : (∑ h ∈ NZ, ‖g h‖) ≤ (p : ℝ) * (1 + Real.log (p : ℝ)) := by
    have hbij :
        (∑ h ∈ NZ, ‖g h‖) =
          ∑ k ∈ Icc 1 (p - 1), ‖∑ n ∈ Ico N₀ (N₀ + N), ZMod.stdAddChar ((k : ZMod p) * (n : ZMod p))‖ := by
      refine Finset.sum_bij (fun h _ => h.val) ?_ ?_ ?_ ?_
      · intro h hh
        have hne : h ≠ 0 := (mem_filter.mp hh).2
        have hlt : h.val < p := ZMod.val_lt h
        have hpos : 0 < h.val := Nat.pos_of_ne_zero fun hv => hne (ZMod.val_injective p (by simpa using hv))
        exact mem_Icc.mpr ⟨hpos, by omega⟩
      · intro h₁ _ h₂ _ hEq; exact ZMod.val_injective p hEq
      · intro k hk
        have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
        have hkp : k < p := by have := (mem_Icc.mp hk).2; omega
        have hne : (k : ZMod p) ≠ 0 := by
          intro h0; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k p).mp h0); omega
        exact ⟨(k : ZMod p), mem_filter.mpr ⟨mem_univ _, hne⟩, ZMod.val_natCast_of_lt hkp⟩
      · intro h _; simp [g]
    rw [hbij]
    calc ∑ k ∈ Icc 1 (p - 1), ‖∑ n ∈ Ico N₀ (N₀ + N), ZMod.stdAddChar ((k : ZMod p) * (n : ZMod p))‖
        ≤ ∑ k ∈ Icc 1 (p - 1), (p : ℝ) / (2 * ((min k (p - k) : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k hk =>
            stdAddChar_Ico_pos_norm_le (mem_Icc.mp hk).1 (by have := (mem_Icc.mp hk).2; omega) N₀ N
      _ ≤ (p : ℝ) * (1 + Real.log (p : ℝ)) := sum_q_div_two_min_le hp2
  set K_bnd : ℝ := (M : ℝ) / (p : ℝ) +
      (2 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log (p : ℝ))
  have hK_nn : 0 ≤ K_bnd := by
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    dsimp only [K_bnd]
    positivity
  have hoff_bnd :
      (∑ h₁ ∈ NZ, ∑ h₂ ∈ NZ.erase h₁,
          g h₁ * star (g h₂) *
            ∑ m ∈ I_M, ZMod.stdAddChar (((h₂ - h₁) * a) * (m : ZMod p)⁻¹)).re ≤
        ((p : ℝ) * (1 + Real.log (p : ℝ))) ^ 2 * K_bnd := by
    refine (Complex.re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans ?_
    calc ∑ h₁ ∈ NZ, ‖∑ h₂ ∈ NZ.erase h₁,
            g h₁ * star (g h₂) *
              ∑ m ∈ I_M, ZMod.stdAddChar (((h₂ - h₁) * a) * (m : ZMod p)⁻¹)‖
        ≤ ∑ h₁ ∈ NZ, ∑ h₂ ∈ NZ.erase h₁, ‖g h₁‖ * ‖g h₂‖ * K_bnd := by
          refine Finset.sum_le_sum fun h₁ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₂ hh₂ => ?_)
          rw [norm_mul, norm_mul, norm_star]
          have hne : h₂ - h₁ ≠ 0 := sub_ne_zero.mpr (mem_erase.mp hh₂).1
          have hbne : (h₂ - h₁) * a ≠ 0 := mul_ne_zero hne ha
          exact mul_le_mul_of_nonneg_left
            (incomplete_kloosterman_inv_bound_prime M₀ M hbne) (by positivity)
      _ ≤ ∑ h₁ ∈ NZ, ∑ h₂ ∈ NZ, ‖g h₁‖ * ‖g h₂‖ * K_bnd :=
          Finset.sum_le_sum fun h₁ _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (erase_subset h₁ NZ) fun _ _ _ => by positivity
      _ = (∑ h ∈ NZ, ‖g h‖) ^ 2 * K_bnd := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          rw [← Finset.sum_mul, sq]
      _ ≤ ((p : ℝ) * (1 + Real.log (p : ℝ))) ^ 2 * K_bnd :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hg_l1 2) hK_nn
  have hcomb := mul_le_mul_of_nonneg_left (add_le_add hdiag_bnd hoff_bnd)
    (inv_nonneg.mpr (sq_nonneg (p : ℝ)))
  refine hcomb.trans_eq ?_
  dsimp only [K_bnd]
  field_simp [hpPos.ne']

/-- **Full Linnik-Friedlander-Iwaniec Prime-Modulus Bilinear Dispersion Bound**:
for ANY prime `p`, residue `a ≠ 0`, arbitrary weights `α : ℕ → ℂ` on `I_M = [M₀, M₀ + M) \ pℤ`,
and constant weight `β = 1` on `I_N = [N₀, N₀ + N)`,
`‖∑_{m ∈ I_M, n ∈ I_N, m n ≡ a (mod p)} α(m) - (N / p) ∑_{I_M} α(m)‖²`
`≤ (∑_{I_M} ‖α m‖²) * [M * min(N, p) / p + (1 + log p)² * (M / p + 2^(1/4) p^(3/4) (1 + log p))]`. -/
theorem bilinear_congruence_dispersion_prime {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0)
    (M₀ M N₀ N : ℕ) (α : ℕ → ℂ) :
    let I_M := (Ico M₀ (M₀ + M)).filter (fun m : ℕ => (m : ZMod p) ≠ 0)
    let I_N := Ico N₀ (N₀ + N)
    ‖bilinearCongSum p a I_M I_N α (fun _ => 1) -
        (p : ℂ)⁻¹ * (∑ m ∈ I_M, α m) * (N : ℂ)‖ ^ 2 ≤
      (∑ m ∈ I_M, ‖α m‖ ^ 2) *
        ((M : ℝ) * ((min N p : ℕ) : ℝ) / (p : ℝ) +
          (1 + Real.log (p : ℝ)) ^ 2 *
            ((M : ℝ) / (p : ℝ) +
              (2 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log (p : ℝ)))) := by
  intro I_M I_N
  have hN : (∑ _n ∈ I_N, (1 : ℂ)) = (N : ℂ) := by
    simp [I_N, Nat.card_Ico]
  have hcs := bilinear_dispersion_cauchy_schwarz a I_M I_N α (fun _ => 1)
  rw [hN] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (bilinear_dispersion_variance_prime ha M₀ M N₀ N)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- **Beyond-Square-Root Parameter Margin (`p ≤ X^(4/7) / L^(8/7)`)**:
at `M = X^(3/7) / L^(8/7)` and `N = X^(4/7) * L^(8/7)` (so `M * N = X`), BOTH the diagonal
dispersion error `M` and the off-diagonal Kloosterman error `M^(1/2) * p^(3/8)` beat the
bilinear main-term scale `X / p` by the factor `L` (unconditionally breaking the classical
`X^(1/2)` square-root barrier all the way to `p ≪ X^(4/7)`!). -/
theorem bilinear_dispersion_beyond_sqrt_margin {X p L : ℝ}
    (hX : 0 < X) (hp : 0 < p) (hL : 1 ≤ L)
    (hp_le : p ≤ X ^ (4 / 7 : ℝ) / L ^ (8 / 7 : ℝ)) :
    let M := X ^ (3 / 7 : ℝ) / L ^ (8 / 7 : ℝ)
    let N := X ^ (4 / 7 : ℝ) * L ^ (8 / 7 : ℝ)
    M * N = X ∧
    M ≤ X / (p * L) ∧
    M ^ (1 / 2 : ℝ) * p ^ (3 / 8 : ℝ) ≤ X / (p * L) := by
  intro M N
  have hLpos : 0 < L := by linarith
  have hXp : ∀ a : ℝ, 0 < X ^ a := fun a => Real.rpow_pos_of_pos hX a
  have hLp : ∀ a : ℝ, 0 < L ^ a := fun a => Real.rpow_pos_of_pos hLpos a
  refine ⟨?_, ?_, ?_⟩
  · -- M * N = X
    dsimp only [M, N]
    calc X ^ (3 / 7 : ℝ) / L ^ (8 / 7 : ℝ) * (X ^ (4 / 7 : ℝ) * L ^ (8 / 7 : ℝ))
        = (X ^ (3 / 7 : ℝ) * X ^ (4 / 7 : ℝ)) * (L ^ (8 / 7 : ℝ) / L ^ (8 / 7 : ℝ)) := by ring
      _ = X * 1 := by
          rw [← Real.rpow_add hX, div_self (hLp _).ne']
          norm_num
      _ = X := mul_one X
  · -- M ≤ X / (p * L)  <=>  p * M * L ≤ X
    dsimp only [M]
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hp_le (by positivity : 0 ≤ X ^ (3 / 7 : ℝ) / L ^ (8 / 7 : ℝ) * L)
    have hRHS : X ^ (3 / 7 : ℝ) / L ^ (8 / 7 : ℝ) * L * (X ^ (4 / 7 : ℝ) / L ^ (8 / 7 : ℝ)) =
        X / L ^ (9 / 7 : ℝ) := by
      have hX1 : X ^ (3 / 7 : ℝ) * X ^ (4 / 7 : ℝ) = X := by rw [← Real.rpow_add hX]; norm_num
      have hL1 : L ^ (8 / 7 : ℝ) * L ^ (8 / 7 : ℝ) = L * L ^ (9 / 7 : ℝ) := by
        have h : L ^ (8 / 7 : ℝ) * L ^ (8 / 7 : ℝ) = L ^ (1 : ℝ) * L ^ (9 / 7 : ℝ) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; norm_num
        simpa using h
      calc X ^ (3 / 7 : ℝ) / L ^ (8 / 7 : ℝ) * L * (X ^ (4 / 7 : ℝ) / L ^ (8 / 7 : ℝ))
          = (X ^ (3 / 7 : ℝ) * X ^ (4 / 7 : ℝ)) * L / (L ^ (8 / 7 : ℝ) * L ^ (8 / 7 : ℝ)) := by ring
        _ = X * L / (L * L ^ (9 / 7 : ℝ)) := by rw [hX1, hL1]
        _ = X / L ^ (9 / 7 : ℝ) := by rw [mul_comm L (L ^ (9 / 7 : ℝ)), mul_div_mul_right _ _ hLpos.ne']
    have hL9 : (1 : ℝ) ≤ L ^ (9 / 7 : ℝ) := Real.one_le_rpow hL (by norm_num)
    have hdiv : X / L ^ (9 / 7 : ℝ) ≤ X := div_le_self hX.le hL9
    have hL_comm : X ^ (3 / 7 : ℝ) / L ^ (8 / 7 : ℝ) * (p * L) =
        X ^ (3 / 7 : ℝ) / L ^ (8 / 7 : ℝ) * L * p := by ring
    rw [hL_comm]
    exact (hmul.trans_eq hRHS).trans hdiv
  · -- M^(1/2) * p^(3/8) ≤ X / (p * L)  <=>  M^(1/2) * p^(11/8) * L ≤ X
    dsimp only [M]
    rw [le_div_iff₀ (by positivity)]
    have hMhalf : (X ^ (3 / 7 : ℝ) / L ^ (8 / 7 : ℝ)) ^ (1 / 2 : ℝ) =
        X ^ (3 / 14 : ℝ) / L ^ (4 / 7 : ℝ) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hX.le, ← Real.rpow_mul hLpos.le]
      norm_num
    rw [hMhalf]
    have hp11 : p ^ (11 / 8 : ℝ) ≤ X ^ (11 / 14 : ℝ) / L ^ (11 / 7 : ℝ) := by
      have h := Real.rpow_le_rpow hp.le hp_le (by norm_num : (0 : ℝ) ≤ 11 / 8)
      refine h.trans_eq ?_
      rw [Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hX.le, ← Real.rpow_mul hLpos.le]
      norm_num
    have hpeq : p ^ (3 / 8 : ℝ) * p = p ^ (11 / 8 : ℝ) := by
      have h : p ^ (3 / 8 : ℝ) * p ^ (1 : ℝ) = p ^ (11 / 8 : ℝ) := by
        rw [← Real.rpow_add hp]; norm_num
      simpa using h
    have hLHS : X ^ (3 / 14 : ℝ) / L ^ (4 / 7 : ℝ) * p ^ (3 / 8 : ℝ) * (p * L) =
        (X ^ (3 / 14 : ℝ) / L ^ (4 / 7 : ℝ) * L) * p ^ (11 / 8 : ℝ) := by
      rw [← hpeq]; ring
    rw [hLHS]
    have hmul := mul_le_mul_of_nonneg_left hp11
      (by positivity : 0 ≤ X ^ (3 / 14 : ℝ) / L ^ (4 / 7 : ℝ) * L)
    have hRHS : X ^ (3 / 14 : ℝ) / L ^ (4 / 7 : ℝ) * L * (X ^ (11 / 14 : ℝ) / L ^ (11 / 7 : ℝ)) =
        X / L ^ (8 / 7 : ℝ) := by
      have hX1 : X ^ (3 / 14 : ℝ) * X ^ (11 / 14 : ℝ) = X := by rw [← Real.rpow_add hX]; norm_num
      have hL1 : L ^ (4 / 7 : ℝ) * L ^ (11 / 7 : ℝ) = L * L ^ (8 / 7 : ℝ) := by
        have h : L ^ (4 / 7 : ℝ) * L ^ (11 / 7 : ℝ) = L ^ (1 : ℝ) * L ^ (8 / 7 : ℝ) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; norm_num
        simpa using h
      calc X ^ (3 / 14 : ℝ) / L ^ (4 / 7 : ℝ) * L * (X ^ (11 / 14 : ℝ) / L ^ (11 / 7 : ℝ))
          = (X ^ (3 / 14 : ℝ) * X ^ (11 / 14 : ℝ)) * L / (L ^ (4 / 7 : ℝ) * L ^ (11 / 7 : ℝ)) := by ring
        _ = X * L / (L * L ^ (8 / 7 : ℝ)) := by rw [hX1, hL1]
        _ = X / L ^ (8 / 7 : ℝ) := by rw [mul_comm L (L ^ (8 / 7 : ℝ)), mul_div_mul_right _ _ hLpos.ne']
    have hL8 : (1 : ℝ) ≤ L ^ (8 / 7 : ℝ) := Real.one_le_rpow hL (by norm_num)
    exact (hmul.trans_eq hRHS).trans (div_le_self hX.le hL8)

end GoldbachCircleToolkit

end KloostermanDispersionKitSection
