/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 Weyl Differencing & All-Degree Hua Lemma Toolkit.

Contents:
  - Section 1: Discrete forward difference operator `fwdDiff` and iterated `j`-fold
    forward differences `iterFwdDiff` on `ℤ[X]`, exact divisibility by `∏ h_i`,
    and exact degree/leading-coefficient reduction (`deg(Δ_h P) = k - j`,
    `lc(Δ_h P) = k.descFactorial j * (∏ h_i) * lc(P)`).
  - Section 2: Weyl shrunk intervals `weylInterval`, exact one-step squaring identity
    `weyl_sq_eq_sum_diff`, and the exact iterated Weyl differencing hierarchy
    (both signed real form `weyl_differencing_signed` for Hua's lemma and
    norm form `weyl_differencing_norm` for minor-arc exponential sums).
  - Section 3: Explicit all-degree (`k ≥ 2`) Weyl minor-arc exponential sum inequality
    (`weyl_minor_arc_pow_bound` and `weyl_minor_arc_clean_bound`), obtained by wiring
    iterated Weyl differencing directly into `ArithProgCircleKit.apGeomSum_norm_le_kernel`
    and `VinogradovReciprocalKit.vinogradov_reciprocal_sum`, plus the zero-divisor-loss
    quadratic specialization `weyl_quadratic_minor_arc_bound`.
  - Section 4: Exact even-moment Parseval identity (`integral_norm_weylSum_pow_mul_phase`)
    and full-degree (`k ≥ 2`, `1 ≤ j ≤ k`) Hua's Lemma (`hua_lemma_all_degrees`):
      `∫_0^1 ‖S_P(α)‖^(2^j) dα ≤ huaConst k T j * L^(2^j - j)`.
  - Section 5: Direct bridge to `PolynomialEnergyKit.polyEnergy` (`hua_polyEnergy_all_degrees`),
    concrete value-capped form (`hua_lemma_of_abs_bound`), and cubic 8th-moment corollary
    (`hua_cubic_eighth_moment`: `∫_0^1 ‖S_P(α)‖^8 dα ≤ huaConst 3 T 3 * L^5`).

Depends ONLY on Mathlib and GoldbachCircleToolkit modules
(zero external axioms; strictly [propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib
import GoldbachCircleToolkit.AnalyticTricksKit
import GoldbachCircleToolkit.VinogradovReciprocalKit
import GoldbachCircleToolkit.FejerSamplingKit
import GoldbachCircleToolkit.LinnikZeroDiagMajorantKit
import GoldbachCircleToolkit.ArithProgCircleKit
import GoldbachCircleToolkit.PolynomialEnergyKit

section WeylDifferencingHuaKitSection

open Finset Real MeasureTheory AddCircle
open scoped ComplexConjugate BigOperators Classical

namespace GoldbachCircleToolkit

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ## Section 1: Discrete Forward Difference Operator & Iterated Differences on `ℤ[X]` -/

/-- One-step discrete forward difference of an integer polynomial:
`fwdDiff h P (X) = P(X + h) - P(X)`. -/
noncomputable def fwdDiff (h : ℤ) (P : Polynomial ℤ) : Polynomial ℤ :=
  P.comp (Polynomial.X + Polynomial.C h) - P

theorem fwdDiff_eval (h : ℤ) (P : Polynomial ℤ) (x : ℤ) :
    (fwdDiff h P).eval x = P.eval (x + h) - P.eval x := by
  unfold fwdDiff
  simp [Polynomial.eval_comp]

theorem fwdDiff_zero (P : Polynomial ℤ) : fwdDiff 0 P = 0 := by
  unfold fwdDiff
  simp

theorem fwdDiff_zero_poly (h : ℤ) : fwdDiff h 0 = 0 := by
  unfold fwdDiff
  simp

theorem fwdDiff_C_mul (h c : ℤ) (P : Polynomial ℤ) :
    fwdDiff h (Polynomial.C c * P) = Polynomial.C c * fwdDiff h P := by
  unfold fwdDiff
  rw [Polynomial.mul_comp, Polynomial.C_comp, mul_sub]

private theorem poly_finset_sum_comp {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℤ) (q : Polynomial ℤ) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.add_comp, ih, Finset.sum_insert ha]

/-- Divisibility property: `C h` always divides `P(X + h) - P(X)` in `ℤ[X]`. -/
theorem fwdDiff_dvd_C (h : ℤ) (P : Polynomial ℤ) :
    Polynomial.C h ∣ fwdDiff h P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : fwdDiff h (p + q) = fwdDiff h p + fwdDiff h q := by
      unfold fwdDiff
      rw [Polynomial.add_comp]
      exact add_sub_add_comm _ _ _ _
    rw [hadd]
    exact dvd_add hp hq
  | monomial n a =>
    have hmon : fwdDiff h (Polynomial.monomial n a) =
        Polynomial.C a * ((Polynomial.X + Polynomial.C h) ^ n - Polynomial.X ^ n) := by
      unfold fwdDiff
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, mul_sub]
    rw [hmon]
    refine dvd_mul_of_dvd_right ?_ _
    simpa only [add_sub_cancel_left] using
      sub_dvd_pow_sub_pow ((Polynomial.X : Polynomial ℤ) + Polynomial.C h)
        (Polynomial.X : Polynomial ℤ) n

private theorem coeff_X_add_C_pow_weyl (e : ℤ) (i k : ℕ) :
    ((Polynomial.X + Polynomial.C e) ^ i).coeff k =
      if k ≤ i then e ^ (i - k) * (i.choose k : ℤ) else 0 := by
  rw [add_pow, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]
  have hterm : ∀ j ∈ range (i + 1),
      (Polynomial.X ^ j * Polynomial.C e ^ (i - j) * (i.choose j : Polynomial ℤ)).coeff k =
        if j = k then e ^ (i - k) * (i.choose k : ℤ) else 0 := by
    intro j _
    have hC : Polynomial.C e ^ (i - j) * (i.choose j : Polynomial ℤ) =
        Polynomial.C (e ^ (i - j) * (i.choose j : ℤ)) := by
      rw [← Polynomial.C_pow, ← map_natCast Polynomial.C, ← Polynomial.C_mul]
    rw [mul_assoc, hC, mul_comm, Polynomial.coeff_C_mul_X_pow]
    by_cases hjk : j = k
    · subst hjk
      simp
    · have hkj : k ≠ j := fun h => hjk h.symm
      simp [hjk, hkj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hki : k ≤ i
  · have hmem : k ∈ range (i + 1) := mem_range.mpr (by omega)
    simp [hki, hmem]
  · have hnot : k ∉ range (i + 1) := by
      simp only [mem_range]
      omega
    simp [hki, hnot]

private theorem coeff_comp_X_add_C_eq (P : Polynomial ℤ) (h : ℤ) (m : ℕ) :
    (P.comp (Polynomial.X + Polynomial.C h)).coeff m =
      ∑ i ∈ range (P.natDegree + 1),
        P.coeff i * (if m ≤ i then h ^ (i - m) * (i.choose m : ℤ) else 0) := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
  rw [poly_finset_sum_comp, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.coeff_C_mul, coeff_X_add_C_pow_weyl]

/-- Exact degree and leading-coefficient reduction of a single forward difference:
if `1 ≤ P.natDegree` and `h ≠ 0`, then `(fwdDiff h P).natDegree = P.natDegree - 1` and
`(fwdDiff h P).leadingCoeff = P.natDegree * h * P.leadingCoeff`. -/
theorem fwdDiff_natDegree_and_leadingCoeff {P : Polynomial ℤ} (hdeg : 1 ≤ P.natDegree)
    {h : ℤ} (hh : h ≠ 0) :
    (fwdDiff h P).natDegree = P.natDegree - 1 ∧
      (fwdDiff h P).leadingCoeff = (P.natDegree : ℤ) * h * P.leadingCoeff := by
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  set d := P.natDegree
  have hlc : P.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
  have hcoeff_hi : ∀ m : ℕ, d ≤ m → (fwdDiff h P).coeff m = 0 := by
    intro m hm
    unfold fwdDiff
    rw [Polynomial.coeff_sub, coeff_comp_X_add_C_eq]
    by_cases hmd : m = d
    · subst hmd
      have hterm : ∀ i ∈ range (d + 1),
          P.coeff i * (if d ≤ i then h ^ (i - d) * (i.choose d : ℤ) else 0) =
            if i = d then P.coeff d else 0 := by
        intro i hi
        have hilt : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
        by_cases hid : i = d
        · subst hid
          simp
        · have hnot : ¬ d ≤ i := by omega
          simp [hid, hnot]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp
    · have hmgt : d < m := by omega
      have hsum0 : ∑ i ∈ range (d + 1),
          P.coeff i * (if m ≤ i then h ^ (i - m) * (i.choose m : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hilt : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hnot : ¬ m ≤ i := by omega
        simp [hnot]
      rw [hsum0, Polynomial.coeff_eq_zero_of_natDegree_lt hmgt, sub_self]
  have hcoeff_top : (fwdDiff h P).coeff (d - 1) = (d : ℤ) * h * P.leadingCoeff := by
    unfold fwdDiff
    rw [Polynomial.coeff_sub, coeff_comp_X_add_C_eq]
    have hsplit : range (d + 1) = insert d (insert (d - 1) (range (d - 1))) := by
      ext i
      simp only [mem_range, mem_insert]
      omega
    have hnot1 : d ∉ insert (d - 1) (range (d - 1)) := by
      simp only [mem_insert, mem_range]
      omega
    have hnot2 : d - 1 ∉ range (d - 1) := by
      simp only [mem_range]
      omega
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
    have hrest : ∑ i ∈ range (d - 1),
        P.coeff i * (if d - 1 ≤ i then h ^ (i - (d - 1)) * (i.choose (d - 1) : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hilt : i < d - 1 := mem_range.mp hi
      have hnot : ¬ d - 1 ≤ i := by omega
      simp [hnot]
    rw [hrest, add_zero]
    have hd1 : d - 1 ≤ d := Nat.sub_le d 1
    have hdsub : d - (d - 1) = 1 := by omega
    have hchoose : d.choose (d - 1) = d := by
      rw [← Nat.choose_symm hd1, hdsub, Nat.choose_one_right]
    simp only [hd1, le_refl, ↓reduceIte, hdsub, pow_one, Nat.sub_self, pow_zero,
      Nat.choose_self, Nat.cast_one, mul_one, hchoose]
    change P.leadingCoeff * (h * (d : ℤ)) + P.coeff (d - 1) - P.coeff (d - 1) =
      (d : ℤ) * h * P.leadingCoeff
    ring
  have htop_ne : (fwdDiff h P).coeff (d - 1) ≠ 0 := by
    rw [hcoeff_top]
    have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    exact mul_ne_zero (mul_ne_zero hdZ hh) hlc
  have hdeg_le : (fwdDiff h P).natDegree ≤ d - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    exact hcoeff_hi m (by omega)
  have hdeg_ge : d - 1 ≤ (fwdDiff h P).natDegree :=
    Polynomial.le_natDegree_of_ne_zero htop_ne
  have hdeg_eq : (fwdDiff h P).natDegree = d - 1 := le_antisymm hdeg_le hdeg_ge
  refine ⟨hdeg_eq, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff_top]

/-- Iterated `j`-fold discrete forward difference `Δ_{h_0, ..., h_{j-1}} P` in `ℤ[X]`. -/
noncomputable def iterFwdDiff : {j : ℕ} → (Fin j → ℤ) → Polynomial ℤ → Polynomial ℤ
  | 0, _, P => P
  | _ + 1, hs, P => fwdDiff (hs 0) (iterFwdDiff (Fin.tail hs) P)

theorem iterFwdDiff_zero (hs : Fin 0 → ℤ) (P : Polynomial ℤ) :
    iterFwdDiff hs P = P := rfl

theorem iterFwdDiff_succ {j : ℕ} (hs : Fin (j + 1) → ℤ) (P : Polynomial ℤ) :
    iterFwdDiff hs P = fwdDiff (hs 0) (iterFwdDiff (Fin.tail hs) P) := rfl

/-- If ANY shift `hs i = 0`, the iterated forward difference vanishes identically. -/
theorem iterFwdDiff_eq_zero_of_exists_zero {j : ℕ} (hs : Fin j → ℤ) (P : Polynomial ℤ)
    (h0 : ∃ i : Fin j, hs i = 0) :
    iterFwdDiff hs P = 0 := by
  induction j with
  | zero =>
    obtain ⟨i, _⟩ := h0
    exact Fin.elim0 i
  | succ j ih =>
    rw [iterFwdDiff_succ]
    obtain ⟨i, hi⟩ := h0
    refine Fin.cases ?_ ?_ i hi
    · intro hhead
      rw [hhead, fwdDiff_zero]
    · intro k htail
      rw [ih (Fin.tail hs) ⟨k, htail⟩, fwdDiff_zero_poly]

/-- Exact divisibility of iterated differences by the shift product:
`C (∏ i, hs i) ∣ iterFwdDiff hs P` in `ℤ[X]`. -/
theorem iterFwdDiff_dvd_prod {j : ℕ} (hs : Fin j → ℤ) (P : Polynomial ℤ) :
    Polynomial.C (∏ i : Fin j, hs i) ∣ iterFwdDiff hs P := by
  induction j with
  | zero =>
    simp [iterFwdDiff]
  | succ j ih =>
    rw [iterFwdDiff_succ, Fin.prod_univ_succ, Polynomial.C_mul]
    obtain ⟨Q, hQ⟩ := ih (Fin.tail hs)
    rw [hQ, fwdDiff_C_mul]
    obtain ⟨R, hR⟩ := fwdDiff_dvd_C (hs 0) Q
    rw [hR]
    exact ⟨R, by simp only [Fin.tail]; ring⟩

/-- Pointwise integer divisibility corollary: `(∏ i, hs i) ∣ (iterFwdDiff hs P).eval x`. -/
theorem prod_dvd_iterFwdDiff_eval {j : ℕ} (hs : Fin j → ℤ) (P : Polynomial ℤ) (x : ℤ) :
    (∏ i : Fin j, hs i) ∣ (iterFwdDiff hs P).eval x := by
  obtain ⟨Q, hQ⟩ := iterFwdDiff_dvd_prod hs P
  refine ⟨Q.eval x, ?_⟩
  have hev := congrArg (Polynomial.eval x) hQ
  simpa only [Polynomial.eval_mul, Polynomial.eval_C] using hev

/-- Exact degree and leading-coefficient formula for `j`-fold forward differences:
for `j ≤ P.natDegree` and all shifts nonzero,
`deg(iterFwdDiff hs P) = P.natDegree - j` and
`lc(iterFwdDiff hs P) = (P.natDegree.descFactorial j) * (∏ i, hs i) * P.leadingCoeff`. -/
theorem iterFwdDiff_natDegree_and_leadingCoeff {j : ℕ} (hs : Fin j → ℤ) (P : Polynomial ℤ)
    (hj : j ≤ P.natDegree) (hnez : ∀ i : Fin j, hs i ≠ 0) :
    (iterFwdDiff hs P).natDegree = P.natDegree - j ∧
      (iterFwdDiff hs P).leadingCoeff =
        ((P.natDegree.descFactorial j : ℕ) : ℤ) * (∏ i : Fin j, hs i) * P.leadingCoeff := by
  induction j with
  | zero =>
    simp [iterFwdDiff]
  | succ j ih =>
    have htail := ih (Fin.tail hs) (by omega) (fun i => hnez i.succ)
    have hdeg1 : 1 ≤ (iterFwdDiff (Fin.tail hs) P).natDegree := by
      rw [htail.1]
      omega
    have hstep := fwdDiff_natDegree_and_leadingCoeff hdeg1 (hnez 0)
    rw [iterFwdDiff_succ]
    refine ⟨?_, ?_⟩
    · rw [hstep.1, htail.1]
      omega
    · rw [hstep.2, htail.1, htail.2, Fin.prod_univ_succ, Nat.descFactorial_succ]
      simp only [Fin.tail]
      push_cast
      ring

private theorem descFactorial_pred_eq_factorial {k : ℕ} (hk : 1 ≤ k) :
    k.descFactorial (k - 1) = k.factorial := by
  have h := Nat.descFactorial_succ k (k - 1)
  have h1 : k - 1 + 1 = k := by omega
  have h2 : k - (k - 1) = 1 := by omega
  rw [h1, h2, one_mul, Nat.descFactorial_self] at h
  exact h.symm

/-- At `j = k - 1` (`k = P.natDegree ≥ 1`), the `(k - 1)`-fold forward difference is strictly
linear with exact slope `k! * (∏ i, hs i) * P.leadingCoeff`. -/
theorem iterFwdDiff_linear_eval {P : Polynomial ℤ} (hdeg : 1 ≤ P.natDegree)
    (hs : Fin (P.natDegree - 1) → ℤ) (hnez : ∀ i, hs i ≠ 0) (x : ℤ) :
    (iterFwdDiff hs P).eval x =
      ((P.natDegree.factorial : ℤ) * (∏ i, hs i) * P.leadingCoeff) * x +
        (iterFwdDiff hs P).coeff 0 := by
  set Q := iterFwdDiff hs P
  have hQ := iterFwdDiff_natDegree_and_leadingCoeff hs P (Nat.sub_le _ _) hnez
  have hQdeg : Q.natDegree = 1 := by
    change (iterFwdDiff hs P).natDegree = 1
    rw [hQ.1]
    omega
  have hQlc : Q.leadingCoeff = (P.natDegree.factorial : ℤ) * (∏ i, hs i) * P.leadingCoeff := by
    change (iterFwdDiff hs P).leadingCoeff = _
    rw [hQ.2, descFactorial_pred_eq_factorial hdeg]
  have hQeq : Q = Polynomial.C (Q.coeff 0) + Polynomial.C (Q.coeff 1) * Polynomial.X := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow Q, hQdeg]
    simp [Finset.sum_range_succ]
  have hQ1 : Q.coeff 1 = Q.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hQdeg]
  have hev := congrArg (Polynomial.eval x) hQeq
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hev
  rw [hev, hQ1, hQlc]
  ring

/-! ## Section 2: Shrunk Weyl Intervals & Exact Weyl Differencing Hierarchy -/

/-- Lower endpoint of the `j`-times shrunk Weyl interval `I(hs)`. -/
def weylLo (a : ℤ) : {j : ℕ} → (Fin j → ℤ) → ℤ
  | 0, _ => a
  | _ + 1, hs => max (weylLo a (Fin.tail hs)) (weylLo a (Fin.tail hs) - hs 0)

/-- Upper endpoint of the `j`-times shrunk Weyl interval `I(hs)`. -/
def weylHi (b : ℤ) : {j : ℕ} → (Fin j → ℤ) → ℤ
  | 0, _ => b
  | _ + 1, hs => min (weylHi b (Fin.tail hs)) (weylHi b (Fin.tail hs) - hs 0)

/-- Shrunk Weyl interval `I(hs) = [weylLo a hs, weylHi b hs] ∩ ℤ`. -/
def weylInterval (a b : ℤ) {j : ℕ} (hs : Fin j → ℤ) : Finset ℤ :=
  Icc (weylLo a hs) (weylHi b hs)

/-- Symmetric integer shift box `(-L, L)^j = (Ioo (-L) L)^j`. -/
def shiftBox (L j : ℕ) : Finset (Fin j → ℤ) :=
  Fintype.piFinset (fun _ : Fin j => Ioo (-(L : ℤ)) (L : ℤ))

/-- Polynomial exponential sum on the integer interval `[lo, hi]`:
`weylSum P lo hi α = ∑_{n ∈ Icc lo hi} e(P(n) α)`. -/
noncomputable def weylSum (P : Polynomial ℤ) (lo hi : ℤ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc lo hi, phase (((P.eval n : ℤ) : ℝ) * α)

theorem continuous_weylSum (P : Polynomial ℤ) (lo hi : ℤ) :
    Continuous (weylSum P lo hi) := by
  unfold weylSum phase
  fun_prop

theorem weylLo_ge (a : ℤ) {j : ℕ} (hs : Fin j → ℤ) : a ≤ weylLo a hs := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    unfold weylLo
    exact (ih (Fin.tail hs)).trans (le_max_left _ _)

theorem weylHi_le (b : ℤ) {j : ℕ} (hs : Fin j → ℤ) : weylHi b hs ≤ b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    unfold weylHi
    exact (min_le_left _ _).trans (ih (Fin.tail hs))

theorem weylInterval_subset_base (a b : ℤ) {j : ℕ} (hs : Fin j → ℤ) :
    weylInterval a b hs ⊆ Icc a b :=
  Icc_subset_Icc (weylLo_ge a hs) (weylHi_le b hs)

theorem weylInterval_card_le (a b : ℤ) {j : ℕ} (hs : Fin j → ℤ) :
    (weylInterval a b hs).card ≤ (Icc a b).card :=
  card_le_card (weylInterval_subset_base a b hs)

theorem shiftBox_card_le {L : ℕ} (hL : 1 ≤ L) (j : ℕ) :
    (shiftBox L j).card ≤ (2 * L) ^ j := by
  unfold shiftBox
  rw [Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine Nat.pow_le_pow_left ?_ j
  rw [Int.card_Ioo]
  omega

/-- **Exact One-Step Weyl Squaring Identity**:
for any integer interval `Icc lo hi` of size `≤ L` and any integer sequence `f : ℤ → ℤ`,
`‖∑_{n ∈ Icc lo hi} e(f(n) α)‖² = ∑_{h ∈ (-L, L)} ∑_{n ∈ I(h)} e((f(n+h) - f(n)) α)`. -/
theorem weyl_sq_eq_sum_diff {lo hi : ℤ} {L : ℕ} (hcard : (Icc lo hi).card ≤ L)
    (f : ℤ → ℤ) (α : ℝ) :
    ((‖∑ n ∈ Icc lo hi, phase ((f n : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ Ioo (-(L : ℤ)) (L : ℤ),
        ∑ n ∈ Icc (max lo (lo - h)) (min hi (hi - h)),
          phase (((f (n + h) - f n : ℤ) : ℝ) * α) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ mn ∈ Icc lo hi ×ˢ Icc lo hi, mn.1 - mn.2 ∈ Ioo (-(L : ℤ)) (L : ℤ) := by
    intro ⟨m, n⟩ hmn
    simp only [mem_product, mem_Icc, mem_Ioo] at hmn ⊢
    have hhi : lo ≤ hi := hmn.1.1.trans hmn.1.2
    have hspan : hi - lo < (L : ℤ) := by
      have hc := hcard
      rw [Int.card_Icc] at hc
      omega
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun h _ => ?_
  refine Finset.sum_bij (fun mn _ => mn.2) ?_ ?_ ?_ ?_
  · intro ⟨m, n⟩ hmn
    simp only [mem_filter, mem_product, mem_Icc] at hmn ⊢
    omega
  · intro ⟨m₁, n₁⟩ h₁ ⟨m₂, n₂⟩ h₂ hEq
    dsimp only at hEq
    simp only [mem_filter] at h₁ h₂
    exact Prod.ext (by omega) hEq
  · intro n hn
    simp only [mem_Icc, max_le_iff, le_min_iff] at hn
    refine ⟨(n + h, n), ?_, rfl⟩
    simp only [mem_filter, mem_product, mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨hn.1.1, hn.2.1⟩⟩, by ring⟩
  · intro ⟨m, n⟩ hmn
    simp only [mem_filter] at hmn
    have hm : m = n + h := by omega
    rw [hm, ← phase_neg, ← phase_add]
    congr 1
    push_cast
    ring

/-- **Exact Iterated Weyl Differencing Inequality (Signed Real Form)**:
for every `j ≥ 1`, `L ≥ 1`, interval `[a, b]` with `card ≤ L`, `P : ℤ[X]`, and `α : ℝ`,
`‖S_P(α)‖^(2^j) ≤ (2 L)^(2^j - j - 1) * (∑_{h ∈ (-L, L)^j} ∑_{n ∈ I(h)} e((Δ_h P)(n) α)).re`.
This signed form feeds directly into all-degree Hua's Lemma without taking norms inside. -/
theorem weyl_differencing_signed {a b : ℤ} {L : ℕ} (hL : 1 ≤ L) (hcard : (Icc a b).card ≤ L)
    (P : Polynomial ℤ) (α : ℝ) :
    ∀ j : ℕ, 1 ≤ j →
      ‖weylSum P a b α‖ ^ (2 ^ j) ≤
        ((2 * L : ℕ) : ℝ) ^ (2 ^ j - j - 1) *
          (∑ hs ∈ shiftBox L j, weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α).re := by
  intro j hj
  induction j with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · -- Base case j = 1: exact equality via weyl_sq_eq_sum_diff
      have hsq := weyl_sq_eq_sum_diff hcard (fun n => P.eval n) α
      have hbij :
          (∑ hs ∈ shiftBox L 1, weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α) =
            ∑ h ∈ Ioo (-(L : ℤ)) (L : ℤ),
              ∑ n ∈ Icc (max a (a - h)) (min b (b - h)),
                phase (((P.eval (n + h) - P.eval n : ℤ) : ℝ) * α) := by
        refine Finset.sum_bij (fun hs _ => hs 0) ?_ ?_ ?_ ?_
        · intro hs hhs
          exact Fintype.mem_piFinset.mp hhs 0
        · intro h₁ _ h₂ _ hEq
          ext i
          fin_cases i
          exact hEq
        · intro h hh
          refine ⟨fun _ => h, Fintype.mem_piFinset.mpr fun _ => hh, rfl⟩
        · intro hs _
          unfold weylSum weylLo weylHi
          simp only [iterFwdDiff_succ, iterFwdDiff_zero, fwdDiff_eval]
          rfl
      rw [hbij, ← hsq]
      unfold weylSum
      rw [Complex.ofReal_re]
      simp
    · -- Inductive step m → m + 1 (1 ≤ m)
      have hIH := ih hmpos
      have hL2pos : (0 : ℝ) ≤ ((2 * L : ℕ) : ℝ) := by positivity
      have hre_le :
          (∑ hs ∈ shiftBox L m, weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α).re ≤
            ∑ hs ∈ shiftBox L m, ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ := by
        rw [Complex.re_sum]
        exact Finset.sum_le_sum fun hs _ => Complex.re_le_norm _
      have hstep1 :
          ‖weylSum P a b α‖ ^ (2 ^ m) ≤
            ((2 * L : ℕ) : ℝ) ^ (2 ^ m - m - 1) *
              ∑ hs ∈ shiftBox L m, ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ :=
        hIH.trans (mul_le_mul_of_nonneg_left hre_le (pow_nonneg hL2pos _))
      have hsq1 :
          ‖weylSum P a b α‖ ^ (2 ^ (m + 1)) ≤
            (((2 * L : ℕ) : ℝ) ^ (2 ^ m - m - 1)) ^ 2 *
              (∑ hs ∈ shiftBox L m, ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖) ^ 2 := by
        have hpow : ‖weylSum P a b α‖ ^ (2 ^ (m + 1)) = (‖weylSum P a b α‖ ^ (2 ^ m)) ^ 2 := by
          rw [← pow_mul, pow_succ]
        rw [hpow, ← mul_pow]
        exact pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hstep1 2
      have hcs :
          (∑ hs ∈ shiftBox L m, ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖) ^ 2 ≤
            ((shiftBox L m).card : ℝ) *
              ∑ hs ∈ shiftBox L m,
                ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ ^ 2 := by
        simpa using (sq_sum_le_card_mul_sum_sq (s := shiftBox L m)
          (f := fun hs => ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖))
      have hcard_box : ((shiftBox L m).card : ℝ) ≤ ((2 * L : ℕ) : ℝ) ^ m := by
        exact_mod_cast shiftBox_card_le hL m
      have hsum_sq_eq :
          (∑ hs ∈ shiftBox L m,
              ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ ^ 2) =
            (∑ hs' ∈ shiftBox L (m + 1),
              weylSum (iterFwdDiff hs' P) (weylLo a hs') (weylHi b hs') α).re := by
        have hC :
            ((∑ hs ∈ shiftBox L m,
                ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ ^ 2 : ℝ) : ℂ) =
              ∑ hs' ∈ shiftBox L (m + 1),
                weylSum (iterFwdDiff hs' P) (weylLo a hs') (weylHi b hs') α := by
          rw [Complex.ofReal_sum]
          have hinner : ∀ hs ∈ shiftBox L m,
              ((‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ ^ 2 : ℝ) : ℂ) =
                ∑ h₀ ∈ Ioo (-(L : ℤ)) (L : ℤ),
                  weylSum (fwdDiff h₀ (iterFwdDiff hs P))
                    (max (weylLo a hs) (weylLo a hs - h₀))
                    (min (weylHi b hs) (weylHi b hs - h₀)) α := by
            intro hs _
            have hc' : (Icc (weylLo a hs) (weylHi b hs)).card ≤ L :=
              (weylInterval_card_le a b hs).trans hcard
            have hsq := weyl_sq_eq_sum_diff hc' (fun n => (iterFwdDiff hs P).eval n) α
            rw [weylSum]
            rw [hsq]
            refine Finset.sum_congr rfl fun h₀ _ => ?_
            unfold weylSum
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [fwdDiff_eval]
          rw [Finset.sum_congr rfl hinner, ← Finset.sum_product']
          refine Finset.sum_bij (fun p _ => Fin.cons p.2 p.1) ?_ ?_ ?_ ?_
          · intro ⟨hs, h₀⟩ hp
            simp only [mem_product] at hp
            rw [shiftBox, Fintype.mem_piFinset]
            intro i
            refine Fin.cases ?_ ?_ i
            · simpa using hp.2
            · intro k
              simpa using Fintype.mem_piFinset.mp hp.1 k
          · intro ⟨hs₁, h₁⟩ _ ⟨hs₂, h₂⟩ _ hEq
            have hhead : h₁ = h₂ := by
              have := congrFun hEq 0
              simpa using this
            have htail : hs₁ = hs₂ := by
              ext k
              have := congrFun hEq k.succ
              simpa using this
            exact Prod.ext htail hhead
          · intro hs' hhs'
            refine ⟨(Fin.tail hs', hs' 0), ?_, Fin.cons_self_tail hs'⟩
            rw [mem_product]
            exact ⟨Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hhs' k.succ,
              Fintype.mem_piFinset.mp hhs' 0⟩
          · intro ⟨hs, h₀⟩ _
            simp only [weylLo, weylHi, iterFwdDiff_succ, Fin.cons_zero, Fin.tail_cons]
        have hre := congrArg Complex.re hC
        rw [Complex.ofReal_re] at hre
        exact hre
      have hexp : 2 * (2 ^ m - m - 1) + m = 2 ^ (m + 1) - (m + 1) - 1 := by
        have h2m : m + 1 ≤ 2 ^ m := by
          clear * - hmpos
          induction m with
          | zero => omega
          | succ t iht =>
            rcases Nat.eq_zero_or_pos t with rfl | ht
            · decide
            · have := iht ht
              rw [pow_succ]
              omega
        rw [pow_succ]
        omega
      have hpowEq :
          (((2 * L : ℕ) : ℝ) ^ (2 ^ m - m - 1)) ^ 2 * ((2 * L : ℕ) : ℝ) ^ m =
            ((2 * L : ℕ) : ℝ) ^ (2 ^ (m + 1) - (m + 1) - 1) := by
        rw [← pow_mul, mul_comm (2 ^ m - m - 1) 2, ← pow_add, hexp]
      have hsum_nn :
          0 ≤ ∑ hs ∈ shiftBox L m,
            ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc ‖weylSum P a b α‖ ^ (2 ^ (m + 1))
          ≤ (((2 * L : ℕ) : ℝ) ^ (2 ^ m - m - 1)) ^ 2 *
              (((shiftBox L m).card : ℝ) *
                ∑ hs ∈ shiftBox L m,
                  ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ ^ 2) :=
            hsq1.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
        _ ≤ (((2 * L : ℕ) : ℝ) ^ (2 ^ m - m - 1)) ^ 2 *
              (((2 * L : ℕ) : ℝ) ^ m *
                ∑ hs ∈ shiftBox L m,
                  ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcard_box hsum_nn) (sq_nonneg _)
        _ = ((2 * L : ℕ) : ℝ) ^ (2 ^ (m + 1) - (m + 1) - 1) *
              (∑ hs' ∈ shiftBox L (m + 1),
                weylSum (iterFwdDiff hs' P) (weylLo a hs') (weylHi b hs') α).re := by
            rw [← mul_assoc, hpowEq, hsum_sq_eq]

/-- **Iterated Weyl Differencing Inequality (Norm Form)**:
immediate corollary of `weyl_differencing_signed` for minor-arc exponential-sum bounds. -/
theorem weyl_differencing_norm {a b : ℤ} {L : ℕ} (hL : 1 ≤ L) (hcard : (Icc a b).card ≤ L)
    (P : Polynomial ℤ) (α : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    ‖weylSum P a b α‖ ^ (2 ^ j) ≤
      ((2 * L : ℕ) : ℝ) ^ (2 ^ j - j - 1) *
        ∑ hs ∈ shiftBox L j, ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ := by
  have h := weyl_differencing_signed hL hcard P α j hj
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Complex.re_sum]
  exact Finset.sum_le_sum fun hs _ => Complex.re_le_norm _

/-! ## Section 3: Explicit All-Degree (`k ≥ 2`) Weyl Minor-Arc Exponential Sum Bounds -/

private theorem phase_int_eq_fourier (k : ℤ) (α : ℝ) :
    phase ((k : ℝ) * α) = (fourier k (α : AddCircle (1 : ℝ)) : ℂ) := by
  rw [fourier_coe_apply]
  unfold phase
  congr 1
  push_cast
  ring

/-- Linear exponential sum kernel bound on an arbitrary integer interval `Icc lo hi`:
for any nonzero integer slope `s ≠ 0`, any offset `c₀`, and `(Icc lo hi).card ≤ L` (`1 ≤ L`),
`‖∑_{n ∈ Icc lo hi} e((s n + c₀) α)‖ ≤ 2 / (1 / L + ‖s.natAbs • α‖)`. -/
theorem linear_expSum_Icc_norm_le {lo hi : ℤ} {L : ℕ} (hL : 1 ≤ L) (hcard : (Icc lo hi).card ≤ L)
    (s c₀ : ℤ) (α : ℝ) :
    ‖∑ n ∈ Icc lo hi, phase (((s * n + c₀ : ℤ) : ℝ) * α)‖ ≤
      2 / (1 / (L : ℝ) + ‖s.natAbs • (α : AddCircle (1 : ℝ))‖) := by
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hdenL : 0 < 1 / (L : ℝ) + ‖s.natAbs • (α : AddCircle (1 : ℝ))‖ := by
    have := norm_nonneg (s.natAbs • (α : AddCircle (1 : ℝ)))
    positivity
  set M := (Icc lo hi).card
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · have hemp : Icc lo hi = ∅ := Finset.card_eq_zero.mp hM0
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity
  · have hlo_hi : lo ≤ hi := by
      by_contra hlt
      have hemp : Icc lo hi = ∅ := Finset.Icc_eq_empty hlt
      dsimp only [M] at hMpos
      rw [hemp, card_empty] at hMpos
      omega
    have hMeq : (M : ℤ) = hi + 1 - lo := by
      dsimp only [M]
      rw [Int.card_Icc]
      omega
    have hreindex :
        (∑ n ∈ Icc lo hi, phase (((s * n + c₀ : ℤ) : ℝ) * α)) =
          phase (((s * lo + c₀ : ℤ) : ℝ) * α) *
            ∑ j ∈ range M, phase (((s * (j : ℤ) : ℤ) : ℝ) * α) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => (n - lo).toNat) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [mem_Icc, mem_range] at hn ⊢
        omega
      · intro n₁ h₁ n₂ h₂ hEq
        simp only [mem_Icc] at h₁ h₂
        omega
      · intro j hj
        simp only [mem_range] at hj
        refine ⟨lo + (j : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        simp only [mem_Icc] at hn
        rw [← phase_add]
        congr 1
        have hnat : (((n - lo).toNat : ℕ) : ℤ) = n - lo := by omega
        have hZ : (s * n + c₀ : ℤ) = (s * lo + c₀) + s * ((n - lo).toNat : ℤ) := by
          rw [hnat]; ring
        rw [hZ]
        push_cast
        ring
    have hnorm_ap :
        ‖∑ j ∈ range M, phase (((s * (j : ℤ) : ℤ) : ℝ) * α)‖ =
          ‖apGeomSum s.natAbs 0 M (α : AddCircle (1 : ℝ))‖ := by
      have hgeom :
          apGeomSum s.natAbs 0 M (α : AddCircle (1 : ℝ)) =
            ∑ j ∈ range M, phase ((((s.natAbs : ℤ) * (j : ℤ) : ℤ) : ℝ) * α) := by
        unfold apGeomSum
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.add_zero, ← phase_int_eq_fourier]
        congr 1
      rw [hgeom]
      rcases Int.natAbs_eq s with hspos | hsneg
      · conv_lhs => rw [hspos]
      · have hconj :
            (∑ j ∈ range M, phase (((s * (j : ℤ) : ℤ) : ℝ) * α)) =
              conj (∑ j ∈ range M, phase ((((s.natAbs : ℤ) * (j : ℤ) : ℤ) : ℝ) * α)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← phase_neg]
          congr 1
          conv_lhs => rw [hsneg]
          push_cast
          ring
        rw [hconj, Complex.norm_conj]
    rw [hreindex, norm_mul, norm_phase, one_mul, hnorm_ap]
    have hkern := apGeomSum_norm_le_kernel (q := s.natAbs) (a := 0) (M := M) hMpos
      (α : AddCircle (1 : ℝ))
    refine hkern.trans ?_
    unfold circleKernel
    rw [mul_one_div]
    have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    have hML : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hcard
    have hinv : 1 / (L : ℝ) ≤ 1 / (M : ℝ) := one_div_le_one_div_of_le hMR hML
    exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hdenL (by linarith)

/-- Exact zero-product tuple count in `shiftBox L j`:
at most `j * (2 L)^(j - 1)` tuples in `(-L, L)^j` have a zero coordinate. -/
theorem shiftBox_prod_zero_card_le {L : ℕ} (hL : 1 ≤ L) (j : ℕ) :
    ((shiftBox L j).filter (fun hs => ∏ i : Fin j, hs i = 0)).card ≤
      j * (2 * L) ^ (j - 1) := by
  induction j with
  | zero =>
    simp
  | succ m ih =>
    have hsub :
        (shiftBox L (m + 1)).filter (fun hs => ∏ i : Fin (m + 1), hs i = 0) ⊆
          ((shiftBox L (m + 1)).filter (fun hs => hs 0 = 0)) ∪
          ((shiftBox L (m + 1)).filter (fun hs => ∏ i : Fin m, Fin.tail hs i = 0)) := by
      intro hs hhs
      simp only [mem_filter, mem_union, Fin.prod_univ_succ, mul_eq_zero] at hhs ⊢
      rcases hhs.2 with h0 | ht
      · exact Or.inl ⟨hhs.1, h0⟩
      · exact Or.inr ⟨hhs.1, ht⟩
    have h1 : ((shiftBox L (m + 1)).filter (fun hs => hs 0 = 0)).card ≤ (2 * L) ^ m := by
      have hinj :
          ((shiftBox L (m + 1)).filter (fun hs => hs 0 = 0)).card ≤ (shiftBox L m).card := by
        apply Finset.card_le_card_of_injOn (fun hs => Fin.tail hs)
        · intro hs hhs
          simp only [Finset.mem_coe, mem_filter] at hhs
          exact Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hhs.1 k.succ
        · intro a ha b hb hEq
          simp only [Finset.mem_coe, mem_filter] at ha hb
          ext i
          refine Fin.cases ?_ ?_ i
          · exact ha.2.trans hb.2.symm
          · intro k
            exact congrFun hEq k
      exact hinj.trans (shiftBox_card_le hL m)
    have h2 :
        ((shiftBox L (m + 1)).filter (fun hs => ∏ i : Fin m, Fin.tail hs i = 0)).card ≤
          m * (2 * L) ^ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · have hemp :
            (shiftBox L 1).filter (fun hs => ∏ i : Fin 0, Fin.tail hs i = 0) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro hs hhs
          simp only [mem_filter] at hhs
          exact one_ne_zero hhs.2
        rw [hemp, card_empty]
        exact Nat.zero_le _
      · have hinj :
            ((shiftBox L (m + 1)).filter (fun hs => ∏ i : Fin m, Fin.tail hs i = 0)).card ≤
              (Ioo (-(L : ℤ)) (L : ℤ) ×ˢ
                (shiftBox L m).filter (fun ht => ∏ i : Fin m, ht i = 0)).card := by
          apply Finset.card_le_card_of_injOn (fun hs => (hs 0, Fin.tail hs))
          · intro hs hhs
            simp only [Finset.mem_coe, mem_filter, mem_product] at hhs ⊢
            exact ⟨Fintype.mem_piFinset.mp hhs.1 0,
              Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hhs.1 k.succ, hhs.2⟩
          · intro a _ b _ hEq
            have h0 := congrArg Prod.fst hEq
            have ht := congrArg Prod.snd hEq
            ext i
            refine Fin.cases h0 (fun k => congrFun ht k) i
        have hIoo : (Ioo (-(L : ℤ)) (L : ℤ)).card ≤ 2 * L := by
          rw [Int.card_Ioo]
          omega
        calc ((shiftBox L (m + 1)).filter (fun hs => ∏ i : Fin m, Fin.tail hs i = 0)).card
            ≤ (Ioo (-(L : ℤ)) (L : ℤ)).card *
                ((shiftBox L m).filter (fun ht => ∏ i : Fin m, ht i = 0)).card :=
              hinj.trans_eq (card_product _ _)
          _ ≤ (2 * L) * (m * (2 * L) ^ (m - 1)) := Nat.mul_le_mul hIoo ih
          _ = m * (2 * L) ^ m := by
              have hp : (2 * L) * (2 * L) ^ (m - 1) = (2 * L) ^ m := by
                rw [← pow_succ', Nat.sub_add_cancel hmpos]
              calc (2 * L) * (m * (2 * L) ^ (m - 1))
                  = m * ((2 * L) * (2 * L) ^ (m - 1)) := by ring
                _ = m * (2 * L) ^ m := by rw [hp]
    calc ((shiftBox L (m + 1)).filter (fun hs => ∏ i : Fin (m + 1), hs i = 0)).card
        ≤ ((shiftBox L (m + 1)).filter (fun hs => hs 0 = 0)).card +
            ((shiftBox L (m + 1)).filter (fun hs => ∏ i : Fin m, Fin.tail hs i = 0)).card :=
          (card_le_card hsub).trans (card_union_le _ _)
      _ ≤ (2 * L) ^ m + m * (2 * L) ^ m := Nat.add_le_add h1 h2
      _ = (m + 1) * (2 * L) ^ m := by ring

/-- Sharp multiplicative divisor multiplicity bound for integer shift products:
for every `j ≥ 1`, `L : ℕ`, and `m ≥ 1`,
`#{hs ∈ shiftBox L j : (∏ i, hs i).natAbs = m} ≤ 2^j * τ(m)^(j - 1)`.
In particular, at `j = 1` (quadratic Weyl sums), the bound is `2` with ZERO divisor loss. -/
theorem shiftBox_prod_natAbs_eq_card_le (L : ℕ) :
    ∀ j : ℕ, 1 ≤ j → ∀ m : ℕ, 1 ≤ m →
      ((shiftBox L j).filter (fun hs => (∏ i : Fin j, hs i).natAbs = m)).card ≤
        2 ^ j * m.divisors.card ^ (j - 1) := by
  intro j hj
  induction j with
  | zero => omega
  | succ r ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · -- j = 1: only hs 0 ∈ {m, -m}
      have hle :
          ((shiftBox L 1).filter (fun hs => (∏ i : Fin 1, hs i).natAbs = m)).card ≤
            ({(m : ℤ), -(m : ℤ)} : Finset ℤ).card := by
        apply Finset.card_le_card_of_injOn (fun hs => hs 0)
        · intro hs hhs
          simp only [Finset.mem_coe, mem_filter, Fin.prod_univ_one] at hhs
          rw [Finset.mem_coe, mem_insert, mem_singleton]
          dsimp only
          rcases Int.natAbs_eq (hs 0) with hpos | hneg
          · left; omega
          · right; omega
        · intro a _ b _ hEq
          ext i; fin_cases i; exact hEq
      exact hle.trans (by
        have h2 : ({(m : ℤ), -(m : ℤ)} : Finset ℤ).card ≤ 2 := card_insert_le _ _
        simpa using h2)
    · -- j = r + 1 (r ≥ 1): fiber over hs 0 ∈ ±divisors(m)
      set S := (shiftBox L (r + 1)).filter (fun hs => (∏ i : Fin (r + 1), hs i).natAbs = m)
      set Dset : Finset ℤ := m.divisors.biUnion (fun d => {(d : ℤ), -(d : ℤ)})
      have hDcard : Dset.card ≤ 2 * m.divisors.card := by
        calc Dset.card
            ≤ ∑ d ∈ m.divisors, ({(d : ℤ), -(d : ℤ)} : Finset ℤ).card := card_biUnion_le
          _ ≤ ∑ _d ∈ m.divisors, 2 := Finset.sum_le_sum fun d _ => card_insert_le _ _
          _ = 2 * m.divisors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hmaps : ∀ hs ∈ S, hs 0 ∈ Dset := by
        intro hs hhs
        simp only [S, mem_filter, Fin.prod_univ_succ, Int.natAbs_mul] at hhs
        rw [Finset.mem_biUnion]
        refine ⟨(hs 0).natAbs, Nat.mem_divisors.mpr ⟨⟨_, hhs.2.symm⟩, by omega⟩, ?_⟩
        rw [mem_insert, mem_singleton]
        rcases Int.natAbs_eq (hs 0) with hpos | hneg
        · left; exact hpos
        · right; exact hneg
      rw [Finset.card_eq_sum_card_fiberwise (s := S) (t := Dset)
        (f := fun hs : Fin (r + 1) → ℤ => hs 0) hmaps]
      calc ∑ h₀ ∈ Dset, (S.filter (fun hs => hs 0 = h₀)).card
          ≤ ∑ _h₀ ∈ Dset, 2 ^ r * m.divisors.card ^ (r - 1) := by
            refine Finset.sum_le_sum fun h₀ hh₀ => ?_
            obtain ⟨d, hd, hhd⟩ := Finset.mem_biUnion.mp hh₀
            have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd).1
            have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
            have hh0_abs : h₀.natAbs = d := by
              rw [mem_insert, mem_singleton] at hhd
              rcases hhd with rfl | rfl <;> simp
            set m' := m / d
            have hdm' : d * m' = m := Nat.mul_div_cancel' hd_dvd
            have hm'pos : 1 ≤ m' := Nat.pos_of_mul_pos_left (a := d) (by rw [hdm']; omega)
            have hinj :
                (S.filter (fun hs => hs 0 = h₀)).card ≤
                  ((shiftBox L r).filter (fun ht => (∏ i : Fin r, ht i).natAbs = m')).card := by
              apply Finset.card_le_card_of_injOn (fun hs => Fin.tail hs)
              · intro hs hhs
                simp only [Finset.mem_coe, S, mem_filter, Fin.prod_univ_succ,
                  Int.natAbs_mul] at hhs ⊢
                refine ⟨Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hhs.1.1 k.succ, ?_⟩
                rw [hhs.2, hh0_abs] at hhs
                exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (hhs.1.2.trans hdm'.symm)
              · intro a ha b hb hEq
                simp only [Finset.mem_coe, mem_filter] at ha hb
                ext i
                refine Fin.cases (ha.2.trans hb.2.symm) (fun k => congrFun hEq k) i
            have hdiv_le : m'.divisors.card ≤ m.divisors.card :=
              card_le_card (Nat.divisors_subset_of_dvd (by omega) ⟨d, by rw [mul_comm, hdm']⟩)
            exact hinj.trans ((ih hrpos m' hm'pos).trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdiv_le _)))
        _ = Dset.card * (2 ^ r * m.divisors.card ^ (r - 1)) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 * m.divisors.card) * (2 ^ r * m.divisors.card ^ (r - 1)) :=
            Nat.mul_le_mul_right _ hDcard
        _ = 2 ^ (r + 1) * m.divisors.card ^ r := by
            have hp : m.divisors.card * m.divisors.card ^ (r - 1) = m.divisors.card ^ r := by
              rw [← pow_succ', Nat.sub_add_cancel hrpos]
            calc (2 * m.divisors.card) * (2 ^ r * m.divisors.card ^ (r - 1))
                = (2 * 2 ^ r) * (m.divisors.card * m.divisors.card ^ (r - 1)) := by ring
              _ = 2 ^ (r + 1) * m.divisors.card ^ r := by rw [← pow_succ', hp]

/-- Elementary harmonic-sum upper bound: `∑_{s=1}^R (1 / s) ≤ 1 + log R` for all `R ≥ 1`. -/
theorem harmonic_sum_le_one_add_log {R : ℕ} (hR : 1 ≤ R) :
    (∑ s ∈ Icc 1 R, 1 / (s : ℝ)) ≤ 1 + Real.log (R : ℝ) := by
  induction R with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp
    · have hsplit : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : m + 1 ∉ Icc 1 m := by simp only [mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot]
      have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
        have hm1R : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hmR hm1R)
        rw [Real.log_div hmR.ne' hm1R.ne'] at hlog
        have hdiff : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hm1R.ne']
          ring
        linarith
      linarith [ih hmpos]

/-- **Explicit All-Degree (`k ≥ 2`) Weyl Minor-Arc Exponential Sum Bound**:
for ANY integer polynomial `P : ℤ[X]` of degree `k ≥ 2` with `C_P := |lc(P)| * k!`,
ANY integer interval `Icc a b` with `card ≤ L` (`1 ≤ L`),
ANY rational approximation `|α - r / q| ≤ 1 / q²` (`1 ≤ q`, `gcd(|r|, q) = 1`),
and ANY divisor cap `T` on `[1, L^(k - 1)]`,
setting `R := C_P * L^(k - 1)` gives the fully explicit bound:
`‖S_P(α)‖^(2^(k-1)) ≤ (2 L)^(2^(k-1) - k) * [(k - 1) 2^(k-2) L^(k-1) + 2^k T^(k-2) * (2 q + (2 C_P L^k / q) * ∑_{s=1}^R 1/s + 28 (2 R + q) log(1 + 2 q))]`. -/
theorem weyl_minor_arc_pow_bound (P : Polynomial ℤ) (hk : 2 ≤ P.natDegree)
    {a b : ℤ} {L : ℕ} (hL : 1 ≤ L) (hcard : (Icc a b).card ≤ L)
    {α : ℝ} {r : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime r.natAbs q)
    (happrox : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (T : ℕ) (hT : ∀ m : ℕ, 1 ≤ m → m ≤ L ^ (P.natDegree - 1) → m.divisors.card ≤ T) :
    let k := P.natDegree
    let CP := P.leadingCoeff.natAbs * k.factorial
    let R := CP * L ^ (k - 1)
    ‖weylSum P a b α‖ ^ (2 ^ (k - 1)) ≤
      ((2 * L : ℕ) : ℝ) ^ (2 ^ (k - 1) - k) *
        (((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 2) * (L : ℝ) ^ (k - 1) +
          (2 : ℝ) ^ k * (T : ℝ) ^ (k - 2) *
            (2 * (q : ℝ) + (2 * (CP : ℝ) * (L : ℝ) ^ k / (q : ℝ)) * (∑ s ∈ Icc 1 R, 1 / (s : ℝ)) +
              28 * (2 * (R : ℝ) + (q : ℝ)) * Real.log (1 + 2 * (q : ℝ)))) := by
  intro k CP R
  have hPne : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hk; omega
  have hlc_pos : 1 ≤ P.leadingCoeff.natAbs :=
    Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPne)
  have hCP_pos : 1 ≤ CP := Nat.mul_pos hlc_pos (Nat.factorial_pos k)
  have hR_pos : 1 ≤ R := Nat.mul_pos hCP_pos (Nat.pow_pos hL)
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hCPR : (0 : ℝ) < (CP : ℝ) := by exact_mod_cast hCP_pos
  have hRR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hweyl := weyl_differencing_norm hL hcard P α (j := k - 1) (by omega)
  have hexp_eq : 2 ^ (k - 1) - (k - 1) - 1 = 2 ^ (k - 1) - k := by omega
  rw [hexp_eq] at hweyl
  refine hweyl.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  -- Split shiftBox L (k - 1) into zero-product and nonzero-product tuples
  set B0 := (shiftBox L (k - 1)).filter (fun hs => ∏ i : Fin (k - 1), hs i = 0)
  set Bne := (shiftBox L (k - 1)).filter (fun hs => ∏ i : Fin (k - 1), hs i ≠ 0)
  have hsplit :
      (∑ hs ∈ shiftBox L (k - 1), ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖) =
        (∑ hs ∈ B0, ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖) +
          (∑ hs ∈ Bne, ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖) := by
    simpa [B0, Bne] using (Finset.sum_filter_add_sum_filter_not (shiftBox L (k - 1))
      (fun hs => ∏ i : Fin (k - 1), hs i = 0)
      (fun hs => ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖)).symm
  rw [hsplit]
  apply add_le_add
  · -- Zero-product contribution
    have htriv : ∀ hs ∈ B0,
        ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ ≤ (L : ℝ) := by
      intro hs _
      unfold weylSum
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ n ∈ Icc (weylLo a hs) (weylHi b hs),
          ‖phase ((((iterFwdDiff hs P).eval n : ℤ) : ℝ) * α)‖ = 1 := fun _ _ => norm_phase _
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (weylInterval_card_le a b hs).trans hcard
    have hB0card : (B0.card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * ((2 * L : ℕ) : ℝ) ^ (k - 2) := by
      have hc := shiftBox_prod_zero_card_le hL (k - 1)
      have hsub : k - 1 - 1 = k - 2 := by omega
      rw [hsub] at hc
      exact_mod_cast hc
    calc ∑ hs ∈ B0, ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖
        ≤ ∑ _hs ∈ B0, (L : ℝ) := Finset.sum_le_sum htriv
      _ = (B0.card : ℝ) * (L : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((k - 1 : ℕ) : ℝ) * ((2 * L : ℕ) : ℝ) ^ (k - 2)) * (L : ℝ) :=
          mul_le_mul_of_nonneg_right hB0card hLR.le
      _ = ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 2) * (L : ℝ) ^ (k - 1) := by
          push_cast
          rw [mul_pow]
          have hLpow : (L : ℝ) ^ (k - 2) * (L : ℝ) = (L : ℝ) ^ (k - 1) := by
            rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
          calc ((k - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (k - 2) * (L : ℝ) ^ (k - 2)) * (L : ℝ)
              = ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 2) * ((L : ℝ) ^ (k - 2) * (L : ℝ)) := by ring
            _ = ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 2) * (L : ℝ) ^ (k - 1) := by rw [hLpow]
  · -- Nonzero-product contribution via linear geometric sums + Vinogradov reciprocal sum
    set δ : ℝ := 1 / ((CP : ℝ) * (L : ℝ) ^ k)
    have hδpos : 0 < δ := by dsimp only [δ]; positivity
    have hmaps : ∀ hs ∈ Bne, CP * (∏ i : Fin (k - 1), hs i).natAbs ∈ Icc 1 R := by
      intro hs hhs
      simp only [Bne, mem_filter] at hhs
      rw [mem_Icc]
      have hpos : 1 ≤ (∏ i : Fin (k - 1), hs i).natAbs := Int.natAbs_pos.mpr hhs.2
      have hle : (∏ i : Fin (k - 1), hs i).natAbs ≤ L ^ (k - 1) := by
        have hprod_abs : ∀ {n : ℕ} (f : Fin n → ℤ),
            (∏ i : Fin n, f i).natAbs = ∏ i : Fin n, (f i).natAbs := by
          intro n
          induction n with
          | zero => intro _; simp
          | succ t iht =>
            intro f
            rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Int.natAbs_mul, iht]
        rw [hprod_abs]
        calc ∏ i : Fin (k - 1), (hs i).natAbs
            ≤ ∏ _i : Fin (k - 1), L := Finset.prod_le_prod fun i _ => by
              have hi := mem_Ioo.mp (Fintype.mem_piFinset.mp hhs.1 i)
              omega
          _ = L ^ (k - 1) := by simp
      exact ⟨Nat.mul_pos hCP_pos hpos, Nat.mul_le_mul_left CP hle⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ m ∈ Icc 1 R,
        (∑ hs ∈ Bne.filter (fun hs => CP * (∏ i : Fin (k - 1), hs i).natAbs = m),
            ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖) ≤
          (2 : ℝ) ^ k * (T : ℝ) ^ (k - 2) *
            (1 / ((m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖)) := by
      intro m hm
      have hm_le : m ≤ R := (mem_Icc.mp hm).2
      have hm_pos : 1 ≤ m := (mem_Icc.mp hm).1
      set Fib := Bne.filter (fun hs => CP * (∏ i : Fin (k - 1), hs i).natAbs = m)
      have hpt : ∀ hs ∈ Fib,
          ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖ ≤
            2 / ((m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖) := by
        intro hs hhs
        simp only [Fib, Bne, mem_filter] at hhs
        have hnez : ∀ i : Fin (k - 1), hs i ≠ 0 := fun i hi =>
          hhs.1.2 (Finset.prod_eq_zero (mem_univ i) hi)
        set s : ℤ := (k.factorial : ℤ) * (∏ i : Fin (k - 1), hs i) * P.leadingCoeff
        have hs_abs : s.natAbs = m := by
          dsimp only [s]
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
          calc k.factorial * (∏ i : Fin (k - 1), hs i).natAbs * P.leadingCoeff.natAbs
              = (P.leadingCoeff.natAbs * k.factorial) * (∏ i : Fin (k - 1), hs i).natAbs := by ring
            _ = m := hhs.2
        have hlin :
            weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α =
              ∑ n ∈ Icc (weylLo a hs) (weylHi b hs),
                phase (((s * n + (iterFwdDiff hs P).coeff 0 : ℤ) : ℝ) * α) := by
          unfold weylSum
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [iterFwdDiff_linear_eval (by omega) hs hnez n]
        rw [hlin]
        have hkern := linear_expSum_Icc_norm_le hL
          ((weylInterval_card_le a b hs).trans hcard) s ((iterFwdDiff hs P).coeff 0) α
        rw [hs_abs] at hkern
        refine hkern.trans ?_
        have hmδ : (m : ℝ) * δ ≤ 1 / (L : ℝ) := by
          dsimp only [δ]
          have hRL : (R : ℝ) = (CP : ℝ) * (L : ℝ) ^ (k - 1) := by
            dsimp only [R]; push_cast; rfl
          have hLk : (L : ℝ) ^ k = (L : ℝ) * (L : ℝ) ^ (k - 1) := by
            rw [← pow_succ', show k - 1 + 1 = k by omega]
          have hmR : (m : ℝ) ≤ (CP : ℝ) * (L : ℝ) ^ (k - 1) := by
            rw [← hRL]; exact_mod_cast hm_le
          rw [mul_one_div, div_le_div_iff₀ (by positivity) hLR, one_mul, hLk]
          nlinarith
        have hdenPos : 0 < (m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖ := by
          have := norm_nonneg (m • (α : AddCircle (1 : ℝ)))
          have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
          positivity
        exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hdenPos (by linarith)
      have hFibCard : (Fib.card : ℝ) ≤ (2 : ℝ) ^ (k - 1) * (T : ℝ) ^ (k - 2) := by
        by_cases hemp : Fib = ∅
        · rw [hemp, card_empty]; simp
        · obtain ⟨hs₀, hhs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hhs₀' := mem_filter.mp hhs₀
          set m' := (∏ i : Fin (k - 1), hs₀ i).natAbs
          have hm'eq : CP * m' = m := hhs₀'.2
          have hm'pos : 1 ≤ m' := Int.natAbs_pos.mpr (mem_filter.mp hhs₀'.1).2
          have hm'le : m' ≤ L ^ (k - 1) := by
            have h1 : CP * m' ≤ CP * L ^ (k - 1) := hm'eq.trans_le hm_le
            exact Nat.le_of_mul_le_mul_left h1 hCP_pos
          have hsub : Fib ⊆ (shiftBox L (k - 1)).filter (fun hs => (∏ i : Fin (k - 1), hs i).natAbs = m') := by
            intro hs hhs
            simp only [Fib, Bne, mem_filter] at hhs ⊢
            exact ⟨hhs.1.1, Nat.eq_of_mul_eq_mul_left hCP_pos (hhs.2.trans hm'eq.symm)⟩
          have hc1 := (card_le_card hsub).trans (shiftBox_prod_natAbs_eq_card_le L (k - 1) (by omega) m' hm'pos)
          have hsub2 : k - 1 - 1 = k - 2 := by omega
          rw [hsub2] at hc1
          have hc2 := hc1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hT m' hm'pos hm'le) _))
          exact_mod_cast hc2
      have hden_nn : 0 ≤ 2 / ((m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖) := by
        have := norm_nonneg (m • (α : AddCircle (1 : ℝ)))
        positivity
      calc ∑ hs ∈ Fib, ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖
          ≤ ∑ _hs ∈ Fib, (2 / ((m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖)) :=
            Finset.sum_le_sum hpt
        _ = (Fib.card : ℝ) * (2 / ((m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ (k - 1) * (T : ℝ) ^ (k - 2)) *
              (2 / ((m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖)) :=
            mul_le_mul_of_nonneg_right hFibCard hden_nn
        _ = (2 : ℝ) ^ k * (T : ℝ) ^ (k - 2) *
              (1 / ((m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖)) := by
            have h2k : (2 : ℝ) ^ (k - 1) * 2 = (2 : ℝ) ^ k := by
              rw [← pow_succ, show k - 1 + 1 = k by omega]
            rw [← h2k]
            ring
    have hvino := vinogradov_reciprocal_sum (x := α) (a := r) (q := q) hq hcop happrox R hδpos
    have hmass := circleKernelMass_le (δ := 1 / (2 * (q : ℝ))) (by positivity)
    have h12q : 1 + 1 / (1 / (2 * (q : ℝ))) = 1 + 2 * (q : ℝ) := by field_simp
    rw [h12q] at hmass
    have hcoef : 2 / ((q : ℝ) * δ) = 2 * (CP : ℝ) * (L : ℝ) ^ k / (q : ℝ) := by
      dsimp only [δ]
      field_simp [hqR.ne', hCPR.ne', hLR.ne']
    have hvino2 :
        (∑ m ∈ Icc 1 R, 1 / ((m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖)) ≤
          2 * (q : ℝ) + (2 * (CP : ℝ) * (L : ℝ) ^ k / (q : ℝ)) * (∑ s ∈ Icc 1 R, 1 / (s : ℝ)) +
            28 * (2 * (R : ℝ) + (q : ℝ)) * Real.log (1 + 2 * (q : ℝ)) := by
      rw [hcoef] at hvino
      have hnonneg : 0 ≤ (2 * (R : ℝ) + (q : ℝ)) * 14 := by positivity
      have hm2 := mul_le_mul_of_nonneg_left hmass hnonneg
      linarith
    calc ∑ m ∈ Icc 1 R,
            ∑ hs ∈ Bne.filter (fun hs => CP * (∏ i : Fin (k - 1), hs i).natAbs = m),
              ‖weylSum (iterFwdDiff hs P) (weylLo a hs) (weylHi b hs) α‖
        ≤ ∑ m ∈ Icc 1 R,
            (2 : ℝ) ^ k * (T : ℝ) ^ (k - 2) *
              (1 / ((m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖)) :=
          Finset.sum_le_sum hfib
      _ = (2 : ℝ) ^ k * (T : ℝ) ^ (k - 2) *
            ∑ m ∈ Icc 1 R, 1 / ((m : ℝ) * δ + ‖m • (α : AddCircle (1 : ℝ))‖) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ k * (T : ℝ) ^ (k - 2) *
            (2 * (q : ℝ) + (2 * (CP : ℝ) * (L : ℝ) ^ k / (q : ℝ)) * (∑ s ∈ Icc 1 R, 1 / (s : ℝ)) +
              28 * (2 * (R : ℝ) + (q : ℝ)) * Real.log (1 + 2 * (q : ℝ))) :=
          mul_le_mul_of_nonneg_left hvino2 (by positivity)

/-- **Clean Textbook All-Degree (`k ≥ 2`) Weyl Minor-Arc Inequality**:
substituting `∑_{s=1}^R 1/s ≤ 1 + log R` into `weyl_minor_arc_pow_bound` yields the iconic
explicit `(1/q + 1/L + q/L^k)` form with zero hidden constants. -/
theorem weyl_minor_arc_clean_bound (P : Polynomial ℤ) (hk : 2 ≤ P.natDegree)
    {a b : ℤ} {L : ℕ} (hL : 1 ≤ L) (hcard : (Icc a b).card ≤ L)
    {α : ℝ} {r : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime r.natAbs q)
    (happrox : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (T : ℕ) (hT1 : 1 ≤ T)
    (hT : ∀ m : ℕ, 1 ≤ m → m ≤ L ^ (P.natDegree - 1) → m.divisors.card ≤ T) :
    let k := P.natDegree
    let CP := P.leadingCoeff.natAbs * k.factorial
    let R := CP * L ^ (k - 1)
    ‖weylSum P a b α‖ ^ (2 ^ (k - 1)) ≤
      (2 : ℝ) ^ (2 ^ (k - 1)) * (CP : ℝ) * (T : ℝ) ^ (k - 2) * (L : ℝ) ^ (2 ^ (k - 1)) *
        (((k - 1 : ℕ) : ℝ) / (L : ℝ) +
          2 * (1 + Real.log (R : ℝ)) / (q : ℝ) +
          56 * Real.log (1 + 2 * (q : ℝ)) / (L : ℝ) +
          (2 + 28 * Real.log (1 + 2 * (q : ℝ))) * (q : ℝ) / ((CP : ℝ) * (L : ℝ) ^ k)) := by
  intro k CP R
  have hPne : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hk; omega
  have hCP_pos : 1 ≤ CP := Nat.mul_pos (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPne))
    (Nat.factorial_pos k)
  have hR_pos : 1 ≤ R := Nat.mul_pos hCP_pos (Nat.pow_pos hL)
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hCPR : (0 : ℝ) < (CP : ℝ) := by exact_mod_cast hCP_pos
  have hCP1 : (1 : ℝ) ≤ (CP : ℝ) := by exact_mod_cast hCP_pos
  have hT1R : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hTpow1 : (1 : ℝ) ≤ (T : ℝ) ^ (k - 2) := one_le_pow₀ hT1R
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlogq : 0 ≤ Real.log (1 + 2 * (q : ℝ)) := Real.log_nonneg (by linarith)
  have hmain := weyl_minor_arc_pow_bound P hk hL hcard hq hcop happrox T hT
  have hharm := harmonic_sum_le_one_add_log hR_pos
  have h2pow : 2 ^ (k - 1) - k + k = 2 ^ (k - 1) := by
    have hk2 : ∀ n : ℕ, 2 ≤ n → n ≤ 2 ^ (n - 1) := by
      intro n
      induction n with
      | zero => omega
      | succ t iht =>
        intro ht2
        rcases le_or_gt 2 t with ht | ht
        · have h1 := iht ht
          have h2 : t - 1 + 1 = t := by omega
          rw [Nat.add_sub_cancel, ← h2, pow_succ]
          omega
        · have : t = 1 := by omega
          subst this; decide
    have := hk2 k hk
    omega
  have h2k_le : (2 : ℝ) ^ (k - 2) ≤ (2 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hterm0 :
      ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 2) * (L : ℝ) ^ (k - 1) ≤
        (2 : ℝ) ^ k * (CP : ℝ) * (T : ℝ) ^ (k - 2) * ((k - 1 : ℕ) : ℝ) * (L : ℝ) ^ (k - 1) := by
    have h1 : (2 : ℝ) ^ (k - 2) ≤ (2 : ℝ) ^ k * (CP : ℝ) * (T : ℝ) ^ (k - 2) := by
      calc (2 : ℝ) ^ (k - 2) ≤ (2 : ℝ) ^ k := h2k_le
        _ = (2 : ℝ) ^ k * 1 * 1 := by ring
        _ ≤ (2 : ℝ) ^ k * (CP : ℝ) * (T : ℝ) ^ (k - 2) := by
            have h12 : (2 : ℝ) ^ k * 1 ≤ (2 : ℝ) ^ k * (CP : ℝ) :=
              mul_le_mul_of_nonneg_left hCP1 (by positivity)
            exact mul_le_mul h12 hTpow1 zero_le_one (by positivity)
    have hnn : 0 ≤ ((k - 1 : ℕ) : ℝ) * (L : ℝ) ^ (k - 1) := by positivity
    calc ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 2) * (L : ℝ) ^ (k - 1)
        = (2 : ℝ) ^ (k - 2) * (((k - 1 : ℕ) : ℝ) * (L : ℝ) ^ (k - 1)) := by ring
      _ ≤ ((2 : ℝ) ^ k * (CP : ℝ) * (T : ℝ) ^ (k - 2)) *
            (((k - 1 : ℕ) : ℝ) * (L : ℝ) ^ (k - 1)) := mul_le_mul_of_nonneg_right h1 hnn
      _ = (2 : ℝ) ^ k * (CP : ℝ) * (T : ℝ) ^ (k - 2) * ((k - 1 : ℕ) : ℝ) * (L : ℝ) ^ (k - 1) := by
          ring
  have hinner_le :
      ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 2) * (L : ℝ) ^ (k - 1) +
        (2 : ℝ) ^ k * (T : ℝ) ^ (k - 2) *
          (2 * (q : ℝ) + (2 * (CP : ℝ) * (L : ℝ) ^ k / (q : ℝ)) * (∑ s ∈ Icc 1 R, 1 / (s : ℝ)) +
            28 * (2 * (R : ℝ) + (q : ℝ)) * Real.log (1 + 2 * (q : ℝ))) ≤
      (2 : ℝ) ^ k * (CP : ℝ) * (T : ℝ) ^ (k - 2) * (L : ℝ) ^ k *
        (((k - 1 : ℕ) : ℝ) / (L : ℝ) +
          2 * (1 + Real.log (R : ℝ)) / (q : ℝ) +
          56 * Real.log (1 + 2 * (q : ℝ)) / (L : ℝ) +
          (2 + 28 * Real.log (1 + 2 * (q : ℝ))) * (q : ℝ) / ((CP : ℝ) * (L : ℝ) ^ k)) := by
    have hRcast : (R : ℝ) = (CP : ℝ) * (L : ℝ) ^ (k - 1) := by
      dsimp only [R]; push_cast; rfl
    have hLk : (L : ℝ) ^ k = (L : ℝ) ^ (k - 1) * (L : ℝ) := by
      rw [← pow_succ, show k - 1 + 1 = k by omega]
    have hharm_mul :
        (2 * (CP : ℝ) * (L : ℝ) ^ k / (q : ℝ)) * (∑ s ∈ Icc 1 R, 1 / (s : ℝ)) ≤
          (2 * (CP : ℝ) * (L : ℝ) ^ k / (q : ℝ)) * (1 + Real.log (R : ℝ)) :=
      mul_le_mul_of_nonneg_left hharm (by positivity)
    have hstepA :
        ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 2) * (L : ℝ) ^ (k - 1) +
          (2 : ℝ) ^ k * (T : ℝ) ^ (k - 2) *
            (2 * (q : ℝ) + (2 * (CP : ℝ) * (L : ℝ) ^ k / (q : ℝ)) * (∑ s ∈ Icc 1 R, 1 / (s : ℝ)) +
              28 * (2 * (R : ℝ) + (q : ℝ)) * Real.log (1 + 2 * (q : ℝ))) ≤
        (2 : ℝ) ^ k * (CP : ℝ) * (T : ℝ) ^ (k - 2) * ((k - 1 : ℕ) : ℝ) * (L : ℝ) ^ (k - 1) +
          (2 : ℝ) ^ k * (T : ℝ) ^ (k - 2) *
            (2 * (q : ℝ) + (2 * (CP : ℝ) * (L : ℝ) ^ k / (q : ℝ)) * (1 + Real.log (R : ℝ)) +
              28 * (2 * (R : ℝ) + (q : ℝ)) * Real.log (1 + 2 * (q : ℝ))) := by
      apply add_le_add hterm0
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    refine hstepA.trans_eq ?_
    rw [hRcast]
    have hLkne : (L : ℝ) ^ k ≠ 0 := (pow_pos hLR k).ne'
    field_simp [hLR.ne', hqR.ne', hCPR.ne', hLkne]
    rw [hLk]
    ring
  have hcomb :
      ((2 * L : ℕ) : ℝ) ^ (2 ^ (k - 1) - k) * ((2 : ℝ) ^ k * (CP : ℝ) * (T : ℝ) ^ (k - 2) * (L : ℝ) ^ k) =
        (2 : ℝ) ^ (2 ^ (k - 1)) * (CP : ℝ) * (T : ℝ) ^ (k - 2) * (L : ℝ) ^ (2 ^ (k - 1)) := by
    push_cast
    rw [mul_pow]
    have h2eq : (2 : ℝ) ^ (2 ^ (k - 1) - k) * (2 : ℝ) ^ k = (2 : ℝ) ^ (2 ^ (k - 1)) := by
      rw [← pow_add, h2pow]
    have hLeq : (L : ℝ) ^ (2 ^ (k - 1) - k) * (L : ℝ) ^ k = (L : ℝ) ^ (2 ^ (k - 1)) := by
      rw [← pow_add, h2pow]
    calc (2 : ℝ) ^ (2 ^ (k - 1) - k) * (L : ℝ) ^ (2 ^ (k - 1) - k) *
            ((2 : ℝ) ^ k * (CP : ℝ) * (T : ℝ) ^ (k - 2) * (L : ℝ) ^ k)
        = ((2 : ℝ) ^ (2 ^ (k - 1) - k) * (2 : ℝ) ^ k) * (CP : ℝ) * (T : ℝ) ^ (k - 2) *
            ((L : ℝ) ^ (2 ^ (k - 1) - k) * (L : ℝ) ^ k) := by ring
      _ = (2 : ℝ) ^ (2 ^ (k - 1)) * (CP : ℝ) * (T : ℝ) ^ (k - 2) * (L : ℝ) ^ (2 ^ (k - 1)) := by
          rw [h2eq, hLeq]
  calc ‖weylSum P a b α‖ ^ (2 ^ (k - 1))
      ≤ ((2 * L : ℕ) : ℝ) ^ (2 ^ (k - 1) - k) *
          ((2 : ℝ) ^ k * (CP : ℝ) * (T : ℝ) ^ (k - 2) * (L : ℝ) ^ k *
            (((k - 1 : ℕ) : ℝ) / (L : ℝ) +
              2 * (1 + Real.log (R : ℝ)) / (q : ℝ) +
              56 * Real.log (1 + 2 * (q : ℝ)) / (L : ℝ) +
              (2 + 28 * Real.log (1 + 2 * (q : ℝ))) * (q : ℝ) / ((CP : ℝ) * (L : ℝ) ^ k))) :=
        hmain.trans (mul_le_mul_of_nonneg_left hinner_le (by positivity))
    _ = (2 : ℝ) ^ (2 ^ (k - 1)) * (CP : ℝ) * (T : ℝ) ^ (k - 2) * (L : ℝ) ^ (2 ^ (k - 1)) *
          (((k - 1 : ℕ) : ℝ) / (L : ℝ) +
            2 * (1 + Real.log (R : ℝ)) / (q : ℝ) +
            56 * Real.log (1 + 2 * (q : ℝ)) / (L : ℝ) +
            (2 + 28 * Real.log (1 + 2 * (q : ℝ))) * (q : ℝ) / ((CP : ℝ) * (L : ℝ) ^ k)) := by
        rw [← mul_assoc, hcomb]

/-- **Quadratic Weyl Minor-Arc Specialization (`deg P = 2`, ZERO Divisor Loss)**:
since `k - 2 = 0`, no divisor-function bound is required at all. -/
theorem weyl_quadratic_minor_arc_bound (P : Polynomial ℤ) (hdeg : P.natDegree = 2)
    {a b : ℤ} {L : ℕ} (hL : 1 ≤ L) (hcard : (Icc a b).card ≤ L)
    {α : ℝ} {r : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime r.natAbs q)
    (happrox : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    let CP := P.leadingCoeff.natAbs * 2
    let R := CP * L
    ‖weylSum P a b α‖ ^ 2 ≤
      (L : ℝ) + 4 * (2 * (q : ℝ) + (2 * (CP : ℝ) * (L : ℝ) ^ 2 / (q : ℝ)) * (1 + Real.log (R : ℝ)) +
        28 * (2 * (R : ℝ) + (q : ℝ)) * Real.log (1 + 2 * (q : ℝ))) := by
  intro CP R
  have hPne : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hCP_pos : 1 ≤ CP := Nat.mul_pos (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPne))
    (by decide)
  have hR_pos : 1 ≤ R := Nat.mul_pos hCP_pos hL
  have hT_triv : ∀ m : ℕ, 1 ≤ m → m ≤ L ^ (P.natDegree - 1) → m.divisors.card ≤ L + 1 := by
    intro m hm hle
    rw [hdeg] at hle
    simp only [Nat.reduceSub, pow_one] at hle
    have hsub : m.divisors ⊆ range (m + 1) := by
      intro d hd
      rw [mem_range]
      exact Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1)
    exact ((card_le_card hsub).trans_eq (card_range _)).trans (by omega)
  have h := weyl_minor_arc_pow_bound P (by omega) hL hcard hq hcop happrox (L + 1) hT_triv
  have hharm := harmonic_sum_le_one_add_log hR_pos
  have h2fac : (2 : ℕ).factorial = 2 := by decide
  simp only [hdeg, h2fac, Nat.reduceSub, pow_one, pow_zero, one_mul, Nat.cast_one] at h
  have hmul :
      (2 * (CP : ℝ) * (L : ℝ) ^ 2 / (q : ℝ)) * (∑ s ∈ Icc 1 R, 1 / (s : ℝ)) ≤
        (2 * (CP : ℝ) * (L : ℝ) ^ 2 / (q : ℝ)) * (1 + Real.log (R : ℝ)) :=
    mul_le_mul_of_nonneg_left hharm (by positivity)
  have h4 : (4 : ℝ) * (2 * (q : ℝ) + (2 * (CP : ℝ) * (L : ℝ) ^ 2 / (q : ℝ)) * (∑ s ∈ Icc 1 R, 1 / (s : ℝ)) +
        28 * (2 * (R : ℝ) + (q : ℝ)) * Real.log (1 + 2 * (q : ℝ))) ≤
      4 * (2 * (q : ℝ) + (2 * (CP : ℝ) * (L : ℝ) ^ 2 / (q : ℝ)) * (1 + Real.log (R : ℝ)) +
        28 * (2 * (R : ℝ) + (q : ℝ)) * Real.log (1 + 2 * (q : ℝ))) := by
    linarith
  have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
  rw [h22] at h
  exact h.trans (by linarith)

/-! ## Section 4: Even-Moment Parseval & Full-Degree (`k ≥ 2`) Hua's Lemma -/

private theorem intervalIntegral_finset_sum_01_weyl {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    (∫ α in (0 : ℝ)..1, ∑ i ∈ s, f i α) = ∑ i ∈ s, ∫ α in (0 : ℝ)..1, f i α := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun α => ∑ i ∈ insert a s, f i α) = fun α => f a α + ∑ i ∈ s, f i α := by
      ext α; exact Finset.sum_insert ha
    have hs_int : IntervalIntegrable (fun α => ∑ i ∈ s, f i α) volume 0 1 := by
      have h0 : IntervalIntegrable (∑ i ∈ s, f i) volume 0 1 :=
        IntervalIntegrable.sum s fun i hi => hf i (mem_insert_of_mem hi)
      have heq : (∑ i ∈ s, f i) = fun α => ∑ i ∈ s, f i α := by
        ext α; exact Finset.sum_apply α s f
      rwa [heq] at h0
    rw [hsum, intervalIntegral.integral_add (hf a (mem_insert_self a s)) hs_int,
      ih (fun i hi => hf i (mem_insert_of_mem hi)), Finset.sum_insert ha]

private theorem sum_phase_pow_eq (P : Polynomial ℤ) (A : Finset ℤ) (r : ℕ) (α : ℝ) :
    (∑ n ∈ A, phase (((P.eval n : ℤ) : ℝ) * α)) ^ r =
      ∑ u ∈ Fintype.piFinset (fun _ : Fin r => A),
        phase ((((∑ i : Fin r, P.eval (u i) : ℤ) : ℝ) * α)) := by
  rw [Finset.sum_pow']
  refine Finset.sum_congr rfl fun u _ => ?_
  clear * -
  induction r with
  | zero =>
    simp [phase_zero]
  | succ m ihm =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ihm (fun i => u i.succ), ← phase_add]
    congr 1
    push_cast
    ring

/-- **Exact Shifted Even-Moment Parseval Identity**:
for any `P : ℤ[X]`, finite `A : Finset ℤ`, `r : ℕ`, and shift `d : ℤ`,
`∫_0^1 ‖∑_{n ∈ A} e(P(n) α)‖^(2 r) * e(d α) dα` equals the exact shifted collision count
`#{(u, v) ∈ A^r × A^r : ∑ P(u_i) - ∑ P(v_i) + d = 0}`. -/
theorem integral_norm_polySum_pow_mul_phase (P : Polynomial ℤ) (A : Finset ℤ) (r : ℕ) (d : ℤ) :
    (∫ α in (0 : ℝ)..1,
      ((‖∑ n ∈ A, phase (((P.eval n : ℤ) : ℝ) * α)‖ ^ (2 * r) : ℝ) : ℂ) * phase ((d : ℝ) * α)) =
    ((((Fintype.piFinset (fun _ : Fin r => A) ×ˢ Fintype.piFinset (fun _ : Fin r => A)).filter
        (fun uv => (∑ i : Fin r, P.eval (uv.1 i)) - (∑ i : Fin r, P.eval (uv.2 i)) + d = 0)).card
      : ℕ) : ℂ) := by
  set S := Fintype.piFinset (fun _ : Fin r => A)
  have hexp : ∀ α : ℝ,
      ((‖∑ n ∈ A, phase (((P.eval n : ℤ) : ℝ) * α)‖ ^ (2 * r) : ℝ) : ℂ) * phase ((d : ℝ) * α) =
        ∑ uv ∈ S ×ˢ S,
          phase ((((∑ i : Fin r, P.eval (uv.1 i)) - (∑ i : Fin r, P.eval (uv.2 i)) + d : ℤ) : ℝ) * α) := by
    intro α
    have hpow : ‖∑ n ∈ A, phase (((P.eval n : ℤ) : ℝ) * α)‖ ^ (2 * r) =
        ‖(∑ n ∈ A, phase (((P.eval n : ℤ) : ℝ) * α)) ^ r‖ ^ 2 := by
      rw [norm_pow, ← pow_mul, mul_comm]
    rw [hpow, Complex.ofReal_pow, ← Complex.mul_conj', sum_phase_pow_eq, map_sum,
      Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul]
    refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => ?_
    rw [← phase_neg, ← phase_add, ← phase_add]
    congr 1
    push_cast
    ring
  simp_rw [hexp]
  rw [intervalIntegral_finset_sum_01_weyl]
  · simp_rw [integral_phase_int]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  · intro uv _
    exact (continuous_phase_mul _).intervalIntegrable 0 1

/-- Real-part shifted even-moment Parseval identity. -/
theorem integral_norm_polySum_pow_mul_re_phase (P : Polynomial ℤ) (A : Finset ℤ) (r : ℕ) (d : ℤ) :
    (∫ α in (0 : ℝ)..1,
      ‖∑ n ∈ A, phase (((P.eval n : ℤ) : ℝ) * α)‖ ^ (2 * r) * (phase ((d : ℝ) * α)).re) =
    ((((Fintype.piFinset (fun _ : Fin r => A) ×ˢ Fintype.piFinset (fun _ : Fin r => A)).filter
        (fun uv => (∑ i : Fin r, P.eval (uv.1 i)) - (∑ i : Fin r, P.eval (uv.2 i)) + d = 0)).card
      : ℕ) : ℝ) := by
  have hcont : Continuous (fun α : ℝ =>
      ((‖∑ n ∈ A, phase (((P.eval n : ℤ) : ℝ) * α)‖ ^ (2 * r) : ℝ) : ℂ) * phase ((d : ℝ) * α)) := by
    have h1 : Continuous (fun α : ℝ => ∑ n ∈ A, phase (((P.eval n : ℤ) : ℝ) * α)) := by
      unfold phase
      fun_prop
    exact (Complex.continuous_ofReal.comp ((h1.norm).pow (2 * r))).mul (continuous_phase_mul d)
  have hre := Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) 0 1)
  have hpt : (fun α : ℝ =>
      Complex.reCLM (((‖∑ n ∈ A, phase (((P.eval n : ℤ) : ℝ) * α)‖ ^ (2 * r) : ℝ) : ℂ) *
        phase ((d : ℝ) * α))) =
      fun α : ℝ => ‖∑ n ∈ A, phase (((P.eval n : ℤ) : ℝ) * α)‖ ^ (2 * r) * (phase ((d : ℝ) * α)).re := by
    ext α
    rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hpt] at hre
  rw [hre, integral_norm_polySum_pow_mul_phase]
  simp [Complex.reCLM_apply]

/-- Exact Parseval bridge: `∫_0^1 ‖∑_{n ∈ A} e(P(n) α)‖^(2 r) dα = polyEnergy r P A`. -/
theorem integral_norm_polySum_pow_eq_polyEnergy (P : Polynomial ℤ) (A : Finset ℤ) (r : ℕ) :
    (∫ α in (0 : ℝ)..1, ‖∑ n ∈ A, phase (((P.eval n : ℤ) : ℝ) * α)‖ ^ (2 * r)) =
      (polyEnergy r P A : ℝ) := by
  have h := integral_norm_polySum_pow_mul_re_phase P A r 0
  simp only [Int.cast_zero, zero_mul, phase_zero, Complex.one_re, mul_one, add_zero,
    sub_eq_zero] at h
  exact h

/-- Explicit inductive Hua constant `huaConst k T j` for degree `k`, divisor cap `T`,
and moment index `j` (`1 ≤ j ≤ k`):
- `huaConst k T 1 = k`
- `huaConst k T (j + 1) = 2^(2^j - 1) * (k * huaConst k T j + k * T^j)`. -/
def huaConst (k T : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => (k : ℝ)
  | j + 1 => (2 : ℝ) ^ (2 ^ j - 1) * ((k : ℝ) * huaConst k T j + (k : ℝ) * (T : ℝ) ^ j)

theorem huaConst_nonneg (k T j : ℕ) : 0 ≤ huaConst k T j := by
  induction j with
  | zero => simp [huaConst]
  | succ m ih =>
    rcases m with _ | r
    · simp [huaConst]
    · simp only [huaConst]
      positivity

/-- **Full-Degree Hua's Lemma (`1 ≤ j ≤ deg P`)**:
for ANY integer polynomial `P : ℤ[X]` of degree `k := P.natDegree ≥ 1`,
ANY integer interval `Icc a b` with `card ≤ L` (`1 ≤ L`),
ANY `1 ≤ j ≤ k`, and ANY divisor cap `T` on the nonzero values of `iterFwdDiff hs P`
for `1 ≤ r < j`,
`∫_0^1 ‖weylSum P a b α‖^(2^j) dα ≤ huaConst k T j * L^(2^j - j)`. -/
theorem hua_lemma_all_degrees (P : Polynomial ℤ) (hk : 1 ≤ P.natDegree)
    {a b : ℤ} {L : ℕ} (hL : 1 ≤ L) (hcard : (Icc a b).card ≤ L)
    (T : ℕ) :
    ∀ j : ℕ, 1 ≤ j → j ≤ P.natDegree →
      (∀ (r : ℕ), 1 ≤ r → r < j →
        ∀ hs ∈ shiftBox L r, (∀ i : Fin r, hs i ≠ 0) →
          ∀ n ∈ weylInterval a b hs,
            (iterFwdDiff hs P).eval n ≠ 0 →
              ((iterFwdDiff hs P).eval n).natAbs.divisors.card ≤ T) →
      (∫ α in (0 : ℝ)..1, ‖weylSum P a b α‖ ^ (2 ^ j)) ≤
        huaConst P.natDegree T j * (L : ℝ) ^ (2 ^ j - j) := by
  set k := P.natDegree
  set I := Icc a b
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  intro j hj hjk
  induction j with
  | zero => omega
  | succ m ih =>
    intro hT
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · -- Base case j = 1: ∫ |S|^2 = polyEnergy 1 P I ≤ k * L
      have hpar := integral_norm_polySum_pow_eq_polyEnergy P I 1
      have h21 : 2 ^ 1 = 2 * 1 := by decide
      rw [h21]
      change (∫ α in (0 : ℝ)..1, ‖∑ n ∈ I, phase (((P.eval n : ℤ) : ℝ) * α)‖ ^ (2 * 1)) ≤ _
      rw [hpar]
      have he1 : polyEnergy 1 P I ≤ k * I.card := by
        unfold polyEnergy collisionCount
        have hle :
            ((Fintype.piFinset (fun _ : Fin 1 => I) ×ˢ Fintype.piFinset (fun _ : Fin 1 => I)).filter
                (fun uv => ∑ i : Fin 1, P.eval (uv.1 i) = ∑ i : Fin 1, P.eval (uv.2 i))).card ≤
              ((I ×ˢ I).filter (fun xy => P.eval xy.1 = P.eval xy.2)).card := by
          apply Finset.card_le_card_of_injOn (fun uv => (uv.1 0, uv.2 0))
          · intro uv huv
            simp only [Finset.mem_coe, mem_filter, mem_product, Fintype.mem_piFinset,
              Fin.sum_univ_one] at huv ⊢
            exact ⟨⟨huv.1.1 0, huv.1.2 0⟩, huv.2⟩
          · intro u _ v _ hEq
            apply Prod.ext <;> (ext i; fin_cases i)
            · exact congrArg Prod.fst hEq
            · exact congrArg Prod.snd hEq
        exact hle.trans (poly_equal_pairs_card_le P hk I)
      have he1' : (polyEnergy 1 P I : ℝ) ≤ (k : ℝ) * (L : ℝ) := by
        exact_mod_cast he1.trans (Nat.mul_le_mul_left k hcard)
      simpa [huaConst] using he1'
    · -- Inductive step m → m + 1 (1 ≤ m, m + 1 ≤ k)
      have hIH : (∫ α in (0 : ℝ)..1, ‖weylSum P a b α‖ ^ (2 ^ m)) ≤
          huaConst k T m * (L : ℝ) ^ (2 ^ m - m) :=
        ih hmpos (by omega) (fun r hr1 hrm => hT r hr1 (by omega))
      set r := 2 ^ (m - 1)
      have h2r : 2 * r = 2 ^ m := by
        dsimp only [r]
        rw [← pow_succ', Nat.sub_add_cancel hmpos]
      have h2m1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
      -- Pointwise multiply weyl_differencing_signed at m by ‖weylSum P a b α‖^(2^m) ≥ 0
      have hpt : ∀ α : ℝ,
          ‖weylSum P a b α‖ ^ (2 ^ (m + 1)) ≤
            ((2 * L : ℕ) : ℝ) ^ (2 ^ m - m - 1) *
              ∑ hs ∈ shiftBox L m,
                ∑ n ∈ weylInterval a b hs,
                  ‖weylSum P a b α‖ ^ (2 * r) *
                    (phase ((((iterFwdDiff hs P).eval n : ℤ) : ℝ) * α)).re := by
        intro α
        have hws := weyl_differencing_signed hL hcard P α m hmpos
        have hmul := mul_le_mul_of_nonneg_left hws (pow_nonneg (norm_nonneg (weylSum P a b α)) (2 ^ m))
        rw [← pow_add, ← h2m1] at hmul
        refine hmul.trans_eq ?_
        rw [mul_left_comm, h2r]
        congr 1
        rw [Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun hs _ => ?_
        dsimp only [weylSum, weylInterval]
        rw [Complex.re_sum, Finset.mul_sum]
      -- Integrate both sides over [0, 1]
      have hIntL : IntervalIntegrable (fun α : ℝ => ‖weylSum P a b α‖ ^ (2 ^ (m + 1))) volume 0 1 :=
        (((continuous_weylSum P a b).norm).pow _).intervalIntegrable 0 1
      have hIntTerm : ∀ hs ∈ shiftBox L m, ∀ n ∈ weylInterval a b hs,
          IntervalIntegrable
            (fun α : ℝ => ‖weylSum P a b α‖ ^ (2 * r) *
              (phase ((((iterFwdDiff hs P).eval n : ℤ) : ℝ) * α)).re) volume 0 1 := by
        intro hs _ n _
        exact ((((continuous_weylSum P a b).norm).pow _).mul
          (Complex.continuous_re.comp (continuous_phase_mul _))).intervalIntegrable 0 1
      have hIntInner : ∀ hs ∈ shiftBox L m,
          IntervalIntegrable
            (fun α : ℝ => ∑ n ∈ weylInterval a b hs,
              ‖weylSum P a b α‖ ^ (2 * r) *
                (phase ((((iterFwdDiff hs P).eval n : ℤ) : ℝ) * α)).re) volume 0 1 := by
        intro hs hhs
        have h0 : IntervalIntegrable
            (∑ n ∈ weylInterval a b hs,
              fun α : ℝ => ‖weylSum P a b α‖ ^ (2 * r) *
                (phase ((((iterFwdDiff hs P).eval n : ℤ) : ℝ) * α)).re) volume 0 1 :=
          IntervalIntegrable.sum _ fun n hn => hIntTerm hs hhs n hn
        have heq : (∑ n ∈ weylInterval a b hs,
              fun α : ℝ => ‖weylSum P a b α‖ ^ (2 * r) *
                (phase ((((iterFwdDiff hs P).eval n : ℤ) : ℝ) * α)).re) =
            fun α : ℝ => ∑ n ∈ weylInterval a b hs,
              ‖weylSum P a b α‖ ^ (2 * r) *
                (phase ((((iterFwdDiff hs P).eval n : ℤ) : ℝ) * α)).re := by
          ext α; exact Finset.sum_apply α _ _
        rwa [heq] at h0
      have hIntSum : IntervalIntegrable
          (fun α : ℝ => ∑ hs ∈ shiftBox L m, ∑ n ∈ weylInterval a b hs,
            ‖weylSum P a b α‖ ^ (2 * r) *
              (phase ((((iterFwdDiff hs P).eval n : ℤ) : ℝ) * α)).re) volume 0 1 := by
        have h0 : IntervalIntegrable
            (∑ hs ∈ shiftBox L m, fun α : ℝ => ∑ n ∈ weylInterval a b hs,
              ‖weylSum P a b α‖ ^ (2 * r) *
                (phase ((((iterFwdDiff hs P).eval n : ℤ) : ℝ) * α)).re) volume 0 1 :=
          IntervalIntegrable.sum _ hIntInner
        have heq : (∑ hs ∈ shiftBox L m, fun α : ℝ => ∑ n ∈ weylInterval a b hs,
              ‖weylSum P a b α‖ ^ (2 * r) *
                (phase ((((iterFwdDiff hs P).eval n : ℤ) : ℝ) * α)).re) =
            fun α : ℝ => ∑ hs ∈ shiftBox L m, ∑ n ∈ weylInterval a b hs,
              ‖weylSum P a b α‖ ^ (2 * r) *
                (phase ((((iterFwdDiff hs P).eval n : ℤ) : ℝ) * α)).re := by
          ext α; exact Finset.sum_apply α _ _
        rwa [heq] at h0
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        hIntL (hIntSum.const_mul _) (fun α _ => hpt α)
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral_finset_sum_01_weyl (shiftBox L m) _ hIntInner] at hmono
      have hrew_sum :
          (∑ hs ∈ shiftBox L m,
            ∫ α in (0 : ℝ)..1, ∑ n ∈ weylInterval a b hs,
              ‖weylSum P a b α‖ ^ (2 * r) *
                (phase ((((iterFwdDiff hs P).eval n : ℤ) : ℝ) * α)).re) =
          ∑ hs ∈ shiftBox L m, ∑ n ∈ weylInterval a b hs,
            ((((Fintype.piFinset (fun _ : Fin r => I) ×ˢ Fintype.piFinset (fun _ : Fin r => I)).filter
                (fun uv => (∑ i : Fin r, P.eval (uv.1 i)) - (∑ i : Fin r, P.eval (uv.2 i)) +
                  (iterFwdDiff hs P).eval n = 0)).card : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun hs hhs => ?_
        rw [intervalIntegral_finset_sum_01_weyl (weylInterval a b hs) _ (hIntTerm hs hhs)]
        refine Finset.sum_congr rfl fun n _ => ?_
        exact integral_norm_polySum_pow_mul_re_phase P I r ((iterFwdDiff hs P).eval n)
      rw [hrew_sum] at hmono
      -- Identify polyEnergy r P I with the IH bound
      have hEr_le : (polyEnergy r P I : ℝ) ≤ huaConst k T m * (L : ℝ) ^ (2 ^ m - m) := by
        have hpar := integral_norm_polySum_pow_eq_polyEnergy P I r
        rw [← hpar, h2r]
        exact hIH
      -- Split shiftBox L m into zero-product B0 and nonzero-product Bne
      set S := Fintype.piFinset (fun _ : Fin r => I)
      set B0 := (shiftBox L m).filter (fun hs => ∏ i : Fin m, hs i = 0)
      set Bne := (shiftBox L m).filter (fun hs => ∏ i : Fin m, hs i ≠ 0)
      set countPair : (Fin m → ℤ) → ℤ → ℕ := fun hs n =>
        ((S ×ˢ S).filter (fun uv =>
          (∑ i : Fin r, P.eval (uv.1 i)) - (∑ i : Fin r, P.eval (uv.2 i)) +
            (iterFwdDiff hs P).eval n = 0)).card
      have hsplitB :
          (∑ hs ∈ shiftBox L m, ∑ n ∈ weylInterval a b hs, (countPair hs n : ℝ)) =
            (∑ hs ∈ B0, ∑ n ∈ weylInterval a b hs, (countPair hs n : ℝ)) +
              (∑ hs ∈ Bne, ∑ n ∈ weylInterval a b hs, (countPair hs n : ℝ)) := by
        simpa [B0, Bne] using (Finset.sum_filter_add_sum_filter_not (shiftBox L m)
          (fun hs => ∏ i : Fin m, hs i = 0)
          (fun hs => ∑ n ∈ weylInterval a b hs, (countPair hs n : ℝ))).symm
      -- Bound Part 1 (zero-product hs): iterFwdDiff hs P = 0, so countPair hs n = polyEnergy r P I
      have hPart1 :
          (∑ hs ∈ B0, ∑ n ∈ weylInterval a b hs, (countPair hs n : ℝ)) ≤
            ((m : ℝ) * ((2 * L : ℕ) : ℝ) ^ (m - 1) * (L : ℝ)) * (polyEnergy r P I : ℝ) := by
        have hinner0 : ∀ hs ∈ B0,
            (∑ n ∈ weylInterval a b hs, (countPair hs n : ℝ)) ≤ (L : ℝ) * (polyEnergy r P I : ℝ) := by
          intro hs hhs
          have hex0 : ∃ i : Fin m, hs i = 0 := by
            have hp0 := (mem_filter.mp hhs).2
            obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hp0
            exact ⟨i, hi⟩
          have hdiff0 : iterFwdDiff hs P = 0 := iterFwdDiff_eq_zero_of_exists_zero hs P hex0
          have hterm : ∀ n ∈ weylInterval a b hs, (countPair hs n : ℝ) = (polyEnergy r P I : ℝ) := by
            intro n _
            dsimp only [countPair]
            simp only [hdiff0, Polynomial.eval_zero, add_zero]
            unfold polyEnergy collisionCount
            congr 2
            ext uv
            simp [S, sub_eq_zero]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (weylInterval_card_le a b hs).trans hcard) (Nat.cast_nonneg _)
        have hB0c : (B0.card : ℝ) ≤ (m : ℝ) * ((2 * L : ℕ) : ℝ) ^ (m - 1) := by
          exact_mod_cast shiftBox_prod_zero_card_le hL m
        calc ∑ hs ∈ B0, ∑ n ∈ weylInterval a b hs, (countPair hs n : ℝ)
            ≤ ∑ _hs ∈ B0, ((L : ℝ) * (polyEnergy r P I : ℝ)) := Finset.sum_le_sum hinner0
          _ = (B0.card : ℝ) * ((L : ℝ) * (polyEnergy r P I : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((m : ℝ) * ((2 * L : ℕ) : ℝ) ^ (m - 1)) * ((L : ℝ) * (polyEnergy r P I : ℝ)) :=
              mul_le_mul_of_nonneg_right hB0c (by positivity)
          _ = ((m : ℝ) * ((2 * L : ℕ) : ℝ) ^ (m - 1) * (L : ℝ)) * (polyEnergy r P I : ℝ) := by ring
      -- Bound Part 2 (nonzero-product hs): swap sums to sum over uv ∈ S ×ˢ S
      have hPart2 :
          (∑ hs ∈ Bne, ∑ n ∈ weylInterval a b hs, (countPair hs n : ℝ)) ≤
            (((k - m : ℕ) : ℝ) * ((2 * L : ℕ) : ℝ) ^ m) * (polyEnergy r P I : ℝ) +
              (L : ℝ) ^ (2 ^ m) * (((k - m : ℕ) : ℝ) * (2 * (T : ℝ)) ^ m) := by
        -- Rewrite as integer sum and swap via double counting over uv ∈ S ×ˢ S
        have hNat :
            (∑ hs ∈ Bne, ∑ n ∈ weylInterval a b hs, countPair hs n) ≤
              (k - m) * (2 * L) ^ m * polyEnergy r P I +
                L ^ (2 ^ m) * ((k - m) * (2 * T) ^ m) := by
          have hswap :
              (∑ hs ∈ Bne, ∑ n ∈ weylInterval a b hs, countPair hs n) =
                ∑ uv ∈ S ×ˢ S,
                  ∑ hs ∈ Bne,
                    ((weylInterval a b hs).filter (fun n =>
                      (iterFwdDiff hs P).eval n =
                        (∑ i : Fin r, P.eval (uv.2 i)) - (∑ i : Fin r, P.eval (uv.1 i)))).card := by
            have h1 : ∀ hs ∈ Bne, ∀ n ∈ weylInterval a b hs,
                countPair hs n = ∑ uv ∈ S ×ˢ S,
                  if (iterFwdDiff hs P).eval n =
                      (∑ i : Fin r, P.eval (uv.2 i)) - (∑ i : Fin r, P.eval (uv.1 i))
                  then 1 else 0 := by
              intro hs _ n _
              dsimp only [countPair]
              rw [Finset.card_filter]
              refine Finset.sum_congr rfl fun uv _ => ?_
              have hiff : ((∑ i : Fin r, P.eval (uv.1 i)) - (∑ i : Fin r, P.eval (uv.2 i)) +
                  (iterFwdDiff hs P).eval n = 0) ↔
                  ((iterFwdDiff hs P).eval n =
                    (∑ i : Fin r, P.eval (uv.2 i)) - (∑ i : Fin r, P.eval (uv.1 i))) := by omega
              simp only [hiff]
            calc ∑ hs ∈ Bne, ∑ n ∈ weylInterval a b hs, countPair hs n
                = ∑ hs ∈ Bne, ∑ n ∈ weylInterval a b hs, ∑ uv ∈ S ×ˢ S,
                    if (iterFwdDiff hs P).eval n =
                        (∑ i : Fin r, P.eval (uv.2 i)) - (∑ i : Fin r, P.eval (uv.1 i))
                    then 1 else 0 :=
                  Finset.sum_congr rfl fun hs hhs => Finset.sum_congr rfl fun n hn => h1 hs hhs n hn
              _ = ∑ hs ∈ Bne, ∑ uv ∈ S ×ˢ S, ∑ n ∈ weylInterval a b hs,
                    if (iterFwdDiff hs P).eval n =
                        (∑ i : Fin r, P.eval (uv.2 i)) - (∑ i : Fin r, P.eval (uv.1 i))
                    then 1 else 0 :=
                  Finset.sum_congr rfl fun hs _ => Finset.sum_comm
              _ = ∑ uv ∈ S ×ˢ S, ∑ hs ∈ Bne, ∑ n ∈ weylInterval a b hs,
                    if (iterFwdDiff hs P).eval n =
                        (∑ i : Fin r, P.eval (uv.2 i)) - (∑ i : Fin r, P.eval (uv.1 i))
                    then 1 else 0 := Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun uv _ => Finset.sum_congr rfl fun hs _ =>
                    (Finset.card_filter _ _).symm
          rw [hswap]
          -- Split uv ∈ S ×ˢ S into δ = 0 and δ ≠ 0
          set Diag := (S ×ˢ S).filter (fun uv =>
            (∑ i : Fin r, P.eval (uv.2 i)) - (∑ i : Fin r, P.eval (uv.1 i)) = 0)
          set Off := (S ×ˢ S).filter (fun uv =>
            (∑ i : Fin r, P.eval (uv.2 i)) - (∑ i : Fin r, P.eval (uv.1 i)) ≠ 0)
          have hsplitUV :
              (∑ uv ∈ S ×ˢ S, ∑ hs ∈ Bne,
                  ((weylInterval a b hs).filter (fun n =>
                    (iterFwdDiff hs P).eval n =
                      (∑ i : Fin r, P.eval (uv.2 i)) - (∑ i : Fin r, P.eval (uv.1 i)))).card) =
              (∑ uv ∈ Diag, ∑ hs ∈ Bne,
                  ((weylInterval a b hs).filter (fun n =>
                    (iterFwdDiff hs P).eval n =
                      (∑ i : Fin r, P.eval (uv.2 i)) - (∑ i : Fin r, P.eval (uv.1 i)))).card) +
              (∑ uv ∈ Off, ∑ hs ∈ Bne,
                  ((weylInterval a b hs).filter (fun n =>
                    (iterFwdDiff hs P).eval n =
                      (∑ i : Fin r, P.eval (uv.2 i)) - (∑ i : Fin r, P.eval (uv.1 i)))).card) := by
            simpa [Diag, Off] using (Finset.sum_filter_add_sum_filter_not (S ×ˢ S)
              (fun uv => (∑ i : Fin r, P.eval (uv.2 i)) - (∑ i : Fin r, P.eval (uv.1 i)) = 0)
              (fun uv => ∑ hs ∈ Bne, ((weylInterval a b hs).filter (fun n =>
                (iterFwdDiff hs P).eval n =
                  (∑ i : Fin r, P.eval (uv.2 i)) - (∑ i : Fin r, P.eval (uv.1 i)))).card)).symm
          rw [hsplitUV]
          have hdeg_hs : ∀ hs ∈ Bne, (iterFwdDiff hs P).natDegree = k - m := by
            intro hs hhs
            have hnez : ∀ i : Fin m, hs i ≠ 0 := fun i hi =>
              (mem_filter.mp hhs).2 (Finset.prod_eq_zero (mem_univ i) hi)
            exact (iterFwdDiff_natDegree_and_leadingCoeff hs P (by omega) hnez).1
          apply Nat.add_le_add
          · -- Subcase 2a: δ = 0 (at most polyEnergy r P I tuples uv, each with ≤ (k - m) * (2L)^m)
            have hDiagCard : Diag.card = polyEnergy r P I := by
              unfold polyEnergy collisionCount
              congr 1
              ext uv
              simp only [Diag, S, mem_filter, mem_product]
              exact and_congr_right fun _ => by omega
            have hBneCard : Bne.card ≤ (2 * L) ^ m :=
              (card_le_card (filter_subset _ _)).trans (shiftBox_card_le hL m)
            calc ∑ uv ∈ Diag, ∑ hs ∈ Bne,
                    ((weylInterval a b hs).filter (fun n =>
                      (iterFwdDiff hs P).eval n =
                        (∑ i : Fin r, P.eval (uv.2 i)) - (∑ i : Fin r, P.eval (uv.1 i)))).card
                ≤ ∑ _uv ∈ Diag, ((k - m) * (2 * L) ^ m) := by
                  refine Finset.sum_le_sum fun uv _ => ?_
                  calc ∑ hs ∈ Bne, ((weylInterval a b hs).filter _).card
                      ≤ ∑ _hs ∈ Bne, (k - m) := Finset.sum_le_sum fun hs hhs => by
                        have hd := hdeg_hs hs hhs
                        have hle := poly_eval_eq_card_le (iterFwdDiff hs P) (by omega)
                          (weylInterval a b hs)
                          ((∑ i : Fin r, P.eval (uv.2 i)) - (∑ i : Fin r, P.eval (uv.1 i)))
                        rwa [hd] at hle
                    _ = Bne.card * (k - m) := by rw [Finset.sum_const, smul_eq_mul]
                    _ ≤ (2 * L) ^ m * (k - m) := Nat.mul_le_mul_right _ hBneCard
                    _ = (k - m) * (2 * L) ^ m := mul_comm _ _
              _ = Diag.card * ((k - m) * (2 * L) ^ m) := by rw [Finset.sum_const, smul_eq_mul]
              _ = (k - m) * (2 * L) ^ m * polyEnergy r P I := by rw [hDiagCard, mul_comm]
          · -- Subcase 2b: δ ≠ 0 (at most L^(2^m) tuples uv; for each, h_i ∣ δ gives ≤ (2T)^m shifts)
            have hOffCard : Off.card ≤ L ^ (2 ^ m) := by
              calc Off.card ≤ (S ×ˢ S).card := card_le_card (filter_subset _ _)
                _ = S.card * S.card := card_product S S
                _ = I.card ^ r * I.card ^ r := by simp [S, Fintype.card_piFinset]
                _ = I.card ^ (2 ^ m) := by rw [← pow_add, show r + r = 2 ^ m by omega]
                _ ≤ L ^ (2 ^ m) := Nat.pow_le_pow_left hcard _
            calc ∑ uv ∈ Off, ∑ hs ∈ Bne,
                    ((weylInterval a b hs).filter (fun n =>
                      (iterFwdDiff hs P).eval n =
                        (∑ i : Fin r, P.eval (uv.2 i)) - (∑ i : Fin r, P.eval (uv.1 i)))).card
                ≤ ∑ _uv ∈ Off, ((k - m) * (2 * T) ^ m) := by
                  refine Finset.sum_le_sum fun uv huv => ?_
                  set δ : ℤ := (∑ i : Fin r, P.eval (uv.2 i)) - (∑ i : Fin r, P.eval (uv.1 i))
                  have hδne : δ ≠ 0 := (mem_filter.mp huv).2
                  set Active := Bne.filter (fun hs =>
                    ∃ n ∈ weylInterval a b hs, (iterFwdDiff hs P).eval n = δ)
                  have hrestrict :
                      (∑ hs ∈ Bne, ((weylInterval a b hs).filter (fun n =>
                          (iterFwdDiff hs P).eval n = δ)).card) =
                        ∑ hs ∈ Active, ((weylInterval a b hs).filter (fun n =>
                          (iterFwdDiff hs P).eval n = δ)).card := by
                    symm
                    refine Finset.sum_subset (filter_subset _ _) fun hs hhs hnot => ?_
                    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                    intro n hn
                    exact hnot (mem_filter.mpr ⟨hhs, n, (mem_filter.mp hn).1, (mem_filter.mp hn).2⟩)
                  rw [hrestrict]
                  by_cases hAemp : Active = ∅
                  · rw [hAemp, Finset.sum_empty]; exact Nat.zero_le _
                  · obtain ⟨hs₀, hhs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hAemp
                    have hhs₀' := mem_filter.mp hhs₀
                    obtain ⟨n₀, hn₀, hn₀eq⟩ := hhs₀'.2
                    have hnez₀ : ∀ i : Fin m, hs₀ i ≠ 0 := fun i hi =>
                      (mem_filter.mp hhs₀'.1).2 (Finset.prod_eq_zero (mem_univ i) hi)
                    have hδT : δ.natAbs.divisors.card ≤ T := by
                      have h := hT m hmpos (by omega) hs₀ (mem_filter.mp hhs₀'.1).1 hnez₀ n₀ hn₀
                        (by rw [hn₀eq]; exact hδne)
                      rwa [hn₀eq] at h
                    -- Every hs ∈ Active has hs i ∈ ±divisors(δ.natAbs) for every i : Fin m
                    set Dδ : Finset ℤ := δ.natAbs.divisors.biUnion (fun d => {(d : ℤ), -(d : ℤ)})
                    have hDδ : Dδ.card ≤ 2 * T := by
                      calc Dδ.card
                          ≤ ∑ d ∈ δ.natAbs.divisors, ({(d : ℤ), -(d : ℤ)} : Finset ℤ).card :=
                            card_biUnion_le
                        _ ≤ ∑ _d ∈ δ.natAbs.divisors, 2 :=
                            Finset.sum_le_sum fun _ _ => card_insert_le _ _
                        _ = 2 * δ.natAbs.divisors.card := by
                            rw [Finset.sum_const, smul_eq_mul, mul_comm]
                        _ ≤ 2 * T := Nat.mul_le_mul_left 2 hδT
                    have hActiveSub : Active ⊆ Fintype.piFinset (fun _ : Fin m => Dδ) := by
                      intro hs hhs
                      have hhs' := mem_filter.mp hhs
                      obtain ⟨n, _, hneq⟩ := hhs'.2
                      have hdvd_prod : (∏ i : Fin m, hs i) ∣ δ := by
                        rw [← hneq]
                        exact prod_dvd_iterFwdDiff_eval hs P n
                      rw [Fintype.mem_piFinset]
                      intro i
                      have hi_dvd : hs i ∣ δ :=
                        (Finset.dvd_prod_of_mem hs (mem_univ i)).trans hdvd_prod
                      have hi_abs_dvd : (hs i).natAbs ∣ δ.natAbs :=
                        Int.natAbs_dvd_natAbs.mpr hi_dvd
                      rw [Finset.mem_biUnion]
                      refine ⟨(hs i).natAbs,
                        Nat.mem_divisors.mpr ⟨hi_abs_dvd, Int.natAbs_ne_zero.mpr hδne⟩, ?_⟩
                      rw [mem_insert, mem_singleton]
                      rcases Int.natAbs_eq (hs i) with hpos | hneg
                      · left; exact hpos
                      · right; exact hneg
                    have hActCard : Active.card ≤ (2 * T) ^ m := by
                      calc Active.card
                          ≤ (Fintype.piFinset (fun _ : Fin m => Dδ)).card := card_le_card hActiveSub
                        _ = Dδ.card ^ m := by simp [Fintype.card_piFinset]
                        _ ≤ (2 * T) ^ m := Nat.pow_le_pow_left hDδ m
                    calc ∑ hs ∈ Active, ((weylInterval a b hs).filter (fun n =>
                            (iterFwdDiff hs P).eval n = δ)).card
                        ≤ ∑ _hs ∈ Active, (k - m) := Finset.sum_le_sum fun hs hhs => by
                          have hd := hdeg_hs hs (mem_filter.mp hhs).1
                          have hle := poly_eval_eq_card_le (iterFwdDiff hs P) (by omega)
                            (weylInterval a b hs) δ
                          rwa [hd] at hle
                      _ = Active.card * (k - m) := by rw [Finset.sum_const, smul_eq_mul]
                      _ ≤ (2 * T) ^ m * (k - m) := Nat.mul_le_mul_right _ hActCard
                      _ = (k - m) * (2 * T) ^ m := mul_comm _ _
              _ = Off.card * ((k - m) * (2 * T) ^ m) := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ L ^ (2 ^ m) * ((k - m) * (2 * T) ^ m) := Nat.mul_le_mul_right _ hOffCard
        have hNatR : ((∑ hs ∈ Bne, ∑ n ∈ weylInterval a b hs, countPair hs n : ℕ) : ℝ) ≤
            (((k - m) * (2 * L) ^ m * polyEnergy r P I +
              L ^ (2 ^ m) * ((k - m) * (2 * T) ^ m) : ℕ) : ℝ) := by
          exact_mod_cast hNat
        simpa [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hNatR
      -- Combine Part 1 + Part 2 and multiply by (2 L)^(2^m - m - 1)
      have h2m_ge : m + 1 ≤ 2 ^ m := by
        clear * - hmpos
        induction m with
        | zero => omega
        | succ t iht =>
          rcases Nat.eq_zero_or_pos t with rfl | ht
          · decide
          · have := iht ht
            rw [pow_succ]; omega
      have hPart12 :
          (∑ hs ∈ shiftBox L m, ∑ n ∈ weylInterval a b hs, (countPair hs n : ℝ)) ≤
            ((k : ℝ) * (2 : ℝ) ^ m * (L : ℝ) ^ m) * (huaConst k T m * (L : ℝ) ^ (2 ^ m - m)) +
              (L : ℝ) ^ (2 ^ m) * ((k : ℝ) * (2 : ℝ) ^ m * (T : ℝ) ^ m) := by
        have h1 : (m : ℝ) * ((2 * L : ℕ) : ℝ) ^ (m - 1) * (L : ℝ) +
            ((k - m : ℕ) : ℝ) * ((2 * L : ℕ) : ℝ) ^ m ≤
            (k : ℝ) * (2 : ℝ) ^ m * (L : ℝ) ^ m := by
          push_cast
          rw [mul_pow, mul_pow]
          have hLpow : (L : ℝ) ^ (m - 1) * (L : ℝ) = (L : ℝ) ^ m := by
            rw [← pow_succ, Nat.sub_add_cancel hmpos]
          have h2le : (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ m :=
            pow_le_pow_right₀ (by norm_num) (Nat.sub_le m 1)
          have hkm : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
          rw [hkm]
          have hA : (m : ℝ) * ((2 : ℝ) ^ (m - 1) * (L : ℝ) ^ (m - 1)) * (L : ℝ) =
              (m : ℝ) * (2 : ℝ) ^ (m - 1) * (L : ℝ) ^ m := by
            rw [← hLpow]; ring
          rw [hA]
          have hB : (m : ℝ) * (2 : ℝ) ^ (m - 1) * (L : ℝ) ^ m ≤
              (m : ℝ) * (2 : ℝ) ^ m * (L : ℝ) ^ m := by
            have hnn : 0 ≤ (m : ℝ) * (L : ℝ) ^ m := by positivity
            calc (m : ℝ) * (2 : ℝ) ^ (m - 1) * (L : ℝ) ^ m
                = (2 : ℝ) ^ (m - 1) * ((m : ℝ) * (L : ℝ) ^ m) := by ring
              _ ≤ (2 : ℝ) ^ m * ((m : ℝ) * (L : ℝ) ^ m) := mul_le_mul_of_nonneg_right h2le hnn
              _ = (m : ℝ) * (2 : ℝ) ^ m * (L : ℝ) ^ m := by ring
          linarith
        have h2 : ((k - m : ℕ) : ℝ) * (2 * (T : ℝ)) ^ m ≤ (k : ℝ) * (2 : ℝ) ^ m * (T : ℝ) ^ m := by
          rw [mul_pow]
          have hkm : ((k - m : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k m
          have hnn : 0 ≤ (2 : ℝ) ^ m * (T : ℝ) ^ m := by positivity
          calc ((k - m : ℕ) : ℝ) * ((2 : ℝ) ^ m * (T : ℝ) ^ m)
              ≤ (k : ℝ) * ((2 : ℝ) ^ m * (T : ℝ) ^ m) := mul_le_mul_of_nonneg_right hkm hnn
            _ = (k : ℝ) * (2 : ℝ) ^ m * (T : ℝ) ^ m := by ring
        rw [hsplitB]
        have hsum12 := add_le_add hPart1 hPart2
        have hEr_nn : (0 : ℝ) ≤ (polyEnergy r P I : ℝ) := Nat.cast_nonneg _
        have hcoeff_comb :
            ((m : ℝ) * ((2 * L : ℕ) : ℝ) ^ (m - 1) * (L : ℝ)) * (polyEnergy r P I : ℝ) +
              (((k - m : ℕ) : ℝ) * ((2 * L : ℕ) : ℝ) ^ m) * (polyEnergy r P I : ℝ) ≤
            ((k : ℝ) * (2 : ℝ) ^ m * (L : ℝ) ^ m) * (huaConst k T m * (L : ℝ) ^ (2 ^ m - m)) := by
          calc _ = ((m : ℝ) * ((2 * L : ℕ) : ℝ) ^ (m - 1) * (L : ℝ) +
                    ((k - m : ℕ) : ℝ) * ((2 * L : ℕ) : ℝ) ^ m) * (polyEnergy r P I : ℝ) := by ring
            _ ≤ ((k : ℝ) * (2 : ℝ) ^ m * (L : ℝ) ^ m) * (polyEnergy r P I : ℝ) :=
                mul_le_mul_of_nonneg_right h1 hEr_nn
            _ ≤ ((k : ℝ) * (2 : ℝ) ^ m * (L : ℝ) ^ m) * (huaConst k T m * (L : ℝ) ^ (2 ^ m - m)) :=
                mul_le_mul_of_nonneg_left hEr_le (by positivity)
        have htail_comb :
            (L : ℝ) ^ (2 ^ m) * (((k - m : ℕ) : ℝ) * (2 * (T : ℝ)) ^ m) ≤
              (L : ℝ) ^ (2 ^ m) * ((k : ℝ) * (2 : ℝ) ^ m * (T : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
      have hfinal_eq :
          ((2 * L : ℕ) : ℝ) ^ (2 ^ m - m - 1) *
            (((k : ℝ) * (2 : ℝ) ^ m * (L : ℝ) ^ m) * (huaConst k T m * (L : ℝ) ^ (2 ^ m - m)) +
              (L : ℝ) ^ (2 ^ m) * ((k : ℝ) * (2 : ℝ) ^ m * (T : ℝ) ^ m)) =
          huaConst k T (m + 1) * (L : ℝ) ^ (2 ^ (m + 1) - (m + 1)) := by
        have hhc : huaConst k T (m + 1) =
            (2 : ℝ) ^ (2 ^ m - 1) * ((k : ℝ) * huaConst k T m + (k : ℝ) * (T : ℝ) ^ m) := by
          cases m with
          | zero => omega
          | succ t => rfl
        rw [hhc]
        push_cast
        rw [mul_pow]
        have h2exp : (2 : ℝ) ^ (2 ^ m - m - 1) * (2 : ℝ) ^ m = (2 : ℝ) ^ (2 ^ m - 1) := by
          rw [← pow_add]
          congr 1
          omega
        have hLexp1 : (L : ℝ) ^ (2 ^ m - m - 1) * (L : ℝ) ^ m * (L : ℝ) ^ (2 ^ m - m) =
            (L : ℝ) ^ (2 ^ (m + 1) - (m + 1)) := by
          rw [← pow_add, ← pow_add]
          congr 1
          rw [pow_succ]
          omega
        have hLexp2 : (L : ℝ) ^ (2 ^ m - m - 1) * (L : ℝ) ^ (2 ^ m) =
            (L : ℝ) ^ (2 ^ (m + 1) - (m + 1)) := by
          rw [← pow_add]
          congr 1
          rw [pow_succ]
          omega
        calc (2 : ℝ) ^ (2 ^ m - m - 1) * (L : ℝ) ^ (2 ^ m - m - 1) *
              ((k : ℝ) * (2 : ℝ) ^ m * (L : ℝ) ^ m * (huaConst k T m * (L : ℝ) ^ (2 ^ m - m)) +
                (L : ℝ) ^ (2 ^ m) * ((k : ℝ) * (2 : ℝ) ^ m * (T : ℝ) ^ m))
            = ((2 : ℝ) ^ (2 ^ m - m - 1) * (2 : ℝ) ^ m) * (k : ℝ) * huaConst k T m *
                ((L : ℝ) ^ (2 ^ m - m - 1) * (L : ℝ) ^ m * (L : ℝ) ^ (2 ^ m - m)) +
              ((2 : ℝ) ^ (2 ^ m - m - 1) * (2 : ℝ) ^ m) * (k : ℝ) * (T : ℝ) ^ m *
                ((L : ℝ) ^ (2 ^ m - m - 1) * (L : ℝ) ^ (2 ^ m)) := by ring
          _ = (2 : ℝ) ^ (2 ^ m - 1) * (k : ℝ) * huaConst k T m * (L : ℝ) ^ (2 ^ (m + 1) - (m + 1)) +
              (2 : ℝ) ^ (2 ^ m - 1) * (k : ℝ) * (T : ℝ) ^ m * (L : ℝ) ^ (2 ^ (m + 1) - (m + 1)) := by
              rw [h2exp, hLexp1, hLexp2]
          _ = (2 : ℝ) ^ (2 ^ m - 1) * ((k : ℝ) * huaConst k T m + (k : ℝ) * (T : ℝ) ^ m) *
                (L : ℝ) ^ (2 ^ (m + 1) - (m + 1)) := by ring
      exact (hmono.trans (mul_le_mul_of_nonneg_left hPart12 (by positivity))).trans_eq hfinal_eq

/-! ## Section 5: Value-Capped Hua's Lemma, `polyEnergy` Bridge & Cubic 8th-Moment Corollary -/

/-- Upper bound on the magnitude of an iterated `r`-fold forward difference on `weylInterval a b hs`:
if `|P(n)| ≤ M` on `Icc a b`, then `|(iterFwdDiff hs P).eval n| ≤ 2^r * M`. -/
theorem iterFwdDiff_eval_natAbs_le (P : Polynomial ℤ) {a b : ℤ} {M : ℕ}
    (hM : ∀ n ∈ Icc a b, (P.eval n).natAbs ≤ M) :
    ∀ {r : ℕ} (hs : Fin r → ℤ) (n : ℤ),
      n ∈ weylInterval a b hs →
      ((iterFwdDiff hs P).eval n).natAbs ≤ 2 ^ r * M := by
  intro r
  induction r with
  | zero =>
    intro hs n hn
    simpa [iterFwdDiff, weylInterval, weylLo, weylHi] using hM n hn
  | succ t iht =>
    intro hs n hn
    rw [iterFwdDiff_succ, fwdDiff_eval]
    have hmem1 : n ∈ weylInterval a b (Fin.tail hs) := by
      simp only [weylInterval, weylLo, weylHi, mem_Icc, max_le_iff, le_min_iff] at hn ⊢
      exact ⟨hn.1.1, hn.2.1⟩
    have hmem2 : n + hs 0 ∈ weylInterval a b (Fin.tail hs) := by
      simp only [weylInterval, weylLo, weylHi, mem_Icc, max_le_iff, le_min_iff] at hn ⊢
      exact ⟨by omega, by omega⟩
    have h1 := iht (Fin.tail hs) (n + hs 0) hmem2
    have h2 := iht (Fin.tail hs) n hmem1
    have htri : ((iterFwdDiff (Fin.tail hs) P).eval (n + hs 0) -
        (iterFwdDiff (Fin.tail hs) P).eval n).natAbs ≤
        ((iterFwdDiff (Fin.tail hs) P).eval (n + hs 0)).natAbs +
          ((iterFwdDiff (Fin.tail hs) P).eval n).natAbs := by
      have := Int.natAbs_sub_le ((iterFwdDiff (Fin.tail hs) P).eval (n + hs 0))
        ((iterFwdDiff (Fin.tail hs) P).eval n)
      exact this
    calc ((iterFwdDiff (Fin.tail hs) P).eval (n + hs 0) -
            (iterFwdDiff (Fin.tail hs) P).eval n).natAbs
        ≤ 2 ^ t * M + 2 ^ t * M := htri.trans (Nat.add_le_add h1 h2)
      _ = 2 ^ (t + 1) * M := by rw [pow_succ]; ring

/-- **Value-Capped All-Degree Hua's Lemma**:
if `|P(n)| ≤ M` for all `n ∈ Icc a b` and `τ(m) ≤ T` for all `1 ≤ m ≤ 2^(j - 1) * M`, then
`∫_0^1 ‖weylSum P a b α‖^(2^j) dα ≤ huaConst (deg P) T j * L^(2^j - j)`. -/
theorem hua_lemma_of_abs_bound (P : Polynomial ℤ) (hk : 1 ≤ P.natDegree)
    {a b : ℤ} {L : ℕ} (hL : 1 ≤ L) (hcard : (Icc a b).card ≤ L)
    {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ P.natDegree)
    {M T : ℕ} (hM : ∀ n ∈ Icc a b, (P.eval n).natAbs ≤ M)
    (hT : ∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ (j - 1) * M → m.divisors.card ≤ T) :
    (∫ α in (0 : ℝ)..1, ‖weylSum P a b α‖ ^ (2 ^ j)) ≤
      huaConst P.natDegree T j * (L : ℝ) ^ (2 ^ j - j) := by
  refine hua_lemma_all_degrees P hk hL hcard T j hj hjk ?_
  intro r _ hrj hs _ _ n hn hne
  have hle := iterFwdDiff_eval_natAbs_le P hM hs n hn
  have h2le : 2 ^ r * M ≤ 2 ^ (j - 1) * M :=
    Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide) (by omega))
  exact hT _ (Int.natAbs_pos.mpr hne) (hle.trans h2le)

/-- **Direct Bridge to `PolynomialEnergyKit.polyEnergy`**:
for any `1 ≤ j ≤ deg P`, the `(2^(j-1))`-fold polynomial collision count on `Icc a b`
satisfies `(polyEnergy (2^(j-1)) P (Icc a b) : ℝ) ≤ huaConst (deg P) T j * L^(2^j - j)`. -/
theorem hua_polyEnergy_all_degrees (P : Polynomial ℤ) (hk : 1 ≤ P.natDegree)
    {a b : ℤ} {L : ℕ} (hL : 1 ≤ L) (hcard : (Icc a b).card ≤ L)
    {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ P.natDegree)
    {M T : ℕ} (hM : ∀ n ∈ Icc a b, (P.eval n).natAbs ≤ M)
    (hT : ∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ (j - 1) * M → m.divisors.card ≤ T) :
    (polyEnergy (2 ^ (j - 1)) P (Icc a b) : ℝ) ≤
      huaConst P.natDegree T j * (L : ℝ) ^ (2 ^ j - j) := by
  have hpar := integral_norm_polySum_pow_eq_polyEnergy P (Icc a b) (2 ^ (j - 1))
  have h2j : 2 * 2 ^ (j - 1) = 2 ^ j := by
    rw [← pow_succ', Nat.sub_add_cancel hj]
  rw [h2j] at hpar
  rw [← hpar]
  exact hua_lemma_of_abs_bound P hk hL hcard hj hjk hM hT

/-- **Cubic Hua 8th-Moment Corollary (`deg P = 3`, `j = 3`)**:
`∫_0^1 ‖weylSum P a b α‖^8 dα ≤ (432 + 144 * T + 24 * T^2) * L^5` (exact `L^5` Hua exponent!). -/
theorem hua_cubic_eighth_moment (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    {a b : ℤ} {L : ℕ} (hL : 1 ≤ L) (hcard : (Icc a b).card ≤ L)
    {M T : ℕ} (hM : ∀ n ∈ Icc a b, (P.eval n).natAbs ≤ M)
    (hT : ∀ m : ℕ, 1 ≤ m → m ≤ 4 * M → m.divisors.card ≤ T) :
    (∫ α in (0 : ℝ)..1, ‖weylSum P a b α‖ ^ 8) ≤
      (432 + 144 * (T : ℝ) + 24 * (T : ℝ) ^ 2) * (L : ℝ) ^ 5 := by
  have h := hua_lemma_of_abs_bound P (by omega) hL hcard (j := 3) (by decide) (by omega) hM
    (by simpa using hT)
  have hconst : huaConst 3 T 3 = 432 + 144 * (T : ℝ) + 24 * (T : ℝ) ^ 2 := by
    simp only [huaConst]
    ring
  rw [hdeg, hconst] at h
  simpa using h

end GoldbachCircleToolkit

end WeylDifferencingHuaKitSection
