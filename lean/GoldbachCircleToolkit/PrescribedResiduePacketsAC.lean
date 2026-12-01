/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 implementation of Discussion #7133 Packet A and Packet C
for L-goldbach-prescribed-residues-square-root-moduli and its cut
L-goldbach-cut-06220a703716d58fcfdfebaa.

Contents:
  - Section 1 (Packet A): Uniform lower bound (> 1 / 2 for all q >= 1 and even n;
    > 1 for odd q) for the truncated coprime-to-q Goldbach singular series,
    exact squarefree Euler-product expansion, and main-term lower bound.
  - Section 2 (Packet C): Exact finite algebraic Vaughan identity via
    ArithmeticFunction ring arithmetic, mod-q exponential-sum decomposition
    (Head + Type Ia - Type Ib - Type II), coprime-divisor reindexing to
    ArithProgCircleKit.apGeomSum / apTypeISum, and uniform-in-residue Type-II
    Cauchy-Schwarz reduction exposing the q^2-rescaled frequency.

Depends ONLY on Mathlib and GoldbachCircleToolkit.ArithProgCircleKit
(zero external axioms; strictly [propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib
import GoldbachCircleToolkit.ArithProgCircleKit

section PrescribedResiduePacketsACSection

open Finset ArithmeticFunction AddCircle
open scoped BigOperators Classical ComplexConjugate

namespace GoldbachCircleToolkit

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ## Section 1 (Packet A): Prescribed-Residue Singular Series Uniform Lower Bound -/

private theorem finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (mem_insert_self a s)
    have hle : f a ≤ g a := hfg a (mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (mem_insert_of_mem hi)
    have ihs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi))
    exact mul_le_mul hle ihs hfs (hfa.trans hle)

private theorem finset_prod_le_one_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  have h := finset_prod_le_prod_nonneg s f (fun _ => (1 : ℝ)) hf0 hf1
  simpa using h

/-- Elementary telescoping product:
`∏_{k = 2}^{M + 1} (1 - 1 / k^2) = (M + 2) / (2 * (M + 1))` for all `M ≥ 1`. -/
theorem prod_one_sub_inv_sq (M : ℕ) (hM : 1 ≤ M) :
    ∏ k ∈ Icc 2 (M + 1), (1 - 1 / ((k : ℝ) ^ 2)) =
      ((M : ℝ) + 2) / (2 * ((M : ℝ) + 1)) := by
  induction M, hM using Nat.le_induction with
  | base =>
    simp
    norm_num
  | succ m hm ih =>
    have hle : 2 ≤ m + 1 + 1 := by omega
    rw [Finset.prod_Icc_succ_top hle, ih]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    push_cast
    field_simp
    ring

/-- Strict lower bound `1 / 2 < ∏_{k = 2}^{M + 1} (1 - 1 / k^2)` for all `M ≥ 1`. -/
theorem half_lt_prod_one_sub_inv_sq (M : ℕ) (hM : 1 ≤ M) :
    (1 : ℝ) / 2 < ∏ k ∈ Icc 2 (M + 1), (1 - 1 / ((k : ℝ) ^ 2)) := by
  rw [prod_one_sub_inv_sq M hM]
  have hm1 : (0 : ℝ) < (M : ℝ) + 1 := by exact_mod_cast (by omega : 0 < M + 1)
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith

/-- Local Goldbach Euler factor at a prime `p` for target `n`:
`1 + 1 / (p - 1)` when `p ∣ n`, and `1 - 1 / (p - 1)^2` when `¬ (p ∣ n)`. -/
noncomputable def goldbachLocalFactor (n p : ℕ) : ℝ :=
  if p ∣ n then 1 + 1 / ((p : ℝ) - 1) else 1 - 1 / (((p : ℝ) - 1) ^ 2)

/-- Ramanujan-sum deviation term `goldbachLocalFactor n p - 1`. -/
noncomputable def ramanujanLocal (n p : ℕ) : ℝ :=
  if p ∣ n then 1 / ((p : ℝ) - 1) else -(1 / (((p : ℝ) - 1) ^ 2))

theorem goldbachLocalFactor_eq_one_add (n p : ℕ) :
    goldbachLocalFactor n p = 1 + ramanujanLocal n p := by
  unfold goldbachLocalFactor ramanujanLocal
  split_ifs <;> ring

/-- Finite set of primes `2 ≤ p ≤ P` not dividing the modulus `q`. -/
def coprimePrimesUpTo (q P : ℕ) : Finset ℕ :=
  (Icc 2 P).filter (fun p => Nat.Prime p ∧ ¬ p ∣ q)

/-- Truncated coprime-to-`q` Goldbach singular series `S^(q)_P(n)`. -/
noncomputable def prescribedSingularSeries (q P n : ℕ) : ℝ :=
  ∏ p ∈ coprimePrimesUpTo q P, goldbachLocalFactor n p

/-- Exact squarefree Euler-product expansion of `prescribedSingularSeries q P n` as a
sum over squarefree sets of primes not dividing `q`. -/
theorem prescribedSingularSeries_eq_powerset_sum (q P n : ℕ) :
    prescribedSingularSeries q P n =
      ∑ D ∈ (coprimePrimesUpTo q P).powerset, ∏ p ∈ D, ramanujanLocal n p := by
  unfold prescribedSingularSeries
  have h1 : ∏ p ∈ coprimePrimesUpTo q P, goldbachLocalFactor n p =
      ∏ p ∈ coprimePrimesUpTo q P, (1 + ramanujanLocal n p) :=
    prod_congr rfl fun p _ => goldbachLocalFactor_eq_one_add n p
  rw [h1, Finset.prod_one_add]

private theorem odd_primes_prod_gt_half (S : Finset ℕ) (P : ℕ)
    (hS : ∀ p ∈ S, 3 ≤ p ∧ p ≤ P) (n : ℕ) :
    (1 : ℝ) / 2 < ∏ p ∈ S, goldbachLocalFactor n p := by
  have hterm : ∀ p ∈ S, 1 - 1 / (((p : ℝ) - 1) ^ 2) ≤ goldbachLocalFactor n p := by
    intro p hp
    have hp3 : 3 ≤ p := (hS p hp).1
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    unfold goldbachLocalFactor
    split_ifs
    · have hpos1 : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
      have hpos2 : 0 ≤ 1 / (((p : ℝ) - 1) ^ 2) := by positivity
      linarith
    · exact le_rfl
  have hnn : ∀ p ∈ S, 0 ≤ 1 - 1 / (((p : ℝ) - 1) ^ 2) := by
    intro p hp
    have hp3 : 3 ≤ p := (hS p hp).1
    have h2 : (2 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hle : 1 / (((p : ℝ) - 1) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hprod1 : ∏ p ∈ S, (1 - 1 / (((p : ℝ) - 1) ^ 2)) ≤ ∏ p ∈ S, goldbachLocalFactor n p :=
    finset_prod_le_prod_nonneg S _ _ hnn hterm
  set T : Finset ℕ := S.image (fun p => p - 1)
  have hinj : Set.InjOn (fun p : ℕ => p - 1) (S : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have ha3 : 3 ≤ a := (hS a ha).1
    have hb3 : 3 ≤ b := (hS b hb).1
    omega
  have hrew : ∏ p ∈ S, (1 - 1 / (((p : ℝ) - 1) ^ 2)) =
      ∏ k ∈ T, (1 - 1 / ((k : ℝ) ^ 2)) := by
    rw [Finset.prod_image hinj]
    refine prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := by have := (hS p hp).1; omega
    rw [Nat.cast_sub hp1, Nat.cast_one]
  set M : ℕ := max P 1
  have hM1 : 1 ≤ M := le_max_right P 1
  have hsub : T ⊆ Icc 2 (M + 1) := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
    have hp3 := (hS p hp).1
    have hpP := (hS p hp).2
    have hPM : P ≤ M := le_max_left P 1
    rw [mem_Icc]
    omega
  have hfnn : ∀ k ∈ Icc 2 (M + 1), 0 ≤ 1 - 1 / ((k : ℝ) ^ 2) := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
    have hle : 1 / ((k : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  have hfle1 : ∀ k ∈ Icc 2 (M + 1), 1 - 1 / ((k : ℝ) ^ 2) ≤ 1 := by
    intro k hk
    have : 0 ≤ 1 / ((k : ℝ) ^ 2) := by positivity
    linarith
  have hprod2 : ∏ k ∈ Icc 2 (M + 1), (1 - 1 / ((k : ℝ) ^ 2)) ≤
      ∏ k ∈ T, (1 - 1 / ((k : ℝ) ^ 2)) := by
    rw [← Finset.prod_sdiff hsub]
    have hTnn : 0 ≤ ∏ k ∈ T, (1 - 1 / ((k : ℝ) ^ 2)) :=
      Finset.prod_nonneg fun k hk => hfnn k (hsub hk)
    have hrest : ∏ k ∈ (Icc 2 (M + 1)) \ T, (1 - 1 / ((k : ℝ) ^ 2)) ≤ 1 :=
      finset_prod_le_one_nonneg _ _ (fun k hk => hfnn k (mem_sdiff.mp hk).1)
        (fun k hk => hfle1 k (mem_sdiff.mp hk).1)
    nlinarith
  have hhalf := half_lt_prod_one_sub_inv_sq M hM1
  linarith [hrew ▸ hprod1, hprod2]

/-- **Packet A Main Theorem (Uniform Lower Bound)**:
For EVERY modulus `q ≥ 1`, EVERY truncation `P`, and EVERY even target `n`,
the truncated coprime-to-`q` singular series satisfies `1 / 2 < prescribedSingularSeries q P n`. -/
theorem prescribedSingularSeries_gt_half {q P n : ℕ} (heven : Even n) :
    (1 : ℝ) / 2 < prescribedSingularSeries q P n := by
  set S := coprimePrimesUpTo q P
  set Sodd := S.filter (fun p => 3 ≤ p)
  have hSodd : ∀ p ∈ Sodd, 3 ≤ p ∧ p ≤ P := by
    intro p hp
    have hp' := mem_filter.mp hp
    have hpS := mem_filter.mp hp'.1
    exact ⟨hp'.2, (mem_Icc.mp hpS.1).2⟩
  have hoddBound : (1 : ℝ) / 2 < ∏ p ∈ Sodd, goldbachLocalFactor n p :=
    odd_primes_prod_gt_half Sodd P hSodd n
  have h2dvd : 2 ∣ n := even_iff_two_dvd.mp heven
  have h2val : goldbachLocalFactor n 2 = 2 := by
    unfold goldbachLocalFactor
    simp [h2dvd]
    norm_num
  unfold prescribedSingularSeries
  by_cases h2 : 2 ∈ S
  · have hSsplit : S = insert 2 Sodd := by
      ext p
      simp only [mem_insert, Sodd, mem_filter]
      constructor
      · intro hp
        have hp2 : 2 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
        by_cases heq : p = 2
        · exact Or.inl heq
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (rfl | ⟨hp, _⟩)
        · exact h2
        · exact hp
    have h2not : 2 ∉ Sodd := by
      simp [Sodd]
    rw [show coprimePrimesUpTo q P = S from rfl, hSsplit, Finset.prod_insert h2not, h2val]
    linarith
  · have hSeq : S = Sodd := by
      ext p
      simp only [Sodd, mem_filter]
      constructor
      · intro hp
        have hp2 : 2 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
        have hne : p ≠ 2 := fun heq => h2 (heq ▸ hp)
        exact ⟨hp, by omega⟩
      · exact fun h => h.1
    rw [show coprimePrimesUpTo q P = S from rfl, hSeq]
    exact hoddBound

/-- Strengthened Packet A lower bound for odd moduli `q` (where `p = 2` contributes a factor `2`):
`1 < prescribedSingularSeries q P n` whenever `Odd q`, `2 ≤ P`, and `Even n`. -/
theorem prescribedSingularSeries_odd_gt_one {q P n : ℕ} (hodd : Odd q) (hP : 2 ≤ P)
    (heven : Even n) :
    (1 : ℝ) < prescribedSingularSeries q P n := by
  set S := coprimePrimesUpTo q P
  set Sodd := S.filter (fun p => 3 ≤ p)
  have hSodd : ∀ p ∈ Sodd, 3 ≤ p ∧ p ≤ P := by
    intro p hp
    have hp' := mem_filter.mp hp
    have hpS := mem_filter.mp hp'.1
    exact ⟨hp'.2, (mem_Icc.mp hpS.1).2⟩
  have hoddBound : (1 : ℝ) / 2 < ∏ p ∈ Sodd, goldbachLocalFactor n p :=
    odd_primes_prod_gt_half Sodd P hSodd n
  have h2notq : ¬ 2 ∣ q := by
    intro h
    have heq := even_iff_two_dvd.mpr h
    exact (Nat.not_odd_iff_even.mpr heq) hodd
  have h2mem : 2 ∈ S := by
    simp only [S, coprimePrimesUpTo, mem_filter, mem_Icc]
    exact ⟨⟨le_rfl, hP⟩, Nat.prime_two, h2notq⟩
  have hSsplit : S = insert 2 Sodd := by
    ext p
    simp only [mem_insert, Sodd, mem_filter]
    constructor
    · intro hp
      have hp2 : 2 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
      by_cases heq : p = 2
      · exact Or.inl heq
      · exact Or.inr ⟨hp, by omega⟩
    · rintro (rfl | ⟨hp, _⟩)
      · exact h2mem
      · exact hp
  have h2not : 2 ∉ Sodd := by simp [Sodd]
  have h2val : goldbachLocalFactor n 2 = 2 := by
    unfold goldbachLocalFactor
    simp [even_iff_two_dvd.mp heven]
    norm_num
  unfold prescribedSingularSeries
  rw [show coprimePrimesUpTo q P = S from rfl, hSsplit, Finset.prod_insert h2not, h2val]
  linarith

/-- **Packet A Main-Term Floor**:
The prescribed-residue main term `(q / φ(q)^2) * S^(q)_P(n) * n` is uniformly at least
`n / (2 * q)` for all `q ≥ 1`, all `P`, and all even `n`. -/
theorem prescribedMainTerm_ge {q P n : ℕ} (hq : 1 ≤ q) (heven : Even n) :
    (n : ℝ) / (2 * (q : ℝ)) ≤
      ((q : ℝ) / ((Nat.totient q : ℝ) ^ 2)) * prescribedSingularSeries q P n * (n : ℝ) := by
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hphiPos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
  have hphiLe : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have hrat : 1 / (q : ℝ) ≤ (q : ℝ) / ((Nat.totient q : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hqPos (by positivity)]
    nlinarith
  have hS : (1 : ℝ) / 2 ≤ prescribedSingularSeries q P n :=
    (prescribedSingularSeries_gt_half heven).le
  have hprod : 1 / (2 * (q : ℝ)) ≤
      ((q : ℝ) / ((Nat.totient q : ℝ) ^ 2)) * prescribedSingularSeries q P n := by
    have h1 := mul_le_mul hrat hS (by norm_num) (by positivity)
    linarith [show (1 / (q : ℝ)) * ((1 : ℝ) / 2) = 1 / (2 * (q : ℝ)) by ring]
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h2 := mul_le_mul_of_nonneg_right hprod hn0
  linarith [show 1 / (2 * (q : ℝ)) * (n : ℝ) = (n : ℝ) / (2 * (q : ℝ)) by ring]

/-! ## Section 2 (Packet C): Exact Mod-q Vaughan Decomposition & Type-II Reduction -/

/-- Truncated Möbius function `μ_{≤ U}` as a real `ArithmeticFunction`. -/
def moebiusLe (U : ℕ) : ArithmeticFunction ℝ where
  toFun d := if d ≤ U then (moebius d : ℝ) else 0
  map_zero' := by simp

/-- Tail Möbius function `μ_{> U}` as a real `ArithmeticFunction`. -/
def moebiusGt (U : ℕ) : ArithmeticFunction ℝ where
  toFun d := if U < d then (moebius d : ℝ) else 0
  map_zero' := by simp

/-- Truncated von Mangoldt function `Λ_{≤ V}` as a real `ArithmeticFunction`. -/
noncomputable def mangoldtLe (V : ℕ) : ArithmeticFunction ℝ where
  toFun d := if d ≤ V then vonMangoldt d else 0
  map_zero' := by simp

/-- Tail von Mangoldt function `Λ_{> V}` as a real `ArithmeticFunction`. -/
noncomputable def mangoldtGt (V : ℕ) : ArithmeticFunction ℝ where
  toFun d := if V < d then vonMangoldt d else 0
  map_zero' := by simp

private theorem moebiusLe_apply (U n : ℕ) :
    moebiusLe U n = if n ≤ U then (moebius n : ℝ) else 0 := rfl

private theorem moebiusGt_apply (U n : ℕ) :
    moebiusGt U n = if U < n then (moebius n : ℝ) else 0 := rfl

private theorem mangoldtLe_apply (V n : ℕ) :
    mangoldtLe V n = if n ≤ V then vonMangoldt n else 0 := rfl

private theorem mangoldtGt_apply (V n : ℕ) :
    mangoldtGt V n = if V < n then vonMangoldt n else 0 := rfl

private theorem moebiusLe_add_moebiusGt (U : ℕ) :
    moebiusLe U + moebiusGt U = (moebius : ArithmeticFunction ℝ) := by
  ext n
  change moebiusLe U n + moebiusGt U n = (moebius n : ℝ)
  rw [moebiusLe_apply, moebiusGt_apply]
  by_cases h : n ≤ U
  · have hnot : ¬ U < n := by omega
    simp [h, hnot]
  · have hlt : U < n := by omega
    simp [h, hlt]

private theorem mangoldtLe_add_mangoldtGt (V : ℕ) :
    mangoldtLe V + mangoldtGt V = vonMangoldt := by
  ext n
  change mangoldtLe V n + mangoldtGt V n = vonMangoldt n
  rw [mangoldtLe_apply, mangoldtGt_apply]
  by_cases h : n ≤ V
  · have hnot : ¬ V < n := by omega
    simp [h, hnot]
  · have hlt : V < n := by omega
    simp [h, hlt]

private theorem moebius_mul_zeta_real :
    ((moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ)) = 1 := by
  ext n
  have hz := congrArg (fun f : ArithmeticFunction ℤ => (f n : ℝ))
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply] at hz ⊢
  push_cast at hz
  by_cases hn : n = 1
  · subst hn
    simp
  · simpa [hn] using hz

/-- Vaughan Type-Ib divisor coefficient `c_{U,V}(d) = ∑_{u ∣ d, u ≤ U, d/u ≤ V} μ(u) Λ(d/u)`. -/
noncomputable def vaughanCoeffC (U V d : ℕ) : ℝ :=
  (moebiusLe U * mangoldtLe V) d

/-- Vaughan Type-II coefficient `a_U(m) = ∑_{u ∣ m, u ≤ U} μ(u)`. -/
noncomputable def vaughanCoeffA (U m : ℕ) : ℝ :=
  (moebiusLe U * (zeta : ArithmeticFunction ℝ)) m

theorem vaughanCoeffC_eq_zero_of_gt {U V d : ℕ} (hd : U * V < d) :
    vaughanCoeffC U V d = 0 := by
  unfold vaughanCoeffC
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hprod : x.1 * x.2 = d := (Nat.mem_divisorsAntidiagonal.mp hx).1
  rw [moebiusLe_apply, mangoldtLe_apply]
  by_cases h1 : x.1 ≤ U
  · by_cases h2 : x.2 ≤ V
    · have : x.1 * x.2 ≤ U * V := Nat.mul_le_mul h1 h2
      omega
    · simp [h2]
  · simp [h1]

theorem moebiusGt_mul_zeta_eq {U m : ℕ} (hU : 1 ≤ U) :
    (moebiusGt U * (zeta : ArithmeticFunction ℝ)) m =
      if U < m then -(vaughanCoeffA U m) else 0 := by
  by_cases hm : U < m
  · simp only [hm, ↓reduceIte]
    have hsum : ((moebiusLe U + moebiusGt U) * (zeta : ArithmeticFunction ℝ)) m = 0 := by
      rw [moebiusLe_add_moebiusGt, moebius_mul_zeta_real]
      have hne : m ≠ 1 := by omega
      simp [hne]
    rw [add_mul] at hsum
    change (moebiusLe U * (zeta : ArithmeticFunction ℝ)) m +
      (moebiusGt U * (zeta : ArithmeticFunction ℝ)) m = 0 at hsum
    unfold vaughanCoeffA
    linarith
  · simp only [hm, ↓reduceIte]
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hprod : x.1 * x.2 = m := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hne : m ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hx).2
    have hx2 : 1 ≤ x.2 := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hprod; exact hne hprod.symm
    have hx1le : x.1 ≤ m := by nlinarith
    have hnot : ¬ U < x.1 := by omega
    rw [moebiusGt_apply]
    simp [hnot]

/-- **Exact Pointwise Vaughan Identity (pure ArithmeticFunction algebra)**:
For all `U ≥ 1`, `V`, and every `k > V`,
`Λ(k) = (μ_{≤ U} * log)(k) - ((μ_{≤ U} * Λ_{≤ V}) * ζ)(k) - ∑_{mn = k, m > U, n > V} a_U(m) Λ(n)`. -/
theorem vaughan_identity_pointwise {U V k : ℕ} (hU : 1 ≤ U) (hk : V < k) :
    vonMangoldt k =
      (moebiusLe U * ArithmeticFunction.log) k -
        ((moebiusLe U * mangoldtLe V) * (zeta : ArithmeticFunction ℝ)) k -
        ∑ x ∈ Nat.divisorsAntidiagonal k,
          if U < x.1 ∧ V < x.2 then vaughanCoeffA U x.1 * vonMangoldt x.2 else 0 := by
  have hid : mangoldtGt V =
      moebiusLe U * ArithmeticFunction.log -
        (moebiusLe U * mangoldtLe V) * (zeta : ArithmeticFunction ℝ) +
        (moebiusGt U * (zeta : ArithmeticFunction ℝ)) * mangoldtGt V := by
    have h1 : mangoldtGt V = ((moebiusLe U + moebiusGt U) * (zeta : ArithmeticFunction ℝ)) * mangoldtGt V := by
      rw [moebiusLe_add_moebiusGt, moebius_mul_zeta_real, one_mul]
    have h2 : (zeta : ArithmeticFunction ℝ) * mangoldtGt V =
        ArithmeticFunction.log - (zeta : ArithmeticFunction ℝ) * mangoldtLe V := by
      have hlog : (zeta : ArithmeticFunction ℝ) * vonMangoldt = ArithmeticFunction.log := by
        rw [mul_comm]
        exact ArithmeticFunction.vonMangoldt_mul_zeta
      rw [← mangoldtLe_add_mangoldtGt V, mul_add] at hlog
      exact eq_sub_of_add_eq' hlog
    calc mangoldtGt V
        = ((moebiusLe U + moebiusGt U) * (zeta : ArithmeticFunction ℝ)) * mangoldtGt V := h1
      _ = moebiusLe U * ((zeta : ArithmeticFunction ℝ) * mangoldtGt V) +
            (moebiusGt U * (zeta : ArithmeticFunction ℝ)) * mangoldtGt V := by
              rw [add_mul, add_mul, mul_assoc]
      _ = moebiusLe U * (ArithmeticFunction.log - (zeta : ArithmeticFunction ℝ) * mangoldtLe V) +
            (moebiusGt U * (zeta : ArithmeticFunction ℝ)) * mangoldtGt V := by rw [h2]
      _ = moebiusLe U * ArithmeticFunction.log -
            (moebiusLe U * mangoldtLe V) * (zeta : ArithmeticFunction ℝ) +
            (moebiusGt U * (zeta : ArithmeticFunction ℝ)) * mangoldtGt V := by
              rw [mul_sub]
              congr 2
              ring
  have hval : mangoldtGt V k =
      (moebiusLe U * ArithmeticFunction.log) k -
        ((moebiusLe U * mangoldtLe V) * (zeta : ArithmeticFunction ℝ)) k +
        ((moebiusGt U * (zeta : ArithmeticFunction ℝ)) * mangoldtGt V) k := by
    have h := congrArg (fun f : ArithmeticFunction ℝ => f k) hid
    exact h
  rw [mangoldtGt_apply] at hval
  simp only [hk, ↓reduceIte] at hval
  have htail : ((moebiusGt U * (zeta : ArithmeticFunction ℝ)) * mangoldtGt V) k =
      -(∑ x ∈ Nat.divisorsAntidiagonal k,
        if U < x.1 ∧ V < x.2 then vaughanCoeffA U x.1 * vonMangoldt x.2 else 0) := by
    rw [ArithmeticFunction.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [moebiusGt_mul_zeta_eq hU, mangoldtGt_apply]
    by_cases h1 : U < x.1 <;> by_cases h2 : V < x.2 <;> simp [h1, h2]
  rw [hval, htail]
  ring

/-- Von Mangoldt exponential sum restricted to the residue class `k ≡ a (mod q)`. -/
noncomputable def apMangoldtSum (q a N : ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
  ∑ k ∈ (Icc 1 N).filter (fun k => Nat.mod k q = a),
    (vonMangoldt k : ℂ) * (fourier (k : ℤ) t : ℂ)

/-- Head sum `k ≤ min V N` in the mod-`q` Vaughan decomposition. -/
noncomputable def apVaughanHead (q a N V : ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
  ∑ k ∈ (Icc 1 (min V N)).filter (fun k => Nat.mod k q = a),
    (vonMangoldt k : ℂ) * (fourier (k : ℤ) t : ℂ)

/-- Type-Ia bilinear sum `∑_{d ≤ U} μ(d) ∑_{m: dm ∈ (V, N], dm ≡ a (q)} log(m) e(d m t)`. -/
noncomputable def apVaughanTypeIa (q a N U V : ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
  ∑ k ∈ (Icc (V + 1) N).filter (fun k => Nat.mod k q = a),
    (((moebiusLe U * ArithmeticFunction.log) k : ℝ) : ℂ) * (fourier (k : ℤ) t : ℂ)

/-- Type-Ib sum `∑_{d ≤ U V} c_{U,V}(d) ∑_{m: dm ∈ (V, N], dm ≡ a (q)} e(d m t)`. -/
noncomputable def apVaughanTypeIb (q a N U V : ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
  ∑ d ∈ Icc 1 (U * V), (vaughanCoeffC U V d : ℂ) *
    ∑ m ∈ (Icc 1 (N / d)).filter (fun m => V < d * m ∧ Nat.mod (d * m) q = a),
      (fourier ((d * m : ℕ) : ℤ) t : ℂ)

/-- Type-II bilinear sum `∑_{m > U} ∑_{n > V, mn ≤ N, mn ≡ a (q)} a_U(m) Λ(n) e(m n t)`. -/
noncomputable def apVaughanTypeII (q a N U V : ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
  ∑ k ∈ (Icc (V + 1) N).filter (fun k => Nat.mod k q = a),
    ((∑ x ∈ Nat.divisorsAntidiagonal k,
      if U < x.1 ∧ V < x.2 then vaughanCoeffA U x.1 * vonMangoldt x.2 else 0 : ℝ) : ℂ) *
      (fourier (k : ℤ) t : ℂ)

private theorem apVaughanTypeIb_eq_conv (q a N U V : ℕ) (t : AddCircle (1 : ℝ)) :
    apVaughanTypeIb q a N U V t =
      ∑ k ∈ (Icc (V + 1) N).filter (fun k => Nat.mod k q = a),
        ((((moebiusLe U * mangoldtLe V) * (zeta : ArithmeticFunction ℝ)) k : ℝ) : ℂ) *
          (fourier (k : ℤ) t : ℂ) := by
  unfold apVaughanTypeIb
  have h1 : ∑ d ∈ Icc 1 (U * V), (vaughanCoeffC U V d : ℂ) *
      ∑ m ∈ (Icc 1 (N / d)).filter (fun m => V < d * m ∧ Nat.mod (d * m) q = a),
        (fourier ((d * m : ℕ) : ℤ) t : ℂ) =
      ∑ d ∈ Icc 1 (U * V),
        ∑ m ∈ (Icc 1 (N / d)).filter (fun m => V < d * m ∧ Nat.mod (d * m) q = a),
          (vaughanCoeffC U V d : ℂ) * (fourier ((d * m : ℕ) : ℤ) t : ℂ) :=
    sum_congr rfl fun d _ => Finset.mul_sum _ _ _
  rw [h1, Finset.sum_sigma']
  have h2 : ∑ k ∈ (Icc (V + 1) N).filter (fun k => Nat.mod k q = a),
      ((((moebiusLe U * mangoldtLe V) * (zeta : ArithmeticFunction ℝ)) k : ℝ) : ℂ) *
        (fourier (k : ℤ) t : ℂ) =
      ∑ k ∈ (Icc (V + 1) N).filter (fun k => Nat.mod k q = a),
        ∑ x ∈ (Nat.divisorsAntidiagonal k).filter (fun x => x.1 ≤ U * V),
          (vaughanCoeffC U V x.1 : ℂ) * (fourier (k : ℤ) t : ℂ) := by
    refine sum_congr rfl fun k _ => ?_
    rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
    have hsplit : ∑ x ∈ Nat.divisorsAntidiagonal k,
        (((moebiusLe U * mangoldtLe V) x.1 * (zeta : ArithmeticFunction ℝ) x.2 : ℝ) : ℂ) *
          (fourier (k : ℤ) t : ℂ) =
        ∑ x ∈ (Nat.divisorsAntidiagonal k).filter (fun x => x.1 ≤ U * V),
          (((moebiusLe U * mangoldtLe V) x.1 * (zeta : ArithmeticFunction ℝ) x.2 : ℝ) : ℂ) *
            (fourier (k : ℤ) t : ℂ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Nat.divisorsAntidiagonal k) (fun x => x.1 ≤ U * V)]
      have hzero : ∑ x ∈ (Nat.divisorsAntidiagonal k).filter (fun x => ¬ x.1 ≤ U * V),
          (((moebiusLe U * mangoldtLe V) x.1 * (zeta : ArithmeticFunction ℝ) x.2 : ℝ) : ℂ) *
            (fourier (k : ℤ) t : ℂ) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hgt : U * V < x.1 := by have := (mem_filter.mp hx).2; omega
        have hc0 : (moebiusLe U * mangoldtLe V) x.1 = 0 := vaughanCoeffC_eq_zero_of_gt hgt
        simp [hc0]
      rw [hzero, add_zero]
    rw [hsplit]
    refine sum_congr rfl fun x hx => ?_
    have hx2ne : x.2 ≠ 0 := by
      intro h0
      have hmem := (mem_filter.mp hx).1
      have hprod := (Nat.mem_divisorsAntidiagonal.mp hmem).1
      have hk0 := (Nat.mem_divisorsAntidiagonal.mp hmem).2
      simp [h0] at hprod
      exact hk0 hprod.symm
    have hzeta : (zeta : ArithmeticFunction ℝ) x.2 = 1 := by
      simp [ArithmeticFunction.zeta_apply, hx2ne]
    rw [hzeta, mul_one]
    rfl
  rw [h2, Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, (p.1, p.2)⟩) ?_ ?_ ?_ ?_
  · intro ⟨d, m⟩ hp
    simp only [mem_sigma, mem_Icc, mem_filter] at hp ⊢
    have hd1 : 1 ≤ d := hp.1.1
    have hdUV : d ≤ U * V := hp.1.2
    have hm1 : 1 ≤ m := hp.2.1.1
    have hmle : m ≤ N / d := hp.2.1.2
    have hdmN : d * m ≤ N :=
      (Nat.mul_le_mul_left d hmle).trans (Nat.mul_div_le N d)
    have hdmPos : d * m ≠ 0 := by nlinarith
    refine ⟨⟨⟨by omega, hdmN⟩, hp.2.2.2⟩, ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hdmPos⟩, hdUV⟩⟩
  · intro ⟨d₁, m₁⟩ _ ⟨d₂, m₂⟩ _ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
    exact Sigma.ext heq.2.1 (heq_of_eq heq.2.2)
  · intro ⟨k, ⟨d, m⟩⟩ hk
    simp only [mem_sigma, mem_filter, mem_Icc] at hk
    have hprod : d * m = k := (Nat.mem_divisorsAntidiagonal.mp hk.2.1).1
    have hkPos : 1 ≤ k := by omega
    have hdPos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hprod; omega
    have hmPos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hprod; omega
    have hmle : m ≤ N / d := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      rw [Nat.mul_comm, hprod]
      exact hk.1.1.2
    refine ⟨⟨d, m⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_Icc, mem_filter]
      exact ⟨⟨hdPos, hk.2.2⟩, ⟨⟨hmPos, hmle⟩, by omega, hprod.symm ▸ hk.1.2⟩⟩
    · exact Sigma.ext hprod (heq_of_eq rfl)
  · intro ⟨d, m⟩ _
    rfl

/-- **Packet C Main Theorem 1 (Exact Mod-`q` Vaughan Decomposition)**:
For all `U ≥ 1`, `V`, `q`, `a`, `N`, and `t : AddCircle 1`,
`apMangoldtSum q a N t = apVaughanHead q a N V t + apVaughanTypeIa q a N U V t - apVaughanTypeIb q a N U V t - apVaughanTypeII q a N U V t`. -/
theorem apMangoldtSum_vaughan_decomp {q a N U V : ℕ} (hU : 1 ≤ U) (t : AddCircle (1 : ℝ)) :
    apMangoldtSum q a N t =
      apVaughanHead q a N V t +
        apVaughanTypeIa q a N U V t -
        apVaughanTypeIb q a N U V t -
        apVaughanTypeII q a N U V t := by
  rw [apVaughanTypeIb_eq_conv]
  unfold apMangoldtSum apVaughanHead apVaughanTypeIa apVaughanTypeII
  set S := (Icc 1 N).filter (fun k => Nat.mod k q = a)
  set Slo := (Icc 1 (min V N)).filter (fun k => Nat.mod k q = a)
  set Shi := (Icc (V + 1) N).filter (fun k => Nat.mod k q = a)
  have hunion : S = Slo ∪ Shi := by
    ext k
    simp only [S, Slo, Shi, mem_union, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h1, hN⟩, hmod⟩
      by_cases hV : k ≤ V
      · exact Or.inl ⟨⟨h1, le_min hV hN⟩, hmod⟩
      · exact Or.inr ⟨⟨by omega, hN⟩, hmod⟩
    · rintro (⟨⟨h1, hle⟩, hmod⟩ | ⟨⟨hgt, hN⟩, hmod⟩)
      · exact ⟨⟨h1, hle.trans (min_le_right V N)⟩, hmod⟩
      · exact ⟨⟨by omega, hN⟩, hmod⟩
  have hdisj : Disjoint Slo Shi := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    have hle := (mem_Icc.mp (mem_filter.mp h1).1).2
    have hgt := (mem_Icc.mp (mem_filter.mp h2).1).1
    have := le_trans hle (min_le_left V N)
    omega
  rw [hunion, Finset.sum_union hdisj]
  have hhi : ∑ k ∈ Shi, (vonMangoldt k : ℂ) * (fourier (k : ℤ) t : ℂ) =
      (∑ k ∈ Shi, (((moebiusLe U * ArithmeticFunction.log) k : ℝ) : ℂ) * (fourier (k : ℤ) t : ℂ)) -
      (∑ k ∈ Shi, ((((moebiusLe U * mangoldtLe V) * (zeta : ArithmeticFunction ℝ)) k : ℝ) : ℂ) *
        (fourier (k : ℤ) t : ℂ)) -
      (∑ k ∈ Shi, ((∑ x ∈ Nat.divisorsAntidiagonal k,
        if U < x.1 ∧ V < x.2 then vaughanCoeffA U x.1 * vonMangoldt x.2 else 0 : ℝ) : ℂ) *
        (fourier (k : ℤ) t : ℂ)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkV : V < k := by
      have := (mem_Icc.mp (mem_filter.mp hk).1).1
      omega
    have hpt := vaughan_identity_pointwise (V := V) hU hkV
    rw [hpt]
    push_cast
    ring
  rw [hhi]
  ring

/-- Trivial head bound: `‖apVaughanHead q a N V t‖ ≤ V * log (max V 1)`. -/
theorem apVaughanHead_norm_le (q a N V : ℕ) (t : AddCircle (1 : ℝ)) :
    ‖apVaughanHead q a N V t‖ ≤ (V : ℝ) * Real.log (max V 1 : ℕ) := by
  unfold apVaughanHead
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ (Icc 1 (min V N)).filter (fun k => Nat.mod k q = a),
      ‖(vonMangoldt k : ℂ) * (fourier (k : ℤ) t : ℂ)‖ ≤ Real.log (max V 1 : ℕ) := by
    intro k hk
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
    have hf : ‖(fourier (k : ℤ) t : ℂ)‖ = 1 := by simp
    rw [hf, mul_one]
    have hk1 : 1 ≤ k := (mem_Icc.mp (mem_filter.mp hk).1).1
    have hkV : k ≤ max V 1 :=
      ((mem_Icc.mp (mem_filter.mp hk).1).2.trans (min_le_left V N)).trans (le_max_left V 1)
    exact vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hk1) (by exact_mod_cast hkV))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (((Icc 1 (min V N)).filter (fun k => Nat.mod k q = a)).card : ℝ) ≤ (V : ℝ) := by
    have h1 : ((Icc 1 (min V N)).filter (fun k => Nat.mod k q = a)).card ≤ (Icc 1 (min V N)).card :=
      card_filter_le _ _
    have h2 : (Icc 1 (min V N)).card = min V N := by simp
    have h3 : min V N ≤ V := min_le_left V N
    exact_mod_cast (h1.trans (h2 ▸ h3))
  have hlog : 0 ≤ Real.log (max V 1 : ℕ) := by
    apply Real.log_nonneg
    exact_mod_cast (le_max_right V 1)
  exact mul_le_mul_of_nonneg_right hcard hlog

private theorem finset_sum_sdiff_union_inter {α : Type*} [DecidableEq α]
    (A B : Finset α) (f : α → ℂ) :
    ∑ m ∈ A, f m = ∑ m ∈ A \ B, f m + ∑ m ∈ A ∩ B, f m := by
  have hu : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
  have hd : Disjoint (A \ B) (A ∩ B) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
  conv_lhs => rw [hu]
  exact Finset.sum_union hd

/-- **Packet C Bridge to `ArithProgCircleKit.apGeomSum`**:
For any modulus `q ≥ 1`, residue `r < q`, factor `d ≥ 1`, and upper limit `L`, the exponential
sum over `m ∈ [1, L]` with `Nat.mod m q = r` differs from `apGeomSum (d * q) (d * r) (L / q) t`
by at most `2` (one boundary term at `j = 0` and one remainder block term at `j = L / q`). -/
theorem apInnerSum_norm_le_apGeomSum {q r d L : ℕ} (hq : 1 ≤ q) (hr : r < q)
    (t : AddCircle (1 : ℝ)) :
    ‖∑ m ∈ (Icc 1 L).filter (fun m => Nat.mod m q = r), (fourier ((d * m : ℕ) : ℤ) t : ℂ)‖ ≤
      ‖apGeomSum (d * q) (d * r) (L / q) t‖ + 2 := by
  have hrew : apGeomSum (d * q) (d * r) (L / q) t =
      ∑ m ∈ (Ico 0 ((L / q) * q)).filter (fun m => Nat.mod m q = r),
        (fourier ((d * m : ℕ) : ℤ) t : ℂ) := by
    unfold apGeomSum
    refine Finset.sum_bij (fun j _ => q * j + r) ?_ ?_ ?_ ?_
    · intro j hj
      have hjlt : j < L / q := mem_range.mp hj
      simp only [mem_filter, mem_Ico]
      refine ⟨⟨Nat.zero_le _, ?_⟩, ?_⟩
      · have h1 : q * (j + 1) ≤ (L / q) * q := by
          rw [Nat.mul_comm (L / q) q]
          exact Nat.mul_le_mul_left q (by omega)
        have h2 : q * j + r < q * (j + 1) := by
          rw [Nat.mul_succ]
          omega
        omega
      · exact Eq.trans (Nat.mul_add_mod q j r) (Nat.mod_eq_of_lt hr)
    · intro j₁ _ j₂ _ heq
      have : q * j₁ = q * j₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    · intro m hm
      simp only [mem_filter, mem_Ico] at hm
      refine ⟨m / q, mem_range.mpr ?_, ?_⟩
      · have hlt : m < (L / q) * q := hm.1.2
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      · have hdiv := Nat.div_add_mod m q
        have hmod : Nat.mod m q = r := hm.2
        change q * (m / q) + Nat.mod m q = m at hdiv
        omega
    · intro j _
      have hexp : (d * q) * j + d * r = d * (q * j + r) := by ring
      rw [hexp]
  set A := (Icc 1 L).filter (fun m => Nat.mod m q = r)
  set B := (Ico 0 ((L / q) * q)).filter (fun m => Nat.mod m q = r)
  have hAB : (A \ B).card ≤ 1 := by
    have hsub : A \ B ⊆ {(L / q) * q + r} := by
      intro m hm
      simp only [mem_sdiff, A, B, mem_filter, mem_Icc, mem_Ico, mem_singleton] at hm ⊢
      have hdiv := Nat.div_add_mod m q
      change q * (m / q) + Nat.mod m q = m at hdiv
      have hmod : Nat.mod m q = r := hm.1.2
      have hge : (L / q) * q ≤ m := by
        by_contra hlt
        push Not at hlt
        exact hm.2 ⟨⟨Nat.zero_le m, hlt⟩, hmod⟩
      have hqge : L / q ≤ m / q := (Nat.le_div_iff_mul_le (by omega)).mpr hge
      have hqle : m / q ≤ L / q := Nat.div_le_div_right hm.1.1.2
      have heq : m / q = L / q := le_antisymm hqle hqge
      rw [heq, hmod, Nat.mul_comm] at hdiv
      exact hdiv.symm
    exact (card_le_card hsub).trans (by simp)
  have hBA : (B \ A).card ≤ 1 := by
    have hsub : B \ A ⊆ {0} := by
      intro m hm
      simp only [mem_sdiff, A, B, mem_filter, mem_Icc, mem_Ico, mem_singleton] at hm ⊢
      have hle : m ≤ L := by
        have h1 : (L / q) * q ≤ L := Nat.div_mul_le_self L q
        omega
      by_contra hne
      exact hm.2 ⟨⟨by omega, hle⟩, hm.1.2⟩
    exact (card_le_card hsub).trans (by simp)
  set f : ℕ → ℂ := fun m => (fourier ((d * m : ℕ) : ℤ) t : ℂ)
  have hdiff : ∑ m ∈ A, f m - ∑ m ∈ B, f m =
      ∑ m ∈ A \ B, f m - ∑ m ∈ B \ A, f m := by
    have hA := finset_sum_sdiff_union_inter A B f
    have hB := finset_sum_sdiff_union_inter B A f
    rw [hA, hB, Finset.inter_comm B A]
    ring
  have hnorm1 : ‖∑ m ∈ A \ B, f m‖ ≤ 1 := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ m ∈ A \ B, ‖f m‖ = 1 := fun m _ => by simp [f]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hAB
  have hnorm2 : ‖∑ m ∈ B \ A, f m‖ ≤ 1 := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ m ∈ B \ A, ‖f m‖ = 1 := fun m _ => by simp [f]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hBA
  have htri : ‖∑ m ∈ A, f m‖ ≤ ‖∑ m ∈ B, f m‖ + ‖∑ m ∈ A, f m - ∑ m ∈ B, f m‖ := by
    have := norm_add_le (∑ m ∈ B, f m) (∑ m ∈ A, f m - ∑ m ∈ B, f m)
    simpa using this
  have hsubNorm : ‖∑ m ∈ A, f m - ∑ m ∈ B, f m‖ ≤ 2 := by
    rw [hdiff]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [hrew]
  linarith

/-- **Packet C Uniform-in-Residue Type-II Inner Geometric Sum Bound (exposing `q^2 • t`)**:
In the Cauchy-Schwarz step of a mod-`q` Type-II bilinear sum
`∑_{m ≡ r(n₁) (q)} e(m * (n₁ - n₂) * α)` where `n₁ - n₂ = q * h` (`h ≥ 1`),
the phase frequency rescales to `(h * (q * q)) • t` with length `M`, yielding the
uniform-in-residue bound `2 / (1 / M + ‖(h * (q * q)) • t‖)`.
This formalizes the exact `q^2`-arc phenomenon in `#7133` Type-II analysis. -/
theorem apTypeII_inner_geom_bound {q r h M : ℕ} (hM : 1 ≤ M) (t : AddCircle (1 : ℝ)) :
    ‖∑ j ∈ range M, (fourier (((q * j + r) * (q * h) : ℕ) : ℤ) t : ℂ)‖ ≤
      2 * circleKernel (1 / (M : ℝ)) ((h * (q * q)) • t) := by
  have hterm : ∀ j ∈ range M,
      (fourier (((q * j + r) * (q * h) : ℕ) : ℤ) t : ℂ) =
        (fourier ((r * (q * h) : ℕ) : ℤ) t : ℂ) *
          (fourier 1 ((h * (q * q)) • t) : ℂ) ^ j := by
    intro j _
    have hexp : ((q * j + r) * (q * h) : ℕ) = (h * (q * q)) * j + r * (q * h) := by ring
    rw [hexp]
    exact fourier_ap_term (h * (q * q)) (r * (q * h)) j t
  rw [sum_congr rfl hterm, ← Finset.mul_sum, norm_mul]
  have hphase : ‖(fourier ((r * (q * h) : ℕ) : ℤ) t : ℂ)‖ = 1 := by simp
  rw [hphase, one_mul]
  have heq := apGeomSum_norm_eq (h * (q * q)) 0 M t
  rw [← heq]
  exact apGeomSum_norm_le_kernel (q := h * (q * q)) (a := 0) hM t

end GoldbachCircleToolkit

end PrescribedResiduePacketsACSection
