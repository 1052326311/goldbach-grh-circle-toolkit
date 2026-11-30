/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Standalone pure-Mathlib Lean 4.36.0 analytic number theory & circle-method toolkit.
Independently authored from scratch; depends ONLY on Mathlib (zero external axioms).

Contents:
1. Elementary Euler-product upper bounds on squarefree multiplicative/totient sums
   (`sum_telescoping_inv_mul_pred`, `sqfree_mult_sum_le_exp`, `sqfree_totient_eq_prod`,
    `sum_sqfree_q_div_totient_le`, `sum_sqfree_inv_totient_sq_le`).
2. Complete Farey sequence dissection of `[0, 1]` via mediants & Bézout successors
   (`fareyPairs`, `fareyList`, `farey_bezout_successor`, `fareyPt_bounds`,
    `farey_integral_split`, `farey_sum_reindex`).
3. Complex interval-integral Cauchy-Schwarz, FTC L²-H¹ pointwise bound, trigonometric
   polynomial Parseval identity, and Gallagher-Sobolev short-window envelope on Farey arcs
   (`intervalIntegral_cauchy_schwarz`, `ftc_pointwise_sq_le`, `trigPoly_parseval`,
    `short_window_sobolev_envelope`).
-/
import Mathlib

section GoldbachCircleToolkitSection

open Filter Finset MeasureTheory
open scoped Interval Topology BigOperators ComplexConjugate Classical

namespace GoldbachCircleToolkit

/-- Standard additive character `e(x) = exp(2πix)`. -/
noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_nat (k : ℕ) : phase (k : ℝ) = 1 := by
  unfold phase
  have h : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact_mod_cast Complex.exp_int_mul_two_pi_mul_I (k : ℤ)

/-- Trigonometric polynomial `∑ k < N, a k * e(k t)`. -/
noncomputable def poly (N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range N, a k * phase ((k : ℝ) * t)

/-! ### Subsection 5.2: Elementary Euler-product bounds on squarefree sums -/

theorem sum_telescoping_inv_mul_pred (Q : ℕ) :
    (∑ k ∈ Finset.Icc 2 Q, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) ≤ 1 := by
  induction Q with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · by_cases hm1 : m = 1
      · subst hm1; norm_num
      · have hm2 : 2 ≤ m := by omega
        have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
        have hexact : ∀ N : ℕ, 1 ≤ N →
            (∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) = 1 - 1 / (N : ℝ) := by
          intro N
          induction N with
          | zero => intro h; omega
          | succ r ihr =>
            intro hr
            by_cases hr0 : r = 0
            · subst hr0; simp
            · have hr1 : 1 ≤ r := by omega
              have hs : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hn : r + 1 ∉ Finset.Icc 2 r := by simp
              rw [hs, Finset.sum_insert hn, ihr hr1]
              have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr0
              have hr1R : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              push_cast
              field_simp [hrR]
              ring
        rw [hexact (m + 1) (by omega)]
        have hpos : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
        linarith

theorem sqfree_mult_sum_le_exp (Q : ℕ) (_hQ : 1 ≤ Q)
    (c : ℕ → ℝ) (hc0 : ∀ p, 0 ≤ c p) :
    (∑ d ∈ Finset.Icc 1 Q, if Squarefree d then ∏ p ∈ d.primeFactors, c p else 0) ≤
      Real.exp (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p) := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun d => if d = 0 then 0 else if Squarefree d then ∏ p ∈ d.primeFactors, c p else 0,
      by simp⟩
  have hf_eq : (∑ d ∈ Finset.Icc 1 Q, if Squarefree d then ∏ p ∈ d.primeFactors, c p else 0) =
      ∑ d ∈ Finset.Icc 1 Q, f d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
    simp [f, hd0]
  rw [hf_eq]
  have hf_nonneg (d : ℕ) : 0 ≤ f d := by
    dsimp [f]
    split_ifs with h0 hs
    · exact le_rfl
    · exact Finset.prod_nonneg fun p _ => hc0 p
    · exact le_rfl
  have hf_mult : ArithmeticFunction.IsMultiplicative f := by
    refine ⟨by simp [f], fun {a b} hab => ?_⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simp [f]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [f]
    have hsf : Squarefree (a * b) ↔ Squarefree a ∧ Squarefree b := Nat.squarefree_mul hab
    have hdisj : Disjoint a.primeFactors b.primeFactors := hab.disjoint_primeFactors
    simp only [f, ArithmeticFunction.coe_mk, mul_ne_zero ha hb, ha, hb, ite_false]
    by_cases h1 : Squarefree a <;> by_cases h2 : Squarefree b
    · rw [ite_eq_left (hsf.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2,
        Nat.primeFactors_mul ha hb, Finset.prod_union hdisj]
    · simp [hsf, h1, h2]
    · simp [hsf, h1, h2]
    · simp [hsf, h1, h2]
  let A : ArithmeticFunction ℝ := f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hA_mult : ArithmeticFunction.IsMultiplicative A :=
    hf_mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hA_eq (m : ℕ) : A m = ∑ d ∈ m.divisors, f d := ArithmeticFunction.coe_mul_zeta_apply
  let M := Q.factorial
  have hM : 0 < M := Nat.factorial_pos Q
  have hsub : Finset.Icc 1 Q ⊆ M.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2, hM.ne'⟩
  have hprod := hA_mult.multiplicative_factorization A hM.ne'
  rw [hA_eq] at hprod
  have hApow (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) : A (p ^ k) = 1 + c p := by
    rw [hA_eq, Nat.sum_divisors_prime_pow hp]
    have hsplit : ∑ i ∈ Finset.range (k + 1), f (p ^ i) = f (p ^ 0) + f (p ^ 1) := by
      have h2 : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
        omega
      symm
      rw [show f (p ^ 0) + f (p ^ 1) = ∑ i ∈ ({0, 1} : Finset ℕ), f (p ^ i) by simp]
      refine Finset.sum_subset h2 fun i hi hnot => ?_
      have hi2 : 2 ≤ i := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        omega
      have hns : ¬ Squarefree (p ^ i) := by
        intro hsf
        have hsq : p * p ∣ p ^ i := by
          rw [← pow_two]
          exact pow_dvd_pow p hi2
        exact hp.ne_one (Nat.isUnit_iff.mp (hsf p hsq))
      simp [f, hns]
    rw [hsplit]
    have hf0 : f (p ^ 0) = 1 := by simp [f]
    have hf1 : f (p ^ 1) = c p := by
      simp [f, hp.ne_zero, hp.squarefree, hp.primeFactors]
    rw [hf0, hf1]
  have hsupp_sub : M.factorization.support ⊆ (Finset.Icc 1 Q).filter Nat.Prime := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (M.support_factorization ▸ hp)
    have hdvd : p ∣ Q.factorial := Nat.dvd_of_mem_primeFactors (M.support_factorization ▸ hp)
    have hle : p ≤ Q := (hprime.dvd_factorial).mp hdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.pos, hle⟩, hprime⟩
  calc
    (∑ d ∈ Finset.Icc 1 Q, f d) ≤ ∑ d ∈ M.divisors, f d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => hf_nonneg d
    _ = ∏ p ∈ M.factorization.support, A (p ^ M.factorization p) := by
      rw [hprod, Finsupp.prod]
    _ = ∏ p ∈ M.factorization.support, (1 + c p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors (M.support_factorization ▸ hp)
      have hk : 1 ≤ M.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      exact hApow p (M.factorization p) hprime hk
    _ ≤ ∏ p ∈ M.factorization.support, Real.exp (c p) := by
      refine Finset.prod_le_prod₀ (fun p _ => by linarith [hc0 p]) fun p _ => ?_
      linarith [Real.add_one_le_exp (c p)]
    _ = Real.exp (∑ p ∈ M.factorization.support, c p) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p) :=
      Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsupp_sub fun p _ _ => hc0 p)

theorem sqfree_totient_eq_prod {q : ℕ} (hq : 0 < q) (hsf : Squarefree q) :
    (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
  have h1 := Nat.totient_eq_prod_factorization hq.ne'
  have h2 : q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
    rw [h1, Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hfac1 : q.factorization p = 1 := by
      have hge1 : 1 ≤ q.factorization p := hprime.dvd_iff_one_le_factorization hq.ne' |>.mp hdvd
      have hle1 : q.factorization p ≤ 1 := by
        by_contra hgt
        have h2dvd : p * p ∣ q := by
          rw [← pow_two]
          exact (pow_dvd_pow p (by omega : 2 ≤ q.factorization p)).trans
            (Nat.ordProj_dvd q p)
        exact hprime.ne_one (Nat.isUnit_iff.mp (hsf p h2dvd))
      omega
    rw [hfac1]
    simp
  rw [h2, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  rw [Nat.cast_sub hprime.pos, Nat.cast_one]

theorem sqfree_div_totient_eq_sum {q : ℕ} (hq : 0 < q) (hsf : Squarefree q) :
    (q : ℝ) / (q.totient : ℝ) =
      ∑ d ∈ q.divisors, if Squarefree d then 1 / (d.totient : ℝ) else 0 := by
  let g : ArithmeticFunction ℝ :=
    ⟨fun d => if d = 0 then 0 else if Squarefree d then 1 / (d.totient : ℝ) else 0, by simp⟩
  have hg_mult : ArithmeticFunction.IsMultiplicative g := by
    refine ⟨by simp [g], fun {a b} hab => ?_⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simp [g]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [g]
    have hsfm : Squarefree (a * b) ↔ Squarefree a ∧ Squarefree b := Nat.squarefree_mul hab
    simp only [g, ArithmeticFunction.coe_mk, mul_ne_zero ha hb, ha, hb, ite_false]
    by_cases h1 : Squarefree a <;> by_cases h2 : Squarefree b
    · rw [ite_eq_left (hsfm.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2,
        Nat.totient_mul hab, Nat.cast_mul]
      ring
    · simp [hsfm, h1, h2]
    · simp [hsfm, h1, h2]
    · simp [hsfm, h1, h2]
  let A : ArithmeticFunction ℝ := g * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hA_mult : ArithmeticFunction.IsMultiplicative A :=
    hg_mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hA_eq (m : ℕ) : A m = ∑ d ∈ m.divisors, g d := ArithmeticFunction.coe_mul_zeta_apply
  have hprod := hA_mult.multiplicative_factorization A hq.ne'
  rw [hA_eq] at hprod
  have hrhs : (∑ d ∈ q.divisors, if Squarefree d then 1 / (d.totient : ℝ) else 0) =
      ∑ d ∈ q.divisors, g d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    simp [g, hd0]
  rw [hrhs, hprod, Finsupp.prod, Nat.support_factorization]
  have hqprod : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
    rw [Nat.cast_prod]
  rw [hqprod, sqfree_totient_eq_prod hq hsf, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hfac1 : q.factorization p = 1 := by
    have hge1 : 1 ≤ q.factorization p := hprime.dvd_iff_one_le_factorization hq.ne' |>.mp hdvd
    have hle1 : q.factorization p ≤ 1 := by
      by_contra hgt
      have h2dvd : p * p ∣ q := by
        rw [← pow_two]
        exact (pow_dvd_pow p (by omega : 2 ≤ q.factorization p)).trans (Nat.ordProj_dvd q p)
      exact hprime.ne_one (Nat.isUnit_iff.mp (hsf p h2dvd))
    omega
  rw [hfac1, pow_one, hA_eq, hprime.divisors, Finset.sum_pair hprime.ne_one.symm]
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    linarith
  have hgp : g p = 1 / ((p : ℝ) - 1) := by
    simp only [g, ArithmeticFunction.coe_mk, hprime.ne_zero, ite_false, hprime.squarefree,
      ite_true, Nat.totient_prime hprime]
    rw [Nat.cast_sub hprime.pos, Nat.cast_one]
  have hg1 : g 1 = 1 := by simp [g]
  rw [hg1, hgp]
  field_simp [hp1]
  ring

theorem sum_sqfree_q_div_totient_le (Q : ℕ) (hQ : 1 ≤ Q) :
    (∑ q ∈ Finset.Icc 1 Q,
      if Squarefree q then (q : ℝ) / (q.totient : ℝ) else 0) ≤ 3 * (Q : ℝ) := by
  let g : ℕ → ℝ := fun d => if Squarefree d then 1 / (d.totient : ℝ) else 0
  have hg0 (d : ℕ) : 0 ≤ g d := by dsimp [g]; split_ifs <;> positivity
  have hstep1 : (∑ q ∈ Finset.Icc 1 Q,
      if Squarefree q then (q : ℝ) / (q.totient : ℝ) else 0) ≤
      ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors, g d := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hq0 := (Finset.mem_Icc.mp hq).1
    by_cases hsf : Squarefree q
    · rw [ite_eq_left hsf, sqfree_div_totient_eq_sum hq0 hsf]
    · rw [ite_eq_right hsf]
      exact Finset.sum_nonneg fun d _ => hg0 d
  have hswap : (∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors, g d) =
      ∑ d ∈ Finset.Icc 1 Q, ((Q / d : ℕ) : ℝ) * g d := by
    have hrew : (∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors, g d) =
        ∑ q ∈ Finset.Icc 1 Q, ∑ v ∈ q.divisorsAntidiagonal, g v.1 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Nat.sum_divisorsAntidiagonal (fun d _ => g d)]
    rw [hrew]
    let S := Finset.Icc 1 Q
    have hf (q : ℕ) (hq : q ∈ S) :
        q.divisorsAntidiagonal = (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 = q) := by
      obtain ⟨hq0, hqQ⟩ := Finset.mem_Icc.mp hq
      ext ab
      constructor
      · intro hab
        have hm (a : ℕ) (ha : a ∈ q.divisors) : a ∈ S :=
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,
            (Nat.le_of_dvd hq0 (Nat.dvd_of_mem_divisors ha)).trans hqQ⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hm _ (Nat.fst_mem_divisors_of_mem_antidiagonal hab),
            hm _ (Nat.snd_mem_divisors_of_mem_antidiagonal hab)⟩,
          (Nat.mem_divisorsAntidiagonal.mp hab).1⟩
      · intro hh
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨(Finset.mem_filter.mp hh).2, by omega⟩
    calc
      (∑ q ∈ S, ∑ v ∈ q.divisorsAntidiagonal, g v.1)
          = ∑ q ∈ S, ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 = q), g v.1 :=
        Finset.sum_congr rfl fun q hq => by rw [hf q hq]
      _ = ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 ∈ S), g v.1 :=
        Finset.sum_fiberwise_eq_sum_filter _ _ _ _
      _ = ∑ d ∈ S, ∑ k ∈ S.filter (fun k => d * k ∈ S), g d := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_filter]
      _ = ∑ d ∈ S, ((Q / d : ℕ) : ℝ) * g d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd0 := (Finset.mem_Icc.mp hd).1
        have hkd : S.filter (fun k => d * k ∈ S) = Finset.Icc 1 (Q / d) := by
          ext k
          simp only [S, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hk, _⟩, _, hdk⟩
            exact ⟨hk, (Nat.le_div_iff_mul_le hd0).mpr (by simpa [mul_comm] using hdk)⟩
          · rintro ⟨hk, hkx⟩
            exact ⟨⟨hk, hkx.trans (Nat.div_le_self _ _)⟩, Nat.mul_pos hd0 hk,
              by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd0).mp hkx⟩
        rw [hkd, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  let c : ℕ → ℝ := fun p => if 2 ≤ p then 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 0
  have hc0 (p : ℕ) : 0 ≤ c p := by
    dsimp [c]
    split_ifs with h
    · have hp : (2 : ℝ) ≤ p := by exact_mod_cast h
      have : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      exact div_nonneg zero_le_one this.le
    · exact le_rfl
  have hEuler := sqfree_mult_sum_le_exp Q hQ c hc0
  have hterm_eq (d : ℕ) (hd : d ∈ Finset.Icc 1 Q) :
      g d / (d : ℝ) = if Squarefree d then ∏ p ∈ d.primeFactors, c p else 0 := by
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    dsimp only [g]
    by_cases hsf : Squarefree d
    · rw [ite_eq_left hsf, ite_eq_left hsf]
      have hdprod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
        rw [Nat.cast_prod]
      have htot := sqfree_totient_eq_prod hd0 hsf
      rw [div_div, mul_comm (d.totient : ℝ) (d : ℝ), hdprod, htot, ← Finset.prod_mul_distrib,
        one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hprime := Nat.prime_of_mem_primeFactors hp
      simp [c, hprime.two_le, one_div]
    · simp [hsf]
  have hQsum : (∑ d ∈ Finset.Icc 1 Q, ((Q / d : ℕ) : ℝ) * g d) ≤
      (Q : ℝ) * ∑ d ∈ Finset.Icc 1 Q, g d / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdR : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hdiv : ((Q / d : ℕ) : ℝ) ≤ (Q : ℝ) / (d : ℝ) :=
      (le_div_iff₀ hdR).2 (by exact_mod_cast Nat.div_mul_le_self Q d)
    calc
      ((Q / d : ℕ) : ℝ) * g d ≤ ((Q : ℝ) / (d : ℝ)) * g d :=
        mul_le_mul_of_nonneg_right hdiv (hg0 d)
      _ = (Q : ℝ) * (g d / (d : ℝ)) := by ring
  have hsum_c : (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p) ≤ 1 := by
    have hsub : (Finset.Icc 1 Q).filter Nat.Prime ⊆ Finset.Icc 2 Q := by
      intro p hp
      obtain ⟨h1, hpr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Icc.mp h1).2⟩
    calc
      (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p)
          ≤ ∑ p ∈ Finset.Icc 2 Q, c p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hc0 p
      _ = ∑ k ∈ Finset.Icc 2 Q, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [c, (Finset.mem_Icc.mp hk).1]
      _ ≤ 1 := sum_telescoping_inv_mul_pred Q
  have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc
    (∑ q ∈ Finset.Icc 1 Q, if Squarefree q then (q : ℝ) / (q.totient : ℝ) else 0)
        ≤ (Q : ℝ) * ∑ d ∈ Finset.Icc 1 Q, g d / (d : ℝ) := (hstep1.trans_eq hswap).trans hQsum
    _ ≤ (Q : ℝ) * Real.exp (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg Q)
      rw [Finset.sum_congr rfl hterm_eq]
      exact hEuler
    _ ≤ (Q : ℝ) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_c) (Nat.cast_nonneg Q)
    _ ≤ (Q : ℝ) * 3 := mul_le_mul_of_nonneg_left hexp1 (Nat.cast_nonneg Q)
    _ = 3 * (Q : ℝ) := by ring

theorem sum_sqfree_inv_totient_sq_le (Q : ℕ) (hQ : 1 ≤ Q) :
    (∑ q ∈ Finset.Icc 1 Q,
      if Squarefree q then 1 / ((q.totient : ℝ) ^ 2) else 0) ≤ 8 := by
  let c : ℕ → ℝ := fun p => if 2 ≤ p then 1 / (((p : ℝ) - 1) ^ 2) else 0
  have hc0 (p : ℕ) : 0 ≤ c p := by
    dsimp [c]
    split_ifs <;> positivity
  have hEuler := sqfree_mult_sum_le_exp Q hQ c hc0
  have hterm_eq (d : ℕ) (hd : d ∈ Finset.Icc 1 Q) :
      (if Squarefree d then 1 / ((d.totient : ℝ) ^ 2) else 0) =
        (if Squarefree d then ∏ p ∈ d.primeFactors, c p else 0) := by
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    by_cases hsf : Squarefree d
    · rw [ite_eq_left hsf, ite_eq_left hsf, sqfree_totient_eq_prod hd0 hsf,
        ← Finset.prod_pow, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hprime := Nat.prime_of_mem_primeFactors hp
      simp [c, hprime.two_le, one_div]
    · simp [hsf]
  have hsum_c : (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p) ≤ 2 := by
    have hsub : (Finset.Icc 1 Q).filter Nat.Prime ⊆ insert 2 (Finset.Icc 3 Q) := by
      intro p hp
      obtain ⟨h1, hpr⟩ := Finset.mem_filter.mp hp
      have h2 := hpr.two_le
      have hle := (Finset.mem_Icc.mp h1).2
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2 : 2 ∉ Finset.Icc 3 Q := by simp
    have h3 : (∑ k ∈ Finset.Icc 3 Q, c k) ≤ 1 := by
      let ψ : ℕ → ℝ := fun j => (1 : ℝ) / ((j : ℝ) * ((j : ℝ) - 1))
      calc
        (∑ k ∈ Finset.Icc 3 Q, c k)
            ≤ ∑ k ∈ Finset.Icc 3 Q, ψ (k - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
          dsimp only [ψ]
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          simp only [c, show 2 ≤ k by omega, ite_true]
          have hpos : (0 : ℝ) < ((k : ℝ) - 1) * (((k : ℝ) - 1) - 1) := by nlinarith
          exact one_div_le_one_div_of_le hpos (by nlinarith)
        _ = ∑ j ∈ (Finset.Icc 3 Q).image (fun k => k - 1), ψ j := by
          symm
          refine Finset.sum_image ?_
          intro a ha b hb hab
          dsimp only at hab
          have ha3 := (Finset.mem_Icc.mp ha).1
          have hb3 := (Finset.mem_Icc.mp hb).1
          omega
        _ ≤ ∑ j ∈ Finset.Icc 2 Q, ψ j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j hj _ => ?_
          · intro j hj
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
            obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
            have : (0 : ℝ) < (j : ℝ) * ((j : ℝ) - 1) := by nlinarith
            exact div_nonneg zero_le_one this.le
        _ ≤ 1 := sum_telescoping_inv_mul_pred Q
    calc
      (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p)
          ≤ ∑ k ∈ insert 2 (Finset.Icc 3 Q), c k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hc0 k
      _ = c 2 + ∑ k ∈ Finset.Icc 3 Q, c k := Finset.sum_insert hnot2
      _ ≤ 1 + 1 := by
        have hc2 : c 2 = 1 := by norm_num [c]
        linarith
      _ = 2 := by norm_num
  have hexp2 : Real.exp 2 ≤ 8 := by
    have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  calc
    (∑ q ∈ Finset.Icc 1 Q, if Squarefree q then 1 / ((q.totient : ℝ) ^ 2) else 0)
        ≤ Real.exp (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p) := by
      rw [Finset.sum_congr rfl hterm_eq]
      exact hEuler
    _ ≤ Real.exp 2 := Real.exp_le_exp.mpr hsum_c
    _ ≤ 8 := hexp2

/-! ### Subsection 5.3: Farey dissection via sorted rationals in `[0, 1)` -/

theorem rat_div_nat_eq_mk {a q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime a q) :
    ((a : ℚ) / (q : ℚ)) = ⟨(a : ℤ), q, hq.ne', by simpa using hcop⟩ := by
  let r : ℚ := ⟨(a : ℤ), q, hq.ne', by simpa using hcop⟩
  simpa [r] using Rat.num_div_den r

theorem rat_div_nat_den {a q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime a q) :
    ((a : ℚ) / (q : ℚ)).den = q := by
  rw [rat_div_nat_eq_mk hq hcop]

theorem rat_div_nat_num {a q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime a q) :
    ((a : ℚ) / (q : ℚ)).num = (a : ℤ) := by
  rw [rat_div_nat_eq_mk hq hcop]

def fareyPairs (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Q) ×ˢ (Finset.range Q)).filter (fun p => p.2 < p.1 ∧ Nat.Coprime p.2 p.1)

def fareyRatSet (Q : ℕ) : Finset ℚ :=
  (fareyPairs Q).image (fun p => (p.2 : ℚ) / (p.1 : ℚ))

def fareyList (Q : ℕ) : List ℚ :=
  (fareyRatSet Q).sort (· ≤ ·)

theorem mem_fareyRatSet_iff {Q : ℕ} {r : ℚ} :
    r ∈ fareyRatSet Q ↔ 0 ≤ r ∧ r < 1 ∧ r.den ≤ Q := by
  constructor
  · intro hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hprod, hlt, hcop⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqI, _⟩ := Finset.mem_product.mp hprod
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hqI
    have hqpos : (0 : ℚ) < p.1 := by exact_mod_cast hq1
    have hden : ((p.2 : ℚ) / (p.1 : ℚ)).den = p.1 := rat_div_nat_den hq1 hcop
    refine ⟨by positivity, (div_lt_one hqpos).2 (by exact_mod_cast hlt), by rw [hden]; exact hqQ⟩
  · rintro ⟨hr0, hr1, hdenQ⟩
    have hnum_nonneg : 0 ≤ r.num := Rat.num_nonneg.mpr hr0
    let a : ℕ := r.num.toNat
    let q : ℕ := r.den
    have haZ : (a : ℤ) = r.num := Int.toNat_of_nonneg hnum_nonneg
    have hqpos : 0 < q := r.den_pos
    have hcop : Nat.Coprime a q := by
      have hr := r.reduced
      have habs : r.num.natAbs = a := by omega
      rwa [habs] at hr
    have hr_eq : (a : ℚ) / (q : ℚ) = r := by
      have := Rat.num_div_den r
      rw [← this, ← haZ]
      simp [q]
    have ha_lt_q : a < q := by
      have hqR : (0 : ℚ) < q := by exact_mod_cast hqpos
      have : (a : ℚ) < (q : ℚ) := (div_lt_one hqR).1 (hr_eq.symm ▸ hr1)
      exact_mod_cast this
    have hp : (q, a) ∈ fareyPairs Q := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hqpos, hdenQ⟩,
        Finset.mem_range.mpr (ha_lt_q.trans_le hdenQ)⟩, ha_lt_q, hcop⟩
    exact Finset.mem_image.mpr ⟨(q, a), hp, hr_eq⟩

theorem farey_bezout_successor {Q : ℕ} (hQ : 2 ≤ Q) {r : ℚ}
    (hr : r ∈ fareyRatSet Q) :
    ∃ w : ℚ, (w ∈ fareyRatSet Q ∨ w = 1) ∧ r < w ∧
      w.num * (r.den : ℤ) - r.num * (w.den : ℤ) = 1 ∧
      Q < r.den + w.den ∧ r.den + w.den ≤ 2 * Q ∧
      ∀ u : ℚ, (u ∈ fareyRatSet Q ∨ u = 1) → r < u → w ≤ u := by
  obtain ⟨hr0, hr1, hdenQ⟩ := mem_fareyRatSet_iff.mp hr
  let q : ℕ := r.den
  let a : ℕ := r.num.toNat
  have hqpos : 0 < q := r.den_pos
  have hnum0 : 0 ≤ r.num := Rat.num_nonneg.mpr hr0
  have haZ : (a : ℤ) = r.num := Int.toNat_of_nonneg hnum0
  have hcop : Nat.Coprime a q := by
    have hred := r.reduced
    have : r.num.natAbs = a := by omega
    rwa [this] at hred
  have ha_lt_q : a < q := by
    have hqQ : (0 : ℚ) < q := by exact_mod_cast hqpos
    have hreq : (a : ℚ) / (q : ℚ) = r := by
      rw [← Rat.num_div_den r, ← haZ]; simp [q]
    have : (a : ℚ) < (q : ℚ) := (div_lt_one hqQ).1 (hreq.symm ▸ hr1)
    exact_mod_cast this
  have hbez : (a : ℤ) * Nat.gcdA a q + (q : ℤ) * Nat.gcdB a q = 1 := by
    have h := Nat.gcd_eq_gcd_ab a q
    rw [hcop.gcd_eq_one] at h
    push_cast at h
    linarith
  let y₀ : ℤ := -Nat.gcdA a q
  let x₀ : ℤ := Nat.gcdB a q
  have hxy₀ : (q : ℤ) * x₀ - (a : ℤ) * y₀ = 1 := by dsimp [x₀, y₀]; linarith
  let t : ℤ := ((Q : ℤ) - y₀) / (q : ℤ)
  let y : ℤ := y₀ + t * (q : ℤ)
  let x : ℤ := x₀ + t * (a : ℤ)
  have hxy : (q : ℤ) * x - (a : ℤ) * y = 1 := by dsimp [x, y]; linarith
  have hmod_nonneg : 0 ≤ ((Q : ℤ) - y₀) % (q : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast hqpos.ne')
  have hmod_lt : ((Q : ℤ) - y₀) % (q : ℤ) < (q : ℤ) :=
    Int.emod_lt_of_pos _ (by exact_mod_cast hqpos)
  have hQy : (Q : ℤ) - y = ((Q : ℤ) - y₀) % (q : ℤ) := by
    have hdiv := Int.mul_ediv_add_emod ((Q : ℤ) - y₀) (q : ℤ)
    dsimp [y, t]
    linarith
  have hy_le : y ≤ Q := by linarith
  have hy_gt : (Q : ℤ) - (q : ℤ) < y := by linarith
  have hy_pos : 0 < y := by
    have hqQ : (q : ℤ) ≤ Q := by exact_mod_cast hdenQ
    linarith
  have hx_pos : 0 < x := by
    have h1 : 1 ≤ (q : ℤ) * x := by nlinarith
    nlinarith
  have hx_le_y : x ≤ y := by
    have haq : (a : ℤ) + 1 ≤ (q : ℤ) := by omega
    have : (q : ℤ) * x ≤ (q : ℤ) * y := by nlinarith
    nlinarith
  let yN : ℕ := y.toNat
  let xN : ℕ := x.toNat
  have hyN : (yN : ℤ) = y := Int.toNat_of_nonneg hy_pos.le
  have hxN : (xN : ℤ) = x := Int.toNat_of_nonneg hx_pos.le
  have hcopXY : Nat.Coprime xN yN := by
    refine Nat.coprime_of_dvd fun p hp hpx hpy => ?_
    have h1 : (p : ℤ) ∣ (x : ℤ) := by rw [← hxN]; exact_mod_cast hpx
    have h2 : (p : ℤ) ∣ (y : ℤ) := by rw [← hyN]; exact_mod_cast hpy
    have h3 : (p : ℤ) ∣ (q : ℤ) * x - (a : ℤ) * y := dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
    rw [hxy] at h3
    have hp1 : p ∣ 1 := by exact_mod_cast h3
    exact hp.not_dvd_one hp1
  let w : ℚ := Rat.mk' (xN : ℤ) yN (by omega) (by simpa using hcopXY)
  have hw_num : w.num = x := by simp [w, hxN]
  have hw_den : w.den = yN := rfl
  have hw_eq : w = (x : ℚ) / (y : ℚ) := by
    have hyQ : (yN : ℚ) = (y : ℚ) := by exact_mod_cast hyN
    rw [← Rat.num_div_den w, hw_num, hw_den, hyQ]
  have hr_eq : r = (a : ℚ) / (q : ℚ) := by
    rw [← Rat.num_div_den r, ← haZ]; simp [q]
  have hr_lt_w : r < w := by
    rw [hr_eq, hw_eq, div_lt_div_iff₀ (by exact_mod_cast hqpos) (by exact_mod_cast hy_pos)]
    have hxyQ : (q : ℚ) * (x : ℚ) - (a : ℚ) * (y : ℚ) = 1 := by exact_mod_cast hxy
    linarith
  have hw_mem : w ∈ fareyRatSet Q ∨ w = 1 := by
    by_cases hxyeq : x = y
    · right
      rw [hw_eq, hxyeq, div_self (by exact_mod_cast hy_pos.ne')]
    · left
      refine mem_fareyRatSet_iff.mpr ⟨?_, ?_, ?_⟩
      · rw [hw_eq]; exact div_nonneg (by exact_mod_cast hx_pos.le) (by exact_mod_cast hy_pos.le)
      · rw [hw_eq, div_lt_one (by exact_mod_cast hy_pos)]
        exact_mod_cast (show x < y by omega)
      · rw [hw_den]; omega
  refine ⟨w, hw_mem, hr_lt_w, ?_, ?_, ?_, ?_⟩
  · rw [hw_num, hw_den, ← haZ, hyN]; change x * (q : ℤ) - (a : ℤ) * y = 1; linarith
  · rw [hw_den]; omega
  · rw [hw_den]; omega
  · intro u hu hru
    by_contra hlt
    push Not at hlt
    have hu_den_le : u.den ≤ Q := by
      rcases hu with huF | rfl
      · exact (mem_fareyRatSet_iff.mp huF).2.2
      · simp; omega
    have hu_den_pos : (0 : ℤ) < u.den := by exact_mod_cast u.den_pos
    have h1 : 1 ≤ u.num * (q : ℤ) - (a : ℤ) * (u.den : ℤ) := by
      have hru' : ((a : ℚ) / (q : ℚ)) < (u.num : ℚ) / (u.den : ℚ) := by
        rw [← hr_eq, Rat.num_div_den]; exact hru
      have hmul := (div_lt_div_iff₀ (by exact_mod_cast hqpos) (by exact_mod_cast u.den_pos)).1 hru'
      have hZ : (a : ℤ) * (u.den : ℤ) < u.num * (q : ℤ) := by exact_mod_cast hmul
      omega
    have h2 : 1 ≤ x * (u.den : ℤ) - u.num * y := by
      have huw' : (u.num : ℚ) / (u.den : ℚ) < (x : ℚ) / (y : ℚ) := by
        rw [Rat.num_div_den, ← hw_eq]; exact hlt
      have hmul := (div_lt_div_iff₀ (by exact_mod_cast u.den_pos) (by exact_mod_cast hy_pos)).1 huw'
      have hZ : u.num * y < x * (u.den : ℤ) := by exact_mod_cast hmul
      omega
    have hid : (u.den : ℤ) =
        (q : ℤ) * (x * (u.den : ℤ) - u.num * y) + y * (u.num * (q : ℤ) - (a : ℤ) * (u.den : ℤ)) := by
      linear_combination (u.den : ℤ) * hxy.symm
    have hbig : (q : ℤ) + y ≤ (u.den : ℤ) := by nlinarith
    have : (u.den : ℤ) ≤ Q := by exact_mod_cast hu_den_le
    linarith

def fareyExt (Q : ℕ) (k : ℕ) : ℚ :=
  if h : k < (fareyList Q).length then (fareyList Q)[k] else 1

theorem fareyList_pairwise_lt (Q : ℕ) : (fareyList Q).Pairwise (· < ·) := by
  have hle : (fareyList Q).Pairwise (· ≤ ·) := Finset.pairwise_sort (fareyRatSet Q) (· ≤ ·)
  have hnd : (fareyList Q).Nodup := Finset.sort_nodup (fareyRatSet Q) (· ≤ ·)
  exact (hle.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)

theorem fareyList_strictMono (Q : ℕ) {i j : ℕ}
    (hi : i < (fareyList Q).length) (hj : j < (fareyList Q).length) (hij : i < j) :
    (fareyList Q)[i] < (fareyList Q)[j] :=
  List.pairwise_iff_getElem.mp (fareyList_pairwise_lt Q) i j hi hj hij

theorem fareyList_nonempty {Q : ℕ} (hQ : 2 ≤ Q) : 0 < (fareyList Q).length := by
  have h0 : (0 : ℚ) ∈ fareyRatSet Q := mem_fareyRatSet_iff.mpr ⟨le_rfl, zero_lt_one, by simp; omega⟩
  have hmem : (0 : ℚ) ∈ fareyList Q := (Finset.mem_sort (· ≤ ·)).mpr h0
  exact List.length_pos_of_mem hmem

theorem fareyExt_zero {Q : ℕ} (hQ : 2 ≤ Q) : fareyExt Q 0 = 0 := by
  have hlen := fareyList_nonempty hQ
  simp only [fareyExt, hlen, dite_true]
  have h0mem : (0 : ℚ) ∈ fareyList Q :=
    (Finset.mem_sort (· ≤ ·)).mpr (mem_fareyRatSet_iff.mpr ⟨le_rfl, zero_lt_one, by simp; omega⟩)
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem h0mem
  have hmem0 : (fareyList Q)[0] ∈ fareyRatSet Q :=
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlen)
  have hge0 : 0 ≤ (fareyList Q)[0] := (mem_fareyRatSet_iff.mp hmem0).1
  by_cases hk0 : k = 0
  · subst hk0; exact hkeq
  · have hlt := fareyList_strictMono Q hlen hk (by omega)
    linarith

theorem fareyExt_step {Q : ℕ} (hQ : 2 ≤ Q) {k : ℕ} (hk : k < (fareyList Q).length) :
    let r := fareyExt Q k
    let r' := fareyExt Q (k + 1)
    r < r' ∧ r'.num * (r.den : ℤ) - r.num * (r'.den : ℤ) = 1 ∧
      Q < r.den + r'.den ∧ r.den + r'.den ≤ 2 * Q := by
  have hr_mem : fareyExt Q k ∈ fareyRatSet Q := by
    simp only [fareyExt, hk, dite_true]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk)
  obtain ⟨w, hw_mem, hr_lt_w, hdet, hsum_gt, hsum_le, hmin⟩ := farey_bezout_successor hQ hr_mem
  have hr'_eq : fareyExt Q (k + 1) = w := by
    by_cases hk1 : k + 1 < (fareyList Q).length
    · have hr'_mem : fareyExt Q (k + 1) ∈ fareyRatSet Q := by
        simp only [fareyExt, hk1, dite_true]
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk1)
      have hr_lt_r' : fareyExt Q k < fareyExt Q (k + 1) := by
        simp only [fareyExt, hk, hk1, dite_true]
        exact fareyList_strictMono Q hk hk1 (Nat.lt_succ_self k)
      have hw_le_r' : w ≤ fareyExt Q (k + 1) := hmin _ (Or.inl hr'_mem) hr_lt_r'
      have hr'_le_w : fareyExt Q (k + 1) ≤ w := by
        rcases hw_mem with hwF | rfl
        · have hwL : w ∈ fareyList Q := (Finset.mem_sort (· ≤ ·)).mpr hwF
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hwL
          have hkj : k < j := by
            by_contra hle
            push Not at hle
            rcases hle.eq_or_lt with rfl | hjk
            · simp only [fareyExt, hk, dite_true] at hr_lt_w
              linarith
            · have := fareyList_strictMono Q hj hk hjk
              simp only [fareyExt, hk, dite_true] at hr_lt_w
              linarith
          have hk1j : k + 1 ≤ j := hkj
          rcases hk1j.eq_or_lt with rfl | hlt
          · simp only [fareyExt, hk1, dite_true, hjeq, le_rfl]
          · simp only [fareyExt, hk1, dite_true, ← hjeq]
            exact (fareyList_strictMono Q hk1 hj hlt).le
        · exact (mem_fareyRatSet_iff.mp hr'_mem).2.1.le
      exact le_antisymm hr'_le_w hw_le_r'
    · have hk_last : k + 1 = (fareyList Q).length := by omega
      have hr'_val : fareyExt Q (k + 1) = 1 := by simp [fareyExt, hk1]
      rw [hr'_val]
      rcases hw_mem with hwF | rfl
      · exfalso
        have hwL : w ∈ fareyList Q := (Finset.mem_sort (· ≤ ·)).mpr hwF
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hwL
        have hjk : j ≤ k := by omega
        rcases hjk.eq_or_lt with rfl | hlt
        · simp only [fareyExt, hk, dite_true] at hr_lt_w; linarith
        · have := fareyList_strictMono Q hj hk hlt
          simp only [fareyExt, hk, dite_true] at hr_lt_w; linarith
      · rfl
  simp only [hr'_eq]
  exact ⟨hr_lt_w, hdet, hsum_gt, hsum_le⟩

theorem fareyExt_one {Q : ℕ} (hQ : 2 ≤ Q) : fareyExt Q 1 = 1 / (Q : ℚ) := by
  have hlen := fareyList_nonempty hQ
  obtain ⟨hlt, hdet, hgt, hle⟩ := fareyExt_step hQ hlen
  rw [fareyExt_zero hQ] at hlt hdet hgt hle
  simp only [zero_add, Rat.num_zero, Rat.den_zero, zero_mul, sub_zero] at hdet hgt hle
  have hnum1 : (fareyExt Q 1).num = 1 := by omega
  have hdenQ : (fareyExt Q 1).den = Q := by
    have hden_le : (fareyExt Q 1).den ≤ Q := by
      by_cases h1 : 1 < (fareyList Q).length
      · have hm : fareyExt Q 1 ∈ fareyRatSet Q := by
          simp only [fareyExt, h1, dite_true]
          exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h1)
        exact (mem_fareyRatSet_iff.mp hm).2.2
      · simp [fareyExt, h1]; omega
    omega
  rw [← Rat.num_div_den (fareyExt Q 1), hnum1, hdenQ]
  simp

theorem fareyExt_last {Q : ℕ} (hQ : 2 ≤ Q) :
    fareyExt Q ((fareyList Q).length - 1) = ((Q - 1 : ℕ) : ℚ) / (Q : ℚ) := by
  have hlen := fareyList_nonempty hQ
  let k := (fareyList Q).length - 1
  have hk : k < (fareyList Q).length := by omega
  have hk1 : k + 1 = (fareyList Q).length := by omega
  obtain ⟨_, hdet, hgt, _⟩ := fareyExt_step hQ hk
  have hr' : fareyExt Q (k + 1) = 1 := by simp [fareyExt, hk1]
  rw [hr'] at hdet hgt
  simp only [Rat.num_one, Rat.den_one, one_mul] at hdet hgt
  have hmem : fareyExt Q k ∈ fareyRatSet Q := by
    simp only [fareyExt, hk, dite_true]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk)
  have hden_le : (fareyExt Q k).den ≤ Q := (mem_fareyRatSet_iff.mp hmem).2.2
  have hdenQ : (fareyExt Q k).den = Q := by omega
  have hnumQ : (fareyExt Q k).num = (Q : ℤ) - 1 := by omega
  rw [← Rat.num_div_den (fareyExt Q k), hnumQ, hdenQ]
  have : ((Q - 1 : ℕ) : ℚ) = (Q : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one]
  rw [this]; push_cast; rfl

noncomputable def fareyPt (Q : ℕ) (k : ℕ) : ℝ :=
  if k = 0 then -(1 : ℝ) / ((Q : ℝ) + 1)
  else
    let r₁ := fareyExt Q (k - 1)
    let r₂ := fareyExt Q k
    ((r₁.num + r₂.num : ℤ) : ℝ) / ((r₁.den + r₂.den : ℕ) : ℝ)

theorem fareyPt_end {Q : ℕ} (hQ : 2 ≤ Q) :
    fareyPt Q (fareyList Q).length = fareyPt Q 0 + 1 := by
  have hlen := fareyList_nonempty hQ
  have hne : (fareyList Q).length ≠ 0 := hlen.ne'
  simp only [fareyPt, hne, ite_false, ite_true]
  have hlast := fareyExt_last hQ
  have hend : fareyExt Q (fareyList Q).length = 1 := by simp [fareyExt]
  rw [hend, hlast]
  have hcop : Nat.Coprime (Q - 1) Q := by
    have : Nat.Coprime (Q - 1) ((Q - 1) + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ Q)] at this
  rw [rat_div_nat_num (by omega : 0 < Q) hcop, rat_div_nat_den (by omega : 0 < Q) hcop]
  simp only [Rat.num_one, Rat.den_one]
  have hQ1 : ((Q : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one]
  field_simp [hQ1]
  ring

theorem fareyPt_bounds {Q : ℕ} (hQ : 2 ≤ Q) {k : ℕ} (hk : k < (fareyList Q).length) :
    let r := fareyExt Q k
    let c : ℝ := (r : ℝ)
    let β₁ : ℝ := c - fareyPt Q k
    let β₂ : ℝ := fareyPt Q (k + 1) - c
    (1 : ℝ) / (2 * (r.den : ℝ) * (Q : ℝ)) ≤ β₁ ∧ β₁ ≤ (1 : ℝ) / ((r.den : ℝ) * (Q : ℝ)) ∧
    (1 : ℝ) / (2 * (r.den : ℝ) * (Q : ℝ)) ≤ β₂ ∧ β₂ ≤ (1 : ℝ) / ((r.den : ℝ) * (Q : ℝ)) := by
  intro r c β₁ β₂
  have hQR : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hr_den_pos : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hc_eq : c = (r.num : ℝ) / (r.den : ℝ) := by
    dsimp [c]; rw [Rat.cast_def]
  have hright : (1 : ℝ) / (2 * (r.den : ℝ) * (Q : ℝ)) ≤ β₂ ∧
      β₂ ≤ (1 : ℝ) / ((r.den : ℝ) * (Q : ℝ)) := by
    obtain ⟨_, hdet, hgt, hle⟩ := fareyExt_step hQ hk
    let r' := fareyExt Q (k + 1)
    have hsum_pos : (0 : ℝ) < (r.den : ℝ) + (r'.den : ℝ) := by positivity
    have hβ₂_eq : β₂ = 1 / ((r.den : ℝ) * ((r.den : ℝ) + (r'.den : ℝ))) := by
      dsimp only [β₂, fareyPt]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [hc_eq]
      change ((r.num + r'.num : ℤ) : ℝ) / ((r.den + r'.den : ℕ) : ℝ) - (r.num : ℝ) / (r.den : ℝ) = _
      have hdetR : (r'.num : ℝ) * (r.den : ℝ) - (r.num : ℝ) * (r'.den : ℝ) = 1 := by
        exact_mod_cast hdet
      push_cast
      field_simp [hr_den_pos.ne', hsum_pos.ne']
      linarith
    rw [hβ₂_eq]
    have hgtR : (Q : ℝ) ≤ (r.den : ℝ) + (r'.den : ℝ) := by exact_mod_cast hgt.le
    have hleR : (r.den : ℝ) + (r'.den : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hle
    constructor
    · refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    · refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
  have hleft : (1 : ℝ) / (2 * (r.den : ℝ) * (Q : ℝ)) ≤ β₁ ∧
      β₁ ≤ (1 : ℝ) / ((r.den : ℝ) * (Q : ℝ)) := by
    by_cases hk0 : k = 0
    · subst hk0
      have hr0 : r = 0 := fareyExt_zero hQ
      have hden1 : (r.den : ℝ) = 1 := by simp [hr0]
      have hβ₁ : β₁ = 1 / ((Q : ℝ) + 1) := by
        dsimp only [β₁, c, fareyPt]
        simp [hr0]
        ring
      rw [hβ₁, hden1]
      constructor
      · refine one_div_le_one_div_of_le (by positivity) (by linarith)
      · refine one_div_le_one_div_of_le (by positivity) (by linarith)
    · have hkprev : k - 1 < (fareyList Q).length := by omega
      have hsucc : k - 1 + 1 = k := by omega
      obtain ⟨_, hdet, hgt, hle⟩ := fareyExt_step hQ hkprev
      rw [hsucc] at hdet hgt hle
      let r₀ := fareyExt Q (k - 1)
      have hsum_pos : (0 : ℝ) < (r₀.den : ℝ) + (r.den : ℝ) := by positivity
      have hβ₁_eq : β₁ = 1 / ((r.den : ℝ) * ((r₀.den : ℝ) + (r.den : ℝ))) := by
        dsimp only [β₁, fareyPt]
        simp only [hk0, ite_false]
        rw [hc_eq]
        change (r.num : ℝ) / (r.den : ℝ) - ((r₀.num + r.num : ℤ) : ℝ) / ((r₀.den + r.den : ℕ) : ℝ) = _
        have hdetR : (r.num : ℝ) * (r₀.den : ℝ) - (r₀.num : ℝ) * (r.den : ℝ) = 1 := by
          exact_mod_cast hdet
        push_cast
        field_simp [hr_den_pos.ne', hsum_pos.ne']
        linarith
      rw [hβ₁_eq]
      have hgtR : (Q : ℝ) ≤ (r₀.den : ℝ) + (r.den : ℝ) := by exact_mod_cast hgt.le
      have hleR : (r₀.den : ℝ) + (r.den : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hle
      constructor
      · refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith
      · refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith
  exact ⟨hleft.1, hleft.2, hright.1, hright.2⟩

theorem farey_integral_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : ℕ} (hQ : 2 ≤ Q) {F : ℝ → E} (hF : Continuous F) :
    (∫ t in (fareyPt Q 0)..(fareyPt Q 0 + 1), F t) =
      ∑ k ∈ Finset.range (fareyList Q).length, ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), F t := by
  rw [← fareyPt_end hQ]
  have htel : ∀ m : ℕ, (∫ t in (fareyPt Q 0)..(fareyPt Q m), F t) =
      ∑ k ∈ Finset.range m, ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), F t := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)).symm
  exact htel (fareyList Q).length

theorem farey_sum_reindex {β : Type*} [AddCommMonoid β] (Q : ℕ) (f : ℚ → β) :
    (∑ k ∈ Finset.range (fareyList Q).length, f (fareyExt Q k)) =
      ∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), f ((a : ℚ) / (q : ℚ)) := by
  have h1 : (∑ k ∈ Finset.range (fareyList Q).length, f (fareyExt Q k)) =
      ∑ r ∈ fareyRatSet Q, f r := by
    refine Finset.sum_bij (fun k _ => fareyExt Q k) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      simp only [fareyExt, hk', dite_true]
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk')
    · intro i hi j hj hij
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      simp only [fareyExt, hi', hj', dite_true] at hij
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact absurd hij (fareyList_strictMono Q hi' hj' hlt).ne
      · exact heq
      · exact absurd hij.symm (fareyList_strictMono Q hj' hi' hgt).ne
    · intro r hr
      have hmem : r ∈ fareyList Q := (Finset.mem_sort (· ≤ ·)).mpr hr
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
      exact ⟨k, Finset.mem_range.mpr hk, by simp [fareyExt, hk]⟩
  rw [h1]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.2 : ℚ) / (p.1 : ℚ)) (↑(fareyPairs Q) : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    obtain ⟨hpP, hplt, hpcop⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqP, hqlt, hqcop⟩ := Finset.mem_filter.mp hq
    have hp1 : 0 < p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpP).1).1
    have hq1 : 0 < q.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hqP).1).1
    have hmul : (p.2 : ℚ) * (q.1 : ℚ) = (q.2 : ℚ) * (p.1 : ℚ) :=
      (div_eq_div_iff (by exact_mod_cast hp1.ne') (by exact_mod_cast hq1.ne')).1 heq
    have hN : p.2 * q.1 = q.2 * p.1 := by exact_mod_cast hmul
    have hd1 : p.1 ∣ q.1 := hpcop.symm.dvd_of_dvd_mul_left ⟨q.2, by linarith⟩
    have hd2 : q.1 ∣ p.1 := hqcop.symm.dvd_of_dvd_mul_left ⟨p.2, by linarith⟩
    have h1eq : p.1 = q.1 := Nat.dvd_antisymm hd1 hd2
    have h2eq : p.2 = q.2 := by
      rw [h1eq] at hN
      exact Nat.eq_of_mul_eq_mul_right hq1 hN
    exact Prod.ext h1eq h2eq
  rw [fareyRatSet, Finset.sum_image hinj]
  have hpair : (∑ p ∈ fareyPairs Q, f ((p.2 : ℚ) / (p.1 : ℚ))) =
      ∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), f ((a : ℚ) / (q : ℚ)) := by
    unfold fareyPairs
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
    rw [Finset.sum_filter]
    have hsub : Finset.range q ⊆ Finset.range Q := Finset.range_mono hqQ
    have hcongr : (∑ a ∈ Finset.range q, if a.Coprime q then f ((a : ℚ) / (q : ℚ)) else 0) =
        ∑ a ∈ Finset.range q, if a < q ∧ a.Coprime q then f ((a : ℚ) / (q : ℚ)) else 0 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp [Finset.mem_range.mp ha]
    rw [hcongr]
    symm
    refine Finset.sum_subset hsub ?_
    intro a _ hnot
    have haq : ¬ a < q := by simpa [Finset.mem_range] using hnot
    simp [haq]
  exact hpair

/-! ### Subsection 5.4: Elementary Cauchy-Schwarz and FTC Sobolev-Parseval bound -/

theorem intervalIntegral_cauchy_schwarz {u v : ℝ} (huv : u ≤ v)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) :
    (∫ t in u..v, f t * g t) ^ 2 ≤ (∫ t in u..v, f t ^ 2) * (∫ t in u..v, g t ^ 2) := by
  let A := ∫ t in u..v, f t ^ 2
  let B := ∫ t in u..v, f t * g t
  let C := ∫ t in u..v, g t ^ 2
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg huv fun t _ => sq_nonneg (f t)
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg huv fun t _ => mul_nonneg (hf0 t) (hg0 t)
  have hC0 : 0 ≤ C := intervalIntegral.integral_nonneg huv fun t _ => sq_nonneg (g t)
  have hquad (s : ℝ) : 0 ≤ s ^ 2 * A - 2 * s * B + C := by
    have hnon : 0 ≤ ∫ t in u..v, (s * f t - g t) ^ 2 :=
      intervalIntegral.integral_nonneg huv fun t _ => sq_nonneg _
    have hexp : (fun t => (s * f t - g t) ^ 2) =
        (fun t => (s ^ 2 * f t ^ 2 - 2 * s * (f t * g t)) + g t ^ 2) := by
      funext t; ring
    have hc1 : Continuous (fun t => s ^ 2 * f t ^ 2) := continuous_const.mul (hf.pow 2)
    have hc2 : Continuous (fun t => 2 * s * (f t * g t)) := continuous_const.mul (hf.mul hg)
    have hc12 : Continuous (fun t => s ^ 2 * f t ^ 2 - 2 * s * (f t * g t)) := hc1.sub hc2
    have hc3 : Continuous (fun t => g t ^ 2) := hg.pow 2
    rw [hexp,
      intervalIntegral.integral_add (hc12.intervalIntegrable u v) (hc3.intervalIntegrable u v),
      intervalIntegral.integral_sub (hc1.intervalIntegrable u v) (hc2.intervalIntegrable u v),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnon
    exact hnon
  change B ^ 2 ≤ A * C
  by_cases hA : A = 0
  · have hB_eq : B = 0 := by
      by_contra hBne
      have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBne)
      have hq := hquad ((C + 1) / (2 * B))
      rw [hA, mul_zero, zero_sub] at hq
      have hsimp : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBpos.ne']
      linarith
    rw [hB_eq, hA]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    have hq := hquad (B / A)
    have hmul := mul_nonneg hApos.le hq
    have hrew : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
      field_simp [hApos.ne']
      ring
    linarith

theorem hasDerivAt_norm_sq_complex {g g' : ℝ → ℂ} {t : ℝ}
    (hg : HasDerivAt g (g' t) t) :
    HasDerivAt (fun x => ‖g x‖ ^ 2) (2 * ((g t).re * (g' t).re + (g t).im * (g' t).im)) t := by
  have hre : HasDerivAt (fun x => (g x).re) (g' t).re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg
  have him : HasDerivAt (fun x => (g x).im) (g' t).im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg
  have hsq : (fun x => ‖g x‖ ^ 2) = fun x => (g x).re ^ 2 + (g x).im ^ 2 := by
    funext x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hsq]
  have hd := (hre.pow 2).add (him.pow 2)
  convert hd using 1
  ring

theorem ftc_pointwise_sq_le {g g' : ℝ → ℂ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg'c : Continuous g')
    {u v : ℝ} (huv : u < v) {x : ℝ} (hx : x ∈ Set.Icc u v) :
    ‖g x‖ ^ 2 ≤ (1 / (v - u)) * (∫ t in u..v, ‖g t‖ ^ 2) +
      2 * (∫ t in u..v, ‖g t‖ * ‖g' t‖) := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  let φ (t : ℝ) : ℝ := ‖g t‖ ^ 2
  let φ' (t : ℝ) : ℝ := 2 * ((g t).re * (g' t).re + (g t).im * (g' t).im)
  have hφ'c : Continuous φ' := by
    dsimp [φ']
    exact continuous_const.mul
      (((Complex.continuous_re.comp hgc).mul (Complex.continuous_re.comp hg'c)).add
        ((Complex.continuous_im.comp hgc).mul (Complex.continuous_im.comp hg'c)))
  have hφ'_abs (t : ℝ) : |φ' t| ≤ 2 * (‖g t‖ * ‖g' t‖) := by
    dsimp [φ']
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hsq : ((g t).re * (g' t).re + (g t).im * (g' t).im) ^ 2 ≤
        (‖g t‖ * ‖g' t‖) ^ 2 := by
      rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      nlinarith [sq_nonneg ((g t).re * (g' t).im - (g t).im * (g' t).re)]
    exact abs_le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hdiff (y : ℝ) (hy : y ∈ Set.Icc u v) :
      φ x ≤ φ y + 2 * (∫ t in u..v, ‖g t‖ * ‖g' t‖) := by
    have hftc : ∫ t in y..x, φ' t = φ x - φ y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hasDerivAt_norm_sq_complex (hg t)) (hφ'c.intervalIntegrable y x)
    have h2int : ∫ t in u..v, 2 * (‖g t‖ * ‖g' t‖) = 2 * ∫ t in u..v, ‖g t‖ * ‖g' t‖ :=
      intervalIntegral.integral_const_mul 2 _
    have hnonneg : ∀ t, 0 ≤ 2 * (‖g t‖ * ‖g' t‖) := fun t => by positivity
    have hcont2 : Continuous (fun t => 2 * (‖g t‖ * ‖g' t‖)) :=
      continuous_const.mul (hgc.norm.mul hg'c.norm)
    have hbound : φ x - φ y ≤ ∫ t in u..v, 2 * (‖g t‖ * ‖g' t‖) := by
      by_cases hyx : y ≤ x
      · rw [← hftc]
        calc
          (∫ t in y..x, φ' t) ≤ ∫ t in y..x, 2 * (‖g t‖ * ‖g' t‖) :=
            intervalIntegral.integral_mono_on hyx (hφ'c.intervalIntegrable y x)
              (hcont2.intervalIntegrable y x) fun t _ => (le_abs_self _).trans (hφ'_abs t)
          _ ≤ ∫ t in u..v, 2 * (‖g t‖ * ‖g' t‖) :=
            intervalIntegral.integral_mono_interval hy.1 hyx hx.2
              (Filter.Eventually.of_forall hnonneg) (hcont2.intervalIntegrable u v)
      · have hxy : x ≤ y := le_of_not_ge hyx
        rw [← hftc, intervalIntegral.integral_symm x y]
        calc
          -(∫ t in x..y, φ' t) = ∫ t in x..y, -φ' t := (intervalIntegral.integral_neg).symm
          _ ≤ ∫ t in x..y, 2 * (‖g t‖ * ‖g' t‖) :=
            intervalIntegral.integral_mono_on hxy (hφ'c.neg.intervalIntegrable x y)
              (hcont2.intervalIntegrable x y) fun t _ => (neg_le_abs _).trans (hφ'_abs t)
          _ ≤ ∫ t in u..v, 2 * (‖g t‖ * ‖g' t‖) :=
            intervalIntegral.integral_mono_interval hx.1 hxy hy.2
              (Filter.Eventually.of_forall hnonneg) (hcont2.intervalIntegrable u v)
    linarith
  have hφc : Continuous φ := hgc.norm.pow 2
  have hφc_add : Continuous (fun y => φ y + 2 * (∫ t in u..v, ‖g t‖ * ‖g' t‖)) :=
    hφc.add continuous_const
  have hint := intervalIntegral.integral_mono_on huv.le
    (continuous_const.intervalIntegrable (μ := volume) u v)
    (hφc_add.intervalIntegrable (μ := volume) u v)
    (fun y hy => hdiff y hy)
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (hφc.intervalIntegrable (μ := volume) u v)
      (continuous_const.intervalIntegrable (μ := volume) u v),
    intervalIntegral.integral_const, smul_eq_mul] at hint
  have hvu : 0 < v - u := sub_pos.mpr huv
  have hdiv := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hvu.le)
  have hL : (v - u)⁻¹ * ((v - u) * φ x) = φ x := by field_simp [hvu.ne']
  have hR : (v - u)⁻¹ * ((∫ t in u..v, φ t) + (v - u) * (2 * ∫ t in u..v, ‖g t‖ * ‖g' t‖)) =
      (1 / (v - u)) * (∫ t in u..v, φ t) + 2 * (∫ t in u..v, ‖g t‖ * ‖g' t‖) := by
    field_simp [hvu.ne']
  change φ x ≤ (1 / (v - u)) * (∫ t in u..v, φ t) + 2 * (∫ t in u..v, ‖g t‖ * ‖g' t‖)
  linarith


/-! ### Fourier orthogonality and trigonometric polynomial Parseval identity -/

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


theorem trigPoly_parseval (N : ℕ) (a : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖poly N a t‖ ^ 2) = ∑ k ∈ Finset.range N, ‖a k‖ ^ 2 := by
  have hphase_conj (x : ℝ) : conj (phase x) = phase (-x) := by
    unfold phase
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hcont_mode (j k : ℕ) :
      Continuous (fun t : ℝ => a j * conj (a k) * phase ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t)) := by
    unfold phase
    exact continuous_const.mul (by fun_prop)
  have hexpand (t : ℝ) : ((‖poly N a t‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        a j * conj (a k) * phase ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', poly, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, hphase_conj]
    have hmul : phase ((j : ℝ) * t) * phase (-((k : ℝ) * t)) =
        phase ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t) := by
      rw [← phase_add]
      congr 1
      push_cast
      ring
    calc
      a j * phase ((j : ℝ) * t) * (conj (a k) * phase (-((k : ℝ) * t)))
          = a j * conj (a k) * (phase ((j : ℝ) * t) * phase (-((k : ℝ) * t))) := by ring
      _ = a j * conj (a k) * phase ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t) := by rw [hmul]
  have hC : ((∫ t in (0 : ℝ)..1, ‖poly N a t‖ ^ 2 : ℝ) : ℂ) =
      ((∑ k ∈ Finset.range N, ‖a k‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hexpand]
    rw [intervalIntegral_finset_sum fun j _ =>
      (continuous_finsetSum _ fun k _ => hcont_mode j k).intervalIntegrable 0 1]
    have hinner : ∀ j ∈ Finset.range N,
        (∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range N,
          a j * conj (a k) * phase ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t)) =
          ((‖a j‖ ^ 2 : ℝ) : ℂ) := by
      intro j hj
      rw [intervalIntegral_finset_sum fun k _ => (hcont_mode j k).intervalIntegrable 0 1]
      have hterm : ∀ k ∈ Finset.range N,
          (∫ t in (0 : ℝ)..1,
            a j * conj (a k) * phase ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t)) =
            if k = j then ((‖a j‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro k _
        rw [intervalIntegral.integral_const_mul, mode_integral_unit ((j : ℤ) - (k : ℤ))]
        by_cases hkj : k = j
        · subst hkj
          simp only [sub_self, ite_true, mul_one, Complex.mul_conj', Complex.ofReal_pow]
        · have hne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
          simp [hkj, hne]
      rw [Finset.sum_congr rfl hterm]
      simp [hj]
    rw [Finset.sum_congr rfl hinner, Complex.ofReal_sum]
  exact Complex.ofReal_injective hC


theorem short_window_sobolev_envelope {X H Q : ℕ} (hH : 1 ≤ H) (hQ : 2 ≤ Q)
    (hQsq : Q ^ 2 ≤ H) {E : Finset ℕ} (hE : E ⊆ Finset.Icc (X - H) X) :
    let K : ℝ → ℂ := fun t => ∑ n ∈ E, phase (-(n : ℝ) * t)
    ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧
      (∀ k < (fareyList Q).length, ∀ t ∈ Set.Icc (fareyPt Q k) (fareyPt Q (k + 1)),
        ‖K t‖ ≤ M k) ∧
      (∑ k ∈ Finset.range (fareyList Q).length, M k ^ 2) ≤ 17 * (H : ℝ) * (E.card : ℝ) := by
  intro K
  let g : ℝ → ℂ := fun t => ∑ n ∈ E, phase (((n - (X - H) : ℕ) : ℝ) * t)
  let g' : ℝ → ℂ := fun t =>
    ∑ n ∈ E, (((2 * Real.pi * ((n - (X - H) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
      phase (((n - (X - H) : ℕ) : ℝ) * t)
  have hg_deriv (t : ℝ) : HasDerivAt g (g' t) t := by
    have heach (n : ℕ) : HasDerivAt (fun x : ℝ => phase (((n - (X - H) : ℕ) : ℝ) * x))
        ((((2 * Real.pi * ((n - (X - H) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
          phase (((n - (X - H) : ℕ) : ℝ) * t)) t := by
      let c : ℂ := ((2 * Real.pi * ((n - (X - H) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I
      have hfun : (fun x : ℝ => phase (((n - (X - H) : ℕ) : ℝ) * x)) =
          fun x : ℝ => Complex.exp (c * (x : ℂ)) := by
        funext x; unfold phase; dsimp [c]; congr 1; push_cast; ring
      rw [hfun]
      have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      have hlin : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa [mul_one] using hof.const_mul c
      convert hlin.cexp using 1
      rw [mul_comm]
      unfold phase
      dsimp only [c]
      congr 2
      push_cast; ring
    have hsum : ∀ s : Finset ℕ,
        HasDerivAt (fun x : ℝ => ∑ n ∈ s, phase (((n - (X - H) : ℕ) : ℝ) * x))
          (∑ n ∈ s, (((2 * Real.pi * ((n - (X - H) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
            phase (((n - (X - H) : ℕ) : ℝ) * t)) t := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hasDerivAt_const t (0 : ℂ)
      | insert a u ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (heach a).add ih
    exact hsum E
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt
  have hg'c : Continuous g' := by
    unfold g' phase
    exact continuous_finsetSum _ fun n _ => continuous_const.mul (by fun_prop)
  have hK_norm (t : ℝ) : ‖K t‖ = ‖g t‖ := by
    have hphase_conj (x : ℝ) : conj (phase x) = phase (-x) := by
      unfold phase
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    have hEq : K t = phase (-((X - H : ℕ) : ℝ) * t) * conj (g t) := by
      dsimp only [K, g]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hge : X - H ≤ n := (Finset.mem_Icc.mp (hE hn)).1
      rw [hphase_conj, ← phase_add]
      congr 1
      have hsub : ((n - (X - H) : ℕ) : ℝ) = (n : ℝ) - ((X - H : ℕ) : ℝ) := Nat.cast_sub hge
      rw [hsub]; ring
    rw [hEq, norm_mul, Complex.norm_conj]
    have hunit : ‖phase (-((X - H : ℕ) : ℝ) * t)‖ = 1 := by
      unfold phase
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hunit, one_mul]
  let V (k : ℕ) : ℝ :=
    (1 / (fareyPt Q (k + 1) - fareyPt Q k)) * (∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), ‖g t‖ ^ 2) +
      2 * (∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), ‖g t‖ * ‖g' t‖)
  let M (k : ℕ) : ℝ := Real.sqrt (max (V k) 0)
  refine ⟨M, fun k => Real.sqrt_nonneg _, ?_, ?_⟩
  · intro k hk t ht
    obtain ⟨hβ₁_lo, _, hβ₂_lo, _⟩ := fareyPt_bounds hQ hk
    have hlen_pos : 0 < fareyPt Q (k + 1) - fareyPt Q k := by
      have h1 : (0 : ℝ) < 1 / (2 * ((fareyExt Q k).den : ℝ) * (Q : ℝ)) := by
        have := (fareyExt Q k).den_pos
        positivity
      linarith
    have hpt := ftc_pointwise_sq_le hg_deriv hg'c (sub_pos.mp hlen_pos) ht
    have hsq : ‖K t‖ ^ 2 ≤ M k ^ 2 := by
      rw [hK_norm, Real.sq_sqrt (le_max_right _ _)]
      exact hpt.trans (le_max_left _ _)
    have hle : |‖K t‖| ≤ |M k| := sq_le_sq.mp hsq
    have hMk0 : 0 ≤ M k := Real.sqrt_nonneg _
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hMk0] at hle
  · have hVnonneg (k : ℕ) (hk : k < (fareyList Q).length) : 0 ≤ V k := by
      obtain ⟨hβ₁_lo, _, hβ₂_lo, _⟩ := fareyPt_bounds hQ hk
      have hpos : (0 : ℝ) < 1 / (2 * ((fareyExt Q k).den : ℝ) * (Q : ℝ)) := by
        have := (fareyExt Q k).den_pos; positivity
      have hle : fareyPt Q k ≤ fareyPt Q (k + 1) := by linarith
      have h1 : 0 ≤ ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), ‖g t‖ ^ 2 :=
        intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _
      have h2 : 0 ≤ ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), ‖g t‖ * ‖g' t‖ :=
        intervalIntegral.integral_nonneg hle fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      exact add_nonneg (mul_nonneg (div_nonneg zero_le_one (by linarith)) h1)
        (mul_nonneg (by norm_num) h2)
    have hwidth (k : ℕ) (hk : k < (fareyList Q).length) :
        1 / (fareyPt Q (k + 1) - fareyPt Q k) ≤ (Q : ℝ) ^ 2 := by
      obtain ⟨hβ₁_lo, _, hβ₂_lo, _⟩ := fareyPt_bounds hQ hk
      have hden_le : ((fareyExt Q k).den : ℝ) ≤ (Q : ℝ) := by
        have hm : fareyExt Q k ∈ fareyRatSet Q := by
          simp only [fareyExt, hk, dite_true]
          exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk)
        exact_mod_cast (mem_fareyRatSet_iff.mp hm).2.2
      have hden_pos : (0 : ℝ) < (fareyExt Q k).den := by exact_mod_cast (fareyExt Q k).den_pos
      have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
      have hinv : (1 : ℝ) / ((Q : ℝ) ^ 2) ≤ fareyPt Q (k + 1) - fareyPt Q k := by
        have h1 : (1 : ℝ) / ((Q : ℝ) ^ 2) ≤ 1 / (((fareyExt Q k).den : ℝ) * (Q : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
        have h2 : 1 / (((fareyExt Q k).den : ℝ) * (Q : ℝ)) =
            1 / (2 * ((fareyExt Q k).den : ℝ) * (Q : ℝ)) +
            1 / (2 * ((fareyExt Q k).den : ℝ) * (Q : ℝ)) := by ring
        linarith
      exact (div_le_iff₀ (lt_of_lt_of_le (by positivity) hinv)).2
        (by have := mul_le_mul_of_nonneg_left hinv (sq_nonneg (Q : ℝ)); field_simp [hQpos.ne'] at this; linarith)
    have hsum_le : (∑ k ∈ Finset.range (fareyList Q).length, M k ^ 2) ≤
        (Q : ℝ) ^ 2 * (∫ t in (fareyPt Q 0)..(fareyPt Q 0 + 1), ‖g t‖ ^ 2) +
          2 * (∫ t in (fareyPt Q 0)..(fareyPt Q 0 + 1), ‖g t‖ * ‖g' t‖) := by
      have hsp1 := farey_integral_split hQ (F := fun t => ‖g t‖ ^ 2) (hgc.norm.pow 2)
      have hsp2 := farey_integral_split hQ (F := fun t => ‖g t‖ * ‖g' t‖) (hgc.norm.mul hg'c.norm)
      rw [hsp1, hsp2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have hMk : M k ^ 2 = V k := by
        dsimp [M]; rw [Real.sq_sqrt (le_max_right _ _), max_eq_left (hVnonneg k hk')]
      rw [hMk]
      dsimp only [V]
      obtain ⟨hβ₁_lo, _, hβ₂_lo, _⟩ := fareyPt_bounds hQ hk'
      have hpos : (0 : ℝ) < 1 / (2 * ((fareyExt Q k).den : ℝ) * (Q : ℝ)) := by
        have := (fareyExt Q k).den_pos; positivity
      have hint0 : 0 ≤ ∫ t in (fareyPt Q k)..(fareyPt Q (k + 1)), ‖g t‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      exact add_le_add (mul_le_mul_of_nonneg_right (hwidth k hk') hint0) le_rfl
    have hg_per : Function.Periodic g 1 := by
      intro t
      dsimp only [g]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_add, mul_one, phase_add, phase_nat, mul_one]
    have hg'_per : Function.Periodic g' 1 := by
      intro t
      dsimp only [g']
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_add, mul_one, phase_add, phase_nat, mul_one]
    have hshift1 : (∫ t in (fareyPt Q 0)..(fareyPt Q 0 + 1), ‖g t‖ ^ 2) =
        ∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2 := by
      have hp : Function.Periodic (fun t => ‖g t‖ ^ 2) 1 := fun t => by simp [hg_per t]
      simpa using hp.intervalIntegral_add_eq (fareyPt Q 0) 0
    have hshift2 : (∫ t in (fareyPt Q 0)..(fareyPt Q 0 + 1), ‖g t‖ * ‖g' t‖) =
        ∫ t in (0 : ℝ)..1, ‖g t‖ * ‖g' t‖ := by
      have hp : Function.Periodic (fun t => ‖g t‖ * ‖g' t‖) 1 := fun t => by simp [hg_per t, hg'_per t]
      simpa using hp.intervalIntegral_add_eq (fareyPt Q 0) 0
    let b : ℕ → ℂ := fun j => if X - H + j ∈ E then 1 else 0
    let b' : ℕ → ℂ := fun j =>
      if X - H + j ∈ E then ((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I else 0
    have hg_eq_poly (t : ℝ) : g t = poly (H + 1) b t := by
      dsimp only [g, poly, b]
      have h1 : (∑ j ∈ Finset.range (H + 1), (if X - H + j ∈ E then (1 : ℂ) else 0) * phase ((j : ℝ) * t)) =
          ∑ j ∈ (Finset.range (H + 1)).filter (fun j => X - H + j ∈ E), phase ((j : ℝ) * t) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [h1]
      symm
      refine Finset.sum_bij (fun j _ => X - H + j) ?_ ?_ ?_ ?_
      · intro j hj; exact (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; omega
      · intro n hn
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hE hn)
        refine ⟨n - (X - H), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
        rwa [Nat.add_sub_of_le hlo]
      · intro j _; simp only [Nat.add_sub_cancel_left]
    have hg'_eq_poly (t : ℝ) : g' t = poly (H + 1) b' t := by
      dsimp only [g', poly, b']
      have h1 : (∑ j ∈ Finset.range (H + 1),
            (if X - H + j ∈ E then ((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I else 0) *
              phase ((j : ℝ) * t)) =
          ∑ j ∈ (Finset.range (H + 1)).filter (fun j => X - H + j ∈ E),
            (((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I) * phase ((j : ℝ) * t) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [h1]
      symm
      refine Finset.sum_bij (fun j _ => X - H + j) ?_ ?_ ?_ ?_
      · intro j hj; exact (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; omega
      · intro n hn
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hE hn)
        refine ⟨n - (X - H), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
        rwa [Nat.add_sub_of_le hlo]
      · intro j _; simp only [Nat.add_sub_cancel_left]
    have hcard_eq : ((Finset.range (H + 1)).filter (fun j => X - H + j ∈ E)).card = E.card := by
      refine Finset.card_bij (fun j _ => X - H + j) ?_ ?_ ?_
      · intro j hj; exact (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; omega
      · intro n hn
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hE hn)
        refine ⟨n - (X - H), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
        rwa [Nat.add_sub_of_le hlo]
    have hg_L2 : (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2) = (E.card : ℝ) := by
      simp_rw [hg_eq_poly]
      rw [trigPoly_parseval (H + 1) b]
      have : (∑ j ∈ Finset.range (H + 1), ‖b j‖ ^ 2) =
          ∑ j ∈ (Finset.range (H + 1)).filter (fun j => X - H + j ∈ E), (1 : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by dsimp [b]; split_ifs <;> simp
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_eq]
    have hg'_L2 : (∫ t in (0 : ℝ)..1, ‖g' t‖ ^ 2) ≤ (2 * Real.pi * (H : ℝ)) ^ 2 * (E.card : ℝ) := by
      simp_rw [hg'_eq_poly]
      rw [trigPoly_parseval (H + 1) b']
      calc
        (∑ j ∈ Finset.range (H + 1), ‖b' j‖ ^ 2)
            ≤ ∑ j ∈ Finset.range (H + 1),
                if X - H + j ∈ E then (2 * Real.pi * (H : ℝ)) ^ 2 else 0 := by
          refine Finset.sum_le_sum fun j hj => ?_
          dsimp [b']
          split_ifs with hmem
          · have hjH : (j : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
            exact pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left hjH (by positivity)) 2
          · simp
        _ = (2 * Real.pi * (H : ℝ)) ^ 2 * (E.card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_eq, mul_comm]
    have hlam_pos : 0 < 2 * Real.pi * (H : ℝ) := by
      have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
      have := Real.pi_pos
      positivity
    have hcross : 2 * (∫ t in (0 : ℝ)..1, ‖g t‖ * ‖g' t‖) ≤
        4 * Real.pi * (H : ℝ) * (E.card : ℝ) := by
      let lam := 2 * Real.pi * (H : ℝ)
      have hpw (t : ℝ) : 2 * (‖g t‖ * ‖g' t‖) ≤ lam * ‖g t‖ ^ 2 + lam⁻¹ * ‖g' t‖ ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt lam * ‖g t‖ - (Real.sqrt lam)⁻¹ * ‖g' t‖) ^ 2 := sq_nonneg _
        have hs1 : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam_pos.le
        have hs2 : ((Real.sqrt lam)⁻¹) ^ 2 = lam⁻¹ := by rw [inv_pow, hs1]
        have hs3 : Real.sqrt lam * (Real.sqrt lam)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hlam_pos).ne'
        have hexp : (Real.sqrt lam * ‖g t‖ - (Real.sqrt lam)⁻¹ * ‖g' t‖) ^ 2 =
            lam * ‖g t‖ ^ 2 + lam⁻¹ * ‖g' t‖ ^ 2 - 2 * (‖g t‖ * ‖g' t‖) := by
          calc
            (Real.sqrt lam * ‖g t‖ - (Real.sqrt lam)⁻¹ * ‖g' t‖) ^ 2
                = Real.sqrt lam ^ 2 * ‖g t‖ ^ 2 + ((Real.sqrt lam)⁻¹) ^ 2 * ‖g' t‖ ^ 2 -
                    2 * (Real.sqrt lam * (Real.sqrt lam)⁻¹) * (‖g t‖ * ‖g' t‖) := by ring
            _ = lam * ‖g t‖ ^ 2 + lam⁻¹ * ‖g' t‖ ^ 2 - 2 * (‖g t‖ * ‖g' t‖) := by
              rw [hs1, hs2, hs3, mul_one]
        linarith
      have hcl1 : Continuous (fun t => lam * ‖g t‖ ^ 2) := continuous_const.mul (hgc.norm.pow 2)
      have hcl2 : Continuous (fun t => lam⁻¹ * ‖g' t‖ ^ 2) := continuous_const.mul (hg'c.norm.pow 2)
      calc
        2 * (∫ t in (0 : ℝ)..1, ‖g t‖ * ‖g' t‖)
            = ∫ t in (0 : ℝ)..1, 2 * (‖g t‖ * ‖g' t‖) := (intervalIntegral.integral_const_mul 2 _).symm
        _ ≤ ∫ t in (0 : ℝ)..1, (lam * ‖g t‖ ^ 2 + lam⁻¹ * ‖g' t‖ ^ 2) :=
          intervalIntegral.integral_mono_on zero_le_one
            ((continuous_const.mul (hgc.norm.mul hg'c.norm)).intervalIntegrable 0 1)
            ((hcl1.add hcl2).intervalIntegrable 0 1)
            fun t _ => hpw t
        _ = lam * (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2) + lam⁻¹ * (∫ t in (0 : ℝ)..1, ‖g' t‖ ^ 2) := by
          rw [intervalIntegral.integral_add (hcl1.intervalIntegrable 0 1) (hcl2.intervalIntegrable 0 1),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        _ ≤ lam * (E.card : ℝ) + lam⁻¹ * (lam ^ 2 * (E.card : ℝ)) := by
          rw [hg_L2]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hg'_L2 (inv_nonneg.mpr hlam_pos.le))
        _ = 4 * Real.pi * (H : ℝ) * (E.card : ℝ) := by
          dsimp [lam]; field_simp [hlam_pos.ne']; ring
    have hQsqR : (Q : ℝ) ^ 2 ≤ (H : ℝ) := by exact_mod_cast hQsq
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    calc
      (∑ k ∈ Finset.range (fareyList Q).length, M k ^ 2)
          ≤ (Q : ℝ) ^ 2 * (E.card : ℝ) + 4 * Real.pi * (H : ℝ) * (E.card : ℝ) := by
        rw [hshift1, hshift2, hg_L2] at hsum_le
        linarith
      _ ≤ (H : ℝ) * (E.card : ℝ) + 4 * 4 * (H : ℝ) * (E.card : ℝ) := by
        have hE0 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
        have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
        have h1 : (Q : ℝ) ^ 2 * (E.card : ℝ) ≤ (H : ℝ) * (E.card : ℝ) :=
          mul_le_mul_of_nonneg_right hQsqR hE0
        have h2 : 4 * Real.pi * (H : ℝ) * (E.card : ℝ) ≤ 4 * 4 * (H : ℝ) * (E.card : ℝ) := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpi4 (by norm_num : (0 : ℝ) ≤ 4))
            (mul_nonneg hH0 hE0)
          linarith only [this, show 4 * Real.pi * ((H : ℝ) * (E.card : ℝ)) =
            4 * Real.pi * (H : ℝ) * (E.card : ℝ) by ring,
            show 4 * 4 * ((H : ℝ) * (E.card : ℝ)) = 4 * 4 * (H : ℝ) * (E.card : ℝ) by ring]
        linarith
      _ = 17 * (H : ℝ) * (E.card : ℝ) := by ring

/-! ### Subsection 5.5: Fourier orthogonality, vanishing on exceptions, and main-term floor -/

end GoldbachCircleToolkit

end GoldbachCircleToolkitSection
