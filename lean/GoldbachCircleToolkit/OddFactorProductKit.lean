/-
Copyright (c) 2026 hoot22. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

A cardinality envelope for finite products of (p-1)/(p-2) on odd integers,
and its logarithmic specialization to the odd prime divisors of N.
-/
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace GoldbachCircleToolkit.OddFactorProduct
open Finset
noncomputable section

/-- Product of the local correction factors at the odd prime divisors of `N`. -/
def oddPrimeCorrection (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (2 < ·), (1 + 1 / ((p : ℝ) - 2))

/-- Bounding by cardinality alone requires neither primality nor pairwise coprimality. -/
theorem product_sq_le_four_card_add_one (s : Finset ℕ) (hs : ∀ p ∈ s, Odd p ∧ 3 ≤ p) :
    (∏ p ∈ s, (1 + 1 / ((p : ℝ) - 2))) ^ 2 ≤ 4 * (s.card : ℝ) + 1 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have ha' := hs a (mem_insert_self ..)
    have hs' (p) (hp : p ∈ s) := hs p (mem_insert_of_mem hp)
    have ih' := ih hs'
    have han : a ∉ s := fun h => (lt_irrefl a) (ha a h)
    -- There are at most (a-3)/2 odd integers in [3,a).
    have hcard : s.card ≤ (a-3)/2 := by
      have hle : s.card ≤ (range ((a-3)/2)).card := by
        apply card_le_card_of_injOn (fun p : ℕ => (p-3)/2)
        · intro p hp; have hh := ha p hp; obtain ⟨⟨j,hj⟩,h3⟩ := hs' p hp
          obtain ⟨k,hk⟩ := ha'.1; apply mem_range.mpr; change (p-3)/2 < (a-3)/2; omega
        · intro p hp q hq he; obtain ⟨⟨j,hj⟩,hj'⟩ := hs' p hp; obtain ⟨⟨k,hk⟩,hk'⟩ := hs' q hq
          change (p-3)/2 = (q-3)/2 at he; omega
      simpa using hle
    have hk : 2*(s.card:ℝ)+3 ≤ a := by exact_mod_cast (show 2*s.card+3 ≤ a by omega)
    have hd : 0 < (a:ℝ)-2 := by linarith [show (0:ℝ) ≤ s.card by positivity]
    have hcomp : (1+1/((a:ℝ)-2))^2 ≤ (1+1/(2*(s.card:ℝ)+1))^2 := by
      apply pow_le_pow_left₀ (by positivity) _ 2
      linarith [one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2*(s.card:ℝ)+1) (show 2*(s.card:ℝ)+1 ≤ (a:ℝ)-2 by linarith)]
    rw [prod_insert han, mul_pow, card_insert_of_notMem han, Nat.cast_add_one]
    calc
      _ ≤ (1+1/(2*(s.card:ℝ)+1))^2*(4*s.card+1) := mul_le_mul hcomp ih' (sq_nonneg _) (by positivity)
      _ ≤ _ := by field_simp; nlinarith [show (0:ℝ) ≤ s.card by positivity]

/-- Logarithmic envelope, using `2 ^ N.primeFactors.card ≤ N`. -/
theorem odd_prime_divisor_product_sq_le {N : ℕ} (hN : 1 ≤ N) :
    (oddPrimeCorrection N) ^ 2 ≤ 4 / Real.log 2 * Real.log N + 1 := by
  let s := N.primeFactors.filter (2 < ·)
  have h := product_sq_le_four_card_add_one s (fun p hp => by
    obtain ⟨hpp,h2⟩ := mem_filter.mp hp
    exact ⟨(Nat.prime_of_mem_primeFactors hpp).odd_of_ne_two (by omega),h2⟩)
  have hp : 2^N.primeFactors.card ≤ N := calc
    _ = ∏ _p ∈ N.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ N.primeFactors, p := Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  have hpp : (2:ℝ)^N.primeFactors.card ≤ N := by exact_mod_cast hp
  have hh := Real.log_le_log (by positivity) hpp
  rw [Real.log_pow] at hh
  have hc : (s.card:ℝ) ≤ N.primeFactors.card := by exact_mod_cast (card_le_card (filter_subset _ _) : s.card ≤ _)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change (∏ p ∈ s, (1+1/((p:ℝ)-2)))^2 ≤ _
  apply h.trans; rw [div_mul_eq_mul_div]; apply add_le_add_left
  apply (le_div_iff₀ hl).mpr
  nlinarith [mul_le_mul_of_nonneg_right hc hl.le]

end
end GoldbachCircleToolkit.OddFactorProduct
