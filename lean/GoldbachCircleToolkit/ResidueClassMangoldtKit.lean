import Mathlib.NumberTheory.Chebyshev

/-! # The von Mangoldt sum in a residue class

Group the terms by prime-power exponent. At exponent `k`, the admissible primes
are exactly those whose `k`th power belongs to the given residue class.
-/

namespace GoldbachCircleToolkit.ResidueClassMangoldt

open ArithmeticFunction Finset

/-- Expand a von Mangoldt sum over one residue class into sums of logarithms of primes. -/
theorem sum_vonMangoldt_modEq_eq_sum_prime_powers (q a : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊ with n ≡ a [MOD q], vonMangoldt n) =
      ∑ k ∈ Icc 1 ⌊Real.log x / Real.log 2⌋₊,
        ∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime ∧ p ^ k ≡ a [MOD q], Real.log p := by
  let weight (n : ℕ) : ℝ := if n ≡ a [MOD q] then vonMangoldt n else 0
  calc
    _ = ∑ n ∈ Ioc 0 ⌊x⌋₊ with IsPrimePow n, weight n := by
      simp only [sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases h : IsPrimePow n
      · simp [h, weight]
      · simp [h, vonMangoldt_eq_zero_iff.mpr h]
    _ = _ := by
      rw [Chebyshev.sum_PrimePow_eq_sum_sum weight hx]
      apply sum_congr rfl
      intro k hk
      have hk' : k ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hk).1
      simp only [sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases hp : p.Prime
      · simp [hp, weight, vonMangoldt_apply_pow hk', vonMangoldt_apply_prime hp]
      · simp [hp]

end GoldbachCircleToolkit.ResidueClassMangoldt
