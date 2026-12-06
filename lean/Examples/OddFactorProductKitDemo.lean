import GoldbachCircleToolkit.OddFactorProductKit

namespace GoldbachCircleToolkitExamples.OddFactorProduct
open GoldbachCircleToolkit.OddFactorProduct Finset

-- The empty product attains the constant term of the bound.
theorem emptyProductDemo : (∏ p ∈ (∅ : Finset ℕ), (1 + 1 / ((p : ℝ) - 2))) ^ 2 = 1 := by simp

-- The odd elements need not be primes or coprime (3 divides 9).
theorem nonCoprimeProductDemo : (∏ p ∈ ({3, 9} : Finset ℕ), (1 + 1 / ((p : ℝ) - 2))) ^ 2 ≤ 9 := by
  have h := product_sq_le_four_card_add_one ({3, 9} : Finset ℕ) (by
    intro p hp; simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide)
  rw [show (({3, 9} : Finset ℕ).card : ℝ) = 2 by norm_num] at h
  linarith only [h]

-- The logarithmic envelope includes the boundary N = 1.
theorem correctionAtOneDemo : (oddPrimeCorrection 1) ^ 2 ≤ 1 := by
  simpa using odd_prime_divisor_product_sq_le (N := 1) (by decide)

end GoldbachCircleToolkitExamples.OddFactorProduct
