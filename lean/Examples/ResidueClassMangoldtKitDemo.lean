import GoldbachCircleToolkit.ResidueClassMangoldtKit

/-! Taking the unique residue class modulo one recovers the unrestricted sum. -/

namespace GoldbachCircleToolkitExamples

open Finset Real GoldbachCircleToolkit.ResidueClassMangoldt

/-- Group the ordinary Chebyshev psi function by prime-power exponent. -/
theorem psi_eq_sum_prime_powers_mod_one {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x =
      ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊,
        ∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime, log p := by
  simpa [Chebyshev.psi, Nat.modEq_one] using
    sum_vonMangoldt_modEq_eq_sum_prime_powers 1 0 hx

end GoldbachCircleToolkitExamples
