import GoldbachCircleToolkit.TernaryCubicAnisotropyKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.TernaryCubicAnisotropy

/-- A nonzero first coordinate excludes an integer zero of the cubic. -/
theorem ternaryCubicIntegerDemo (x y z : ℤ) (hx : x ≠ 0) :
    x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 ≠ 0 := by
  intro h
  exact hx ((int_eq_zero_iff x y z).mp h).1

/-- In particular, a polynomial parametrization of the level one is constant. -/
theorem ternaryCubicPolynomialDemo (P Q R : Polynomial ℚ)
    (h : P ^ 3 + 2 * Q ^ 3 + 4 * R ^ 3 = 1) :
    P.natDegree = 0 ∧ Q.natDegree = 0 ∧ R.natDegree = 0 := by
  have h' : P ^ 3 + 2 * Q ^ 3 + 4 * R ^ 3 = Polynomial.C 1 := by simpa using h
  obtain ⟨hp, hq, hr⟩ := polynomial_constant_of_cubic_eq_constant P Q R 1 h'
  constructor
  · rw [hp]
    simp
  constructor
  · rw [hq]
    simp
  · rw [hr]
    simp

end GoldbachCircleToolkitExamples
