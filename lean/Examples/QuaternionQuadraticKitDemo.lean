import GoldbachCircleToolkit.QuaternionQuadraticKit

namespace GoldbachCircleToolkitExamples

/-- Concrete components of `q * (1 - q)` at `q = 1 + 2i + 3j + 4k`. -/
theorem quaternionQuadraticDemo :
    ((⟨1, 2, 3, 4⟩ : Quaternion ℝ) * (1 - ⟨1, 2, 3, 4⟩)).re = 29 ∧
      ((⟨1, 2, 3, 4⟩ : Quaternion ℝ) * (1 - ⟨1, 2, 3, 4⟩)).imI = -2 := by
  constructor
  · rw [GoldbachCircleToolkit.QuaternionQuadratic.re_mul_one_sub]; norm_num
  · rw [GoldbachCircleToolkit.QuaternionQuadratic.imI_mul_one_sub]; norm_num

/-- A vanishing imaginary part of `q * (1 - q)` forces the corresponding imaginary part
of `q` to vanish, provided `q.re ≠ 1/2`. -/
theorem quaternionQuadraticRealDemo (q : Quaternion ℝ) (hre : q.re ≠ 1 / 2)
    (h : (q * (1 - q)).imI = 0) : q.imI = 0 :=
  GoldbachCircleToolkit.QuaternionQuadratic.imI_eq_zero_of_imI_mul_one_sub_eq_zero hre h

/-- Concrete parabola instance: `a = 4/5` solves `a * (1 - a) = 4/25` inside `(3/5, 1)`. -/
theorem parabolaDemo : ∃ a : ℝ, 3 / 5 < a ∧ a < 1 ∧ a * (1 - a) = 4 / 25 :=
  GoldbachCircleToolkit.QuaternionQuadratic.exists_mul_one_sub_eq
    (by norm_num) (by norm_num) (by norm_num)

/-- The monotonicity half of the parabola analysis at `c = 3/5`, `a = 4/5`. -/
theorem parabolaMonoDemo : (4 / 5 : ℝ) * (1 - 4 / 5) < (3 / 5) * (1 - 3 / 5) :=
  GoldbachCircleToolkit.QuaternionQuadratic.mul_one_sub_lt_mul_one_sub
    (by norm_num) (by norm_num)

end GoldbachCircleToolkitExamples
