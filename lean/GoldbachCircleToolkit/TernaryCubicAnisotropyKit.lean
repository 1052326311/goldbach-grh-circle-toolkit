/-
Copyright (c) 2026 hongwei-2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongwei-2026
-/
import Mathlib

/-!
# The diagonal cubic with coefficients one, two, and four

An elementary infinite descent proves that the integer equation
`x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 = 0` has only the zero solution.
Clearing denominators gives the rational version. Comparing highest
coefficients then excludes nonconstant rational polynomial curves on any
constant level of this cubic.
-/

namespace GoldbachCircleToolkit.TernaryCubicAnisotropy

/-- Any integer zero has even first coordinate. -/
theorem two_dvd_first {x y z : ℤ} (h : x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 = 0) :
    (2 : ℤ) ∣ x := by
  have hx : (2 : ℤ) ∣ x ^ 3 := ⟨-(y ^ 3 + 2 * z ^ 3), by linarith⟩
  exact (by norm_num : Prime (2 : ℤ)).dvd_of_dvd_pow hx

/-- Dividing the even first coordinate by two rotates the same equation. -/
theorem rotate_descent {a y z : ℤ}
    (h : (2 * a) ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 = 0) :
    y ^ 3 + 2 * z ^ 3 + 4 * a ^ 3 = 0 := by
  nlinarith [h]

/-- The diagonal cubic has no nonzero integer zero. -/
theorem int_eq_zero_iff (x y z : ℤ) :
    x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  constructor
  · have H : ∀ n : ℕ, ∀ x y z : ℤ,
        x.natAbs + y.natAbs + z.natAbs = n →
        x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro x y z hn heq
        by_cases hn0 : n = 0
        · exact ⟨Int.natAbs_eq_zero.mp (by omega),
            Int.natAbs_eq_zero.mp (by omega), Int.natAbs_eq_zero.mp (by omega)⟩
        · obtain ⟨a, rfl⟩ := two_dvd_first heq
          have h1 := rotate_descent heq
          obtain ⟨b, rfl⟩ := two_dvd_first h1
          have h2 := rotate_descent h1
          obtain ⟨c, rfl⟩ := two_dvd_first h2
          have habc : a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 = 0 := by nlinarith [heq]
          have hsmall : a.natAbs + b.natAbs + c.natAbs < n := by
            simp only [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl] at hn
            omega
          obtain ⟨ha, hb, hc⟩ := ih _ hsmall a b c rfl habc
          simp [ha, hb, hc]
    exact H _ x y z rfl
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- Clearing denominators transfers anisotropy from integers to rationals. -/
theorem rat_eq_zero_iff (x y z : ℚ) :
    x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  constructor
  · intro h
    let d : ℚ := (x.den : ℚ) * y.den * z.den
    let a : ℤ := x.num * y.den * z.den
    let b : ℤ := y.num * x.den * z.den
    let c : ℤ := z.num * x.den * y.den
    have hd : d ≠ 0 := by
      dsimp [d]
      exact mul_ne_zero (mul_ne_zero (by exact_mod_cast x.den_ne_zero)
        (by exact_mod_cast y.den_ne_zero)) (by exact_mod_cast z.den_ne_zero)
    have scale (u v w : ℚ) :
        ((u.num * (v.den : ℤ) * w.den : ℤ) : ℚ) =
          u * ((u.den : ℚ) * v.den * w.den) := by
      push_cast
      rw [← Rat.mul_den_eq_num u]
      ring
    have ha : (a : ℚ) = d * x := by dsimp [a, d]; rw [scale]; ring
    have hb : (b : ℚ) = d * y := by dsimp [b, d]; rw [scale]; ring
    have hc : (c : ℚ) = d * z := by dsimp [c, d]; rw [scale]; ring
    have hscaled : (a : ℚ) ^ 3 + 2 * (b : ℚ) ^ 3 + 4 * (c : ℚ) ^ 3 = 0 := by
      rw [ha, hb, hc]
      calc
        _ = d ^ 3 * (x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3) := by ring
        _ = 0 := by rw [h, mul_zero]
    have hint : a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 = 0 := by exact_mod_cast hscaled
    obtain ⟨ha0, hb0, hc0⟩ := (int_eq_zero_iff a b c).mp hint
    have hdx : d * x = 0 := by rw [← ha, ha0]; norm_num
    have hdy : d * y = 0 := by rw [← hb, hb0]; norm_num
    have hdz : d * z = 0 := by rw [← hc, hc0]; norm_num
    exact ⟨(mul_eq_zero.mp hdx).resolve_left hd,
      (mul_eq_zero.mp hdy).resolve_left hd, (mul_eq_zero.mp hdz).resolve_left hd⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- No nonconstant rational polynomial curve lies on a constant level of the cubic. -/
theorem polynomial_constant_of_cubic_eq_constant (P Q R : Polynomial ℚ) (c : ℚ)
    (h : P ^ 3 + 2 * Q ^ 3 + 4 * R ^ 3 = Polynomial.C c) :
    P = Polynomial.C (P.coeff 0) ∧ Q = Polynomial.C (Q.coeff 0) ∧
      R = Polynomial.C (R.coeff 0) := by
  let n := max P.natDegree (max Q.natDegree R.natDegree)
  have hP : P.natDegree ≤ n := le_max_left _ _
  have hQ : Q.natDegree ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hR : R.natDegree ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hn : n = 0 := by
    by_contra hn
    have hidx : 3 * n ≠ 0 := Nat.mul_ne_zero (by decide) hn
    have hcoef := congrArg (fun f : Polynomial ℚ => f.coeff (3 * n)) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
      Polynomial.coeff_pow_of_natDegree_le hP, Polynomial.coeff_pow_of_natDegree_le hQ,
      Polynomial.coeff_pow_of_natDegree_le hR, Polynomial.coeff_C, hidx, ite_false] at hcoef
    obtain ⟨hp, hq, hr⟩ := (rat_eq_zero_iff (P.coeff n) (Q.coeff n) (R.coeff n)).mp hcoef
    have smaller (S : Polynomial ℚ) (hle : S.natDegree ≤ n) (hz : S.coeff n = 0) :
        S.natDegree < n := by
      apply lt_of_le_of_ne hle
      intro heq
      have hS : S = 0 := by
        apply Polynomial.leadingCoeff_eq_zero.mp
        simpa only [← heq, Polynomial.coeff_natDegree] using hz
      have : n = 0 := by simpa [hS] using heq.symm
      exact hn this
    have hp' := smaller P hP hp
    have hq' := smaller Q hQ hq
    have hr' := smaller R hR hr
    dsimp [n] at hp' hq' hr'
    omega
  exact ⟨Polynomial.eq_C_of_natDegree_le_zero (hn ▸ hP),
    Polynomial.eq_C_of_natDegree_le_zero (hn ▸ hQ),
    Polynomial.eq_C_of_natDegree_le_zero (hn ▸ hR)⟩

end GoldbachCircleToolkit.TernaryCubicAnisotropy
