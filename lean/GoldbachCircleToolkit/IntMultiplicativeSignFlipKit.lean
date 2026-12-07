/- Copyright (c) 2026 the goldbach-grh-circle-toolkit contributors. Released under Apache-2.0. -/
import Mathlib

/-!
# An exotic multiplicative automorphism of `ℤ`

Write `v₂ n` for the exponent of `2` in `n`. The map

`n ↦ n * (-1) ^ (v₂ n)`

is multiplicative, involutive, and preserves `|·|`, so it is an automorphism of the
multiplicative monoid `ℤ` that is neither the identity nor a global sign change of the whole ring:
it fixes `3` and sends `2 ↦ -2`. In particular, additive properties are *not* preserved:
`signFlip (1 + 1) = -2` while `signFlip 1 + signFlip 1 = 2`.

This records a small but genuine gap in Mathlib, where the automorphism group of the
multiplicative monoid `ℤ` is not described.
-/

namespace GoldbachCircleToolkit.IntMultiplicativeSignFlip

/-- Negate `n` exactly when the exponent of `2` in `n` is odd. -/
noncomputable def signFlip (n : ℤ) : ℤ := n * (-1) ^ n.natAbs.factorization 2

/-- `signFlip` preserves the absolute value. -/
theorem signFlip_abs (n : ℤ) : |signFlip n| = |n| := by
  unfold signFlip
  rw [abs_mul]
  have h : |(-1 : ℤ) ^ n.natAbs.factorization 2| = 1 := by simp
  rw [h, mul_one]

theorem signFlip_one : signFlip 1 = 1 := by
  unfold signFlip
  norm_num

/-- The map is not the identity: it sends `2` to `-2`. -/
theorem signFlip_two : signFlip 2 = -2 := by
  unfold signFlip
  norm_num

/-- `signFlip` is multiplicative. -/
theorem signFlip_mul (a b : ℤ) : signFlip (a * b) = signFlip a * signFlip b := by
  unfold signFlip
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hna : a.natAbs ≠ 0 := by simpa using ha
  have hnb : b.natAbs ≠ 0 := by simpa using hb
  have hmul : (a * b).natAbs = a.natAbs * b.natAbs := Int.natAbs_mul a b
  have hpow : (a * b).natAbs.factorization 2
      = a.natAbs.factorization 2 + b.natAbs.factorization 2 := by
    rw [hmul, Nat.factorization_mul hna hnb]
    simp
  rw [hpow, pow_add]
  ring

/-- `signFlip` does not change the absolute value of the two-adic valuation. -/
theorem signFlip_natAbs (n : ℤ) : (signFlip n).natAbs = n.natAbs := by
  unfold signFlip
  rw [Int.natAbs_mul]
  have h : ((-1 : ℤ) ^ n.natAbs.factorization 2).natAbs = 1 := by
    rw [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow]
  rw [h, mul_one]

/-- `signFlip` is an involution. -/
theorem signFlip_involutive (n : ℤ) : signFlip (signFlip n) = n := by
  have h : (signFlip n).natAbs = n.natAbs := signFlip_natAbs n
  have h2 : (-1 : ℤ) ^ n.natAbs.factorization 2 * (-1) ^ n.natAbs.factorization 2 = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨n.natAbs.factorization 2, by ring⟩
  calc signFlip (signFlip n) = signFlip n * (-1) ^ (signFlip n).natAbs.factorization 2 := rfl
    _ = signFlip n * (-1) ^ n.natAbs.factorization 2 := by rw [h]
    _ = n * (-1) ^ n.natAbs.factorization 2 * (-1) ^ n.natAbs.factorization 2 := rfl
    _ = n * ((-1) ^ n.natAbs.factorization 2 * (-1) ^ n.natAbs.factorization 2) := by ring
    _ = n * 1 := by rw [h2]
    _ = n := by rw [mul_one]

/-- The exotic multiplicative automorphism of `ℤ`. -/
noncomputable def signFlipEquiv : ℤ ≃* ℤ where
  toFun := signFlip
  invFun := signFlip
  left_inv := signFlip_involutive
  right_inv := signFlip_involutive
  map_mul' := signFlip_mul

theorem signFlipEquiv_apply (n : ℤ) : signFlipEquiv n = signFlip n := rfl

theorem signFlipEquiv_symm_apply (n : ℤ) : signFlipEquiv.symm n = signFlip n := rfl

/-- The automorphism is not the identity, and it is not additive. -/
theorem signFlip_not_identity_and_not_additive :
    signFlip 2 ≠ 2 ∧ signFlip (1 + 1) ≠ signFlip 1 + signFlip 1 := by
  constructor
  · rw [signFlip_two]; norm_num
  · have h11 : (1 : ℤ) + 1 = 2 := rfl
    rw [h11, signFlip_two, signFlip_one]; norm_num

end GoldbachCircleToolkit.IntMultiplicativeSignFlip