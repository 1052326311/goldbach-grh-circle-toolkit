import GoldbachCircleToolkit.IntMultiplicativeSignFlipKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.IntMultiplicativeSignFlip

/-- `2` is sent to `-2`, so the automorphism is not the identity. -/
theorem intSignFlipDemo_two : signFlip 2 = -2 := signFlip_two

/-- Multiplicativity computes the value at `4 = 2 * 2`. -/
theorem intSignFlipDemo_four : signFlip 4 = 4 := by
  have h : (4 : ℤ) = 2 * 2 := by norm_num
  rw [h, signFlip_mul, signFlip_two]
  norm_num

/-- The automorphism is an involution. -/
theorem intSignFlipDemo_involutive (n : ℤ) : signFlip (signFlip n) = n :=
  signFlip_involutive n

/-- The packaged `MulEquiv` behaves as expected on a concrete value. -/
theorem intSignFlipDemo_equiv : signFlipEquiv.symm (signFlipEquiv 5) = 5 := by
  rw [signFlipEquiv_symm_apply, signFlipEquiv_apply, signFlip_involutive]

end GoldbachCircleToolkitExamples