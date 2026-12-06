import GoldbachCircleToolkit.BinaryBridgeAndRecentGoldbachKit

namespace GoldbachCircleToolkit.RecentGoldbach

/-- End-to-end demo of the Pintz-Althofer conditional exceptional-set exponent bound. -/
theorem pintzAlthoferExpFiveEighthsDemo : pintzAlthoferExp (5 / 8) < 7 / 12 :=
  pintzAlthoferExp_lt_seven_twelfths (by norm_num) (by norm_num)

/-- End-to-end demo of the Luo-Song binary bridge endpoint `H_18`. -/
theorem linnikH18EndpointDemo
    (hG : ∀ m : ℕ, 4 ≤ m → m ≤ 4000000000000000000 → Even m →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m) :
    ExactPowTwoRep 18 1208925207928610747318272 :=
  (linnik_eighteen_powers_endpoint_H18 hG).1 1208925207928610747318272
    (by norm_num) le_rfl ⟨604462603964305373659136, by norm_num⟩

/-- End-to-end demo of the compactly supported sine-squared weight symmetry. -/
theorem sinSqWeightSymmDemo (x : ℝ) : sinSqWeight 100 (100 - x) = sinSqWeight 100 x :=
  sinSqWeight_symm (by norm_num) x

end GoldbachCircleToolkit.RecentGoldbach
