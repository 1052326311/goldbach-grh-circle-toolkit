import GoldbachCircleToolkit.ExplicitApThetaTailBudgetKit

namespace GoldbachCircleToolkitExamples

/-- End-to-end scalar budget for all admissible x and q. -/
theorem explicitApThetaTailBudgetDemo {x q : ℝ}
    (hx : 200000000000000 ≤ x) (hq : 1 ≤ q) (hq105 : q ≤ 105) :
    Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
      Real.log q * Real.log x / (2 * Real.pi) + (3 / 4 : ℝ) * Real.log x +
      (1 / 2 : ℝ) * Real.log q) +
      2 * (Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x) ≤
      x / (3360 * Real.log x) := by
  exact GoldbachCircleToolkit.ExplicitApThetaTailBudgetKit.tail_budget hx hq hq105

/-- Transfer supplied psi and correction bounds into the reserved theta budget. -/
theorem explicitApThetaTransferDemo {psi theta mu x q : ℝ}
    (hx : 200000000000000 ≤ x) (hq : 1 ≤ q) (hq105 : q ≤ 105)
    (hpsi : |psi - mu| ≤ Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
      Real.log q * Real.log x / (2 * Real.pi) + (3 / 4 : ℝ) * Real.log x +
      (1 / 2 : ℝ) * Real.log q))
    (hcorrection : |theta - psi| ≤
      Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x) :
    |theta - mu| ≤ x / (3360 * Real.log x) -
      (Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x) := by
  exact GoldbachCircleToolkit.ExplicitApThetaTailBudgetKit.theta_error_of_bounds hx hq hq105 hpsi hcorrection

end GoldbachCircleToolkitExamples
