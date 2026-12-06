import GoldbachCircleToolkit.FinitePhaseEnvelopeKit

namespace GoldbachCircleToolkit.FinitePhaseEnvelope

/-- End-to-end use of the public finite-model cap at an arbitrary phase. -/
theorem finitePhaseEnvelopeDemo (L : ℝ) : gain data L ≤ 7.456 :=
  finite_gain_cap L

end GoldbachCircleToolkit.FinitePhaseEnvelope
