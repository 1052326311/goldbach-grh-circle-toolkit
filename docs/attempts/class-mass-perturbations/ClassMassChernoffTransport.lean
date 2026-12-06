import ClassMassConditional
import ClassMassRealChernoff
import ClassMassRealification
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Transfer the real matrix Chernoff estimate to complex Euclidean operators.
Realification preserves the norm of the sum and the norm of its expectation.
The real dimension is twice the original complex dimension. The real tail
estimate applies Tropp's matrix Chernoff inequality as formalized in PaperLib. -/

open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator

namespace ClassMassChernoffTransport

theorem matrixChernoffUpper_factor_two : ClassMassConditional.MatrixChernoffUpperFactor 2 := by
  classical
  intro Ω ι J _ P _ _ _ X hMeas hInd hOrder m A hm hmA hMean
  let R := ClassMassRealification.realify ι
  let Y (j : J) (ω : Ω) := R (X j ω)
  have hYMeas (j : J) : Measurable (Y j) := R.continuous.measurable.comp (hMeas j)
  have hYInd : ProbabilityTheory.iIndepFun Y P :=
    hInd.comp (fun _ => R) (fun _ => R.continuous.measurable)
  have hYPSD (j : J) : ∀ᵐ ω ∂P, (Y j ω).PosSemidef := by
    filter_upwards [hOrder j] with ω hω
    exact ClassMassRealification.posSemidef_realify ι (X j ω)
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hω.1)
  have hXBound (j : J) : ∀ᵐ ω ∂P, ‖X j ω‖ ≤ 1 := by
    filter_upwards [hOrder j] with ω hω
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg (X j ω) hω.1).mpr hω.2
  have hYBound (j : J) : ∀ᵐ ω ∂P, ‖Y j ω‖ ≤ 1 := by
    filter_upwards [hXBound j] with ω hω
    change ‖ClassMassRealification.realify ι (X j ω)‖ ≤ 1
    rwa [ClassMassRealification.norm_realify]
  have hXInt (j : J) : Integrable (X j) P :=
    Integrable.of_bound (hMeas j).aestronglyMeasurable 1 (hXBound j)
  let _ : CompleteSpace (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    ContinuousLinearMap.instCompleteSpace
  have hYMean : ‖∑ j, ∫ ω, Y j ω ∂P‖ ≤ m := by
    calc
      ‖∑ j, ∫ ω, Y j ω ∂P‖ = ‖R (∑ j, ∫ ω, X j ω ∂P)‖ := by
        rw [map_sum]
        congr 1
        exact Finset.sum_congr rfl (fun j _ => R.integral_comp_comm (hXInt j))
      _ = ‖∑ j, ∫ ω, X j ω ∂P‖ := ClassMassRealification.norm_realify ι _
      _ ≤ m := hMean
  have hNormSum (ω : Ω) : ‖∑ j, Y j ω‖ = ‖∑ j, X j ω‖ := by
    change ‖∑ j, R (X j ω)‖ = _
    rw [← map_sum]
    exact ClassMassRealification.norm_realify ι _
  have hTail := ClassMassRealChernoff.measureReal_norm_finsetSum_ge_le P Finset.univ
    Y hYInd (fun j => (hYMeas j).aemeasurable) (fun j _ => hYPSD j) (fun j _ => hYBound j)
    hYMean hm hmA
  simpa only [hNormSum, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] using hTail

end ClassMassChernoffTransport
