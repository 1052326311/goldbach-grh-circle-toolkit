import PaperLib.Probability.Concentration.MatrixChernoff

/-!
The matrix Chernoff upper tail in operator-norm form for real PSD matrices.

The concentration inequality is due to [Joel A. Tropp, *User-friendly tail bounds for sums of
random matrices*, Theorem 1.1](https://arxiv.org/abs/1004.4389). This module adapts the imported
PaperLib proof `Matrix.matrix_chernoff_lambdaMax_ge` to unit-bounded summands, the PSD
operator-norm tail event, and the simpler real-power bound. The PaperLib dependency is pinned
to `google-deepmind/formal-papers` commit `91adefe6461210c45db016e24d90cbff62062886`.
[PaperLib source](https://raw.githubusercontent.com/google-deepmind/formal-papers/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Probability/Concentration/MatrixChernoff.lean)
-/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix.Norms.L2Operator

namespace ClassMassRealChernoff

private theorem lambdaMax_le_norm {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℝ) : M.lambdaMax ≤ ‖M‖ := by
  classical
  by_cases hM : M.IsHermitian
  · rw [(Matrix.isHermitian_iff_isSymm.mp hM).l2_opNorm_eq_max_lambdaMax]
    exact le_max_left _ _
  · rw [Matrix.lambdaMax_of_not_isHermitian hM]
    exact norm_nonneg _

/-- The Euclidean operator-norm upper tail for a finite sum of independent real PSD matrices
with individual norms at most one almost surely and norm of the sum of means at most `m`. -/
theorem measureReal_norm_finsetSum_ge_le
    {d J Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Finset J) (X : J → Ω → Matrix d d ℝ)
    (hInd : iIndepFun X P) (hMeas : ∀ j, AEMeasurable (X j) P)
    (hPSD : ∀ j ∈ S, ∀ᵐ ω ∂P, (X j ω).PosSemidef)
    (hBound : ∀ j ∈ S, ∀ᵐ ω ∂P, ‖X j ω‖ ≤ 1)
    {m A : ℝ} (hMean : ‖∑ j ∈ S, ∫ ω, X j ω ∂P‖ ≤ m)
    (hm : 0 < m) (hmA : m ≤ A) :
    P.real {ω | A ≤ ‖∑ j ∈ S, X j ω‖} ≤
      (Fintype.card d : ℝ) * (Real.exp 1 * m / A) ^ A := by
  classical
  have hA : 0 < A := hm.trans_le hmA
  cases isEmpty_or_nonempty d with
  | inl hd =>
    let : IsEmpty d := hd
    have hZero (ω : Ω) : (∑ j ∈ S, X j ω) = 0 := Subsingleton.elim _ _
    simp [hZero, not_le.mpr hA]
  | inr hd =>
    let : Nonempty d := hd
    let δ : ℝ := A / m - 1
    have hδ : 0 ≤ δ := sub_nonneg.mpr ((le_div_iff₀ hm).mpr (by simpa using hmA))
    have hOneAdd : 1 + δ = A / m := by dsimp [δ]; ring
    have hThreshold : (1 + δ) * m = A := by
      rw [hOneAdd, div_mul_cancel₀ _ hm.ne']
    have hEvent : {ω | A ≤ ‖∑ j ∈ S, X j ω‖} =ᵐ[P]
        {ω | A ≤ (∑ j ∈ S, X j ω).lambdaMax} := by
      filter_upwards [(ae_ball_iff S.countable_toSet).mpr hPSD] with ω hω
      have hSum : (∑ j ∈ S, X j ω).PosSemidef := Matrix.posSemidef_sum S hω
      simp only [hSum.lambdaMax_eq_norm]
    have hChernoff := Matrix.matrix_chernoff_lambdaMax_ge hInd hMeas hPSD
      (R := 1) zero_lt_one hBound ((lambdaMax_le_norm _).trans hMean) hδ
    rw [hThreshold, div_one] at hChernoff
    have hRate : -m * Matrix.chernoffUpperRate δ ≤ Real.log (Real.exp 1 * m / A) * A := by
      rw [Matrix.chernoffUpperRate_def, hOneAdd, Real.log_div hA.ne' hm.ne',
        Real.log_div (mul_pos (Real.exp_pos _) hm).ne' hA.ne',
        Real.log_mul (Real.exp_pos _).ne' hm.ne', Real.log_exp]
      have hDiv : A / m * m = A := div_mul_cancel₀ _ hm.ne'
      calc
        -m * (A / m * (Real.log A - Real.log m) - δ) =
            A * (1 + Real.log m - Real.log A) - m := by
          dsimp [δ]
          calc
            _ = (A / m * m) * (1 + Real.log m - Real.log A) - m := by ring
            _ = _ := by rw [hDiv]
        _ ≤ _ := by linarith
    rw [measureReal_congr hEvent, Real.rpow_def_of_pos (div_pos (mul_pos (Real.exp_pos _) hm) hA)]
    exact hChernoff.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hRate) (Nat.cast_nonneg _))

end ClassMassRealChernoff
