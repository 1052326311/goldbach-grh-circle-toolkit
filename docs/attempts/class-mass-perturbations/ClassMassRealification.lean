import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Realification of complex Euclidean operators, with the real matrix given the
Euclidean operator norm. -/

open scoped Matrix.Norms.L2Operator

namespace ClassMassRealification

noncomputable section

variable (ι : Type*) [Fintype ι]

local notation "E" => EuclideanSpace ℂ ι
local notation "I" => Fin (2 * Fintype.card ι)

/-- The real dimension of the complex Euclidean space. -/
theorem finrank_real_euclideanSpace : Module.finrank ℝ E = 2 * Fintype.card ι := by
  rw [finrank_real_of_complex, finrank_euclideanSpace]

local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

private def realBasis : OrthonormalBasis I ℝ E :=
  (stdOrthonormalBasis ℝ E).reindex (finCongr (finrank_real_euclideanSpace ι))

private def realifyLinear : (E →L[ℂ] E) →ₗ[ℝ] Matrix I I ℝ where
  toFun T := LinearMap.toMatrixOrthonormal (realBasis ι) (T.restrictScalars ℝ).toLinearMap
  map_add' T S := by
    rw [← map_add]
    rfl
  map_smul' c T := by
    rw [RingHom.id_apply, ← map_smul]
    rfl

private theorem toEuclideanCLM_realifyLinear (T : E →L[ℂ] E) :
    Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (realifyLinear ι T) =
      ((realBasis ι).repr : E →L[ℝ] EuclideanSpace ℝ I).comp
        ((T.restrictScalars ℝ).comp
          ((realBasis ι).repr.symm : EuclideanSpace ℝ I →L[ℝ] E)) := by
  apply ContinuousLinearMap.coe_injective
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  ext x i
  let b := realBasis ι
  have hrepr : (⇑(b.toBasis.repr (b.repr.symm x)) : I → ℝ) = x.ofLp := by
    ext j
    simp
  have h := (T.restrictScalars ℝ).toLinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis
    (b.repr.symm x)
  rw [hrepr] at h
  have hi := congrFun h i
  simpa [realifyLinear, LinearMap.toMatrixOrthonormal, b] using hi

private theorem norm_realifyLinear (T : E →L[ℂ] E) :
    ‖realifyLinear ι T‖ = ‖T‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, toEuclideanCLM_realifyLinear]
  rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp]
  exact (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv
    (T.restrictScalars ℝ) (realBasis ι).repr.symm).trans
      (ContinuousLinearMap.norm_restrictScalars T)

/-- Regard a complex-linear operator as real-linear and express it in a real
orthonormal basis. The resulting map on operators is real-linear and isometric. -/
def realify : (E →L[ℂ] E) →L[ℝ] Matrix I I ℝ :=
  (⟨realifyLinear ι, norm_realifyLinear ι⟩ : (E →L[ℂ] E) →ₗᵢ[ℝ] Matrix I I ℝ)
    |>.toContinuousLinearMap

@[simp] theorem norm_realify (T : E →L[ℂ] E) : ‖realify ι T‖ = ‖T‖ :=
  norm_realifyLinear ι T

@[simp] theorem realify_one : realify ι (1 : E →L[ℂ] E) = 1 := by
  change LinearMap.toMatrixOrthonormal (realBasis ι)
    ((1 : E →L[ℂ] E).restrictScalars ℝ).toLinearMap = 1
  exact map_one _

/-- Realification preserves positivity of operators. -/
theorem posSemidef_realify (T : E →L[ℂ] E) (hT : T.toLinearMap.IsPositive) :
    (realify ι T).PosSemidef := by
  change ((T.restrictScalars ℝ).toLinearMap.toMatrix
    (realBasis ι).toBasis (realBasis ι).toBasis).PosSemidef
  apply (LinearMap.posSemidef_toMatrix_iff (realBasis ι)).mpr
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · change RCLike.re (inner ℂ (T x) y) = RCLike.re (inner ℂ x (T y))
    exact congrArg RCLike.re (hT.isSymmetric x y)
  · exact hT.re_inner_nonneg_left x

end

end ClassMassRealification
