import ClassMassRandomSigns
import ClassMassFourierPlanting
import GoldbachCircleToolkit.ContinuousParsevalTrigKit
import Mathlib.Probability.Distributions.Bernoulli

/-! Independent gate centers and fair signs for the Fourier planting experiment. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace ClassMassExperiment

open GoldbachCircleToolkit.ContinuousParseval

noncomputable section

/-- Uniform probability law on a positive-measure gate in a real fundamental interval. -/
def gateLaw (G : Set ℝ) : Measure ℝ := (volume G)⁻¹ • volume.restrict G

theorem isProbabilityMeasure_gateLaw {G : Set ℝ} (hG₀ : volume G ≠ 0)
    (hG₁ : volume G ≠ ∞) : IsProbabilityMeasure (gateLaw G) := by
  constructor
  simp [gateLaw, ENNReal.inv_mul_cancel hG₀ hG₁]

variable (J : Type*) [Fintype J]

/-- Independent copies of the gate law, one per center. -/
def centerLaw (G : Set ℝ) : Measure (J → ℝ) := Measure.pi (fun _ : J ↦ gateLaw G)

theorem isProbabilityMeasure_centerLaw {G : Set ℝ} (hG₀ : volume G ≠ 0)
    (hG₁ : volume G ≠ ∞) : IsProbabilityMeasure (centerLaw J G) := by
  let := isProbabilityMeasure_gateLaw hG₀ hG₁
  unfold centerLaw
  infer_instance

private def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private def coin : Measure Bool := bernoulliMeasure true false half

private instance : IsProbabilityMeasure coin := by
  unfold coin
  infer_instance

/-- Independent fair coins, also independent of the gate centers in `jointLaw`. -/
def signLaw : Measure (J → Bool) := Measure.pi (fun _ : J ↦ coin)

instance : IsProbabilityMeasure (signLaw J) := by
  unfold signLaw
  infer_instance

def jointLaw (G : Set ℝ) : Measure ((J → ℝ) × (J → Bool)) :=
  (centerLaw J G).prod (signLaw J)

theorem isProbabilityMeasure_jointLaw {G : Set ℝ} (hG₀ : volume G ≠ 0)
    (hG₁ : volume G ≠ ∞) : IsProbabilityMeasure (jointLaw J G) := by
  let := isProbabilityMeasure_centerLaw J hG₀ hG₁
  unfold jointLaw
  infer_instance

def sign {J : Type*} (s : J → Bool) (j : J) : ℝ := if s j then 1 else -1

omit [Fintype J] in
theorem measurable_sign (j : J) : Measurable (fun s : J → Bool ↦ sign s j) := by
  exact (Measurable.of_discrete : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
    (measurable_pi_apply j)

omit [Fintype J] in
theorem sign_sq (s : J → Bool) (j : J) : (sign s j) ^ 2 = 1 := by
  unfold sign
  split <;> norm_num

omit [Fintype J] in
theorem sign_mem_Icc (s : J → Bool) (j : J) : sign s j ∈ Icc (-1 : ℝ) 1 := by
  unfold sign
  split <;> norm_num

theorem integral_sign (j : J) : (∫ s, sign s j ∂signLaw J) = 0 := by
  let f := fun b : Bool ↦ if b then (1 : ℝ) else -1
  have hf : Measurable f := Measurable.of_discrete
  have hp : MeasurePreserving (Function.eval j) (signLaw J) coin :=
    measurePreserving_eval (fun _ : J ↦ coin) j
  change ∫ s, f (s j) ∂signLaw J = 0
  rw [← integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable, hp.map_eq]
  rw [coin, integral_bernoulliMeasure]
  norm_num [half, f, smul_eq_mul]

theorem iIndepFun_sign : iIndepFun (fun j (s : J → Bool) ↦ sign s j) (signLaw J) := by
  exact iIndepFun_pi (X := fun _ (b : Bool) ↦ if b then (1 : ℝ) else -1)
    (fun _ ↦ (Measurable.of_discrete : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).aemeasurable)

theorem iIndepFun_center {G : Set ℝ} (hG₀ : volume G ≠ 0) (hG₁ : volume G ≠ ∞) :
    iIndepFun (fun j (c : J → ℝ) ↦ c j) (centerLaw J G) := by
  let := isProbabilityMeasure_gateLaw hG₀ hG₁
  exact iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

theorem measurePreserving_center {G : Set ℝ} (hG₀ : volume G ≠ 0) (hG₁ : volume G ≠ ∞)
    (j : J) : MeasurePreserving (fun c : J → ℝ ↦ c j) (centerLaw J G) (gateLaw G) := by
  let := isProbabilityMeasure_gateLaw hG₀ hG₁
  exact measurePreserving_eval (fun _ : J ↦ gateLaw G) j

theorem measurePreserving_center_pair {G : Set ℝ} (hG₀ : volume G ≠ 0) (hG₁ : volume G ≠ ∞)
    {k j : J} (hkj : k ≠ j) :
    MeasurePreserving (fun c : J → ℝ ↦ (c k, c j)) (centerLaw J G)
      ((gateLaw G).prod (gateLaw G)) := by
  let := isProbabilityMeasure_centerLaw J hG₀ hG₁
  refine ⟨(measurable_pi_apply k).prodMk (measurable_pi_apply j), ?_⟩
  rw [((iIndepFun_center J hG₀ hG₁).indepFun hkj).map_prod_eq_prod_map_map
    (measurable_pi_apply k).aemeasurable (measurable_pi_apply j).aemeasurable,
    (measurePreserving_center J hG₀ hG₁ k).map_eq,
    (measurePreserving_center J hG₀ hG₁ j).map_eq]

theorem measurePreserving_joint_fst (G : Set ℝ) :
    MeasurePreserving Prod.fst (jointLaw J G) (centerLaw J G) :=
  measurePreserving_fst

theorem measurePreserving_joint_snd {G : Set ℝ} (hG₀ : volume G ≠ 0) (hG₁ : volume G ≠ ∞) :
    MeasurePreserving Prod.snd (jointLaw J G) (signLaw J) := by
  let := isProbabilityMeasure_centerLaw J hG₀ hG₁
  exact measurePreserving_snd

theorem measurePreserving_joint_center (G : Set ℝ) (hG₀ : volume G ≠ 0)
    (hG₁ : volume G ≠ ∞) (j : J) :
    MeasurePreserving (fun x : (J → ℝ) × (J → Bool) ↦ x.1 j) (jointLaw J G) (gateLaw G) :=
  (measurePreserving_center J hG₀ hG₁ j).comp (measurePreserving_joint_fst J G)

theorem iIndepFun_joint_center {G : Set ℝ} (hG₀ : volume G ≠ 0) (hG₁ : volume G ≠ ∞) :
    iIndepFun (fun j (x : (J → ℝ) × (J → Bool)) ↦ x.1 j) (jointLaw J G) := by
  let := isProbabilityMeasure_jointLaw J hG₀ hG₁
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun j ↦
    ((measurable_pi_apply j).comp measurable_fst).aemeasurable)).2 ?_
  change Measure.map Prod.fst (jointLaw J G) =
    Measure.pi (fun j ↦ Measure.map (fun x : (J → ℝ) × (J → Bool) ↦ x.1 j) (jointLaw J G))
  rw [(measurePreserving_joint_fst J G).map_eq]
  simp_rw [(measurePreserving_joint_center J G hG₀ hG₁ _).map_eq]
  rfl

theorem integral_joint_center_eq_setAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : Set ℝ} (hG₀ : volume G ≠ 0) (hG₁ : volume G ≠ ∞)
    (j : J) {f : ℝ → E} (hf : AEStronglyMeasurable f (gateLaw G)) :
    (∫ x, f (x.1 j) ∂jointLaw J G) = ⨍ t in G, f t := by
  have hp := measurePreserving_joint_center J G hG₀ hG₁ j
  have hm : AEStronglyMeasurable f (Measure.map _ (jointLaw J G)) := hp.map_eq ▸ hf
  rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq, setAverage_eq']
  rfl

theorem integral_gate_eq_setAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Set ℝ) (f : ℝ → E) : (∫ t, f t ∂gateLaw G) = ⨍ t in G, f t := by
  rw [setAverage_eq']
  rfl

variable {ι : Type*} [Fintype ι]

def spectrum (freq : ι → ℤ) (ℓ : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ p, (ℓ p : ℂ) * eChar ((freq p : ℝ) * t)

theorem continuous_spectrum (freq : ι → ℤ) (ℓ : ι → ℝ) : Continuous (spectrum freq ℓ) := by
  exact continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
    (continuous_eChar.comp (continuous_const.mul continuous_id))

theorem norm_spectrum_le (freq : ι → ℤ) (ℓ : ι → ℝ) (t : ℝ) :
    ‖spectrum freq ℓ t‖ ≤ ∑ p, |ℓ p| := by
  unfold spectrum
  exact (norm_sum_le _ _).trans (by simp [norm_eChar, Real.norm_eq_abs])

/-- Parseval is unchanged under an integer dilation and a real translation. -/
theorem integral_unit_spectrum_affine (freq : ι → ℤ) (hfreq : Function.Injective freq)
    (ℓ : ι → ℝ) (b : ℤ) (hb : b ≠ 0) (y : ℝ) :
    (∫ t in Ioc (0 : ℝ) 1, ‖spectrum freq ℓ ((b : ℝ) * t + y)‖ ^ 2) = ∑ p, ℓ p ^ 2 := by
  let f := fun p ↦ b * freq p
  let w := fun p ↦ (ℓ p : ℂ) * eChar ((freq p : ℝ) * y)
  have hf : Function.Injective f := fun _ _ h ↦ hfreq (mul_left_cancel₀ hb h)
  have hs (t : ℝ) : spectrum freq ℓ ((b : ℝ) * t + y) =
      ∑ p, w p * eChar ((f p : ℝ) * t) := by
    apply Finset.sum_congr rfl
    intro p _
    simp only [w, f, Int.cast_mul, mul_add, eChar_add]
    rw [show (freq p : ℝ) * ((b : ℝ) * t) = ((b : ℝ) * (freq p : ℝ)) * t by ring]
    ring
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [hs]
  rw [← zero_add (1 : ℝ), continuous_parseval_general 0 Finset.univ f hf.injOn]
  simp [w, norm_eChar, Real.norm_eq_abs, sq_abs]

/-- This applies in particular to the reflected self term with dilation `2`. -/
theorem integral_gate_spectrum_affine_le (freq : ι → ℤ) (hfreq : Function.Injective freq)
    (ℓ : ι → ℝ) (b : ℤ) (hb : b ≠ 0) (y : ℝ) {G : Set ℝ} (hG : G ⊆ Ioc 0 1) :
    (∫ t, ‖spectrum freq ℓ ((b : ℝ) * t + y)‖ ^ 2 ∂gateLaw G) ≤
      (∑ p, ℓ p ^ 2) / volume.real G := by
  have hcont : Continuous (fun t ↦ ‖spectrum freq ℓ ((b : ℝ) * t + y)‖ ^ 2) :=
    ((continuous_spectrum freq ℓ).comp
      ((continuous_const.mul continuous_id).add continuous_const)).norm.pow _
  have hmono := setIntegral_mono_set (hcont.integrableOn_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1))
    (ae_of_all _ (fun _ ↦ sq_nonneg _)) (ae_of_all _ hG)
  rw [integral_unit_spectrum_affine freq hfreq ℓ b hb y] at hmono
  rw [gateLaw, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr measureReal_nonneg)

theorem integral_center_spectrum_affine_le (freq : ι → ℤ) (hfreq : Function.Injective freq)
    (ℓ : ι → ℝ) (b : ℤ) (hb : b ≠ 0) (y : ℝ) (k : J) {G : Set ℝ} (hG : G ⊆ Ioc 0 1)
    (hG₀ : volume G ≠ 0) (hG₁ : volume G ≠ ∞) :
    (∫ c, ‖spectrum freq ℓ ((b : ℝ) * c k + y)‖ ^ 2 ∂centerLaw J G) ≤
      (∑ p, ℓ p ^ 2) / volume.real G := by
  let f := fun t : ℝ ↦ ‖spectrum freq ℓ ((b : ℝ) * t + y)‖ ^ 2
  have hf : Continuous f := ((continuous_spectrum freq ℓ).comp
    ((continuous_const.mul continuous_id).add continuous_const)).norm.pow _
  have hp := measurePreserving_center J hG₀ hG₁ k
  change (∫ c, f (c k) ∂centerLaw J G) ≤ _
  rw [← integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable, hp.map_eq]
  exact integral_gate_spectrum_affine_le freq hfreq ℓ b hb y hG

theorem integral_center_pair_spectrum_affine_le (freq : ι → ℤ) (hfreq : Function.Injective freq)
    (ℓ : ι → ℝ) (b : ℤ) (hb : b ≠ 0) (u : ℝ) {k j : J} (hkj : k ≠ j)
    {G : Set ℝ} (hG : G ⊆ Ioc 0 1) (hG₀ : volume G ≠ 0) (hG₁ : volume G ≠ ∞) :
    (∫ c, ‖spectrum freq ℓ ((b : ℝ) * c j + (c k + u))‖ ^ 2 ∂centerLaw J G) ≤
      (∑ p, ℓ p ^ 2) / volume.real G := by
  let := isProbabilityMeasure_gateLaw hG₀ hG₁
  let f := fun x : ℝ × ℝ ↦ ‖spectrum freq ℓ ((b : ℝ) * x.2 + (x.1 + u))‖ ^ 2
  have hf : Continuous f := ((continuous_spectrum freq ℓ).comp
    ((continuous_const.mul continuous_snd).add (continuous_fst.add continuous_const))).norm.pow _
  have hint : Integrable f ((gateLaw G).prod (gateLaw G)) := by
    apply Integrable.of_bound hf.aestronglyMeasurable ((∑ p, |ℓ p|) ^ 2)
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_spectrum_le freq ℓ _) 2
  have hp := measurePreserving_center_pair J hG₀ hG₁ hkj
  change (∫ c, f (c k, c j) ∂centerLaw J G) ≤ _
  rw [← integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable, hp.map_eq,
    integral_prod _ hint]
  calc
    _ ≤ ∫ _ : ℝ, (∑ p, ℓ p ^ 2) / volume.real G ∂gateLaw G :=
      integral_mono hint.integral_prod_left (integrable_const _) fun x ↦
        integral_gate_spectrum_affine_le freq hfreq ℓ b hb (x + u) hG
    _ = _ := by simp

variable {J}

/-- At the sampled center `k`, the signed term from `k` retains only its reflection. -/
def noiseCoeff [DecidableEq J] (freq : ι → ℤ) (ℓ : ι → ℝ) (a : ℝ)
    (k j : J) (u : ℝ) (c : J → ℝ) : ℂ :=
  (a : ℂ) * if j = k then spectrum freq ℓ (2 * c k + u)
    else spectrum freq ℓ (c k + u + c j) + spectrum freq ℓ (c k + u - c j)

/-- The base polynomial plus the signed modulation, with the peak at offset `u` removed. -/
def rawNoise [DecidableEq J] (freq : ι → ℤ) (ℓ : ι → ℝ) (a : ℝ) (k : J) (u : ℝ)
    (c : J → ℝ) (s : J → Bool) : ℂ :=
  (∑ j, noiseCoeff freq ℓ a k j u c * (sign s j : ℂ)) + spectrum freq ℓ (c k + u)

omit [Fintype J] in
theorem continuous_noiseCoeff [DecidableEq J] (freq : ι → ℤ) (ℓ : ι → ℝ)
    (a : ℝ) (k j : J) (u : ℝ) : Continuous (noiseCoeff freq ℓ a k j u) := by
  have hS := continuous_spectrum freq ℓ
  have hk : Continuous fun c : J → ℝ ↦ c k := continuous_apply k
  have hj : Continuous fun c : J → ℝ ↦ c j := continuous_apply j
  by_cases h : j = k
  · have heq : noiseCoeff freq ℓ a k j u = fun c ↦ (a : ℂ) * spectrum freq ℓ (2 * c k + u) := by
      funext c
      simp [noiseCoeff, h]
    rw [heq]
    exact continuous_const.mul (hS.comp ((continuous_const.mul hk).add continuous_const))
  · have heq : noiseCoeff freq ℓ a k j u = fun c ↦ (a : ℂ) *
        (spectrum freq ℓ (c k + u + c j) + spectrum freq ℓ (c k + u - c j)) := by
      funext c
      simp [noiseCoeff, h]
    rw [heq]
    exact continuous_const.mul ((hS.comp ((hk.add continuous_const).add hj)).add
      (hS.comp ((hk.add continuous_const).sub hj)))

theorem measurable_rawNoise [DecidableEq J] (freq : ι → ℤ) (ℓ : ι → ℝ)
    (a : ℝ) (k : J) (u : ℝ) : Measurable (fun x : (J → ℝ) × (J → Bool) ↦
      rawNoise freq ℓ a k u x.1 x.2) := by
  unfold rawNoise
  have hk : Measurable fun x : (J → ℝ) × (J → Bool) ↦ x.1 k :=
    (measurable_pi_apply k).comp measurable_fst
  exact (Finset.measurable_sum _ fun j _ ↦
    ((continuous_noiseCoeff freq ℓ a k j u).measurable.comp measurable_fst).mul
      (Complex.continuous_ofReal.measurable.comp ((measurable_sign J j).comp measurable_snd))).add
    ((continuous_spectrum freq ℓ).measurable.comp (hk.add_const u))

omit [Fintype J] in
theorem norm_noiseCoeff_le [DecidableEq J] (freq : ι → ℤ) (ℓ : ι → ℝ) (a : ℝ)
    (k j : J) (u : ℝ) (c : J → ℝ) :
    ‖noiseCoeff freq ℓ a k j u c‖ ≤ |a| * (2 * ∑ p, |ℓ p|) := by
  have hW : 0 ≤ ∑ p, |ℓ p| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [noiseCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  split
  · exact (norm_spectrum_le freq ℓ _).trans (by linarith)
  · exact (norm_add_le _ _).trans (by
      linarith only [norm_spectrum_le freq ℓ (c k + u + c j), norm_spectrum_le freq ℓ (c k + u - c j)])

theorem norm_rawNoise_le [DecidableEq J] (freq : ι → ℤ) (ℓ : ι → ℝ) (a : ℝ)
    (k : J) (u : ℝ) (c : J → ℝ) (s : J → Bool) :
    ‖rawNoise freq ℓ a k u c s‖ ≤
      Fintype.card J * (|a| * (2 * ∑ p, |ℓ p|)) + ∑ p, |ℓ p| := by
  have hs (j : J) : ‖(sign s j : ℂ)‖ = 1 := by
    unfold sign
    split <;> simp
  calc
    _ ≤ (∑ j, ‖noiseCoeff freq ℓ a k j u c * (sign s j : ℂ)‖) + ∑ p, |ℓ p| :=
      (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_spectrum_le freq ℓ _))
    _ ≤ _ := by
      simp only [norm_mul, hs, mul_one]
      rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
      exact add_le_add_left (Finset.sum_le_sum fun j _ ↦ norm_noiseCoeff_le freq ℓ a k j u c) _

theorem integral_sign_rawNoise_sq [DecidableEq J] (freq : ι → ℤ) (ℓ : ι → ℝ)
    (a : ℝ) (k : J) (u : ℝ) (c : J → ℝ) :
    (∫ s, ‖rawNoise freq ℓ a k u c s‖ ^ 2 ∂signLaw J) =
      (∑ j, ‖noiseCoeff freq ℓ a k j u c‖ ^ 2) + ‖spectrum freq ℓ (c k + u)‖ ^ 2 := by
  exact GoldbachCircleToolkit.ClassMassRandomSigns.integral_signed_sum_add_norm_sq
    (iIndepFun_sign J) Finset.univ _ _ (fun j ↦ (measurable_sign J j).aemeasurable)
    (fun j _ ↦ ae_of_all _ fun s ↦ sign_sq J s j) (fun j _ ↦ integral_sign J j)

theorem integral_joint_rawNoise_sq_eq [DecidableEq J] (freq : ι → ℤ) (ℓ : ι → ℝ)
    (a : ℝ) (k : J) (u : ℝ) {G : Set ℝ} (hG₀ : volume G ≠ 0) (hG₁ : volume G ≠ ∞) :
    (∫ x, ‖rawNoise freq ℓ a k u x.1 x.2‖ ^ 2 ∂jointLaw J G) =
      (∑ j, ∫ c, ‖noiseCoeff freq ℓ a k j u c‖ ^ 2 ∂centerLaw J G) +
        (∫ c, ‖spectrum freq ℓ (c k + u)‖ ^ 2 ∂centerLaw J G) := by
  let := isProbabilityMeasure_jointLaw J hG₀ hG₁
  let := isProbabilityMeasure_centerLaw J hG₀ hG₁
  have hcont : Continuous (fun c : J → ℝ ↦ ‖spectrum freq ℓ (c k + u)‖ ^ 2) :=
    ((continuous_spectrum freq ℓ).comp ((continuous_apply k).add continuous_const)).norm.pow _
  have hint : Integrable (fun c : J → ℝ ↦ ‖spectrum freq ℓ (c k + u)‖ ^ 2) (centerLaw J G) := by
    apply Integrable.of_bound hcont.aestronglyMeasurable ((∑ p, |ℓ p|) ^ 2)
    exact ae_of_all _ fun c ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_spectrum_le freq ℓ (c k + u)) 2
  have hcoeff (j : J) : Integrable (fun c ↦ ‖noiseCoeff freq ℓ a k j u c‖ ^ 2) (centerLaw J G) := by
    apply Integrable.of_bound ((continuous_noiseCoeff freq ℓ a k j u).norm.pow 2).aestronglyMeasurable
      ((|a| * (2 * ∑ p, |ℓ p|)) ^ 2)
    exact ae_of_all _ fun c ↦ by
      change ‖‖noiseCoeff freq ℓ a k j u c‖ ^ 2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_noiseCoeff_le freq ℓ a k j u c) 2
  have hall : Integrable (fun x : (J → ℝ) × (J → Bool) ↦
      ‖rawNoise freq ℓ a k u x.1 x.2‖ ^ 2) (jointLaw J G) := by
    apply Integrable.of_bound ((measurable_rawNoise freq ℓ a k u).norm.pow_const 2).aestronglyMeasurable
      ((Fintype.card J * (|a| * (2 * ∑ p, |ℓ p|)) + ∑ p, |ℓ p|) ^ 2)
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_rawNoise_le freq ℓ a k u x.1 x.2) 2
  rw [jointLaw, integral_prod _ hall]
  simp_rw [integral_sign_rawNoise_sq]
  rw [integral_add (integrable_finsetSum _ fun j _ ↦ hcoeff j) hint,
    integral_finsetSum _ fun j _ ↦ hcoeff j]

private theorem integral_center_spectrum_pair_sq_le (freq : ι → ℤ) (hfreq : Function.Injective freq)
    (ℓ : ι → ℝ) (u : ℝ) {k j : J} (hkj : k ≠ j) {G : Set ℝ} (hG : G ⊆ Ioc 0 1)
    (hG₀ : volume G ≠ 0) (hG₁ : volume G ≠ ∞) :
    (∫ c, ‖spectrum freq ℓ (c k + u + c j) + spectrum freq ℓ (c k + u - c j)‖ ^ 2
      ∂centerLaw J G) ≤ 4 * ((∑ p, ℓ p ^ 2) / volume.real G) := by
  let := isProbabilityMeasure_centerLaw J hG₀ hG₁
  let f := fun c : J → ℝ ↦ spectrum freq ℓ (c k + u + c j)
  let g := fun c : J → ℝ ↦ spectrum freq ℓ (c k + u - c j)
  have hF : Continuous f := (continuous_spectrum freq ℓ).comp
    (((continuous_apply k).add continuous_const).add (continuous_apply j))
  have hG' : Continuous g := (continuous_spectrum freq ℓ).comp
    (((continuous_apply k).add continuous_const).sub (continuous_apply j))
  have hI (h : (J → ℝ) → ℂ) (hh : Continuous h) (hB : ∀ c, ‖h c‖ ≤ ∑ p, |ℓ p|) :
      Integrable (fun c ↦ ‖h c‖ ^ 2) (centerLaw J G) := by
    have hm : AEStronglyMeasurable (fun c ↦ ‖h c‖ ^ 2) (centerLaw J G) :=
      (hh.norm.pow 2).aestronglyMeasurable
    apply Integrable.of_bound hm ((∑ p, |ℓ p|) ^ 2)
    exact ae_of_all _ fun c ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB c) 2
  have hIF := hI f hF (fun _ ↦ norm_spectrum_le freq ℓ _)
  have hIG := hI g hG' (fun _ ↦ norm_spectrum_le freq ℓ _)
  have hplus : (∫ c, ‖f c‖ ^ 2 ∂centerLaw J G) ≤ (∑ p, ℓ p ^ 2) / volume.real G := by
    simpa [f, add_comm] using
      integral_center_pair_spectrum_affine_le J freq hfreq ℓ 1 (by norm_num) u hkj hG hG₀ hG₁
  have hminus : (∫ c, ‖g c‖ ^ 2 ∂centerLaw J G) ≤ (∑ p, ℓ p ^ 2) / volume.real G := by
    simpa [g, sub_eq_add_neg, add_comm] using
      integral_center_pair_spectrum_affine_le J freq hfreq ℓ (-1) (by norm_num) u hkj hG hG₀ hG₁
  change (∫ c, ‖f c + g c‖ ^ 2 ∂centerLaw J G) ≤ _
  calc
    _ ≤ ∫ c, 2 * (‖f c‖ ^ 2 + ‖g c‖ ^ 2) ∂centerLaw J G := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
        ((hIF.add hIG).const_mul (2 : ℝ))
      exact ae_of_all _ fun c ↦
        (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by
          change _ ≤ 2 * (‖f c‖ ^ 2 + ‖g c‖ ^ 2)
          nlinarith [sq_nonneg (‖f c‖ - ‖g c‖)])
    _ = 2 * ((∫ c, ‖f c‖ ^ 2 ∂centerLaw J G) + (∫ c, ‖g c‖ ^ 2 ∂centerLaw J G)) := by
      rw [integral_const_mul, integral_add hIF hIG]
    _ ≤ _ := by linarith only [hplus, hminus]

/-- Uniform in the offset, with both shifted terms and the reflected self term included. -/
theorem integral_joint_rawNoise_sq_le [DecidableEq J] (freq : ι → ℤ) (hfreq : Function.Injective freq)
    (ℓ : ι → ℝ) (a : ℝ) (k : J) (u : ℝ) {G : Set ℝ} (hG : G ⊆ Ioc 0 1)
    (hG₀ : volume G ≠ 0) (hG₁ : volume G ≠ ∞) :
    (∫ x, ‖rawNoise freq ℓ a k u x.1 x.2‖ ^ 2 ∂jointLaw J G) ≤
      (1 + 4 * Fintype.card J * a ^ 2) * ((∑ p, ℓ p ^ 2) / volume.real G) := by
  let E := (∑ p, ℓ p ^ 2) / volume.real G
  have hE : 0 ≤ E := div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) measureReal_nonneg
  have hbase : (∫ c, ‖spectrum freq ℓ (c k + u)‖ ^ 2 ∂centerLaw J G) ≤ E := by
    simpa [E] using integral_center_spectrum_affine_le J freq hfreq ℓ 1 (by norm_num) u k hG hG₀ hG₁
  have hcoeff (j : J) : (∫ c, ‖noiseCoeff freq ℓ a k j u c‖ ^ 2 ∂centerLaw J G) ≤ 4 * a ^ 2 * E := by
    have heq (c : J → ℝ) : ‖noiseCoeff freq ℓ a k j u c‖ ^ 2 = a ^ 2 *
        ‖if j = k then spectrum freq ℓ (2 * c k + u)
          else spectrum freq ℓ (c k + u + c j) + spectrum freq ℓ (c k + u - c j)‖ ^ 2 := by
      rw [noiseCoeff, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [heq]
    rw [integral_const_mul]
    by_cases h : j = k
    · have hreflect : (∫ c, ‖spectrum freq ℓ (2 * c k + u)‖ ^ 2 ∂centerLaw J G) ≤ E := by
        simpa [E] using integral_center_spectrum_affine_le J freq hfreq ℓ 2 (by norm_num) u k hG hG₀ hG₁
      simp only [h, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_left hreflect (sq_nonneg _)).trans (by
        nlinarith only [mul_nonneg (sq_nonneg a) hE])
    · simp only [h, ↓reduceIte]
      have hp := mul_le_mul_of_nonneg_left
        (integral_center_spectrum_pair_sq_le freq hfreq ℓ u (Ne.symm h) hG hG₀ hG₁) (sq_nonneg a)
      convert hp using 1
      ring
  rw [integral_joint_rawNoise_sq_eq freq ℓ a k u hG₀ hG₁]
  calc
    _ ≤ (∑ _ : J, 4 * a ^ 2 * E) + E := add_le_add (Finset.sum_le_sum fun j _ ↦ hcoeff j) hbase
    _ = _ := by simp [E, nsmul_eq_mul]; ring

/-- Raw relative perturbation before clipping and restoring class totals. -/
def rawPerturbation (freq : ι → ℤ) (a : ℝ) (c : J → ℝ) (s : J → Bool) (p : ι) : ℝ :=
  a * ∑ j, sign s j * (2 * Real.cos ((2 * Real.pi * (freq p : ℝ)) * c j))

def modulation (freq : ι → ℤ) (a : ℝ) (c : J → ℝ) (s : J → Bool) (p : ι) : ℝ :=
  2 * a * ∑ j, sign s j * Real.cos ((2 * Real.pi * (freq p : ℝ)) * c j)

omit [Fintype ι] in
theorem rawPerturbation_eq_modulation (freq : ι → ℤ) (a : ℝ)
    (c : J → ℝ) (s : J → Bool) (p : ι) :
    rawPerturbation freq a c s p = modulation freq a c s p := by
  simp only [rawPerturbation, modulation, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem spectrum_eq_planting (freq : ι → ℤ) (ℓ : ι → ℝ) (t : ℝ) :
    spectrum freq ℓ t = ClassMassFourierPlanting.spectrum Finset.univ ℓ
      (fun p ↦ 2 * Real.pi * (freq p : ℝ)) t := by
  apply Finset.sum_congr rfl
  intro p _
  unfold eChar ClassMassFourierPlanting.phase
  congr 2
  push_cast
  ring

theorem spectrum_raw_eq_peak_add_noise [DecidableEq J] (freq : ι → ℤ) (ℓ : ι → ℝ)
    (a : ℝ) (k : J) (u : ℝ) (c : J → ℝ) (s : J → Bool) :
    spectrum freq (fun p ↦ ℓ p * (1 + rawPerturbation freq a c s p)) (c k + u) =
      (a : ℂ) * (sign s k : ℂ) * spectrum freq ℓ u + rawNoise freq ℓ a k u c s := by
  have hp := ClassMassFourierPlanting.spectrum_at_planted_center
    (Finset.univ : Finset ι) (Finset.univ : Finset J) ℓ (fun p ↦ 2 * Real.pi * (freq p : ℝ))
    a u (sign s) c (Finset.mem_univ k)
  simp_rw [← spectrum_eq_planting] at hp
  rw [rawNoise, ← Finset.sum_erase_add Finset.univ
    (fun j ↦ noiseCoeff freq ℓ a k j u c * (sign s j : ℂ)) (Finset.mem_univ k)]
  simp only [rawPerturbation]
  rw [hp]
  have hn : (∑ j ∈ Finset.univ.erase k, noiseCoeff freq ℓ a k j u c * (sign s j : ℂ)) =
      (a : ℂ) * ∑ j ∈ Finset.univ.erase k, (sign s j : ℂ) *
        (spectrum freq ℓ (c k + u + c j) + spectrum freq ℓ (c k + u - c j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [noiseCoeff, ite_eq_right (Finset.ne_of_mem_erase hj)]
    ring
  rw [hn]
  simp only [noiseCoeff, ite_true]
  ring

theorem spectrum_modulation_sub_peak_eq_rawNoise [DecidableEq J] (freq : ι → ℤ) (ℓ : ι → ℝ)
    (a : ℝ) (k : J) (u : ℝ) (c : J → ℝ) (s : J → Bool) :
    spectrum freq (fun p ↦ ℓ p * (1 + modulation freq a c s p)) (c k + u) -
        (a : ℂ) * (sign s k : ℂ) * spectrum freq ℓ u = rawNoise freq ℓ a k u c s := by
  simp_rw [← rawPerturbation_eq_modulation]
  rw [spectrum_raw_eq_peak_add_noise]
  ring

private theorem measurable_rawNoise_offset [DecidableEq J] (freq : ι → ℤ) (ℓ : ι → ℝ)
    (a : ℝ) (k : J) : Measurable (fun y : ((J → ℝ) × (J → Bool)) × ℝ ↦
      rawNoise freq ℓ a k y.2 y.1.1 y.1.2) := by
  let Ω := ((J → ℝ) × (J → Bool)) × ℝ
  have hc (j : J) : Measurable fun y : Ω ↦ y.1.1 j :=
    ((measurable_pi_apply j).comp measurable_fst).comp measurable_fst
  have hs (j : J) : Measurable fun y : Ω ↦ (sign y.1.2 j : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      (((measurable_sign J j).comp measurable_snd).comp measurable_fst)
  have hS := (continuous_spectrum freq ℓ).measurable
  have hku : Measurable fun y : Ω ↦ y.1.1 k + y.2 := (hc k).add measurable_snd
  have hj (j : J) : Measurable fun y : Ω ↦ noiseCoeff freq ℓ a k j y.2 y.1.1 := by
    by_cases h : j = k
    · simp only [noiseCoeff, h, ↓reduceIte]
      exact measurable_const.mul (hS.comp ((measurable_const.mul (hc k)).add measurable_snd))
    · simp only [noiseCoeff, h, ↓reduceIte]
      exact measurable_const.mul
        ((hS.comp (hku.add (hc j))).add (hS.comp (hku.sub (hc j))))
  unfold rawNoise
  exact (Finset.measurable_sum _ fun j _ ↦ (hj j).mul (hs j)).add (hS.comp hku)

private theorem integrable_rawNoise_offset_sq [DecidableEq J] (freq : ι → ℤ) (ℓ : ι → ℝ)
    (a : ℝ) (k : J) (r : ℝ) {G : Set ℝ} (hG₀ : volume G ≠ 0) (hG₁ : volume G ≠ ∞) :
    Integrable (fun y : ((J → ℝ) × (J → Bool)) × ℝ ↦
      ‖rawNoise freq ℓ a k y.2 y.1.1 y.1.2‖ ^ 2)
      ((jointLaw J G).prod (volume.restrict (Icc (-r) r))) := by
  let := isProbabilityMeasure_jointLaw J hG₀ hG₁
  let : IsFiniteMeasure (volume.restrict (Icc (-r) r)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  apply Integrable.of_bound ((measurable_rawNoise_offset freq ℓ a k).norm.pow_const 2).aestronglyMeasurable
    ((Fintype.card J * (|a| * (2 * ∑ p, |ℓ p|)) + ∑ p, |ℓ p|) ^ 2)
  exact ae_of_all _ fun y ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_rawNoise_le freq ℓ a k y.2 y.1.1 y.1.2) 2

/-- The raw noise budget is the squared error averaged over centers and offsets and divided by `T²`. -/
def rawNoiseMeanSq [DecidableEq J] (freq : ι → ℤ) (ℓ : ι → ℝ) (a r T : ℝ)
    (x : (J → ℝ) × (J → Bool)) : ℝ :=
  (∑ k, ∫ u in Icc (-r) r, ‖rawNoise freq ℓ a k u x.1 x.2‖ ^ 2) /
    (2 * r * Fintype.card J * T ^ 2)

theorem rawNoiseMeanSq_nonneg [DecidableEq J] (freq : ι → ℤ) (ℓ : ι → ℝ) (a : ℝ)
    {r : ℝ} (hr : 0 ≤ r) (T : ℝ) (x : (J → ℝ) × (J → Bool)) :
    0 ≤ rawNoiseMeanSq freq ℓ a r T x :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (by positivity)

theorem measurable_rawNoiseMeanSq [DecidableEq J] (freq : ι → ℤ) (ℓ : ι → ℝ) (a r T : ℝ) :
    Measurable (rawNoiseMeanSq freq ℓ a r T : ((J → ℝ) × (J → Bool)) → ℝ) := by
  let : IsFiniteMeasure (volume.restrict (Icc (-r) r)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  unfold rawNoiseMeanSq
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro k _
  exact ((measurable_rawNoise_offset freq ℓ a k).norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

theorem integrable_rawNoiseMeanSq [DecidableEq J] (freq : ι → ℤ) (ℓ : ι → ℝ) (a r T : ℝ)
    {G : Set ℝ} (hG₀ : volume G ≠ 0) (hG₁ : volume G ≠ ∞) :
    Integrable (rawNoiseMeanSq freq ℓ a r T) (jointLaw J G) := by
  let : IsFiniteMeasure (volume.restrict (Icc (-r) r)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  unfold rawNoiseMeanSq
  exact (integrable_finsetSum _ fun k _ ↦
    (integrable_rawNoise_offset_sq freq ℓ a k r hG₀ hG₁).integral_prod_left).div_const _

theorem integral_rawNoiseMeanSq_le [DecidableEq J] [Nonempty J] (freq : ι → ℤ)
    (hfreq : Function.Injective freq) (ℓ : ι → ℝ) (a : ℝ) {r T : ℝ} (hr : 0 < r) (hT : 0 < T)
    {G : Set ℝ} (hG : G ⊆ Ioc 0 1) (hG₀ : volume G ≠ 0) (hG₁ : volume G ≠ ∞) :
    (∫ x, rawNoiseMeanSq freq ℓ a r T x ∂jointLaw J G) ≤
      (1 + 4 * Fintype.card J * a ^ 2) * ((∑ p, ℓ p ^ 2) / volume.real G) / T ^ 2 := by
  let := isProbabilityMeasure_jointLaw J hG₀ hG₁
  let ν := volume.restrict (Icc (-r) r)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  let B := (1 + 4 * Fintype.card J * a ^ 2) * ((∑ p, ℓ p ^ 2) / volume.real G)
  have hI (k : J) := integrable_rawNoise_offset_sq freq ℓ a k r hG₀ hG₁
  have hlen : ν.real univ = 2 * r := by
    rw [show ν.real univ = volume.real (Icc (-r) r) from measureReal_restrict_apply_univ _]
    rw [Real.volume_real_Icc, max_eq_left (by linarith)]
    ring
  have hk (k : J) : (∫ x : (J → ℝ) × (J → Bool),
      (∫ u in Icc (-r) r, ‖rawNoise freq ℓ a k u x.1 x.2‖ ^ 2) ∂jointLaw J G) ≤ 2 * r * B := by
    change (∫ x, (∫ u, ‖rawNoise freq ℓ a k u x.1 x.2‖ ^ 2 ∂ν) ∂jointLaw J G) ≤ _
    rw [integral_integral_swap (hI k)]
    calc
      _ ≤ ∫ _ : ℝ, B ∂ν := integral_mono (hI k).integral_prod_right (integrable_const _) fun u ↦
        integral_joint_rawNoise_sq_le freq hfreq ℓ a k u hG hG₀ hG₁
      _ = _ := by rw [integral_const, hlen, smul_eq_mul]
  unfold rawNoiseMeanSq
  rw [integral_div, integral_finsetSum _ (fun k _ ↦ (hI k).integral_prod_left)]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset J)) (fun k _ ↦ hk k)
  calc
    _ ≤ (∑ _ : J, 2 * r * B) / (2 * r * Fintype.card J * T ^ 2) := by
      exact div_le_div_of_nonneg_right hsum (by positivity)
    _ = _ := by
      have hcard : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change _ = B / T ^ 2
      field_simp [hr.ne', hcard, hT.ne']

/-- The cap on the base weights gives the base-noise and sampling budgets of the note. -/
theorem integral_rawNoiseMeanSq_le_weight_cap [DecidableEq J] [Nonempty J] (freq : ι → ℤ)
    (hfreq : Function.Injective freq) (ℓ : ι → ℝ) (H : ℝ) (hℓ : ∀ p, 0 ≤ ℓ p)
    (hcap : ∀ p, ℓ p ≤ H) (hW : 0 < ∑ p, ℓ p) {r T : ℝ} (hr : 0 < r) (hT : 0 < T)
    {G : Set ℝ} (hG : G ⊆ Ioc 0 1) (hG₀ : volume G ≠ 0) (hG₁ : volume G ≠ ∞) :
    let W := ∑ p, ℓ p
    let a := (6 / 5) * T / W
    (∫ x, rawNoiseMeanSq freq ℓ a r T x ∂jointLaw J G) ≤
      H * W / (volume.real G * T ^ 2) +
        (144 / 25) * (Fintype.card J * H / (volume.real G * W)) := by
  intro W a
  have hg : 0 < volume.real G := ENNReal.toReal_pos hG₀ hG₁
  have hW' : W ≠ 0 := hW.ne'
  have hs : (∑ p, ℓ p ^ 2) ≤ H * W := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hcap p) (hℓ p)
  calc
    _ ≤ (1 + 4 * Fintype.card J * a ^ 2) * ((∑ p, ℓ p ^ 2) / volume.real G) / T ^ 2 :=
      integral_rawNoiseMeanSq_le freq hfreq ℓ a hr hT hG hG₀ hG₁
    _ ≤ (1 + 4 * Fintype.card J * a ^ 2) * (H * W / volume.real G) / T ^ 2 := by
      gcongr
    _ = _ := by
      change (1 + 4 * Fintype.card J * ((6 / 5) * T / W) ^ 2) *
        (H * W / volume.real G) / T ^ 2 = _
      field_simp [hg.ne', hW', hT.ne']
      ring

end

end ClassMassExperiment
