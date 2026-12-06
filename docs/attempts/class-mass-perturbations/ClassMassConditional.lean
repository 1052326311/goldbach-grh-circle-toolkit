import ClassMassPeakAssembly
import ClassMassSamplingBridge
import GoldbachCircleToolkit.ClassMassPerturbations
import Mathlib.Analysis.Fourier.AddCircle

open MeasureTheory Set Finset
open scoped ENNReal BigOperators

namespace ClassMassConditional

noncomputable section

/-- Matrix upper-tail interface with dimension prefactor `D * card ι`.
The scale `m` bounds the norm of the sum of the expectations. -/
def MatrixChernoffUpperFactor (D : ℝ) : Prop :=
  ∀ {Ω ι J : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [Fintype ι] [Fintype J],
    ∀ (X : J → Ω → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
      (_ : ∀ j, Measurable (X j)) (_ : ProbabilityTheory.iIndepFun X P)
      (_ : ∀ j, ∀ᵐ ω ∂P, 0 ≤ X j ω ∧ X j ω ≤ 1)
      (m A : ℝ) (_ : 0 < m) (_ : m ≤ A)
      (_ : ‖∑ j, ∫ ω, X j ω ∂P‖ ≤ m),
      P.real {ω | A ≤ ‖∑ j, X j ω‖} ≤ (D * Fintype.card ι) * (Real.exp 1 * m / A) ^ A

/-- The matrix upper-tail interface with the original dimension prefactor. -/
abbrev MatrixChernoffUpper : Prop := MatrixChernoffUpperFactor 1

/-- For finitely many nonnegative errors, fixed integral budgets can be paid
on the same draw as any other event of sufficiently large probability. -/
theorem exists_avoiding_event_with_small_errors {Ω J : Type*} [MeasurableSpace Ω]
    [DecidableEq J] (P : Measure Ω) [IsProbabilityMeasure P]
    (bad : Set Ω) (js : Finset J) (loss : J → Ω → ℝ) (cutoff budget : J → ℝ)
    (hcutoff : ∀ j ∈ js, 0 < cutoff j)
    (hnonneg : ∀ j ∈ js, 0 ≤ᵐ[P] loss j)
    (hint : ∀ j ∈ js, Integrable (loss j) P)
    (hexp : ∀ j ∈ js, (∫ ω, loss j ω ∂P) ≤ cutoff j * budget j)
    (htotal : P.real bad + ∑ j ∈ js, budget j < 1) :
    ∃ ω ∉ bad, ∀ j ∈ js, loss j ω < cutoff j := by
  have hmarkov (j : J) (hj : j ∈ js) :
      P.real {ω | cutoff j ≤ loss j ω} ≤ budget j := by
    apply le_of_mul_le_mul_left _ (hcutoff j hj)
    exact (mul_meas_ge_le_integral_of_nonneg (hnonneg j hj) (hint j hj) _).trans (hexp j hj)
  let allBad := bad ∪ ⋃ j ∈ js, {ω | cutoff j ≤ loss j ω}
  have hMass : P.real allBad < 1 := by
    refine lt_of_le_of_lt (measureReal_union_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add (le_refl (P.real bad)) ?_) htotal
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    exact sum_le_sum hmarkov
  have hProper : allBad ≠ Set.univ := by
    intro h
    rw [h, probReal_univ] at hMass
    exact (lt_irrefl _ hMass)
  obtain ⟨ω, hω⟩ := Set.nonempty_compl.mpr hProper
  refine ⟨ω, fun hb => hω (Or.inl hb), ?_⟩
  intro j hj
  apply lt_of_not_ge
  intro hl
  exact hω (Or.inr (mem_iUnion₂.mpr ⟨j, hj, hl⟩))

/-- A separately bounded nonnegative error reserves at most one eighth of
the probability budget at its prescribed cutoff. -/
structure SmallMean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → ℝ) (cutoff : ℝ) : Prop where
  nonneg : 0 ≤ᵐ[P] f
  integrable : Integrable f P
  mean_le : (∫ ω, f ω ∂P) ≤ cutoff / 8

/-- Select one draw satisfying the sampling, geometric and mean-square budgets. -/
theorem exists_one_draw_of_geometry_events {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (bad collision gate : Set Ω)
    (noise correction : Ω → ℝ)
    (hbad : P.real bad ≤ 1 / 4)
    (hc : P.real collision ≤ 1 / 8) (hg : P.real gate ≤ 1 / 8)
    (hn : SmallMean P noise (1 / 100000)) (hw : SmallMean P correction (1 / 100000)) :
    ∃ ω ∉ bad, ω ∉ collision ∧ ω ∉ gate ∧
      noise ω < 1 / 100000 ∧ correction ω < 1 / 100000 := by
  let loss : Fin 2 → Ω → ℝ := ![noise, correction]
  let cutoff : ℝ := 1 / 100000
  have hSmall (j : Fin 2) : SmallMean P (loss j) cutoff := by
    fin_cases j <;> assumption
  let allBad := bad ∪ collision ∪ gate
  have hMass : P.real allBad ≤ 1 / 2 := by
    have h₁ := measureReal_union_le (μ := P) (bad ∪ collision) gate
    have h₂ := measureReal_union_le (μ := P) bad collision
    dsimp [allBad]
    linarith
  obtain ⟨ω, hω, h₁⟩ := exists_avoiding_event_with_small_errors P allBad Finset.univ
    loss (fun _ => cutoff) (fun _ => 1 / 8) (fun _ _ => by norm_num [cutoff])
    (fun j _ => (hSmall j).nonneg) (fun j _ => (hSmall j).integrable)
    (fun j _ => by simpa only [div_eq_mul_inv, one_mul] using (hSmall j).mean_le)
    (by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith)
  exact ⟨ω, fun h => hω (Or.inl (Or.inl h)), fun h => hω (Or.inl (Or.inr h)),
    fun h => hω (Or.inr h), h₁ 0 (mem_univ _), h₁ 1 (mem_univ _)⟩

/-- The band inequality is about a single Fourier polynomial on the unit circle. -/
def circleFourier {ι : Type*} [Fintype ι] (freq : ι → ℤ) (a : ι → ℝ)
    (t : UnitAddCircle) : ℂ :=
  ∑ i, (a i : ℂ) * fourier (freq i) t

theorem continuous_circleFourier {ι : Type*} [Fintype ι] (freq : ι → ℤ) (a : ι → ℝ) :
    Continuous (circleFourier freq a) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (map_continuous _)

theorem circleFourier_coe {ι : Type*} [Fintype ι] (freq : ι → ℤ) (a : ι → ℝ) (t : ℝ) :
    circleFourier freq a (t : UnitAddCircle) = ∑ i, (a i : ℂ) *
      GoldbachCircleToolkit.ContinuousParseval.eChar ((freq i : ℝ) * t) := by
  unfold circleFourier
  apply sum_congr rfl
  intro i _
  rw [fourier_coe_apply]
  unfold GoldbachCircleToolkit.ContinuousParseval.eChar
  push_cast
  ring_nf

section Correction

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ]

open GoldbachCircleToolkit.ClassMassPerturbations

/-- The centered relative coefficients used in the corrected Fourier sum. -/
def centered (cls : ι → κ) (ℓ ξ : ι → ℝ) (B : ℝ) (i : ι) : ℝ :=
  clip B (ξ i) - clippedMean (Finset.univ.filter fun j => cls j = cls i) ℓ ξ B

/-- The explicit positive perturbation, with the same coefficient for every frequency. -/
def correctedWeights (cls : ι → κ) (ℓ ξ : ι → ℝ) (B : ℝ) (i : ι) : ℝ :=
  ℓ i * (1 + centered cls ℓ ξ B i)

theorem correctedWeights_spec (cls : ι → κ) (ℓ ξ : ι → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hBsmall : 2 * B < 1) (hℓ : ∀ i, 0 < ℓ i) :
    (∀ i, 0 < correctedWeights cls ℓ ξ B i) ∧
      (∀ i, |correctedWeights cls ℓ ξ B i - ℓ i| ≤ 2 * B * ℓ i) ∧
      (∀ c, (∑ i ∈ Finset.univ.filter (fun i => cls i = c), correctedWeights cls ℓ ξ B i) =
        ∑ i ∈ Finset.univ.filter (fun i => cls i = c), ℓ i) := by
  let fiber (c : κ) := Finset.univ.filter (fun i => cls i = c)
  have hMass (c : κ) (hc : (fiber c).Nonempty) : 0 < ∑ i ∈ fiber c, ℓ i :=
    sum_pos (fun i _ => hℓ i) hc
  have hcenter (i : ι) : |centered cls ℓ ξ B i| ≤ 2 * B :=
    abs_centeredClip_le (fiber (cls i)) ℓ ξ hB (fun j _ => (hℓ j).le)
      (hMass (cls i) ⟨i, by simp [fiber]⟩) i
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have h := (abs_le.mp (hcenter i)).1
    exact mul_pos (hℓ i) (by linarith)
  · intro i
    rw [correctedWeights, mul_add, mul_one, add_sub_cancel_left, abs_mul,
      abs_of_pos (hℓ i), mul_comm (2 * B)]
    exact mul_le_mul_of_nonneg_left (hcenter i) (hℓ i).le
  · intro c
    change (∑ i ∈ fiber c, correctedWeights cls ℓ ξ B i) = _
    by_cases hn : (fiber c).Nonempty
    · calc
        _ = ∑ i ∈ fiber c, (ℓ i + ℓ i * (clip B (ξ i) - clippedMean (fiber c) ℓ ξ B)) := by
          apply sum_congr rfl
          intro i hi
          have he := (mem_filter.mp hi).2
          simp only [correctedWeights, centered, mul_add, mul_one, he, fiber]
        _ = ∑ i ∈ fiber c, ℓ i := by
          rw [sum_add_distrib, sum_centeredClip_eq_zero _ _ _ _ (hMass c hn), add_zero]
    · simp [fiber, Finset.not_nonempty_iff_eq_empty.mp hn]

theorem circleFourier_correction (freq : ι → ℤ) (cls : ι → κ) (ℓ ξ : ι → ℝ)
    (B : ℝ) (t : UnitAddCircle) :
    circleFourier freq (correctedWeights cls ℓ ξ B) t -
        circleFourier freq (fun i => ℓ i * (1 + ξ i)) t =
      ∑ i, ((ℓ i * (centered cls ℓ ξ B i - ξ i) : ℝ) : ℂ) * fourier (freq i) t := by
  simp only [circleFourier, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sub_mul, ← Complex.ofReal_sub]
  congr 2
  unfold correctedWeights
  ring

/-- Turning the two sampled squared-error budgets and the two window losses
into the band estimate for the explicit class-preserving weights. -/
theorem exists_weights_of_window_budgets {J : Type*} (freq : ι → ℤ) (cls : ι → κ)
    (ℓ ξ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i) {B T V : ℝ}
    (hB : 0 ≤ B) (hBsmall : 2 * B < 1) (hT : 0 < T) (hV : 0 < V)
    (indices : Finset J) (U : J → Set UnitAddCircle) (G : Set UnitAddCircle)
    (main : J → UnitAddCircle → ℂ)
    (hU : ∀ j ∈ indices, MeasurableSet (U j)) (hG : MeasurableSet G)
    (hdis : PairwiseDisjoint (↑indices : Set J) U)
    (hretained : 15 * V / 16 ≤ ∑ j ∈ indices, volume.real (U j))
    (hgate : (∑ j ∈ indices, volume.real (U j \ G)) ≤ V / 16)
    (hmain : ∀ j ∈ indices, Continuous (main j))
    (hpeak : ∀ j ∈ indices, ∀ t ∈ U j, |‖main j t‖ - 6 * T / 5| ≤ T / 125)
    (hnoise : (∑ j ∈ indices, ∫ t in U j,
      ‖circleFourier freq (fun i => ℓ i * (1 + ξ i)) t - main j t‖ ^ 2) ≤
        T ^ 2 * V / 100000)
    (hcorr : (∑ j ∈ indices, ∫ t in U j,
      ‖circleFourier freq (correctedWeights cls ℓ ξ B) t -
        circleFourier freq (fun i => ℓ i * (1 + ξ i)) t‖ ^ 2) ≤ T ^ 2 * V / 100000) :
    ∃ a : ι → ℝ, (∀ i, 0 < a i) ∧ (∀ i, |a i - ℓ i| ≤ 2 * B * ℓ i) ∧
      (∀ c, (∑ i ∈ Finset.univ.filter (fun i => cls i = c), a i) =
        ∑ i ∈ Finset.univ.filter (fun i => cls i = c), ℓ i) ∧
      17 * V / 20 < volume.real
        (G ∩ {t | 11 * T / 10 < ‖circleFourier freq a t‖ ∧
          ‖circleFourier freq a t‖ < 13 * T / 10}) := by
  let a := correctedWeights cls ℓ ξ B
  let raw := circleFourier freq (fun i => ℓ i * (1 + ξ i))
  let corrected := circleFourier freq a
  have hraw : Continuous raw := continuous_circleFourier _ _
  have hcorrected : Continuous corrected := continuous_circleFourier _ _
  obtain ⟨hpos, hpert, hmass⟩ := correctedWeights_spec cls ℓ ξ hB hBsmall hℓ
  refine ⟨a, hpos, hpert, hmass, ?_⟩
  apply ClassMassPeakAssembly.measure_band_of_window_energy volume indices U G
    main raw corrected hT hV hU hG hdis hretained hgate
    (fun j hj => (hmain j hj).measurable) hraw.measurable hcorrected.measurable
    hpeak _ _ hnoise hcorr
  · intro j hj
    exact (((hraw.sub (hmain j hj)).norm.pow _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  · intro _ _
    exact (((hcorrected.sub hraw).norm.pow _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn

end Correction

section Sampling

open ClassMassSampling GoldbachCircleToolkit.ContinuousParseval

variable {ι J : Type*} [Fintype ι]

/-- Apply the assumed matrix inequality to the actual sampling operators.
The measurable independent inputs are the centers. -/
theorem sampling_tail_of_matrixChernoff {Ω ι J : Type} [MeasurableSpace Ω]
    [Fintype ι] [Fintype J]
    {D : ℝ} (hChernoff : MatrixChernoffUpperFactor D) (P : Measure Ω) [IsProbabilityMeasure P]
    (freq : ι → ℤ) (ℓ : ι → ℝ) (center : J → Ω → ℝ)
    (hc : ∀ j, Measurable (center j)) (hind : ProbabilityTheory.iIndepFun center P)
    (hℓ : ∀ i, 0 ≤ ℓ i) (hW : 0 < ∑ i, ℓ i)
    {m A : ℝ} (hm : 0 < m) (hA : m ≤ A)
    (hexp : ‖∑ j, ∫ ω, samplingOperator freq ℓ (center j ω) ∂P‖ ≤ m) :
    P.real {ω | A ≤ ‖∑ j, samplingOperator freq ℓ (center j ω)‖} ≤
      (D * Fintype.card ι) * (Real.exp 1 * m / A) ^ A := by
  apply hChernoff P (fun j ω => samplingOperator freq ℓ (center j ω))
    (fun j => (continuous_samplingOperator freq ℓ).measurable.comp (hc j))
    _ _ m A hm hA hexp
  · exact hind.comp (fun _ => samplingOperator freq ℓ)
      (fun _ => (continuous_samplingOperator freq ℓ).measurable)
  · intro j
    exact ae_of_all _ fun ω => ⟨samplingOperator_nonneg _ _ _,
      samplingOperator_le_one _ _ _ hℓ hW⟩

/-- Convert the simultaneous bound into a bound for a sum of actual window integrals.
The tested coefficients may depend on all centers. -/
theorem sum_windowEnergy_le_of_sampling_cap (samples retained : Finset J)
    (hkeep : retained ⊆ samples) (freq : ι → ℤ) (ℓ z : ι → ℝ) (center : J → ℝ)
    (hℓ : ∀ i, 0 ≤ ℓ i) (hW : 0 < ∑ i, ℓ i)
    (I : Set UnitAddCircle) (U : J → Set UnitAddCircle) (hI : MeasurableSet I)
    (hsub : ∀ j ∈ retained, U j ⊆ (fun u : UnitAddCircle => (center j : UnitAddCircle) + u) '' I)
    {A : ℝ} (hcap : ‖∑ j ∈ samples, samplingOperator freq ℓ (center j)‖ ≤ A) :
    (∑ j ∈ retained, ∫ t in U j, ‖circleFourier freq (fun i => ℓ i * z i) t‖ ^ 2) ≤
      volume.real I * (A * (∑ i, ℓ i) * ∑ i, ℓ i * z i ^ 2) := by
  let f := circleFourier freq (fun i => ℓ i * z i)
  let shift (j : J) := MeasurableEquiv.addLeft (center j : UnitAddCircle)
  apply ClassMassPeakAssembly.sum_window_energy_le_of_common_offset volume retained U I shift
    (fun _ => f) _ hI
  · intro j _
    exact measurePreserving_add_left volume (center j : UnitAddCircle)
  · exact hsub
  · intro _ _
    exact ((continuous_circleFourier freq _).norm.pow _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro u _
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective u
    have hshift (j : J) :
        shift j (v : UnitAddCircle) = ((center j + v : ℝ) : UnitAddCircle) :=
      (QuotientAddGroup.mk_add _ (center j) v).symm
    calc
      (∑ j ∈ retained, ‖f (shift j (v : UnitAddCircle))‖ ^ 2) ≤
          ∑ j ∈ samples, ‖f (shift j (v : UnitAddCircle))‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hkeep (fun _ _ _ => sq_nonneg _)
      _ ≤ A * (∑ i, ℓ i) * ∑ i, ℓ i * z i ^ 2 := by
        have h := sum_weighted_fourier_sq_le_of_norm samples freq ℓ center hℓ hW hcap
          (fun i => (z i : ℂ)) v
        simpa only [f, hshift,
          circleFourier_coe, Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
          sq_abs] using h

/-- The center's own wave gives the main peak in the small interval. -/
theorem mainPeak_of_real_offset (freq : ι → ℤ) (ℓ : ι → ℝ) (σ : ℂ)
    {n T u : ℝ} (hn : 0 < n) (hT : 0 < T) (hℓ : ∀ i, 0 ≤ ℓ i)
    (hf : ∀ i, 0 ≤ (freq i : ℝ) ∧ (freq i : ℝ) ≤ n)
    (hW : 0 < ∑ i, ℓ i) (hu : |u| ≤ 1 / (1000 * n)) (hσ : ‖σ‖ = 1) :
    |‖((6 * T / (5 * ∑ i, ℓ i) : ℝ) : ℂ) * σ * circleFourier freq ℓ
        (u : UnitAddCircle)‖ - 6 * T / 5| ≤ T / 125 := by
  have h := ClassMassPeakAssembly.main_peak_modulus Finset.univ ℓ (fun i => (freq i : ℝ))
    hn hT (fun i _ => hℓ i) (fun i _ => hf i) hW hu σ hσ
  dsimp only at h
  rw [circleFourier_coe]
  have he (i : ι) : eChar ((freq i : ℝ) * u) =
      Complex.exp (Complex.I * ((2 * Real.pi * (freq i : ℝ) * u : ℝ) : ℂ)) := by
    unfold eChar
    congr 1
    push_cast
    ring
  simpa only [he] using h

end Sampling

/-- Conclusion for one gate and one prescribed partition. -/
def PerturbedBand {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (freq : ι → ℤ) (cls : ι → κ) (ℓ : ι → ℝ) (G : Set UnitAddCircle)
    (T C lowerMass : ℝ) : Prop :=
  ∃ a : ι → ℝ,
    (∀ i, 0 < a i) ∧ (∀ i, |a i - ℓ i| ≤ C) ∧
    (∀ c, (∑ i ∈ Finset.univ.filter (fun i => cls i = c), a i) =
      ∑ i ∈ Finset.univ.filter (fun i => cls i = c), ℓ i) ∧
    lowerMass < volume.real (G ∩ {t | 11 * T / 10 < ‖circleFourier freq a t‖ ∧
      ‖circleFourier freq a t‖ < 13 * T / 10})

/-- Deterministic hypotheses supplied by one draw after selecting the retained
windows. All of the energies refer to the same explicit coefficient vector. -/
structure RetainedWindowBudgets {ι κ J : Type*} [Fintype ι] [DecidableEq κ]
    (freq : ι → ℤ) (cls : ι → κ) (ℓ ξ : ι → ℝ)
    (G : Set UnitAddCircle) (B T V : ℝ) (indices : Finset J)
    (U : J → Set UnitAddCircle) (main : J → UnitAddCircle → ℂ) : Prop where
  measurableWindow : ∀ j ∈ indices, MeasurableSet (U j)
  disjointWindow : PairwiseDisjoint (↑indices : Set J) U
  retained : 15 * V / 16 ≤ ∑ j ∈ indices, volume.real (U j)
  gateLoss : (∑ j ∈ indices, volume.real (U j \ G)) ≤ V / 16
  continuousMain : ∀ j ∈ indices, Continuous (main j)
  mainPeak : ∀ j ∈ indices, ∀ t ∈ U j, |‖main j t‖ - 6 * T / 5| ≤ T / 125
  noise : (∑ j ∈ indices, ∫ t in U j,
      ‖circleFourier freq (fun i => ℓ i * (1 + ξ i)) t - main j t‖ ^ 2) ≤
    T ^ 2 * V / 100000
  correction : (∑ j ∈ indices, ∫ t in U j,
      ‖circleFourier freq (correctedWeights cls ℓ ξ B) t -
        circleFourier freq (fun i => ℓ i * (1 + ξ i)) t‖ ^ 2) ≤ T ^ 2 * V / 100000

/-- Pay all losses using one draw, then build the claimed positive weights. -/
theorem perturbedBand_of_joint_budgets
    {Ω ι κ J : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq κ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (freq : ι → ℤ) (cls : ι → κ) (ℓ : ι → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) {H : ℝ} (hℓH : ∀ i, ℓ i ≤ H)
    (G : Set UnitAddCircle) (hG : MeasurableSet G) {B T V lowerMass : ℝ}
    (hB : 0 ≤ B) (hBsmall : 2 * B < 1) (hT : 0 < T) (hV : 0 < V)
    (hlower : lowerMass ≤ 17 * V / 20)
    (bad collision gate : Set Ω) (noise correction : Ω → ℝ)
    (hbad : P.real bad ≤ 1 / 4)
    (hc : P.real collision ≤ 1 / 8) (hg : P.real gate ≤ 1 / 8)
    (hn : SmallMean P noise (1 / 100000)) (hw : SmallMean P correction (1 / 100000))
    (ξ : Ω → ι → ℝ) (indices : Ω → Finset J) (U : Ω → J → Set UnitAddCircle)
    (main : Ω → J → UnitAddCircle → ℂ)
    (hdraw : ∀ ω ∉ bad, ω ∉ collision → ω ∉ gate →
      noise ω < 1 / 100000 → correction ω < 1 / 100000 →
      RetainedWindowBudgets freq cls ℓ (ξ ω) G B T V (indices ω) (U ω) (main ω)) :
    PerturbedBand freq cls ℓ G T (2 * B * H) lowerMass := by
  obtain ⟨ω, hω, hωc, hωg, hωn, hωw⟩ :=
    exists_one_draw_of_geometry_events P bad collision gate noise correction hbad hc hg hn hw
  have h := hdraw ω hω hωc hωg hωn hωw
  obtain ⟨a, ha, hdist, hclass, hmass⟩ :=
    exists_weights_of_window_budgets freq cls ℓ (ξ ω) hℓ hB hBsmall hT hV
      (indices ω) (U ω) G (main ω) h.measurableWindow hG h.disjointWindow
      h.retained h.gateLoss h.continuousMain h.mainPeak h.noise h.correction
  exact ⟨a, ha,
    fun i => (hdist i).trans (mul_le_mul_of_nonneg_left (hℓH i) (by positivity)),
    hclass, hlower.trans_lt hmass⟩

end

end ClassMassConditional
