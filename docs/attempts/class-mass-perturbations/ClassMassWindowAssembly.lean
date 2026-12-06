import ClassMassConditional
import ClassMassGateGeometry

open MeasureTheory Set Finset Metric

namespace ClassMassConditional

open ClassMassGateGeometry ClassMassSampling

noncomputable section

variable {ι κ J : Type*} [Fintype ι] [DecidableEq κ]

/-- The energy scale of the explicit correction. -/
def correctionEnergy (cls : ι → κ) (ℓ ξ : ι → ℝ) (B : ℝ) : ℝ :=
  ∑ i, ℓ i * (centered cls ℓ ξ B i - ξ i) ^ 2

/-- The signed main wave from one center. -/
def mainWave (freq : ι → ℤ) (ℓ : ι → ℝ) (T : ℝ) (center : ℝ) (σ : ℂ)
    (t : UnitAddCircle) : ℂ :=
  ((6 * T / (5 * ∑ i, ℓ i) : ℝ) : ℂ) * σ *
    circleFourier freq ℓ (t - (center : UnitAddCircle))

theorem continuous_mainWave (freq : ι → ℤ) (ℓ : ι → ℝ) (T center : ℝ) (σ : ℂ) :
    Continuous (mainWave freq ℓ T center σ) :=
  continuous_const.mul ((continuous_circleFourier freq ℓ).comp (continuous_id.sub continuous_const))

theorem mainWave_of_window (freq : ι → ℤ) (ℓ : ι → ℝ) (center : ℝ) (σ : ℂ)
    {n T r : ℝ} (hn : 0 < n) (hT : 0 < T) (hℓ : ∀ i, 0 ≤ ℓ i)
    (hf : ∀ i, 0 ≤ (freq i : ℝ) ∧ (freq i : ℝ) ≤ n)
    (hW : 0 < ∑ i, ℓ i) (hr : r ≤ 1 / (1000 * n)) (hσ : ‖σ‖ = 1)
    {t : UnitAddCircle} (ht : t ∈ closedBall (center : UnitAddCircle) r) :
    |‖mainWave freq ℓ T center σ t‖ - 6 * T / 5| ≤ T / 125 := by
  have htu : t - (center : UnitAddCircle) ∈ closedBall (0 : UnitAddCircle) r := by
    simpa [mem_closedBall, dist_eq_norm] using ht
  obtain ⟨u, hu, hue⟩ := exists_real_short_offset htu
  have h := mainPeak_of_real_offset freq ℓ σ hn hT hℓ hf hW (hu.trans hr) hσ
  simpa only [mainWave, hue] using h

/-- The feasible events imply all hypotheses of the deterministic band argument.
The noise budget includes all centers. The repair budget is a coefficient
energy multiplied by the sampling cap, so the repair may depend on all draws. -/
theorem windowBudgets_of_realization (freq : ι → ℤ) (cls : ι → κ)
    (ℓ ξ : ι → ℝ) (center : J → ℝ) (σ : J → ℂ) (s : Finset J)
    {n T B r A : ℝ} (hn : 0 < n) (hT : 0 < T) (hr₀ : 0 ≤ r)
    (hr : r ≤ 1 / 2) (hrn : r ≤ 1 / (1000 * n))
    (hℓ : ∀ i, 0 ≤ ℓ i) (hW : 0 < ∑ i, ℓ i)
    (hf : ∀ i, 0 ≤ (freq i : ℝ) ∧ (freq i : ℝ) ≤ n)
    (hσ : ∀ j ∈ s, ‖σ j‖ = 1)
    (G : Set UnitAddCircle)
    (hcount : (15 : ℝ) * s.card / 16 ≤
      (retained s r (fun j => (center j : UnitAddCircle))).card)
    (hgate : (∑ j ∈ s, volume.real (closedBall (center j : UnitAddCircle) r \ G)) ≤
      s.card * (2 * r) / 16)
    (hnoise : (∑ j ∈ s, ∫ t in closedBall (center j : UnitAddCircle) r,
      ‖circleFourier freq (fun i => ℓ i * (1 + ξ i)) t - mainWave freq ℓ T (center j) (σ j) t‖ ^ 2) ≤
      T ^ 2 * (s.card * (2 * r)) / 100000)
    (hcap : ‖∑ j ∈ s, samplingOperator freq ℓ (center j)‖ ≤ A)
    (hcorrection : (2 * r) * (A * (∑ i, ℓ i) * correctionEnergy cls ℓ ξ B) ≤
      T ^ 2 * (s.card * (2 * r)) / 100000) :
    RetainedWindowBudgets freq cls ℓ ξ G B T (s.card * (2 * r))
      (retained s r (fun j => (center j : UnitAddCircle)))
      (fun j => closedBall (center j : UnitAddCircle) r)
      (fun j => mainWave freq ℓ T (center j) (σ j)) := by
  let x (j : J) := (center j : UnitAddCircle)
  let keep := retained s r x
  have hkeep : keep ⊆ s := retained_subset s r x
  refine ⟨fun _ _ => measurableSet_closedBall, retained_pairwiseDisjoint s r x,
    retained_mass hr₀ hr s x hcount, (sum_retained_window_loss_le s r x G).trans hgate,
    fun j _ => continuous_mainWave freq ℓ T (center j) (σ j),
    fun j hj t ht => mainWave_of_window freq ℓ (center j) (σ j) hn hT hℓ hf hW hrn
      (hσ j (hkeep hj)) ht, ?_, ?_⟩
  · refine le_trans (sum_le_sum_of_subset_of_nonneg hkeep fun _ _ _ => ?_) hnoise
    exact integral_nonneg fun _ => sq_nonneg _
  · let z (i : ι) := centered cls ℓ ξ B i - ξ i
    have heq (t : UnitAddCircle) :
        circleFourier freq (correctedWeights cls ℓ ξ B) t -
          circleFourier freq (fun i => ℓ i * (1 + ξ i)) t =
        circleFourier freq (fun i => ℓ i * z i) t := by
      rw [circleFourier_correction, circleFourier]
    simp_rw [heq]
    have hI : ∀ j ∈ keep, closedBall (x j) r ⊆
        (fun u : UnitAddCircle => x j + u) '' closedBall 0 r := by
      intro j _
      rw [← shift_image_closedBall]
      rfl
    have h := sum_windowEnergy_le_of_sampling_cap s keep hkeep freq ℓ z center hℓ hW
      (closedBall 0 r) (fun j => closedBall (x j) r) measurableSet_closedBall hI hcap
    rw [volumeReal_window _ hr₀ hr] at h
    exact h.trans hcorrection

end

end ClassMassConditional
