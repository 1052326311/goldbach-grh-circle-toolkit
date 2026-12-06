import ClassMassBudgetScales
import ClassMassExperiment
import ClassMassProjectionBudget
import ClassMassWindowAssembly
import ClassMassWindowBridge

open MeasureTheory ProbabilityTheory Set Finset Metric Filter Topology
open scoped ENNReal

namespace ClassMassConditional

open ClassMassBudgetScales ClassMassExperiment ClassMassGateGeometry
  ClassMassSampling ClassMassProjectionBudget

noncomputable section

private theorem dim_le_of_freq {ι : Type*} [Fintype ι]
    (freq : ι → ℤ) (hfreq : Function.Injective freq) (n : ℕ)
    (hf : ∀ i, 1 ≤ freq i ∧ freq i ≤ (n : ℤ)) : Fintype.card ι ≤ n := by
  have h : Set.MapsTo freq (Set.univ : Set ι) (Set.Icc 1 (n : ℤ)) :=
    fun i _ => hf i
  let f (i : ι) : Set.Icc (1 : ℤ) n := ⟨freq i, h (mem_univ i)⟩
  have hf' : Function.Injective f := fun _ _ e => hfreq (congrArg Subtype.val e)
  have hcard := Fintype.card_le_of_injective f hf'
  simpa using hcard

private theorem integral_window_noise_eq {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    (freq : ι → ℤ) (ℓ : ι → ℝ) (T : ℝ) (centers : J → ℝ) (signs : J → Bool)
    (j : J) {r : ℝ} (hr : r < 1 / 2) :
    let a := 6 * T / (5 * ∑ i, ℓ i)
    let ξ := modulation freq a centers signs
    (∫ t in closedBall (centers j : UnitAddCircle) r,
      ‖circleFourier freq (fun i => ℓ i * (1 + ξ i)) t -
        mainWave freq ℓ T (centers j) (sign signs j : ℂ) t‖ ^ 2) =
      ∫ u in Icc (-r) r, ‖rawNoise freq ℓ a j u centers signs‖ ^ 2 := by
  intro a ξ
  let raw := circleFourier freq (fun i => ℓ i * (1 + ξ i))
  let peak := mainWave freq ℓ T (centers j) (sign signs j : ℂ)
  have hcont : Continuous (fun t => ‖raw t - peak t‖ ^ 2) :=
    (((continuous_circleFourier freq _).sub
      (continuous_mainWave freq ℓ T (centers j) (sign signs j : ℂ))).norm.pow 2)
  change (∫ t in closedBall (centers j : UnitAddCircle) r, ‖raw t - peak t‖ ^ 2) = _
  rw [ClassMassWindowBridge.integral_closedBall_eq_integral_offset (centers j) hr hcont]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u _
  apply congrArg (fun y : ℂ => ‖y‖ ^ 2)
  have ht : (↑(centers j + u) : UnitAddCircle) - (centers j : UnitAddCircle) = ↑u := by
    rw [QuotientAddGroup.mk_add, add_comm, add_sub_cancel_right]
  simp only [raw, peak, mainWave, ht, circleFourier_coe]
  exact spectrum_modulation_sub_peak_eq_rawNoise freq ℓ a j u centers signs

set_option maxHeartbeats 1200000 in
/-- Finite sampling-to-perturbation theorem. All deterministic and probability
inputs besides the matrix tail are explicit scalar inequalities. These are
discharged uniformly in the asymptotic theorem below. -/
theorem perturbedBand_finite_of_matrixChernoffFactor
    {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {D : ℝ} (hChernoff : MatrixChernoffUpperFactor D) (hD : 0 ≤ D)
    (freq : ι → ℤ) (hfreq : Function.Injective freq) (cls : ι → κ)
    (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i) (n M : ℕ)
    (hn : 0 < n) (hM : 0 < M) (hf : ∀ i, 1 ≤ freq i ∧ freq i ≤ (n : ℤ))
    (G E : Set UnitAddCircle) (hG : MeasurableSet G) (hE : MeasurableSet E)
    {H T A b lowerMass : ℝ} (hH : 0 < H) (hℓH : ∀ i, ℓ i ≤ H)
    (hT : 0 < T) (hA : 0 < A) (hb : 0 < b) (hbsmall : 2 * b < 1)
    (hW : 0 < ∑ i, ℓ i) (hg : 0 < volume.real G)
    {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hstable : ∀ u ∈ closedBall (0 : UnitAddCircle) (1 / (1000 * (n : ℝ))),
      volume (G \ (shift u ⁻¹' G)) ≤ ENNReal.ofReal η * volume G)
    (hexcluded : volume (E ∩ G) ≤ ENNReal.ofReal ε * volume G)
    (hηε : 16 * (η + ε) ≤ 1 / 8)
    (hsampling : (M : ℝ) * H / (volume.real G * ∑ i, ℓ i) ≤ A)
    (hmatrix : (D * (n : ℝ)) * (Real.exp 1 *
      ((M : ℝ) * H / (volume.real G * ∑ i, ℓ i)) / A) ^ A ≤ 1 / 4)
    (hcollision : 16 * ((M : ℝ) * (4 * (1 / (1000 * (n : ℝ))) / volume.real G)) ≤ 1 / 8)
    (hnoise : H * (∑ i, ℓ i) / (volume.real G * T ^ 2) +
      (4 * (6 / 5 : ℝ) ^ 2) * ((M : ℝ) * H / (volume.real G * ∑ i, ℓ i)) ≤
      (1 / 100000 : ℝ) / 8)
    (hrepair : let W := ∑ i, ℓ i
      let v := 4 * (6 * T / (5 * W)) ^ 2 * (M : ℝ)
      A * W / ((M : ℝ) * T ^ 2) * (clippingMoment W v b +
        v * H * (Finset.univ.image cls).card / volume.real G) ≤ (1 / 100000 : ℝ) / 8)
    (hlower : lowerMass ≤ (17 / 20 : ℝ) * ((M : ℝ) * (2 * (1 / (1000 * (n : ℝ)))))) :
    PerturbedBand freq cls ℓ (G \ E) T (2 * b * H) lowerMass := by
  classical
  let J := Fin M
  let s : Finset J := Finset.univ
  let : Nonempty J := Fin.pos_iff_nonempty.mp hM
  let W := ∑ i, ℓ i
  let g := volume.real G
  let r := 1 / (1000 * (n : ℝ))
  let a := 6 * T / (5 * W)
  let v := 4 * a ^ 2 * (M : ℝ)
  let V := (M : ℝ) * (2 * r)
  let μscale := (M : ℝ) * H / (g * W)
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hr : 0 < r := by dsimp [r]; positivity
  have hrquarter : r ≤ 1 / 4 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [r]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have hrhalf : r < 1 / 2 := hrquarter.trans_lt (by norm_num)
  have hva : 0 < a := by dsimp [a]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hμscale : 0 < μscale := by dsimp [μscale]; positivity
  have hs : s.card = M := by simp [s, J]
  have hsne : s.Nonempty := Finset.card_pos.mp (hs ▸ hM)
  let G₀ := ((↑) : ℝ → UnitAddCircle) ⁻¹' G ∩ Ioc 0 1
  have hG₀sub : G₀ ⊆ Ioc 0 1 := inter_subset_right
  have hG₀mu : volume G₀ = volume G := volume_real_gate hG
  have hG₀g : volume.real G₀ = g := by rw [measureReal_def, hG₀mu]; rfl
  have hG₀pos : volume G₀ ≠ 0 := by
    intro hz
    have h : 0 < g := hg
    rw [← hG₀g, measureReal_def, hz, ENNReal.toReal_zero] at h
    exact (lt_irrefl _ h)
  have hG₀finite : volume G₀ ≠ ∞ := hG₀mu ▸ measure_ne_top volume G
  let ρ := centerLaw J G₀
  let Q := signLaw J
  let P := jointLaw J G₀
  let : IsProbabilityMeasure ρ := isProbabilityMeasure_centerLaw J hG₀pos hG₀finite
  let : IsProbabilityMeasure P := isProbabilityMeasure_jointLaw J hG₀pos hG₀finite
  let Z := (J → ℝ) × (J → Bool)
  let c (j : J) (z : Z) := z.1 j
  let x (j : J) (z : Z) := (c j z : UnitAddCircle)
  have hc (j : J) : Measurable (c j) := (measurable_pi_apply j).comp measurable_fst
  have hx (j : J) : Measurable (x j) := AddCircle.measurable_mk'.comp (hc j)
  have hind : iIndepFun c P := iIndepFun_joint_center J hG₀pos hG₀finite
  have hxind : iIndepFun x P := hind.comp (fun _ => ((↑) : ℝ → UnitAddCircle))
    (fun _ => AddCircle.measurable_mk')
  have hmap (j : J) : P.map (x j) = ClassMassGateGeometry.gateLaw G := by
    change P.map (((↑) : ℝ → UnitAddCircle) ∘ c j) = _
    rw [← Measure.map_map AddCircle.measurable_mk' (hc j),
      (measurePreserving_joint_center J G₀ hG₀pos hG₀finite j).map_eq]
    exact map_real_gateLaw hG
  let bad : Set Z := {z | A ≤ ‖∑ j ∈ s, samplingOperator freq ℓ (c j z)‖}
  let collisionBad : Set Z := {z | (retained s r (fun j => x j z)).card < (15 : ℝ) * s.card / 16}
  let gateBad : Set Z := {z | (s.card : ℝ) * (2 * r) / 16 <
    ∑ j ∈ s, volume.real (closedBall (x j z) r \ (G \ E))}
  have hexp : ‖∑ j, ∫ z, samplingOperator freq ℓ (c j z) ∂P‖ ≤ μscale := by
    dsimp only [c, P]
    simp_rw [integral_joint_center_eq_setAverage J hG₀pos hG₀finite _
      (continuous_samplingOperator freq ℓ).aestronglyMeasurable]
    have h := norm_sum_samplingExpectation_le s freq hfreq ℓ (fun i => (hℓ i).le)
      hW H hH.le hℓH hG₀sub
    simpa only [hG₀g, hs, μscale, s] using h
  have hbad : P.real bad ≤ 1 / 4 := by
    have h := sampling_tail_of_matrixChernoff hChernoff P freq ℓ c hc hind
      (fun i => (hℓ i).le) hW hμscale hsampling hexp
    have hd : (Fintype.card ι : ℝ) ≤ n := by exact_mod_cast dim_le_of_freq freq hfreq n hf
    have htailMul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hD)
      (Real.rpow_nonneg (by positivity : 0 ≤ Real.exp 1 * μscale / A) A)
    change P.real {z | A ≤ ‖∑ j, samplingOperator freq ℓ (c j z)‖} ≤ _
    exact h.trans (htailMul.trans hmatrix)
  have hcollisionBad : P.real collisionBad ≤ 1 / 8 := by
    have h := measure_insufficient_retained_le P hrquarter s hsne x
      (fun j _ => hx j) (fun _ _ _ _ hij => hxind.indepFun hij) (fun j _ => hmap j)
    have hg0 : volume G ≠ 0 := hG₀mu ▸ hG₀pos
    have hfinite : 16 * ((s.card : ℝ≥0∞) * (ENNReal.ofReal (4 * r) / volume G)) ≠ ∞ :=
      ENNReal.mul_ne_top (by norm_num)
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.div_ne_top ENNReal.ofReal_ne_top hg0))
    have h' := ENNReal.toReal_mono hfinite h
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal
      (by positivity : 0 ≤ 4 * r), ENNReal.toReal_natCast] at h'
    simpa only [collisionBad, measureReal_def] using
      h'.trans (by simpa [hs, r, measureReal_def] using hcollision)
  have hgateBad : P.real gateBad ≤ 1 / 8 := by
    have hg0 : volume G ≠ 0 := hG₀mu ▸ hG₀pos
    have h := measure_excess_window_loss_le P hG hE hg0 hr hrhalf.le s hsne x
      (fun j _ => hx j) (fun j _ => hmap j) hstable hexcluded
    have h' := ENNReal.toReal_mono (by finiteness) h
    rw [ENNReal.toReal_mul, ← ENNReal.ofReal_add hη hε,
      ENNReal.toReal_ofReal (add_nonneg hη hε)] at h'
    exact h'.trans (by simpa using hηε)
  let noise : Z → ℝ := rawNoiseMeanSq freq ℓ a r T
  let ξ (z : Z) : ι → ℝ := modulation freq a z.1 z.2
  let scale := A * W / ((M : ℝ) * T ^ 2)
  let correction (z : Z) := scale * correctionEnergy cls ℓ (ξ z) b
  have hnMean : SmallMean P noise (1 / 100000) := by
    refine ⟨ae_of_all _ (rawNoiseMeanSq_nonneg freq ℓ a hr.le T),
      integrable_rawNoiseMeanSq freq ℓ a r T hG₀pos hG₀finite, ?_⟩
    have h := integral_rawNoiseMeanSq_le_weight_cap (J := J) freq hfreq ℓ H (fun i => (hℓ i).le)
      hℓH hW hr hT hG₀sub hG₀pos hG₀finite
    dsimp only at h
    have ha : (6 / 5 : ℝ) * T / (∑ i, ℓ i) = a := by
      dsimp [a, W]
      field_simp
    rw [ha] at h
    refine h.trans ?_
    have hcard : Fintype.card J = M := Fintype.card_fin _
    rw [hcard, hG₀g]
    norm_num at hnoise ⊢
    exact hnoise
  have hξ (z : Z) : ξ z = plantedCosines s freq (2 * a)
      (fun j (p : J → ℝ) => p j) (fun j p => sign p j) z.1 z.2 := by
    funext i
    simp only [ξ, modulation, plantedCosines, s, Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have hvol (j : J) : MeasurePreserving (fun z : J → ℝ => z j) ρ
      ((volume G₀)⁻¹ • volume.restrict G₀) :=
    measurePreserving_center J hG₀pos hG₀finite j
  have hmem (i : ι) : MemLp (fun z : Z => ξ z i) 2 P := by
    simp_rw [hξ]
    exact memLp_plantedCosines_prod (ρ := ρ) (μ := Q) s freq (2 * a)
      (fun j (z : J → ℝ) => z j) (fun j z => sign z j)
      (fun j _ => measurable_pi_apply j) (measurable_sign J)
      (fun j _ z => sign_sq J z j) i
  have hproxy : (2 * a) ^ 2 * (s.card : ℝ) = v := by rw [hs]; dsimp [v]; ring
  have hcorrMean : SmallMean P correction (1 / 100000) := by
    have hscale : 0 ≤ scale := by dsimp [scale]; positivity
    refine ⟨ae_of_all _ (fun z => mul_nonneg hscale (sum_nonneg
      (fun i _ => mul_nonneg (hℓ i).le (sq_nonneg _)))), ?_, ?_⟩
    · exact (integrable_centeredClipped_error cls ℓ ξ hmem hb.le).const_mul scale
    · have h := integral_correctionEnergy_fibers_le (ρ := ρ) (μ := Q) cls ℓ freq hfreq
        hℓ H hℓH s (2 * a) hG₀sub (fun j (z : J → ℝ) => z j)
        (fun j z => sign z j) (fun j _ => hvol j) (iIndepFun_sign J)
        (measurable_sign J) (fun j _ z => sign_sq J z j)
        (fun j _ => integral_sign J j) hb hv hproxy.le
      change (∫ z, scale * correctionEnergy cls ℓ (ξ z) b ∂P) ≤ _
      rw [integral_const_mul]
      simp_rw [hξ]
      refine (mul_le_mul_of_nonneg_left h hscale).trans ?_
      rw [hproxy, hG₀g]
      exact hrepair
  have hfreqReal (i : ι) : 0 ≤ (freq i : ℝ) ∧ (freq i : ℝ) ≤ n := by
    exact ⟨by exact_mod_cast ((show (0 : ℤ) ≤ 1 by norm_num).trans (hf i).1),
      by exact_mod_cast (hf i).2⟩
  have hsign (j : J) (z : Z) : ‖(sign z.2 j : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, sign_sq J]; norm_num)
  have hV' : 0 < (s.card : ℝ) * (2 * r) := by rw [hs]; exact hV
  have hlower' : lowerMass ≤ 17 * (s.card * (2 * r)) / 20 := by
    rw [hs]
    convert hlower using 1
    dsimp [r]
    ring
  refine perturbedBand_of_joint_budgets P freq cls ℓ hℓ hℓH (G \ E) (hG.diff hE)
    hb.le hbsmall hT hV' hlower'
    bad collisionBad gateBad noise correction hbad hcollisionBad hgateBad hnMean hcorrMean
    ξ (fun z => retained s r (fun j => x j z))
    (fun z j => closedBall (x j z) r)
    (fun z j => mainWave freq ℓ T (c j z) (sign z.2 j : ℂ)) ?_
  intro z hzb hzc hzg hzn hzw
  have hnc : (15 : ℝ) * s.card / 16 ≤ (retained s r (fun j => x j z)).card :=
    le_of_not_gt (show ¬ ((retained s r (fun j => x j z)).card : ℝ) < 15 * s.card / 16 from hzc)
  have hng : (∑ j ∈ s, volume.real (closedBall (x j z) r \ (G \ E))) ≤ s.card * (2 * r) / 16 :=
    le_of_not_gt (show ¬ s.card * (2 * r) / 16 <
      ∑ j ∈ s, volume.real (closedBall (x j z) r \ (G \ E)) from hzg)
  have hcap : ‖∑ j ∈ s, samplingOperator freq ℓ (c j z)‖ ≤ A :=
    (lt_of_not_ge (show ¬ A ≤ ‖∑ j ∈ s, samplingOperator freq ℓ (c j z)‖ from hzb)).le
  refine windowBudgets_of_realization freq cls ℓ (ξ z) (fun j => c j z)
    (fun j => (sign z.2 j : ℂ)) s hnr hT hr.le hrhalf.le (by rfl)
    (fun i => (hℓ i).le) hW hfreqReal (fun j _ => hsign j z) (G \ E) hnc hng
    ?_ hcap ?_
  · have heq :
        (∑ j ∈ s, ∫ t in closedBall (x j z) r,
          ‖circleFourier freq (fun i => ℓ i * (1 + ξ z i)) t -
            mainWave freq ℓ T (c j z) (sign z.2 j : ℂ) t‖ ^ 2) =
        ∑ j ∈ s, ∫ u in Icc (-r) r, ‖rawNoise freq ℓ a j u z.1 z.2‖ ^ 2 :=
      sum_congr rfl fun j _ => integral_window_noise_eq freq ℓ T z.1 z.2 j hrhalf
    change (∑ j ∈ s, ∫ t in closedBall (x j z) r,
      ‖circleFourier freq (fun i => ℓ i * (1 + ξ z i)) t -
        mainWave freq ℓ T (c j z) (sign z.2 j : ℂ) t‖ ^ 2) ≤ _
    rw [heq]
    have hd : 0 < 2 * r * (Fintype.card J : ℝ) * T ^ 2 := by
      simpa [J] using (show 0 < 2 * r * (M : ℝ) * T ^ 2 by positivity)
    have hnlt := (div_lt_iff₀ hd).mp hzn
    change (∑ j, ∫ u in Icc (-r) r, ‖rawNoise freq ℓ a j u z.1 z.2‖ ^ 2) < _ at hnlt
    rw [hs]
    refine hnlt.le.trans_eq ?_
    rw [Fintype.card_fin]
    ring
  · have hden : 0 < (M : ℝ) * T ^ 2 := by positivity
    have hh : A * W * correctionEnergy cls ℓ (ξ z) b <
        (1 / 100000 : ℝ) * ((M : ℝ) * T ^ 2) := by
      apply (div_lt_iff₀ hden).mp
      simpa only [correction, scale, div_mul_eq_mul_div] using hzw
    change 2 * r * (A * W * correctionEnergy cls ℓ (ξ z) b) ≤
      T ^ 2 * (s.card * (2 * r)) / 100000
    rw [hs]
    calc
      _ ≤ (2 * r) * ((1 / 100000 : ℝ) * ((M : ℝ) * T ^ 2)) :=
        mul_le_mul_of_nonneg_left hh.le (by positivity)
      _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- The general asymptotic class-mass obstruction, conditional only on the
matrix Chernoff tail beyond the mathematical hypotheses of the paper. The
constant and the threshold in `n` work for every eligible prescribed
partition. -/
theorem classMassObstruction_of_matrixChernoffFactor
    {D : ℝ} (hChernoff : MatrixChernoffUpperFactor D) (hD : 0 ≤ D) (hD₂ : D ≤ 2)
    (I : ℕ → Type) [∀ n, Fintype (I n)]
    (freq : (n : ℕ) → I n → ℤ) (ℓ : (n : ℕ) → I n → ℝ)
    (T : ℕ → ℝ) (G E : ℕ → Set UnitAddCircle) (η εgate : ℕ → ℝ)
    {K α τ ε w₀ w₁ t₀ t₁ g₀ : ℝ}
    (hK : 0 < K) (hgap : 1 + α < τ) (hτ : τ < 2) (hε : 0 < ε)
    (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (hg₀ : 0 < g₀)
    (hdata : ∀ᶠ n : ℕ in atTop, Function.Injective (freq n) ∧
      (∀ i, 1 ≤ freq n i ∧ freq n i ≤ (n : ℤ)) ∧
      (∀ i, 0 < ℓ n i ∧ ℓ n i ≤ logScale n) ∧
      MeasurableSet (G n) ∧ MeasurableSet (E n))
    (hw : ∀ᶠ n : ℕ in atTop, w₀ * n ≤ (∑ i, ℓ n i) ∧ (∑ i, ℓ n i) ≤ w₁ * n)
    (ht : ∀ᶠ n : ℕ in atTop, 0 < T n ∧ t₀ * (n : ℝ) ^ τ * logScale n ^ 4 ≤ T n ^ 2 ∧
      T n ^ 2 ≤ t₁ * (n : ℝ) ^ τ * logScale n ^ 4)
    (hg : ∀ᶠ n : ℕ in atTop, g₀ * (n : ℝ) ^ (-α) ≤ volume.real (G n))
    (hηlim : Tendsto η atTop (𝓝 0)) (hεlim : Tendsto εgate atTop (𝓝 0))
    (hgeometry : ∀ᶠ n : ℕ in atTop, 0 ≤ η n ∧ 0 ≤ εgate n ∧
      (∀ u ∈ closedBall (0 : UnitAddCircle) (1 / (1000 * (n : ℝ))),
        volume (G n \ (shift u ⁻¹' G n)) ≤ ENNReal.ofReal (η n) * volume (G n)) ∧
      volume (E n ∩ G n) ≤ ENNReal.ofReal (εgate n) * volume (G n)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (κ : Type) [DecidableEq κ] (cls : I n → κ),
      ((Finset.univ.image cls).card : ℝ) ≤ (n : ℝ) ^ (1 - α - ε) →
      PerturbedBand (freq n) cls (ℓ n) (G n \ E n) (T n) C
        (K * n / (T n ^ 2 * logScale n ^ 2)) := by
  obtain ⟨A, B, hA, hB, hscales⟩ := budgets_eventually hK hgap hτ hε
    (show 0 < (1 / 10000000 : ℝ) by norm_num) hw₀ hw₁ ht₀ ht₁ hg₀ hw ht hg
  have hηε : ∀ᶠ n : ℕ in atTop, η n + εgate n < 1 / 128 := by
    have hl : Tendsto (fun n => η n + εgate n) atTop (𝓝 (0 : ℝ)) := by
      simpa only [add_zero] using hηlim.add hεlim
    have he : ∀ᶠ x : ℝ in 𝓝 0, x < 1 / 128 :=
      Iio_mem_nhds (show (0 : ℝ) < 1 / 128 by norm_num)
    exact hl.eventually he
  refine ⟨2 * B, by positivity, ?_⟩
  filter_upwards [hdata, hscales, hgeometry, hηε] with n hdata hs hgeo hsmall
  intro κ _ cls hcard
  obtain ⟨hinj, hf, hweights, hG, hE⟩ := hdata
  obtain ⟨hη, hεg, hstable, hexcluded⟩ := hgeo
  let d := (Finset.univ.image cls).card
  have hb := hs d hcard
  let H := logScale n
  let W := ∑ i, ℓ n i
  let M := sampleCount K n (T n)
  let b := B / H
  have hH : 0 < H := (show 0 < 2 * B by positivity).trans hb.clip_lt_half
  have hclip : 2 * b < 1 := by
    change 2 * (B / H) < 1
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hH).mpr (by simpa using hb.clip_lt_half)
  have hbconst : 2 * b * H = 2 * B := by dsimp [b]; field_simp
  rw [← hbconst]
  refine perturbedBand_finite_of_matrixChernoffFactor hChernoff hD (freq n) hinj cls (ℓ n)
    (fun i => (hweights i).1) n M hb.n_pos hb.count_pos hf (G n) (E n) hG hE
    hH (fun i => (hweights i).2) hb.T_pos hA (by dsimp [b]; positivity) hclip
    hb.W_pos hb.gate_pos hη hεg hstable hexcluded (by linarith) hb.sampling_le_threshold
    ?_ ?_ ?_ ?_ ?_
  · rw [mul_assoc]
    calc
      _ ≤ D * (1 / 10000000 : ℝ) := mul_le_mul_of_nonneg_left hb.chernoff.le hD
      _ ≤ 2 * (1 / 10000000 : ℝ) := mul_le_mul_of_nonneg_right hD₂ (by norm_num)
      _ ≤ _ := by norm_num
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast hb.n_pos
    have hg' := hb.gate_pos
    have hcoeff : 16 * ((M : ℝ) * (4 * (1 / (1000 * (n : ℝ))) / volume.real (G n))) =
        (16 * 4 / 1000 : ℝ) * ((M : ℝ) / ((n : ℝ) * volume.real (G n))) := by
      field_simp
    rw [hcoeff]
    exact (mul_le_mul_of_nonneg_left hb.collision.le (by norm_num)).trans (by norm_num)
  · have h₁ := hb.base_noise.le
    have h₂ := hb.sampling.le
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show (0 : ℝ) ≤ 4 * (6 / 5 : ℝ) ^ 2 by norm_num)
    exact (add_le_add h₁ h₃).trans (by norm_num)
  · have ha : 6 * T n / (5 * W) = plantingAmplitude (T n) W := by
      unfold plantingAmplitude
      field_simp
    change A * W / ((M : ℝ) * T n ^ 2) *
      (clippingMoment W (4 * (6 * T n / (5 * W)) ^ 2 * (M : ℝ)) b +
        (4 * (6 * T n / (5 * W)) ^ 2 * (M : ℝ)) * H * d / volume.real (G n)) ≤ _
    rw [ha]
    exact hb.correction.le.trans (by norm_num)
  · refine hb.half_window.le.trans ?_
    rw [show windowRadius = (1 / 1000 : ℝ) from rfl]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hb.n_pos
    have hM' : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
    field_simp
    linarith

/-- The original conditional entry point with the dimension prefactor. -/
abbrev classMassObstruction_of_matrixChernoff (hChernoff : MatrixChernoffUpper) :=
  @classMassObstruction_of_matrixChernoffFactor 1 hChernoff (by norm_num) (by norm_num)

/-- The finite band estimate with the dimension prefactor. -/
abbrev perturbedBand_finite_of_matrixChernoff {ι κ : Type} [Fintype ι] [DecidableEq κ]
    (hChernoff : MatrixChernoffUpper) :=
  @perturbedBand_finite_of_matrixChernoffFactor ι κ _ _ 1 hChernoff (by norm_num)

end

end ClassMassConditional
