import ClassMassGoodBlocks
import ClassMassObstruction
import ClassMassPrimeScales

/-! The class-mass obstruction specialized to the binary half-layer and high prime support. -/

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal symmDiff

namespace ClassMassPrimeObstruction

open ClassMassConditional ClassMassGateGeometry ClassMassGatePacking ClassMassPrimeScales

noncomputable section

abbrev PrimeIndex (n : ℕ) := {p : ℕ // p ∈ primeSupport n}

def primeFrequency (n : ℕ) (p : PrimeIndex n) : ℤ := p.val

def primeWeight (n : ℕ) (p : PrimeIndex n) : ℝ := Real.log p.val

/-- The strict binary cosine band, expressed for every real representative of a point. -/
def binaryBand (n : ℕ) : Set UnitAddCircle :=
  {t | ∀ x : ℝ, (x : UnitAddCircle) = t →
    (1 / 2 : ℝ) * digitLength n < bandCos (digitLength n) x ∧
      bandCos (digitLength n) x < (51 / 100 : ℝ) * digitLength n}

private def gateData (g₀ : ℝ) (η : ℕ → ℝ) (n : ℕ) (G : Set UnitAddCircle) : Prop :=
  MeasurableSet G ∧ g₀ * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ volume.real G ∧ G ⊆ binaryBand n ∧
    ∀ u ∈ closedBall (0 : UnitAddCircle) (1 / (1000 * (n : ℝ))),
      volume (G \ (shift u ⁻¹' G)) ≤ ENNReal.ofReal (η n) * volume G

/-- The long-block construction supplies a single family of measurable gates, with uniform
power-scale mass, digital containment, and vanishing relative translation loss. -/
theorem exists_binary_gate_family : ∃ (g₀ : ℝ) (η : ℕ → ℝ) (G : ℕ → Set UnitAddCircle),
    0 < g₀ ∧ Tendsto η atTop (𝓝 0) ∧ (∀ n, 0 ≤ η n) ∧
      ∀ᶠ n : ℕ in atTop, MeasurableSet (G n) ∧
        g₀ * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ volume.real (G n) ∧ G n ⊆ binaryBand n ∧
        ∀ u ∈ closedBall (0 : UnitAddCircle) (1 / (1000 * (n : ℝ))),
          volume (G n \ (shift u ⁻¹' G n)) ≤ ENNReal.ofReal (η n) * volume (G n) := by
  classical
  obtain ⟨b₀, hblocks⟩ := ClassMassGoodBlocks.exists_goodBlocks
  let m := b₀ + 1
  have hm : 0 < m := by dsimp [m]; omega
  obtain ⟨good, hcodes, hcard, hblock⟩ := hblocks (3 * m) (by dsimp [m]; omega)
  have hcard' : 2 ^ (2 * m) ≤ good.card := by
    rwa [show 2 * (3 * m) / 3 = 2 * m by omega] at hcard
  let η (n : ℕ) : ℝ := ((2 : ℝ) ^ (3 * m + 1) / 250) * (n : ℝ) ^ (-(1 / 2 : ℝ))
  let g₀ : ℝ := ((2 : ℝ) ^ (m + 1))⁻¹
  have hgood : ∀ᶠ n : ℕ in atTop, ∃ G : Set UnitAddCircle, gateData g₀ η n G := by
    filter_upwards [eventually_binary_gate_of_good_blocks hm hcodes hcard' hblock] with n h
    obtain ⟨G, hG, hmass, hband, hstable⟩ := h
    refine ⟨G, hG, hmass, ?_, ?_⟩
    · intro t ht x hxt
      exact hband x (by rwa [hxt])
    · intro u hu
      obtain ⟨v, hv, hvu⟩ := exists_real_short_offset hu
      let s := (fun t : UnitAddCircle => t + (v : UnitAddCircle)) ⁻¹' G
      have hs : shift u ⁻¹' G = s := by
        ext t
        simp [s, hvu, add_comm]
      rw [hs]
      refine (measure_mono (show G \ s ⊆ G ∆ s from ?_)).trans (hstable v hv)
      intro t ht
      exact Or.inl ht
  let G (n : ℕ) : Set UnitAddCircle :=
    if h : ∃ S : Set UnitAddCircle, gateData g₀ η n S then Classical.choose h else ∅
  refine ⟨g₀, η, G, by dsimp [g₀]; positivity, tendsto_packed_translation_envelope m,
    by intro n; dsimp [η]; positivity, ?_⟩
  filter_upwards [hgood] with n hn
  have hn' : gateData g₀ η n (G n) := by
    simpa only [G, dite_eq_left hn] using Classical.choose_spec hn
  exact hn'

private theorem prime_weight_sum (n : ℕ) : ∑ p : PrimeIndex n, primeWeight n p = primeMass n :=
  Finset.sum_coe_sort (primeSupport n) (fun p : ℕ => Real.log p)

/-- The general class-mass construction applied to the precise logarithmic prime support and
binary half-layer. The input exclusion may be any measurable set family of size `o(n⁻¹ᐟ⁶)`. -/
theorem primeHalfLayer_of_matrixChernoffFactor {D : ℝ}
    (hChernoff : MatrixChernoffUpperFactor D) (hD : 0 ≤ D) (hD₂ : D ≤ 2)
    (E : ℕ → Set UnitAddCircle) (hE : ∀ᶠ n : ℕ in atTop, MeasurableSet (E n))
    (hEsmall : Tendsto (fun n : ℕ => volume.real (E n) / (n : ℝ) ^ (-(1 / 6 : ℝ)))
      atTop (𝓝 0)) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (κ : Type) [DecidableEq κ] (cls : PrimeIndex n → κ),
      ((Finset.univ.image cls).card : ℝ) ≤ (n : ℝ) ^ (1 - 1 / 6 - ε : ℝ) →
      ∃ w : PrimeIndex n → ℝ,
        (∀ p, 0 < w p) ∧ (∀ p, |w p - Real.log p.val| ≤ C) ∧
        (∀ c, (∑ p ∈ Finset.univ.filter (fun p => cls p = c), w p) =
          ∑ p ∈ Finset.univ.filter (fun p => cls p = c), Real.log p.val) ∧
        K * n / (halfLayerSquare n * logHeight n ^ 2) <
          volume.real ((binaryBand n \ E n) ∩ {t |
            halfLayerSquare n < ‖circleFourier (primeFrequency n) w t‖ ^ 2 ∧
              ‖circleFourier (primeFrequency n) w t‖ ^ 2 < 2 * halfLayerSquare n}) := by
  classical
  obtain ⟨g₀, η, G, hg₀, hηlim, hη, hG⟩ := exists_binary_gate_family
  let εgate (n : ℕ) : ℝ := (volume.real (E n) / (n : ℝ) ^ (-(1 / 6 : ℝ))) / g₀
  have hεlim : Tendsto εgate atTop (𝓝 0) := by
    simpa only [εgate, zero_div] using hEsmall.div_const g₀
  have hdata : ∀ᶠ n : ℕ in atTop, Function.Injective (primeFrequency n) ∧
      (∀ i, 1 ≤ primeFrequency n i ∧ primeFrequency n i ≤ (n : ℤ)) ∧
      (∀ i, 0 < primeWeight n i ∧ primeWeight n i ≤ ClassMassBudgetScales.logScale n) ∧
      MeasurableSet (G n) ∧ MeasurableSet (E n) := by
    filter_upwards [hG, hE] with n hGn hEn
    refine ⟨?_, ?_, ?_, hGn.1, hEn⟩
    · intro p q heq
      have h : (p.val : ℤ) = q.val := heq
      exact Subtype.ext (by exact_mod_cast h)
    · intro p
      have hp := prime_weights p.property
      unfold primeFrequency
      exact ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2.1⟩
    · exact fun p => (prime_weights p.property).2.2
  have hW : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * n ≤ (∑ i, primeWeight n i) ∧
      (∑ i, primeWeight n i) ≤ 2 * n := by
    simpa only [prime_weight_sum] using eventually_primeMass_bounds
  have hgeo : ∀ᶠ n : ℕ in atTop, 0 ≤ η n ∧ 0 ≤ εgate n ∧
      (∀ u ∈ closedBall (0 : UnitAddCircle) (1 / (1000 * (n : ℝ))),
        volume (G n \ (shift u ⁻¹' G n)) ≤ ENNReal.ofReal (η n) * volume (G n)) ∧
      volume (E n ∩ G n) ≤ ENNReal.ofReal (εgate n) * volume (G n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hG] with n hn hGn
    have hε₀ : 0 ≤ εgate n := div_nonneg (div_nonneg measureReal_nonneg (by positivity)) hg₀.le
    refine ⟨hη n, hε₀, hGn.2.2.2, ?_⟩
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))).1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε₀]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc
      volume.real (E n ∩ G n) ≤ volume.real (E n) := measureReal_mono inter_subset_left
      _ = εgate n * (g₀ * (n : ℝ) ^ (-(1 / 6 : ℝ))) := by
        dsimp [εgate]
        have hpos : 0 < (n : ℝ) ^ (-(1 / 6 : ℝ)) := by positivity
        field_simp
      _ ≤ εgate n * volume.real (G n) := mul_le_mul_of_nonneg_left hGn.2.1 hε₀
  obtain ⟨C, hC, hc⟩ := classMassObstruction_of_matrixChernoffFactor hChernoff hD hD₂ PrimeIndex
    primeFrequency primeWeight halfLayerAmplitude G E η εgate
    (α := 1 / 6) (τ := 5 / 4) (w₀ := 1 / 2) (w₁ := 2) (t₀ := 1 / 2) (t₁ := 1)
    hK (by norm_num) (by norm_num) hε
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 1) hg₀ hdata hW
    (by simpa only [one_mul, ClassMassBudgetScales.logScale, logHeight] using
      eventually_halfLayerAmplitude_bounds)
    (hG.mono fun _ hn => hn.2.1) hηlim hεlim hgeo
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), hG, hc] with n hn hGn hc
  intro κ _ cls hcard
  obtain ⟨w, hw, hwC, hclass, hmass⟩ := hc κ cls hcard
  rw [halfLayerAmplitude_sq] at hmass
  refine ⟨w, hw, hwC, hclass, hmass.trans_le (measureReal_mono ?_)⟩
  intro t ht
  refine ⟨⟨hGn.2.2.1 ht.1.1, ht.1.2⟩, ?_⟩
  apply halfLayerSquare_band hn
  · convert ht.2.1 using 1
    ring
  · convert ht.2.2 using 1
    ring

#print axioms exists_binary_gate_family
/-- The original conditional prime half-layer entry point. -/
abbrev primeHalfLayer_of_matrixChernoff (hChernoff : MatrixChernoffUpper) :=
  @primeHalfLayer_of_matrixChernoffFactor 1 hChernoff (by norm_num) (by norm_num)

#print axioms primeHalfLayer_of_matrixChernoff

end

end ClassMassPrimeObstruction
