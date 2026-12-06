import ClassMassChernoffTransport
import ClassMassPrimeObstruction

/-! End-to-end class-mass obstructions using the proved matrix tail. -/

open Filter MeasureTheory Metric Set Topology

namespace ClassMassConditional

open ClassMassBudgetScales ClassMassGateGeometry

/-- The asymptotic class-mass obstruction, using the proved matrix Chernoff
bound after viewing the complex sampling operators as real operators. -/
theorem classMassObstruction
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
        (K * n / (T n ^ 2 * logScale n ^ 2)) :=
  classMassObstruction_of_matrixChernoffFactor
    ClassMassChernoffTransport.matrixChernoffUpper_factor_two (by norm_num) (by norm_num)
    I freq ℓ T G E η εgate hK hgap hτ hε hw₀ hw₁ ht₀ ht₁ hg₀
    hdata hw ht hg hηlim hεlim hgeometry

end ClassMassConditional

namespace ClassMassPrimeObstruction

open ClassMassConditional ClassMassPrimeScales

/-- The prime half-layer obstruction, including the binary gate construction
and allowed measurable exclusions. -/
theorem primeHalfLayer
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
              ‖circleFourier (primeFrequency n) w t‖ ^ 2 < 2 * halfLayerSquare n}) :=
  primeHalfLayer_of_matrixChernoffFactor
    ClassMassChernoffTransport.matrixChernoffUpper_factor_two (by norm_num) (by norm_num)
    E hE hEsmall hK hε

end ClassMassPrimeObstruction
