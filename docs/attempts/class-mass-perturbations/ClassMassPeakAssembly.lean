import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deterministic parts of the class-mass perturbation argument. -/

open scoped BigOperators
open Finset MeasureTheory Set

namespace ClassMassPeakAssembly

/-- A realization avoiding every bad event exists when the sum of their
probabilities is below one. No independence between bad events is required. -/
theorem exists_avoiding_bad_events {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (events : Finset ι)
    (bad : ι → Set Ω) (hbudget : (∑ i ∈ events, P (bad i)) < 1) :
    ∃ ω, ∀ i ∈ events, ω ∉ bad i := by
  by_contra! hempty
  have hcover : (⋃ i ∈ events, bad i) = Set.univ := by
    ext ω
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨i, hi, hbad⟩ := hempty ω
    exact ⟨i, hi, hbad⟩
  have h := (measure_biUnion_finset_le (μ := P) events bad).trans_lt hbudget
  rw [hcover, measure_univ] at h
  exact (lt_irrefl _ h)

section Windows

variable {X ι : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Integrate a sampling bound over a common offset interval. Each retained window is
contained in the corresponding translate of the interval. The same inequality is valid for
any realization of the centres and of the tested function. -/
theorem sum_window_energy_le_of_common_offset
    (s : Finset ι) (U : ι → Set X) (I : Set X) (shift : ι → X ≃ᵐ X)
    (f : ι → X → ℂ) (B : ℝ) (hI : MeasurableSet I)
    (hshift : ∀ i ∈ s, MeasurePreserving (shift i) μ μ)
    (hsub : ∀ i ∈ s, U i ⊆ shift i '' I)
    (hInt : ∀ i ∈ s, Integrable (fun t => ‖f i t‖ ^ 2) μ)
    (hbound : ∀ u ∈ I, ∑ i ∈ s, ‖f i (shift i u)‖ ^ 2 ≤ B) :
    (∑ i ∈ s, ∫ t in U i, ‖f i t‖ ^ 2 ∂μ) ≤ μ.real I * B := by
  have hoffset (i) (hi : i ∈ s) :
      IntegrableOn (fun u => ‖f i (shift i u)‖ ^ 2) I μ := by
    exact ((hshift i hi).integrable_comp_of_integrable (hInt i hi)).integrableOn
  calc
    _ ≤ ∑ i ∈ s, ∫ t in (shift i '' I), ‖f i t‖ ^ 2 ∂μ :=
      Finset.sum_le_sum fun i hi => setIntegral_mono_set (hInt i hi).integrableOn
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ hx => hsub i hi hx)
    _ = ∑ i ∈ s, ∫ u in I, ‖f i (shift i u)‖ ^ 2 ∂μ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (hshift i hi).setIntegral_image_emb (shift i).measurableEmbedding
        (fun t => ‖f i t‖ ^ 2) I
    _ = ∫ u in I, ∑ i ∈ s, ‖f i (shift i u)‖ ^ 2 ∂μ :=
      (integral_finsetSum s hoffset).symm
    _ ≤ ∫ _ in I, B ∂μ :=
      setIntegral_mono_on (integrable_finsetSum s hoffset) (integrable_const _) hI hbound
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

private theorem measure_bad_mul_sq_le {U : Set X} (hU : MeasurableSet U)
    {f : X → ℂ} (hf : Measurable f) (hi : IntegrableOn (fun x => ‖f x‖ ^ 2) U μ)
    {r : ℝ} (hr : 0 ≤ r) :
    r ^ 2 * μ.real (U ∩ {x | r ≤ ‖f x‖}) ≤ ∫ x in U, ‖f x‖ ^ 2 ∂μ := by
  let B := U ∩ {x | r ≤ ‖f x‖}
  have hB : MeasurableSet B := hU.inter (measurableSet_le measurable_const hf.norm)
  have hBU : B ⊆ U := inter_subset_left
  calc
    r ^ 2 * μ.real B = ∫ _ in B, r ^ 2 ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in B, ‖f x‖ ^ 2 ∂μ := by
      exact setIntegral_mono_ae_restrict (integrable_const _) (hi.mono_set hBU)
        ((ae_restrict_mem hB).mono fun x hx => pow_le_pow_left₀ hr hx.2 2)
    _ ≤ ∫ x in U, ‖f x‖ ^ 2 ∂μ :=
      setIntegral_mono_set hi (Filter.Eventually.of_forall fun x => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ hx => hBU hx)

private theorem sum_measure_bad_le {s : Finset ι} {U : ι → Set X}
    (hU : ∀ i ∈ s, MeasurableSet (U i)) {f : ι → X → ℂ}
    (hf : ∀ i ∈ s, Measurable (f i))
    (hi : ∀ i ∈ s, IntegrableOn (fun x => ‖f i x‖ ^ 2) (U i) μ)
    {T V : ℝ} (hT : 0 < T)
    (henergy : (∑ i ∈ s, ∫ x in U i, ‖f i x‖ ^ 2 ∂μ) ≤ T ^ 2 * V / 100000) :
    (∑ i ∈ s, μ.real (U i ∩ {x | 3 * T / 100 ≤ ‖f i x‖})) ≤ V / 90 := by
  have h := (Finset.sum_le_sum fun i hi' =>
    measure_bad_mul_sq_le μ (hU i hi') (hf i hi') (hi i hi')
      (r := 3 * T / 100) (by positivity)).trans henergy
  rw [← Finset.mul_sum] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hT)
  linarith only [show
    (3 * T / 100) ^ 2 * (∑ i ∈ s, μ.real (U i ∩ {x | 3 * T / 100 ≤ ‖f i x‖})) =
    (9 / 10000 : ℝ) * (T ^ 2 * (∑ i ∈ s, μ.real (U i ∩ {x | 3 * T / 100 ≤ ‖f i x‖}))) by
      ring, h, show T ^ 2 * (V / 90) = (T ^ 2 * V) / 90 by ring]

/-- The deterministic window selection. The retained windows already exclude collided
centres and have mass at least `15 * V / 16`, where `V` is the total nominal window mass.
Each of the two error energies is taken over the retained windows. The output is a
strict lower bound for the measure of a single corrected sum in the prescribed band. -/
theorem measure_band_of_window_energy
    (s : Finset ι) (U : ι → Set X) (G : Set X)
    (main : ι → X → ℂ) (raw corrected : X → ℂ) {T V : ℝ} (hT : 0 < T) (hV : 0 < V)
    (hU : ∀ i ∈ s, MeasurableSet (U i)) (hG : MeasurableSet G)
    (hdis : PairwiseDisjoint (↑s : Set ι) U)
    (hretained : 15 * V / 16 ≤ ∑ i ∈ s, μ.real (U i))
    (hgate : (∑ i ∈ s, μ.real (U i \ G)) ≤ V / 16)
    (hmain : ∀ i ∈ s, Measurable (main i))
    (hraw : Measurable raw) (hcorrected : Measurable corrected)
    (hpeak : ∀ i ∈ s, ∀ x ∈ U i, |‖main i x‖ - 6 * T / 5| ≤ T / 125)
    (hnoiseInt : ∀ i ∈ s, IntegrableOn (fun x => ‖raw x - main i x‖ ^ 2) (U i) μ)
    (hcorrInt : ∀ i ∈ s, IntegrableOn (fun x => ‖corrected x - raw x‖ ^ 2) (U i) μ)
    (hnoise : (∑ i ∈ s, ∫ x in U i, ‖raw x - main i x‖ ^ 2 ∂μ) ≤ T ^ 2 * V / 100000)
    (hcorr : (∑ i ∈ s, ∫ x in U i, ‖corrected x - raw x‖ ^ 2 ∂μ) ≤ T ^ 2 * V / 100000) :
    17 * V / 20 < μ.real (G ∩ {x | 11 * T / 10 < ‖corrected x‖ ∧ ‖corrected x‖ < 13 * T / 10}) := by
  let noiseBad (i : ι) := {x | 3 * T / 100 ≤ ‖raw x - main i x‖}
  let corrBad := {x | 3 * T / 100 ≤ ‖corrected x - raw x‖}
  let good (i : ι) := U i \ ((U i \ G) ∪ (U i ∩ noiseBad i) ∪ (U i ∩ corrBad))
  have hnoiseBad (i) (hi : i ∈ s) : MeasurableSet (noiseBad i) :=
    measurableSet_le measurable_const (hraw.sub (hmain i hi)).norm
  have hcorrBad : MeasurableSet corrBad :=
    measurableSet_le measurable_const (hcorrected.sub hraw).norm
  have hgood (i) (hi : i ∈ s) : MeasurableSet (good i) :=
    (hU i hi).diff
      ((((hU i hi).diff hG).union ((hU i hi).inter (hnoiseBad i hi))).union
        ((hU i hi).inter hcorrBad))
  have hgoodU (i : ι) : good i ⊆ U i := sdiff_subset
  have hnoiseLoss : (∑ i ∈ s, μ.real (U i ∩ noiseBad i)) ≤ V / 90 :=
    sum_measure_bad_le μ hU (fun i hi => hraw.sub (hmain i hi)) hnoiseInt hT hnoise
  have hcorrLoss : (∑ i ∈ s, μ.real (U i ∩ corrBad)) ≤ V / 90 :=
    sum_measure_bad_le μ hU (fun _ _ => hcorrected.sub hraw) hcorrInt hT hcorr
  have hlocal (i : ι) : μ.real (U i) ≤
      μ.real (U i \ G) + μ.real (U i ∩ noiseBad i) + μ.real (U i ∩ corrBad) +
        μ.real (good i) := by
    calc
      μ.real (U i) ≤ μ.real ((U i \ G) ∪ (U i ∩ noiseBad i) ∪ (U i ∩ corrBad)) +
          μ.real (good i) := by
        have h := le_measureReal_sdiff (μ := μ) (s₁ := U i)
          (s₂ := (U i \ G) ∪ (U i ∩ noiseBad i) ∪ (U i ∩ corrBad))
        change μ.real (U i) - _ ≤ μ.real (good i) at h
        linarith
      _ ≤ _ := by
        linarith only [measureReal_union_le (μ := μ) (U i \ G) (U i ∩ noiseBad i),
          measureReal_union_le (μ := μ) ((U i \ G) ∪ (U i ∩ noiseBad i)) (U i ∩ corrBad)]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ s) => hlocal i)
  simp only [Finset.sum_add_distrib] at hsum
  have hband : (⋃ i ∈ s, good i) ⊆
      G ∩ {x | 11 * T / 10 < ‖corrected x‖ ∧ ‖corrected x‖ < 13 * T / 10} := by
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨i, his, hix, hxnot⟩ := hx
    simp only [Set.mem_union, Set.mem_sdiff, mem_inter_iff, hix, true_and, not_or] at hxnot
    obtain ⟨⟨hxG, hxN⟩, hxC⟩ := hxnot
    have hN : ‖raw x - main i x‖ < 3 * T / 100 := lt_of_not_ge hxN
    have hC : ‖corrected x - raw x‖ < 3 * T / 100 := lt_of_not_ge hxC
    have hmain' := abs_le.mp (hpeak i his x hix)
    have hn := abs_le.mp (abs_norm_sub_norm_le (raw x) (main i x))
    have hc := abs_le.mp (abs_norm_sub_norm_le (corrected x) (raw x))
    refine ⟨by simpa using hxG, ?_⟩
    change 11 * T / 10 < ‖corrected x‖ ∧ ‖corrected x‖ < 13 * T / 10
    exact ⟨by linarith [hn.1, hc.1, hmain'.1], by linarith [hn.2, hc.2, hmain'.2]⟩
  have hgoodDis : PairwiseDisjoint (↑s : Set ι) good :=
    fun i hi j hj hij => (hdis hi hj hij).mono (hgoodU i) (hgoodU j)
  have hmeasure := measureReal_mono (μ := μ) hband
  rw [measureReal_biUnion_finset hgoodDis hgood] at hmeasure
  linarith

end Windows

/-- The translated main term stays within `0.008 T` of its central modulus `1.2 T`
throughout the offset window of radius `0.001 / n`. The frequency bound is needed
only on the support, and the multiplying sign can be any complex unit. -/
theorem main_peak_modulus {J : Type*} (p : Finset J) (w freq : J → ℝ)
    {n T u : ℝ} (hn : 0 < n) (hT : 0 < T)
    (hw : ∀ j ∈ p, 0 ≤ w j) (hfreq : ∀ j ∈ p, 0 ≤ freq j ∧ freq j ≤ n)
    (hW : 0 < ∑ j ∈ p, w j) (hu : |u| ≤ 1 / (1000 * n))
    (σ : ℂ) (hσ : ‖σ‖ = 1) :
    let W := ∑ j ∈ p, w j
    let S := ∑ j ∈ p, (w j : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * freq j * u : ℝ) : ℂ))
    |‖((6 * T / (5 * W) : ℝ) : ℂ) * σ * S‖ - 6 * T / 5| ≤ T / 125 := by
  intro W S
  change 0 < W at hW
  let phase (j : J) := Complex.exp (Complex.I * ((2 * Real.pi * freq j * u : ℝ) : ℂ))
  have hphase (j) (hj : j ∈ p) : ‖phase j - 1‖ ≤ (1 / 150 : ℝ) := by
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * freq j * u)).trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos, abs_of_nonneg (hfreq j hj).1]
    have hfreq₀ := (hfreq j hj).1
    calc
      2 * Real.pi * freq j * |u| ≤ 2 * Real.pi * freq j * (1 / (1000 * n)) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ ≤ 2 * Real.pi * n * (1 / (1000 * n)) := by gcongr; exact (hfreq j hj).2
      _ = 2 * Real.pi / 1000 := by field_simp
      _ ≤ _ := by linarith only [Real.pi_lt_d2]
  have hcast : (W : ℂ) = ∑ j ∈ p, (w j : ℂ) := by
    dsimp only [W]
    push_cast
    rfl
  have hsplit : S - (W : ℂ) = ∑ j ∈ p, (w j : ℂ) * (phase j - 1) := by
    rw [hcast]
    change (∑ j ∈ p, (w j : ℂ) * phase j) - _ = _
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  have herror : ‖S - (W : ℂ)‖ ≤ W / 150 := by
    rw [hsplit]
    calc
      _ ≤ ∑ j ∈ p, ‖(w j : ℂ) * (phase j - 1)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ p, w j * (1 / 150 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw j hj)]
        exact mul_le_mul_of_nonneg_left (hphase j hj) (hw j hj)
      _ = _ := by rw [← Finset.sum_mul]; change W * (1 / 150) = _; ring
  have hnorm : |‖S‖ - W| ≤ W / 150 := by
    have h := abs_norm_sub_norm_le S (W : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW] at h
    exact h.trans herror
  have hm : 0 < 6 * T / (5 * W) := by positivity
  rw [norm_mul, norm_mul, hσ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm,
    show 6 * T / (5 * W) * ‖S‖ - 6 * T / 5 =
      (6 * T / (5 * W)) * (‖S‖ - W) by field_simp]
  rw [abs_mul, abs_of_pos hm]
  calc
    _ ≤ (6 * T / (5 * W)) * (W / 150) := mul_le_mul_of_nonneg_left hnorm hm.le
    _ = _ := by field_simp; norm_num

/-- A uniform weighted sampling estimate remains valid after multiplying its coefficients
by a coordinatewise unit-modulus phase. In the application the phase is the common offset,
and the chosen coefficients can depend on all sampled centres. -/
theorem sampling_bound_mul_phase {ι J : Type*} (s : Finset ι) (p : Finset J)
    (w : J → ℝ) (sample : ι → J → ℂ) (phase z : J → ℂ) (A : ℝ)
    (hphase : ∀ j ∈ p, ‖phase j‖ = 1)
    (hbound : ∀ y : J → ℂ,
      (∑ i ∈ s, ‖∑ j ∈ p, (w j : ℂ) * y j * sample i j‖ ^ 2) ≤
        A * (∑ j ∈ p, w j * ‖y j‖ ^ 2)) :
    (∑ i ∈ s, ‖∑ j ∈ p, (w j : ℂ) * z j * (phase j * sample i j)‖ ^ 2) ≤
      A * (∑ j ∈ p, w j * ‖z j‖ ^ 2) := by
  have henergy : (∑ j ∈ p, w j * ‖z j * phase j‖ ^ 2) = ∑ j ∈ p, w j * ‖z j‖ ^ 2 :=
    Finset.sum_congr rfl fun j hj => by rw [norm_mul, hphase j hj, mul_one]
  simpa only [henergy, ← mul_assoc] using hbound (fun j => z j * phase j)

/-- Half the nominal mass of the paper's windows still exceeds the final target, including
the ceiling in the number of centres. -/
theorem target_lt_half_nominal_mass {K δ n T H : ℝ}
    (hK : 0 < K) (hδ : 0 < δ) (hn : 0 < n) (hT : 0 < T) (hH : 0 < H) :
    K * n / (T ^ 2 * H ^ 2) <
      (2 * δ * (⌈(2 * (K + 1) / δ) * n ^ 2 / (T ^ 2 * H ^ 2)⌉₊ : ℝ) / n) / 2 := by
  let q : ℝ := (2 * (K + 1) / δ) * n ^ 2 / (T ^ 2 * H ^ 2)
  have hscale : 0 < n / (T ^ 2 * H ^ 2) := by positivity
  calc
    _ < (K + 1) * (n / (T ^ 2 * H ^ 2)) := by
      rw [mul_div_assoc]
      linarith
    _ ≤ 2 * (K + 1) * (n / (T ^ 2 * H ^ 2)) := by
      linarith only [mul_nonneg (by positivity : 0 ≤ K + 1) hscale.le]
    _ = δ * q / n := by
      dsimp only [q]
      field_simp
    _ ≤ _ := by
      rw [show (2 * δ * (⌈q⌉₊ : ℝ) / n) / 2 = δ * (⌈q⌉₊ : ℝ) / n by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.le_ceil q) hδ.le) hn.le

section WeightedProjection

variable {J : Type*}

/-- Weighted mean over a finite class. Each application assumes positive class weight. -/
noncomputable def classMean (s : Finset J) (w x : J → ℝ) : ℝ :=
  (∑ j ∈ s, w j * x j) / (∑ j ∈ s, w j)

private theorem classMean_sub (s : Finset J) (w x y : J → ℝ) :
    classMean s w (fun j => x j - y j) = classMean s w x - classMean s w y := by
  simp only [classMean, mul_sub, Finset.sum_sub_distrib, sub_div]

private theorem sum_centered_eq_zero (s : Finset J) (w x : J → ℝ)
    (hW : 0 < ∑ j ∈ s, w j) :
    ∑ j ∈ s, w j * (x j - classMean s w x) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, classMean]
  rw [mul_div_cancel₀ _ hW.ne', sub_self]

private theorem sum_sq_add_const (s : Finset J) (w x : J → ℝ) (c : ℝ)
    (hzero : ∑ j ∈ s, w j * x j = 0) :
    (∑ j ∈ s, w j * (x j + c) ^ 2) =
      (∑ j ∈ s, w j * x j ^ 2) + (∑ j ∈ s, w j) * c ^ 2 := by
  calc
    _ = ∑ j ∈ s, (w j * x j ^ 2 + (w j * x j) * (2 * c) + w j * c ^ 2) :=
      Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hzero, zero_mul, add_zero]

/-- If `q` is the clipped vector and `x` the raw perturbation, the correction
has orthogonal components given by the centered clipping error and the raw class mean.
The identity applies to one class and sums over any finite collection of classes. -/
theorem correction_energy_eq (s : Finset J) (w q x : J → ℝ)
    (hW : 0 < ∑ j ∈ s, w j) :
    (∑ j ∈ s, w j * ((q j - classMean s w q) - x j) ^ 2) =
      (∑ j ∈ s, w j * ((q j - x j) - classMean s w (fun k => q k - x k)) ^ 2) +
        (∑ j ∈ s, w j) * classMean s w x ^ 2 := by
  let d := fun j => q j - x j
  have hterm (j : J) : (q j - classMean s w q) - x j =
      (d j - classMean s w d) + (-classMean s w x) := by
    dsimp only [d]
    rw [classMean_sub]
    ring
  simp only [hterm]
  rw [sum_sq_add_const s w _ _ (sum_centered_eq_zero s w d hW), neg_sq]

/-- The centered part of the clipping error has energy at most the full clipping
error. This gives the correction budget without any independence assumption
on the vector being corrected. -/
theorem correction_energy_le (s : Finset J) (w q x : J → ℝ)
    (hW : 0 < ∑ j ∈ s, w j) :
    (∑ j ∈ s, w j * ((q j - classMean s w q) - x j) ^ 2) ≤
      (∑ j ∈ s, w j * (q j - x j) ^ 2) + (∑ j ∈ s, w j) * classMean s w x ^ 2 := by
  let d := fun j => q j - x j
  have hterm (j : J) : d j = (d j - classMean s w d) + classMean s w d := by ring
  have hsplit : (∑ j ∈ s, w j * d j ^ 2) =
      (∑ j ∈ s, w j * (d j - classMean s w d) ^ 2) +
        (∑ j ∈ s, w j) * classMean s w d ^ 2 := by
    calc
      _ = ∑ j ∈ s, w j * ((d j - classMean s w d) + classMean s w d) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [← hterm]
      _ = _ := sum_sq_add_const s w _ _ (sum_centered_eq_zero s w d hW)
  rw [correction_energy_eq s w q x hW]
  change (∑ j ∈ s, w j * (d j - classMean s w d) ^ 2) + _ ≤ (∑ j ∈ s, w j * d j ^ 2) + _
  rw [hsplit]
  linarith only [mul_nonneg hW.le (sq_nonneg (classMean s w d))]

end WeightedProjection

end ClassMassPeakAssembly

#print axioms ClassMassPeakAssembly.measure_band_of_window_energy
#print axioms ClassMassPeakAssembly.sum_window_energy_le_of_common_offset
#print axioms ClassMassPeakAssembly.main_peak_modulus
#print axioms ClassMassPeakAssembly.sampling_bound_mul_phase
#print axioms ClassMassPeakAssembly.target_lt_half_nominal_mass
#print axioms ClassMassPeakAssembly.correction_energy_eq
#print axioms ClassMassPeakAssembly.correction_energy_le
