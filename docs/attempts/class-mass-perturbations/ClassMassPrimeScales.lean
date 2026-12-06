import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic
import ClassMassGatePacking

/-! The scalar hypotheses for the binary half-layer on the truncated prime support. -/

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal symmDiff

namespace ClassMassPrimeScales

noncomputable section

/-- The number of binary cosine terms at size `n`. -/
def digitLength (n : ℕ) : ℕ := Nat.log 2 n / 2

def logHeight (n : ℕ) : ℝ := 1 + Real.log n

def halfLayerSquare (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (digitLength n / 2) * n * logHeight n ^ 4

def halfLayerAmplitude (n : ℕ) : ℝ := Real.sqrt (halfLayerSquare n)

theorem halfLayerAmplitude_sq (n : ℕ) : halfLayerAmplitude n ^ 2 = halfLayerSquare n :=
  Real.sq_sqrt (by unfold halfLayerSquare; positivity)

theorem halfLayerAmplitude_pos {n : ℕ} (hn : 0 < n) : 0 < halfLayerAmplitude n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hH : 0 < logHeight n := by
    dsimp [logHeight]
    linarith [Real.log_nonneg hn']
  exact Real.sqrt_pos.2 (by unfold halfLayerSquare; positivity)

theorem halfLayerSquare_band {n : ℕ} (hn : 0 < n) {v : ℝ}
    (hlo : (11 / 10 : ℝ) * halfLayerAmplitude n < v)
    (hhi : v < (13 / 10 : ℝ) * halfLayerAmplitude n) :
    halfLayerSquare n < v ^ 2 ∧ v ^ 2 < 2 * halfLayerSquare n := by
  have hT := halfLayerAmplitude_pos hn
  have hTv : halfLayerAmplitude n < v := by linarith
  rw [← halfLayerAmplitude_sq]
  constructor
  · exact (pow_lt_pow_left₀ hTv hT.le (by decide : 2 ≠ 0))
  · have hv : 0 ≤ v := (hT.trans hTv).le
    calc
      _ < ((13 / 10 : ℝ) * halfLayerAmplitude n) ^ 2 :=
        pow_lt_pow_left₀ hhi hv (by decide)
      _ < _ := by nlinarith [sq_pos_of_pos hT]

private theorem dyadic_quotient_bounds {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    (n : ℝ) ^ (1 / (d : ℝ)) / 2 < (2 : ℝ) ^ (Nat.log 2 n / d) ∧
      (2 : ℝ) ^ (Nat.log 2 n / d) ≤ (n : ℝ) ^ (1 / (d : ℝ)) := by
  let k := Nat.log 2 n / d
  have hlow : (2 : ℝ) ^ (k * d) ≤ (n : ℝ) := by
    exact_mod_cast (calc
      (2 : ℕ) ^ (k * d) ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..)
      _ ≤ n := Nat.pow_log_le_self 2 hn.ne')
  have hhigh : (n : ℝ) < (2 : ℝ) ^ ((k + 1) * d) := by
    exact_mod_cast (calc
      n < (2 : ℕ) ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
      _ ≤ 2 ^ ((k + 1) * d) := Nat.pow_le_pow_right (by decide)
        (Nat.succ_le_of_lt (by simpa only [k, mul_comm] using Nat.lt_mul_div_succ (Nat.log 2 n) hd)))
  have hroot (j : ℕ) : ((2 : ℝ) ^ (j * d)) ^ (1 / (d : ℝ)) = (2 : ℝ) ^ j := by
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [← Real.rpow_natCast_mul (by norm_num), Nat.cast_mul]
    rw [show (j : ℝ) * (d : ℝ) * (1 / (d : ℝ)) = j by field_simp]
    exact Real.rpow_natCast _ _
  have hlow' := Real.rpow_le_rpow (by positivity) hlow (by positivity : 0 ≤ 1 / (d : ℝ))
  have hhigh' := Real.rpow_lt_rpow (by positivity) hhigh (by positivity : 0 < 1 / (d : ℝ))
  rw [hroot] at hlow' hhigh'
  rw [pow_succ] at hhigh'
  exact ⟨(div_lt_iff₀ (by norm_num)).2 hhigh', hlow'⟩

/-- The integer binary length agrees with the real logarithmic definition. -/
theorem digitLength_eq_floor_logb {n : ℕ} (hn : 0 < n) :
    digitLength n = ⌊Real.logb 2 (n : ℝ) / 2⌋₊ := by
  let L := digitLength n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL := dyadic_quotient_bounds hn (by decide : 0 < (2 : ℕ))
  have heq : (n : ℝ) ^ (1 / (2 : ℝ)) = (2 : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) := by
    rw [show Real.logb 2 (n : ℝ) / 2 = Real.logb 2 (n : ℝ) * (1 / 2) by ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_logb (by norm_num)
      (by norm_num) hn']
  have hlo : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) := by
    rw [← heq]
    exact hL.2
  have hhi : (2 : ℝ) ^ (Real.logb 2 (n : ℝ) / 2) < (2 : ℝ) ^ (L + 1) := by
    rw [← heq, pow_succ]
    exact (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).1 hL.1
  rw [← Real.rpow_natCast (2 : ℝ) L] at hlo
  rw [← Real.rpow_natCast (2 : ℝ) (L + 1)] at hhi
  have hlo' := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 hlo
  have hhi' := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 hhi
  apply le_antisymm
  · exact (Nat.le_floor_iff (le_trans (Nat.cast_nonneg L) hlo')).2 hlo'
  · exact Nat.le_of_lt_succ ((Nat.floor_lt' (Nat.succ_ne_zero L)).2 hhi')

/-- The half-layer threshold has the claimed exponent, with explicit comparison constants. -/
theorem halfLayerSquare_bounds {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) ^ (5 / 4 : ℝ) * logHeight n ^ 4) / 2 ≤ halfLayerSquare n ∧
      halfLayerSquare n ≤ (n : ℝ) ^ (5 / 4 : ℝ) * logHeight n ^ 4 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := dyadic_quotient_bounds hn (by decide : 0 < (4 : ℕ))
  have hquot : digitLength n / 2 = Nat.log 2 n / 4 := by simp [digitLength, Nat.div_div_eq_div_mul]
  have hpow : (n : ℝ) ^ (5 / 4 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * n := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add hn', Real.rpow_one]
  rw [halfLayerSquare, hquot, hpow]
  constructor
  · rw [show (n : ℝ) ^ (1 / 4 : ℝ) * n * logHeight n ^ 4 / 2 =
      ((n : ℝ) ^ (1 / 4 : ℝ) / 2) * n * logHeight n ^ 4 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.1.le hn'.le) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.2 hn'.le) (by positivity)

theorem eventually_halfLayerAmplitude_bounds :
    ∀ᶠ n : ℕ in atTop, 0 < halfLayerAmplitude n ∧
      (1 / 2 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) * logHeight n ^ 4 ≤ halfLayerAmplitude n ^ 2 ∧
      halfLayerAmplitude n ^ 2 ≤ (n : ℝ) ^ (5 / 4 : ℝ) * logHeight n ^ 4 := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [halfLayerAmplitude_sq, show (1 / 2 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) * logHeight n ^ 4 =
    ((n : ℝ) ^ (5 / 4 : ℝ) * logHeight n ^ 4) / 2 by ring]
  exact ⟨halfLayerAmplitude_pos hn, halfLayerSquare_bounds hn⟩

/-- The unnormalized lower mass from packing equals a constant times at least `n^(-1/6)`. -/
theorem packed_mass_scale {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ((2 : ℝ) ^ (m + 1))⁻¹ * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤
      1 / (2 : ℝ) ^ (digitLength n / 3 + m + 1) := by
  have hq : digitLength n / 3 = Nat.log 2 n / 6 := by
    simp [digitLength, Nat.div_div_eq_div_mul]
  have h := (dyadic_quotient_bounds hn (by decide : 0 < (6 : ℕ))).2
  rw [← hq] at h
  rw [Real.rpow_neg (Nat.cast_nonneg n), ← mul_inv]
  rw [show (1 / (2 : ℝ) ^ (digitLength n / 3 + m + 1)) =
      ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (digitLength n / 3))⁻¹ by
    rw [one_div, add_assoc, pow_add, mul_comm]]
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left h (by positivity))

/-- All offsets in the planting window have a uniform, vanishing boundary envelope. -/
theorem packed_translation_scale {n D : ℕ} (hn : 0 < n) (m : ℕ)
    (hD : D ≤ 2 ^ (digitLength n + 3 * m + 1)) {u : ℝ} (hu : |u| ≤ 1 / (1000 * n)) :
    4 * (D : ℝ) * |u| ≤ ((2 : ℝ) ^ (3 * m + 1) / 250) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : (D : ℝ) ≤ (2 : ℝ) ^ (digitLength n + 3 * m + 1) := by exact_mod_cast hD
  have h := (dyadic_quotient_bounds hn (by decide : 0 < (2 : ℕ))).2
  have hd' : (D : ℝ) ≤ (2 : ℝ) ^ (3 * m + 1) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [add_assoc, pow_add, mul_comm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left h (by positivity))
  calc
    _ ≤ 4 * ((2 : ℝ) ^ (3 * m + 1) * (n : ℝ) ^ (1 / 2 : ℝ)) *
        (1 / (1000 * n)) := by gcongr
    _ = _ := by
      rw [show (-(1 / 2 : ℝ)) = 1 / 2 - 1 by norm_num, Real.rpow_sub_one hn'.ne']
      ring

theorem tendsto_packed_translation_envelope (m : ℕ) :
    Tendsto (fun n : ℕ => ((2 : ℝ) ^ (3 * m + 1) / 250) * (n : ℝ) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 0) := by
  simpa only [Function.comp_apply, mul_zero] using
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul ((2 : ℝ) ^ (3 * m + 1) / 250)

theorem tendsto_digitLength_atTop : Tendsto digitLength atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b => ?_
  refine ⟨2 ^ (2 * b), fun n hn => ?_⟩
  have h := Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ)) hn
  dsimp [digitLength]
  omega

section BinaryGate

open ClassMassGatePacking

private theorem circular_disagreement_le {D : ℕ} {codes : Finset ℕ}
    (hD : 0 < D) (hc : ∀ j ∈ codes, j < D) (u : ℝ) :
    let G := circularImage (gate D codes)
    volume (G ∆ ((fun t : UnitAddCircle => t + (u : UnitAddCircle)) ⁻¹' G)) ≤
      ENNReal.ofReal (4 * (D : ℝ) * |u|) * volume G := by
  let q : ℝ → UnitAddCircle := fun x => x
  let G := circularImage (gate D codes)
  let s := (fun t : UnitAddCircle => t + (u : UnitAddCircle)) ⁻¹' G
  have hG : MeasurableSet G :=
    measurableSet_circularImage _ (measurableSet_gate D codes) (gate_periodic D codes)
  have hs : MeasurableSet s := hG.preimage (measurable_id.add_const _)
  have hq : q ⁻¹' G = gate D codes := preimage_circularImage _ (gate_periodic D codes)
  have heq : q ⁻¹' (G ∆ s) = {x | x ∈ gate D codes ∧ x + u ∉ gate D codes} ∪
      {x | x + u ∈ gate D codes ∧ x ∉ gate D codes} := by
    rw [← hq]
    ext x
    simp [symmDiff_def, q, s]
  change volume (G ∆ s) ≤ _
  rw [← measurePreserving_circleQuotient.measure_preimage (hG.symmDiff hs).nullMeasurableSet,
    ← measurePreserving_circleQuotient.measure_preimage hG.nullMeasurableSet]
  change circleLebesgue (q ⁻¹' (G ∆ s)) ≤ _ * circleLebesgue (q ⁻¹' G)
  rw [heq, hq]
  exact gate_disagreement_le hD hc u

/-- The normalized Haar probabilities of every measurable test differ by at most the
relative symmetric-difference bound. -/
theorem gate_probability_discrepancy {G U : Set UnitAddCircle} {η : ℝ}
    (hG : MeasurableSet G) (hU : MeasurableSet U) (hg : 0 < volume.real G) (u : ℝ)
    (hstable : volume (G ∆ ((fun t : UnitAddCircle => t + (u : UnitAddCircle)) ⁻¹' G)) ≤
      ENNReal.ofReal η * volume G) (hη : 0 ≤ η) :
    |volume.real (U ∩ G) / volume.real G -
      volume.real (U ∩ ((fun t : UnitAddCircle => t + (u : UnitAddCircle)) ⁻¹' G)) /
        volume.real G| ≤ η := by
  let s := (fun t : UnitAddCircle => t + (u : UnitAddCircle)) ⁻¹' G
  have hs : MeasurableSet s := hG.preimage (measurable_id.add_const _)
  have hfin : IsFiniteMeasure (volume : Measure UnitAddCircle) :=
    ⟨by rw [UnitAddCircle.measure_univ]; simp⟩
  change |volume.real (U ∩ G) / volume.real G - volume.real (U ∩ s) / volume.real G| ≤ η
  rw [← sub_div, abs_div, abs_of_pos hg, div_le_iff₀ hg]
  calc
    _ ≤ volume.real ((U ∩ G) ∆ (U ∩ s)) :=
      abs_measureReal_sub_le_measureReal_symmDiff (hU.inter hG).nullMeasurableSet
        (hU.inter hs).nullMeasurableSet
    _ ≤ volume.real (G ∆ s) := by
      rw [← Set.inter_symmDiff_distrib_left]
      exact measureReal_mono inter_subset_right
    _ ≤ η * volume.real G := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) hstable
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη] at h

/-- A fixed collection of good blocks produces binary gates satisfying all scalar
hypotheses at sufficiently large `n`. The bound is uniform over every offset and measurable test. -/
theorem eventually_binary_gate_of_good_blocks {m : ℕ} {good : Finset ℕ} (hm : 0 < m)
    (hcodes : good ⊆ range (2 ^ (3 * m))) (hcard : 2 ^ (2 * m) ≤ good.card)
    (hblock : ∀ w ∈ good, ∀ x : ℝ, (w : ℝ) / (2 : ℝ) ^ (3 * m) ≤ x →
      x ≤ ((w : ℝ) + 1) / (2 : ℝ) ^ (3 * m) →
      (50001 / 100000 : ℝ) * (3 * m : ℕ) ≤ blockCos (3 * m) x ∧
        blockCos (3 * m) x ≤ (50999 / 100000 : ℝ) * (3 * m : ℕ)) :
    ∀ᶠ n : ℕ in atTop, ∃ G : Set UnitAddCircle, MeasurableSet G ∧
      ((2 : ℝ) ^ (m + 1))⁻¹ * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ volume.real G ∧
      (∀ x : ℝ, (x : UnitAddCircle) ∈ G →
        (1 / 2 : ℝ) * digitLength n < bandCos (digitLength n) x ∧
          bandCos (digitLength n) x < (51 / 100 : ℝ) * digitLength n) ∧
      (∀ u : ℝ, |u| ≤ 1 / (1000 * n) →
        volume (G ∆ ((fun t : UnitAddCircle => t + (u : UnitAddCircle)) ⁻¹' G)) ≤
          ENNReal.ofReal (((2 : ℝ) ^ (3 * m + 1) / 250) * (n : ℝ) ^ (-(1 / 2 : ℝ))) * volume G) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    tendsto_digitLength_atTop.eventually (eventually_ge_atTop (200001 * (3 * m + 1)))] with n hn hL
  obtain ⟨D, codes, hD, hDscale, hc, hg, hband⟩ := exists_packed_gate hm hcodes hcard hblock hL
  let G := circularImage (gate D codes)
  have hG : MeasurableSet G :=
    measurableSet_circularImage _ (measurableSet_gate D codes) (gate_periodic D codes)
  have hg' : volume G = circleLebesgue (gate D codes) :=
    volume_circularImage _ (measurableSet_gate D codes) (gate_periodic D codes)
  have hfin : IsFiniteMeasure (volume : Measure UnitAddCircle) :=
    ⟨by rw [UnitAddCircle.measure_univ]; simp⟩
  have hGmass : ((2 : ℝ) ^ (m + 1))⁻¹ * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ volume.real G := by
    have h := (ENNReal.ofReal_le_ofReal (packed_mass_scale hn m)).trans (hg.trans_eq hg'.symm)
    have hreal := ENNReal.toReal_mono (measure_ne_top _ _) h
    rwa [ENNReal.toReal_ofReal (by positivity)] at hreal
  refine ⟨G, hG, hGmass, ?_, ?_⟩
  · intro x hx
    exact hband x (by
      change x ∈ (fun y : ℝ => (y : UnitAddCircle)) ⁻¹' G at hx
      rwa [preimage_circularImage _ (gate_periodic D codes)] at hx)
  · intro u hu
    exact (circular_disagreement_le hD hc u).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (packed_translation_scale hn m hDscale hu)) le_rfl)

end BinaryGate

/-- The logarithmic prime weights appearing in the high prime sum. -/
def primeSupport (n : ℕ) : Finset ℕ := (Nat.primesLE n).filter (fun p => n < p ^ 3)

def primeMass (n : ℕ) : ℝ := ∑ p ∈ primeSupport n, Real.log p

theorem primeSupport_subset_Icc (n : ℕ) : primeSupport n ⊆ Finset.Icc 1 n := by
  intro p hp
  obtain ⟨hpn, hprime⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  exact Finset.mem_Icc.mpr ⟨hprime.one_lt.le, hpn⟩

theorem primeSupport_card_le (n : ℕ) : (primeSupport n).card ≤ n := by
  simpa using Finset.card_le_card (primeSupport_subset_Icc n)

theorem prime_weights {n p : ℕ} (hp : p ∈ primeSupport n) :
    1 ≤ p ∧ p ≤ n ∧ 0 < Real.log p ∧ Real.log p ≤ logHeight n := by
  obtain ⟨hpn, hprime⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  have hp' : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
  have hpn' : (p : ℝ) ≤ n := by exact_mod_cast hpn
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < p) hpn'
  exact ⟨hprime.one_lt.le, hpn, Real.log_pos hp', by dsimp [logHeight]; linarith⟩

private theorem prime_cube_le_iff (n p : ℕ) :
    p ^ 3 ≤ n ↔ (p : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
  have hroot (x : ℝ) (hx : 0 ≤ x) : (x ^ 3) ^ (1 / 3 : ℝ) = x := by
    rw [← Real.rpow_natCast_mul hx, show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one]
  have hroot' : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = n := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),
      show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  constructor
  · intro h
    rw [← hroot (p : ℝ) (Nat.cast_nonneg p)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)
  · intro h
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) p) h 3
    rw [hroot'] at hp
    exact_mod_cast hp

theorem primeMass_eq_theta_sub (n : ℕ) :
    primeMass n = Chebyshev.theta n - Chebyshev.theta ((n : ℝ) ^ (1 / 3 : ℝ)) := by
  have hroot_le : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · norm_num
    · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      calc
        _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
        _ = _ := Real.rpow_one _
  rw [primeMass, Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE]
  have hlo : (Nat.primesLE n).filter (fun p => ¬ n < p ^ 3) =
      Nat.primesLE ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ := by
    ext p
    rw [mem_filter, Nat.mem_primesLE, Nat.mem_primesLE, not_lt, prime_cube_le_iff,
      Nat.le_floor_iff (by positivity)]
    exact ⟨fun h => ⟨h.2, h.1.2⟩,
      fun h => ⟨⟨by exact_mod_cast h.1.trans hroot_le, h.2⟩, h.1⟩⟩
  rw [← hlo, primeSupport, ← sum_filter_add_sum_filter_not (Nat.primesLE n) (fun p => n < p ^ 3)]
  abel

/-- The excluded low prime weight is negligible, and the retained mass is asymptotic to `n`. -/
theorem tendsto_primeMass_div :
    Tendsto (fun n : ℕ => primeMass n / (n : ℝ)) atTop (𝓝 1) := by
  have hzero : Tendsto (fun n : ℕ => Chebyshev.theta ((n : ℝ) ^ (1 / 3 : ℝ)) / (n : ℝ))
      atTop (𝓝 0) := by
    have hu : Tendsto (fun n : ℕ => Real.log 4 * (n : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
          tendsto_natCast_atTop_atTop).const_mul (Real.log 4)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact Eventually.of_forall fun n => div_nonneg (Chebyshev.theta_nonneg _) (Nat.cast_nonneg n)
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      calc
        _ ≤ (Real.log 4 * (n : ℝ) ^ (1 / 3 : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (by positivity)) hn'.le
        _ = _ := by
          rw [show (-(2 / 3 : ℝ)) = 1 / 3 - 1 by norm_num, Real.rpow_sub_one hn'.ne', mul_div_assoc]
  have htheta : Tendsto (fun n : ℕ => Chebyshev.theta (n : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  simpa only [primeMass_eq_theta_sub, sub_div, sub_zero] using htheta.sub hzero

theorem eventually_primeMass_bounds :
    ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * n ≤ primeMass n ∧ primeMass n ≤ 2 * (n : ℝ) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    tendsto_primeMass_div.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    tendsto_primeMass_div.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))] with n hn hlo hhi
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact ⟨(lt_div_iff₀ hn').mp hlo |>.le, (div_lt_iff₀ hn').mp hhi |>.le⟩

#print axioms digitLength_eq_floor_logb
#print axioms halfLayerSquare_bounds
#print axioms halfLayerAmplitude_sq
#print axioms halfLayerAmplitude_pos
#print axioms halfLayerSquare_band
#print axioms eventually_halfLayerAmplitude_bounds
#print axioms packed_mass_scale
#print axioms packed_translation_scale
#print axioms tendsto_packed_translation_envelope
#print axioms tendsto_digitLength_atTop
#print axioms gate_probability_discrepancy
#print axioms eventually_binary_gate_of_good_blocks
#print axioms prime_weights
#print axioms primeSupport_card_le
#print axioms primeMass_eq_theta_sub
#print axioms tendsto_primeMass_div
#print axioms eventually_primeMass_bounds

end

end ClassMassPrimeScales
