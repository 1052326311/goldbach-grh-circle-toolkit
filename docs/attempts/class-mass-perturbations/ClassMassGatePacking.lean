import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Packing good binary blocks and controlling translations

A good block is tested against all continuations in its dyadic cell. Packing
such blocks gives a periodic gate, with exact mass and explicit boundary losses.
-/

open Finset Set MeasureTheory
open scoped BigOperators ENNReal

namespace ClassMassGatePacking

noncomputable section

/-- Codes of concatenations of `k` words in base `B`, with leading zeroes allowed. -/
def packed (B : ℕ) (good : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => (good ×ˢ packed B good k).image fun w => w.1 * B ^ k + w.2

theorem packed_lt {B : ℕ} {good : Finset ℕ} (hg : ∀ w ∈ good, w < B)
    {k j : ℕ} (hj : j ∈ packed B good k) : j < B ^ k := by
  induction k generalizing j with
  | zero => simpa [packed] using hj
  | succ k ih =>
    rcases Finset.mem_image.mp hj with ⟨⟨w, v⟩, hv, rfl⟩
    have hv' := Finset.mem_product.mp hv
    have hw := hg w hv'.1
    calc
      w * B ^ k + v < w * B ^ k + B ^ k := Nat.add_lt_add_left (ih hv'.2) _
      _ = (w + 1) * B ^ k := by ring
      _ ≤ B ^ (k + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (by omega)

theorem packed_card {B : ℕ} {good : Finset ℕ} (hg : ∀ w ∈ good, w < B) (k : ℕ) :
    (packed B good k).card = good.card ^ k := by
  induction k with
  | zero => simp [packed]
  | succ k ih =>
    unfold packed
    rw [Finset.card_image_of_injOn, Finset.card_product, ih, pow_succ']
    intro a ha b hb hab
    rcases a with ⟨w, v⟩
    rcases b with ⟨w', v'⟩
    have hv := packed_lt hg (Finset.mem_product.mp ha).2
    have hv' := packed_lt hg (Finset.mem_product.mp hb).2
    change w * B ^ k + v = w' * B ^ k + v' at hab
    have hnext := congrArg (fun n => n % B ^ k) hab
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hv'] at hnext
    subst v'
    have hcancel : w * B ^ k = w' * B ^ k := Nat.add_right_cancel hab
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right (by omega) hcancel) rfl

/-- Dyadic cylinder represented as a half-open interval. -/
def cell (D j : ℕ) : Set ℝ := Ico ((j : ℝ) / D) (((j : ℝ) + 1) / D)

def localGate (D : ℕ) (codes : Finset ℕ) : Set ℝ := ⋃ j ∈ codes, cell D j

def gate (D : ℕ) (codes : Finset ℕ) : Set ℝ := Int.fract ⁻¹' localGate D codes

def circleLebesgue : Measure ℝ := volume.restrict (Ico 0 1)

private theorem cell_subset {D j : ℕ} (hj : j < D) : cell D j ⊆ Ico (0 : ℝ) 1 := by
  intro x hx
  have hD : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hupper : (j : ℝ) + 1 ≤ D := by exact_mod_cast (show j + 1 ≤ D by omega)
  exact ⟨le_trans (by positivity) hx.1, hx.2.trans_le ((div_le_iff₀ hD).2 (by simpa))⟩

theorem measurableSet_localGate (D : ℕ) (codes : Finset ℕ) :
    MeasurableSet (localGate D codes) := by
  exact codes.measurableSet_biUnion fun _ _ => measurableSet_Ico

theorem measurableSet_gate (D : ℕ) (codes : Finset ℕ) : MeasurableSet (gate D codes) :=
  measurable_fract (measurableSet_localGate D codes)

theorem gate_periodic (D : ℕ) (codes : Finset ℕ) :
    Function.Periodic (fun x : ℝ => x ∈ gate D codes) 1 := by
  intro x
  simp [gate, Int.fract_add_one]

theorem gate_inter_unit {D : ℕ} {codes : Finset ℕ} (hc : ∀ j ∈ codes, j < D) :
    gate D codes ∩ Ico 0 1 = localGate D codes := by
  ext x
  constructor
  · rintro ⟨hx, hunit⟩
    simpa [gate, Int.fract_eq_self.2 hunit] using hx
  · intro hx
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
    have hunit := cell_subset (hc j hj) hxj
    exact ⟨by simpa [gate, Int.fract_eq_self.2 hunit] using hx, hunit⟩

theorem gate_measure {D : ℕ} {codes : Finset ℕ} (hD : 0 < D)
    (hc : ∀ j ∈ codes, j < D) :
    circleLebesgue (gate D codes) = ENNReal.ofReal ((codes.card : ℝ) / D) := by
  rw [circleLebesgue, Measure.restrict_apply (measurableSet_gate _ _), gate_inter_unit hc, localGate,
    measure_biUnion_finset]
  · simp only [cell, Real.volume_Ico, ← sub_div, add_sub_cancel_left, Finset.sum_const,
      nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_one_div]
  · intro i hi j hj hij
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have hf {u v : ℕ} (huv : u < v) : Disjoint (cell D u) (cell D v) := by
      have hle : (u : ℝ) + 1 ≤ v := by exact_mod_cast (show u + 1 ≤ v by omega)
      refine Set.disjoint_left.mpr fun x hx hy => ?_
      exact (hx.2.not_ge) ((div_le_div_of_nonneg_right hle hD'.le).trans hy.1)
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact hf hij
    · exact (hf hji).symm
  · exact fun _ _ => measurableSet_Ico

/-- The block observable starts at exponent zero. -/
def blockCos (b : ℕ) (x : ℝ) : ℝ := ∑ r ∈ range b, Real.cos (2 * Real.pi * (2 : ℝ) ^ r * x)

private theorem cos_shift_integer (r : ℕ) (x : ℝ) (w : ℤ) :
    Real.cos (2 * Real.pi * (2 : ℝ) ^ r * (x + w)) =
      Real.cos (2 * Real.pi * (2 : ℝ) ^ r * x) := by
  convert Real.cos_add_int_mul_two_pi (2 * Real.pi * (2 : ℝ) ^ r * x) (2 ^ r * w) using 2
  push_cast
  ring

private theorem blockCos_split (b k : ℕ) (x : ℝ) (w : ℕ) :
    blockCos (b + b * k) x = blockCos b x + blockCos (b * k) ((2 : ℝ) ^ b * x - w) := by
  simp only [blockCos]
  rw [Finset.sum_range_add]
  apply congrArg ((∑ r ∈ range b, Real.cos (2 * Real.pi * (2 : ℝ) ^ r * x)) + ·)
  apply Finset.sum_congr rfl
  intro r _
  rw [pow_add]
  convert cos_shift_integer r ((2 : ℝ) ^ b * x - w) (w : ℤ) using 2
  push_cast
  ring

/-- A packed cylinder inherits the block mean bounds for every continuation. -/
theorem packed_blockCos_bounds {b : ℕ} {good : Finset ℕ} {lo hi : ℝ}
    (hg : ∀ w ∈ good, w < 2 ^ b)
    (hblock : ∀ w ∈ good, ∀ x : ℝ, (w : ℝ) / (2 : ℝ) ^ b ≤ x →
      x ≤ ((w : ℝ) + 1) / (2 : ℝ) ^ b → lo * b ≤ blockCos b x ∧ blockCos b x ≤ hi * b)
    {k j : ℕ} (hj : j ∈ packed (2 ^ b) good k) {x : ℝ} (hx : x ∈ cell ((2 ^ b) ^ k) j) :
    lo * (b * k : ℕ) ≤ blockCos (b * k) x ∧ blockCos (b * k) x ≤ hi * (b * k : ℕ) := by
  induction k generalizing j x with
  | zero => simp [blockCos]
  | succ k ih =>
    rcases Finset.mem_image.mp hj with ⟨⟨w, v⟩, hm, rfl⟩
    obtain ⟨hw, hv⟩ := Finset.mem_product.mp hm
    have hvl := packed_lt hg hv
    have hv' : (v : ℝ) + 1 ≤ ((2 : ℝ) ^ b) ^ k := by exact_mod_cast (show v + 1 ≤ (2 ^ b) ^ k by omega)
    have hB : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have hP : (0 : ℝ) < ((2 : ℝ) ^ b) ^ k := by positivity
    have hprod : (0 : ℝ) < ((2 : ℝ) ^ b) ^ k * (2 : ℝ) ^ b := mul_pos hP hB
    have hxl := hx.1
    have hxu := hx.2
    push_cast [pow_succ] at hxl hxu
    rw [div_le_iff₀ hprod] at hxl
    rw [lt_div_iff₀ hprod] at hxu
    have hrem : (2 : ℝ) ^ b * x - w ∈ cell ((2 ^ b) ^ k) v := by
      constructor
      · change (v : ℝ) / (↑(((2 : ℕ) ^ b) ^ k) : ℝ) ≤ _
        push_cast
        rw [div_le_iff₀ hP]
        nlinarith
      · change _ < ((v : ℝ) + 1) / (↑(((2 : ℕ) ^ b) ^ k) : ℝ)
        push_cast
        rw [lt_div_iff₀ hP]
        nlinarith
    have hleft : (w : ℝ) / (2 : ℝ) ^ b ≤ x := by
      rw [div_le_iff₀ hB]
      have h0 : 0 ≤ (v : ℝ) / ((2 : ℝ) ^ b) ^ k := by positivity
      have h := hrem.1
      push_cast at h
      nlinarith
    have hright : x ≤ ((w : ℝ) + 1) / (2 : ℝ) ^ b := by
      rw [le_div_iff₀ hB]
      have h := hrem.2
      push_cast at h
      have h1 : ((v : ℝ) + 1) / ((2 : ℝ) ^ b) ^ k ≤ 1 := (div_le_iff₀ hP).2 (by simpa)
      linarith [h.trans_le h1]
    obtain ⟨hlo, hhi⟩ := hblock w hw x hleft hright
    obtain ⟨hlo', hhi'⟩ := ih hv hrem
    rw [Nat.mul_succ, add_comm (b * k) b, blockCos_split b k x w]
    rw [Nat.cast_add, mul_add, mul_add]
    exact ⟨add_le_add hlo hlo', add_le_add hhi hhi'⟩

private def boundary (D j : ℕ) (u : ℝ) : Set ℝ :=
  Ico ((j : ℝ) / D) ((j : ℝ) / D + |u|) ∪
    Ico (((j : ℝ) + 1) / D - |u|) (((j : ℝ) + 1) / D)

private theorem volume_boundary_le (D j : ℕ) (u : ℝ) :
    volume (boundary D j u) ≤ ENNReal.ofReal (2 * |u|) := by
  unfold boundary
  refine (measure_union_le _ _).trans ?_
  rw [Real.volume_Ico, Real.volume_Ico, add_sub_cancel_left,
    sub_sub_cancel, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), two_mul]

/-- The part of the gate sent outside itself fits in one pair of strips per cell. -/
theorem gate_miss_le {D : ℕ} {codes : Finset ℕ} (hD : 0 < D)
    (hc : ∀ j ∈ codes, j < D) (u : ℝ) :
    circleLebesgue ({x | x ∈ gate D codes ∧ x + u ∉ gate D codes}) ≤
      ENNReal.ofReal (2 * (D : ℝ) * |u|) * circleLebesgue (gate D codes) := by
  have hmeas : MeasurableSet {x : ℝ | x ∈ gate D codes ∧ x + u ∉ gate D codes} :=
    (measurableSet_gate D codes).inter ((measurableSet_gate D codes).preimage
      (measurable_id.add_const u)).compl
  rw [circleLebesgue, Measure.restrict_apply hmeas, ← circleLebesgue, gate_measure hD hc]
  calc
    _ ≤ volume (⋃ j ∈ codes, boundary D j u) := by
      apply measure_mono
      rintro x ⟨⟨hx, hmiss⟩, hxunit⟩
      have hxlocal : x ∈ localGate D codes := by rw [← gate_inter_unit hc]; exact ⟨hx, hxunit⟩
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hxlocal
      apply Set.mem_iUnion₂.mpr
      refine ⟨j, hj, ?_⟩
      have hm : x + u ∉ cell D j := by
        intro h
        apply hmiss
        have hunit := cell_subset (hc j hj) h
        have hlocal : x + u ∈ localGate D codes := Set.mem_iUnion₂.mpr ⟨j, hj, h⟩
        simpa [gate, Int.fract_eq_self.2 hunit] using hlocal
      have hlo := hxj.1
      have hup := hxj.2
      have hmissCell : x + u < (j : ℝ) / D ∨ ((j : ℝ) + 1) / D ≤ x + u := by
        by_cases h : (j : ℝ) / D ≤ x + u
        · exact Or.inr (le_of_not_gt fun h' => hm ⟨h, h'⟩)
        · exact Or.inl (lt_of_not_ge h)
      rcases hmissCell with h | h
      · exact Or.inl ⟨hlo, by linarith [neg_abs_le u]⟩
      · exact Or.inr ⟨by linarith [le_abs_self u], hup⟩
    _ ≤ ∑ j ∈ codes, volume (boundary D j u) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ codes, ENNReal.ofReal (2 * |u|) := sum_le_sum fun j _ => volume_boundary_le D j u
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
      field_simp

/-- The image of a period-one real set in the additive circle. -/
def circularImage (s : Set ℝ) : Set UnitAddCircle := (fun x : ℝ => (x : UnitAddCircle)) '' s

theorem preimage_circularImage (s : Set ℝ) (hp : Function.Periodic (fun x : ℝ => x ∈ s) 1) :
    (fun x : ℝ => (x : UnitAddCircle)) ⁻¹' circularImage s = s := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    have hzero : ((x - y : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, show (x : UnitAddCircle) = y from he.symm, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero
    have hxy : x = y + (m : ℝ) := by
      change m • (1 : ℝ) = x - y at hm
      rw [zsmul_eq_mul, mul_one] at hm
      linarith
    have hperiod : (y + (m : ℝ) ∈ s) = (y ∈ s) := by
      simpa only [zsmul_one] using hp.zsmul m y
    rwa [hxy, hperiod]
  · exact fun hx => ⟨x, hx, rfl⟩

theorem measurableSet_circularImage (s : Set ℝ) (hs : MeasurableSet s)
    (hp : Function.Periodic (fun x : ℝ => x ∈ s) 1) : MeasurableSet (circularImage s) := by
  change MeasurableSet ((fun x : ℝ => (x : UnitAddCircle)) ⁻¹' circularImage s)
  rwa [preimage_circularImage s hp]

theorem measurePreserving_circleQuotient :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle) circleLebesgue volume := by
  unfold circleLebesgue
  rw [Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
  simpa using UnitAddCircle.measurePreserving_mk 0

theorem volume_circularImage (s : Set ℝ) (hs : MeasurableSet s)
    (hp : Function.Periodic (fun x : ℝ => x ∈ s) 1) :
    volume (circularImage s) = circleLebesgue s := by
  rw [← measurePreserving_circleQuotient.measure_preimage
    (measurableSet_circularImage s hs hp).nullMeasurableSet, preimage_circularImage s hp]

private theorem periodic_measure (s : Set ℝ) (hs : MeasurableSet s)
    (hp : Function.Periodic (fun x : ℝ => x ∈ s) 1) (u : ℝ) :
    circleLebesgue ((fun x : ℝ => x + u) ⁻¹' s) = circleLebesgue s := by
  let q : ℝ → UnitAddCircle := fun x => x
  let Q : Set UnitAddCircle := circularImage s
  have hq : q ⁻¹' Q = s := preimage_circularImage s hp
  have hQ : MeasurableSet Q := measurableSet_circularImage s hs hp
  have hmp : MeasurePreserving q circleLebesgue volume := measurePreserving_circleQuotient
  have heq : (fun x : ℝ => x + u) ⁻¹' s = q ⁻¹' ((fun y : UnitAddCircle => y + (u : UnitAddCircle)) ⁻¹' Q) := by
    rw [← hq]
    ext x
    simp only [Set.mem_preimage, q, AddCircle.coe_add]
  have hshift : MeasurableSet ((fun y : UnitAddCircle => y + (u : UnitAddCircle)) ⁻¹' Q) :=
    hQ.preimage (measurable_id.add_const (u : UnitAddCircle))
  rw [heq, hmp.measure_preimage hshift.nullMeasurableSet,
    measure_preimage_add_right, ← hmp.measure_preimage hQ.nullMeasurableSet, hq]

/-- Offset failures are bounded by the gate boundary loss and the original excluded mass. -/
theorem gate_failure_le {D : ℕ} {codes : Finset ℕ} (hD : 0 < D)
    (hc : ∀ j ∈ codes, j < D) (E : Set ℝ) (hE : MeasurableSet E)
    (hEp : Function.Periodic (fun x : ℝ => x ∈ E) 1) (u : ℝ) :
    circleLebesgue {x | x ∈ gate D codes ∧ x + u ∉ gate D codes \ E} ≤
      ENNReal.ofReal (2 * (D : ℝ) * |u|) * circleLebesgue (gate D codes) +
        circleLebesgue (gate D codes ∩ E) := by
  have hsubset : {x | x ∈ gate D codes ∧ x + u ∉ gate D codes \ E} ⊆
      {x | x ∈ gate D codes ∧ x + u ∉ gate D codes} ∪
        (fun x : ℝ => x + u) ⁻¹' (gate D codes ∩ E) := by
    rintro x ⟨hx, hu⟩
    by_cases hgate : x + u ∈ gate D codes
    · exact Or.inr ⟨hgate, by by_contra h; exact hu ⟨hgate, h⟩⟩
    · exact Or.inl ⟨hx, hgate⟩
  have hp : Function.Periodic (fun x : ℝ => x ∈ gate D codes ∩ E) 1 := by
    intro x
    exact congrArg₂ And (gate_periodic D codes x) (hEp x)
  refine (measure_mono hsubset).trans ((measure_union_le _ _).trans ?_)
  rw [periodic_measure _ ((measurableSet_gate _ _).inter hE) hp u]
  exact add_le_add_left (gate_miss_le hD hc u) _

/-- The packed gate's failure bound stated directly for circular Haar measure. -/
theorem circular_gate_failure_le {D : ℕ} {codes : Finset ℕ} (hD : 0 < D)
    (hc : ∀ j ∈ codes, j < D) (E : Set UnitAddCircle) (hE : MeasurableSet E) (u : ℝ) :
    let G := circularImage (gate D codes)
    volume {t | t ∈ G ∧ t + (u : UnitAddCircle) ∉ G \ E} ≤
      ENNReal.ofReal (2 * (D : ℝ) * |u|) * volume G + volume (G ∩ E) := by
  let q : ℝ → UnitAddCircle := fun x => x
  let G := circularImage (gate D codes)
  have hG : MeasurableSet G :=
    measurableSet_circularImage _ (measurableSet_gate D codes) (gate_periodic D codes)
  have hq : q ⁻¹' G = gate D codes := preimage_circularImage _ (gate_periodic D codes)
  have hbad : MeasurableSet {t : UnitAddCircle | t ∈ G ∧ t + (u : UnitAddCircle) ∉ G \ E} :=
    hG.inter ((hG.diff hE).preimage (measurable_id.add_const _)).compl
  have hEq : q ⁻¹' {t : UnitAddCircle | t ∈ G ∧ t + (u : UnitAddCircle) ∉ G \ E} =
      {x | x ∈ gate D codes ∧ x + u ∉ gate D codes \ (q ⁻¹' E)} := by
    rw [← hq]
    ext x
    simp [q]
  have hEp : Function.Periodic (fun x : ℝ => x ∈ q ⁻¹' E) 1 := by
    intro x
    change (q (x + 1) ∈ E) = (q x ∈ E)
    rw [show q (x + 1) = q x from AddCircle.coe_add_period 1 x]
  change volume {t | t ∈ G ∧ t + (u : UnitAddCircle) ∉ G \ E} ≤
    ENNReal.ofReal (2 * (D : ℝ) * |u|) * volume G + volume (G ∩ E)
  rw [← measurePreserving_circleQuotient.measure_preimage hbad.nullMeasurableSet,
    ← measurePreserving_circleQuotient.measure_preimage hG.nullMeasurableSet,
    ← measurePreserving_circleQuotient.measure_preimage (hG.inter hE).nullMeasurableSet]
  change circleLebesgue (q ⁻¹' _) ≤ ENNReal.ofReal _ * circleLebesgue (q ⁻¹' G) +
    circleLebesgue (q ⁻¹' (G ∩ E))
  rw [hEq, Set.preimage_inter, hq]
  exact gate_failure_le hD hc _ (hE.preimage measurePreserving_circleQuotient.measurable) hEp u

/-- Both directions of gate disagreement under a translation, with a common relative bound. -/
theorem gate_disagreement_le {D : ℕ} {codes : Finset ℕ} (hD : 0 < D)
    (hc : ∀ j ∈ codes, j < D) (u : ℝ) :
    circleLebesgue ({x | x ∈ gate D codes ∧ x + u ∉ gate D codes} ∪
      {x | x + u ∈ gate D codes ∧ x ∉ gate D codes}) ≤
        ENNReal.ofReal (4 * (D : ℝ) * |u|) * circleLebesgue (gate D codes) := by
  let miss : Set ℝ := {x | x ∈ gate D codes ∧ x + (-u) ∉ gate D codes}
  have hmeas : MeasurableSet miss :=
    (measurableSet_gate D codes).inter ((measurableSet_gate D codes).preimage
      (measurable_id.add_const (-u))).compl
  have hp : Function.Periodic (fun x : ℝ => x ∈ miss) 1 := by
    intro x
    change (x + 1 ∈ gate D codes ∧ (x + 1) + (-u) ∉ gate D codes) =
      (x ∈ gate D codes ∧ x + (-u) ∉ gate D codes)
    rw [show x + 1 + (-u) = x + (-u) + 1 by ring]
    exact congrArg₂ And (gate_periodic D codes x) (congrArg Not (gate_periodic D codes (x + (-u))))
  have heq : {x : ℝ | x + u ∈ gate D codes ∧ x ∉ gate D codes} =
      (fun x : ℝ => x + u) ⁻¹' miss := by
    ext x
    simp [miss]
  refine (measure_union_le _ _).trans ?_
  rw [heq, periodic_measure miss hmeas hp u]
  have hneg := gate_miss_le hD hc (-u)
  rw [abs_neg] at hneg
  refine (add_le_add (gate_miss_le hD hc u) hneg).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

/-- The resonant observable sums exponents `1` through `L`. -/
def bandCos (L : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ range L, Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * x)

theorem bandCos_eq_sum_Icc (L : ℕ) (x : ℝ) :
    bandCos L x = ∑ r ∈ Finset.Icc 1 L, Real.cos (2 * Real.pi * (2 : ℝ) ^ r * x) := by
  have hset : Finset.Icc 1 L = Finset.Ico 1 (L + 1) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hset, Finset.sum_Ico_eq_sum_range]
  simp [bandCos, add_comm 1]

private theorem bandCos_fract (L : ℕ) (x : ℝ) : bandCos L (Int.fract x) = bandCos L x := by
  apply Finset.sum_congr rfl
  intro r _
  simpa only [Int.fract_add_floor] using (cos_shift_integer (r + 1) (Int.fract x) ⌊x⌋).symm

private theorem blockCos_sub_bandCos {N L : ℕ} (hN : L + 1 ≤ N) (x : ℝ) :
    |blockCos N x - bandCos L x| ≤ ((N - L : ℕ) : ℝ) := by
  let f : ℕ → ℝ := fun r => Real.cos (2 * Real.pi * (2 : ℝ) ^ r * x)
  let m := N - (1 + L)
  have hlen : 1 + L + m = N := by dsimp [m]; omega
  have hdec : blockCos N x = f 0 + bandCos L x + ∑ i ∈ range m, f (1 + L + i) := by
    change (∑ i ∈ range N, f i) = _
    rw [← hlen, Finset.sum_range_add, Finset.sum_range_add f 1 L]
    simp [bandCos, f, add_comm 1]
  rw [hdec, add_comm (f 0), add_assoc, add_sub_cancel_left]
  have htail : |∑ i ∈ range m, f (1 + L + i)| ≤ (m : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range m, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => Real.abs_cos_le_one _
      _ = m := by simp
  have hsize : 1 + m = N - L := by dsimp [m]; omega
  calc
    _ ≤ |f 0| + |∑ i ∈ range m, f (1 + L + i)| := abs_add_le _ _
    _ ≤ 1 + m := add_le_add (Real.abs_cos_le_one _) htail
    _ = _ := by exact_mod_cast hsize

/-- A gate built from sufficiently many good blocks lies in the strict digit-sum band. -/
theorem packed_gate_band {b k L : ℕ} {good : Finset ℕ}
    (hg : ∀ w ∈ good, w < 2 ^ b)
    (hblock : ∀ w ∈ good, ∀ x : ℝ, (w : ℝ) / (2 : ℝ) ^ b ≤ x →
      x ≤ ((w : ℝ) + 1) / (2 : ℝ) ^ b →
      (50001 / 100000 : ℝ) * b ≤ blockCos b x ∧ blockCos b x ≤ (50999 / 100000 : ℝ) * b)
    (hN₁ : L + 1 ≤ b * k) (hN₂ : b * k ≤ L + b + 1) (hL : 200001 * (b + 1) ≤ L)
    {x : ℝ} (hx : x ∈ gate ((2 ^ b) ^ k) (packed (2 ^ b) good k)) :
    (1 / 2 : ℝ) * L < bandCos L x ∧ bandCos L x < (51 / 100 : ℝ) * L := by
  obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp (show Int.fract x ∈ localGate _ _ from hx)
  obtain ⟨hlo, hhi⟩ := packed_blockCos_bounds hg hblock hj hxj
  have herr := blockCos_sub_bandCos hN₁ (Int.fract x)
  rw [abs_le, Nat.cast_sub (by omega)] at herr
  have hNlo : (L : ℝ) ≤ (b * k : ℕ) := by exact_mod_cast (show L ≤ b * k by omega)
  have hNhi : ((b * k : ℕ) : ℝ) ≤ (L : ℝ) + b + 1 := by exact_mod_cast hN₂
  have hLn : (200001 : ℝ) * ((b : ℝ) + 1) ≤ L := by exact_mod_cast hL
  have hb : (0 : ℝ) ≤ b := by positivity
  rw [← bandCos_fract L x]
  constructor <;> linarith [herr.1, herr.2]

/-- For a fixed good block of length `3m`, obtain the gate for every sufficiently long prefix.
The same dyadic denominator controls the total cell-boundary loss. -/
theorem exists_packed_gate {m L : ℕ} {good : Finset ℕ} (hm : 0 < m)
    (hg : good ⊆ range (2 ^ (3 * m))) (hcard : 2 ^ (2 * m) ≤ good.card)
    (hblock : ∀ w ∈ good, ∀ x : ℝ, (w : ℝ) / (2 : ℝ) ^ (3 * m) ≤ x →
      x ≤ ((w : ℝ) + 1) / (2 : ℝ) ^ (3 * m) →
      (50001 / 100000 : ℝ) * (3 * m : ℕ) ≤ blockCos (3 * m) x ∧
        blockCos (3 * m) x ≤ (50999 / 100000 : ℝ) * (3 * m : ℕ))
    (hL : 200001 * (3 * m + 1) ≤ L) :
    ∃ D : ℕ, ∃ codes : Finset ℕ,
      0 < D ∧ D ≤ 2 ^ (L + 3 * m + 1) ∧ (∀ j ∈ codes, j < D) ∧
      ENNReal.ofReal (1 / (2 : ℝ) ^ (L / 3 + m + 1)) ≤ circleLebesgue (gate D codes) ∧
      ∀ x ∈ gate D codes,
        (1 / 2 : ℝ) * L < bandCos L x ∧ bandCos L x < (51 / 100 : ℝ) * L := by
  let b := 3 * m
  let k := (L + 1) / b + 1
  have hb : 0 < b := by dsimp [b]; omega
  have hdiv := Nat.mod_add_div (L + 1) b
  have hmod := Nat.mod_lt (L + 1) hb
  have hN₁ : L + 1 ≤ b * k := by dsimp [k]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hN₂ : b * k ≤ L + b + 1 := by dsimp [k]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hg' : ∀ w ∈ good, w < 2 ^ b := fun w hw => mem_range.mp (hg hw)
  have hD : 0 < (2 ^ b : ℕ) ^ k := by positivity
  refine ⟨(2 ^ b) ^ k, packed (2 ^ b) good k, hD, ?_, (fun _ => packed_lt hg'), ?_, ?_⟩
  · rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hN₂
  · rw [gate_measure hD (fun _ => packed_lt hg'), packed_card hg']
    push_cast
    apply ENNReal.ofReal_le_ofReal
    have hmk₃ : b * k = 3 * (m * k) := by dsimp [b]; ring
    have hmk : m * k ≤ L / 3 + m + 1 := by
      rw [hmk₃] at hN₂
      dsimp [b] at hN₂
      omega
    have hnumer : (2 : ℝ) ^ (2 * m * k) ≤ (good.card : ℝ) ^ k := by
      rw [pow_mul]
      gcongr
      exact_mod_cast hcard
    calc
      _ ≤ 1 / (2 : ℝ) ^ (m * k) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hmk)
      _ = (2 : ℝ) ^ (2 * m * k) / ((2 : ℝ) ^ b) ^ k := by
        rw [← pow_mul, hmk₃, show 3 * (m * k) = 2 * m * k + m * k by ring, pow_add]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hnumer (by positivity)
  · intro x hx
    exact packed_gate_band hg' hblock hN₁ hN₂ hL hx

/-- At the half-logarithmic binary length, the gate mass lower bound has scale `n⁻¹ᐟ⁶`. -/
theorem gate_mass_scale {L m : ℕ} {n : ℝ} (hn : 0 < n)
    (hL : (2 : ℝ) ^ (2 * L) ≤ n) :
    (1 / (2 : ℝ) ^ (m + 1)) * n ^ (-(1 / 6) : ℝ) ≤
      1 / (2 : ℝ) ^ (L / 3 + m + 1) := by
  have hpow : (n ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = n := by
    rw [← Real.rpow_natCast (n ^ (1 / 6 : ℝ)) 6, ← Real.rpow_mul hn.le]
    norm_num
  have hbase : (2 : ℝ) ^ (L / 3) ≤ n ^ (1 / 6 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 6 ≠ 0)).1
    rw [hpow, ← pow_mul]
    exact (pow_le_pow_right₀ (by norm_num) (show L / 3 * 6 ≤ 2 * L by omega)).trans hL
  rw [Real.rpow_neg hn.le, ← one_div]
  calc
    _ ≤ (1 / (2 : ℝ) ^ (m + 1)) * (1 / (2 : ℝ) ^ (L / 3)) :=
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hbase) (by positivity)
    _ = _ := by
      rw [one_div_mul_one_div, ← pow_add, show m + 1 + L / 3 = L / 3 + m + 1 by omega]

/-- Offsets of size `δ/n` have relative boundary loss of order `1/√n`. -/
theorem gate_offset_scale {D L C : ℕ} {n δ u : ℝ} (hn : 0 < n)
    (hL : (2 : ℝ) ^ (2 * L) ≤ n) (hD : D ≤ 2 ^ (L + C)) (hu : |u| ≤ δ / n) :
    2 * (D : ℝ) * |u| ≤ (2 * (2 : ℝ) ^ C * δ) / Real.sqrt n := by
  have hs := Real.sqrt_pos.2 hn
  have hroot : (2 : ℝ) ^ L ≤ Real.sqrt n := by
    apply (pow_le_pow_iff_left₀ (by positivity) hs.le (by decide : 2 ≠ 0)).1
    rwa [← pow_mul, Real.sq_sqrt hn.le, mul_comm L 2]
  have hD' : (D : ℝ) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ C := by
    rw [← pow_add]
    exact_mod_cast hD
  have hquot : Real.sqrt n / n = 1 / Real.sqrt n := by
    apply (div_eq_div_iff hn.ne' hs.ne').2
    simpa [pow_two] using Real.sq_sqrt hn.le
  have hδ : 0 ≤ δ / n := (abs_nonneg u).trans hu
  calc
    _ ≤ 2 * ((2 : ℝ) ^ L * (2 : ℝ) ^ C) * (δ / n) := by gcongr
    _ ≤ 2 * (Real.sqrt n * (2 : ℝ) ^ C) * (δ / n) := by gcongr
    _ = (2 * (2 : ℝ) ^ C * δ) * (Real.sqrt n / n) := by ring
    _ = _ := by rw [hquot, mul_one_div]

#print axioms packed_lt
#print axioms packed_card
#print axioms gate_measure
#print axioms packed_blockCos_bounds
#print axioms gate_miss_le
#print axioms measurePreserving_circleQuotient
#print axioms volume_circularImage
#print axioms gate_failure_le
#print axioms circular_gate_failure_le
#print axioms gate_disagreement_le
#print axioms bandCos_eq_sum_Icc
#print axioms packed_gate_band
#print axioms exists_packed_gate
#print axioms gate_mass_scale
#print axioms gate_offset_scale

end

end ClassMassGatePacking
