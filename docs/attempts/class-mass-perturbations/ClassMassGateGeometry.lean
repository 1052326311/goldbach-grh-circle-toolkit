import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Circular windows, the collision bound, and the loss at a translated gate. -/

open MeasureTheory Set Metric
open scoped ENNReal

namespace ClassMassGateGeometry

noncomputable section

abbrev Circle := UnitAddCircle

instance : IsProbabilityMeasure (volume : Measure Circle) :=
  ⟨UnitAddCircle.measure_univ⟩

/-- The covering map preserves the measures on a real short window and its circular image. -/
theorem measurePreserving_short_window {r : ℝ} (hr : r < 1 / 2) :
    MeasurePreserving ((↑) : ℝ → Circle)
      (volume.restrict (closedBall 0 r)) (volume.restrict (closedBall 0 r)) := by
  have h := (UnitAddCircle.measurePreserving_mk (-(1 / 2))).restrict_preimage
    (s := closedBall (0 : Circle) r) measurableSet_closedBall
  rw [Measure.restrict_restrict (AddCircle.measurable_mk' measurableSet_closedBall)] at h
  have hI : Ioc (-(1 / 2 : ℝ)) (-(1 / 2) + 1) ⊆ closedBall (0 : ℝ) (|1| / 2) := by
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add, abs_one]
    intro x hx
    exact ⟨hx.1.le, by linarith [hx.2]⟩
  have hpre := AddCircle.coe_real_preimage_closedBall_inter_eq (p := 1) _ hI (ε := r)
  simp only [AddCircle.coe_zero, abs_one, ite_eq_left hr] at hpre
  rw [hpre, inter_eq_left.mpr] at h
  · exact h
  · intro x hx
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem coe_mem_short_window {u r : ℝ} (hu : |u| ≤ r) (hr : r < 1 / 2) :
    (u : Circle) ∈ closedBall 0 r := by
  rw [mem_closedBall, dist_zero_right]
  change ‖(u : AddCircle (1 : ℝ))‖ ≤ r
  rw [(AddCircle.norm_coe_eq_abs_iff (p := 1) one_ne_zero).2 (by simpa using hu.trans hr.le)]
  exact hu

theorem exists_real_short_offset {u : Circle} {r : ℝ} (hu : u ∈ closedBall 0 r) :
    ∃ v : ℝ, |v| ≤ r ∧ (v : Circle) = u := by
  let v := (AddCircle.equivIoc 1 (-(1 / 2))) u
  have hv : ((v : ℝ) : Circle) = u := by
    exact (AddCircle.equivIoc 1 (-(1 / 2))).symm_apply_apply u
  have hvb : |(v : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨v.property.1.le, by linarith [v.property.2]⟩
  refine ⟨v, ?_, hv⟩
  rw [← (AddCircle.norm_coe_eq_abs_iff (p := 1) one_ne_zero).2 (by simpa using hvb), hv]
  simpa only [mem_closedBall, dist_zero_right] using hu

/-- Translation on the unit circle as a measure-preserving measurable equivalence. -/
def shift (x : Circle) : Circle ≃ᵐ Circle where
  toEquiv := Equiv.addLeft x
  measurable_toFun := measurable_const.add measurable_id
  measurable_invFun := measurable_const.add measurable_id

@[simp] theorem shift_apply (x u : Circle) : shift x u = x + u := rfl

theorem measurePreserving_shift (x : Circle) :
    MeasurePreserving (shift x) volume volume :=
  measurePreserving_add_left volume x

theorem shift_image_closedBall (x : Circle) (r : ℝ) :
    shift x '' closedBall 0 r = closedBall x r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [shift_apply, mem_closedBall, add_comm x, dist_eq_norm, add_sub_cancel_right]
    simpa only [mem_closedBall, dist_zero_right] using hu
  · intro hy
    refine ⟨y - x, ?_, by simp [add_comm x, sub_add_cancel]⟩
    simpa [mem_closedBall, dist_eq_norm] using hy

theorem volume_window {r : ℝ} (x : Circle) (hr : r ≤ 1 / 2) :
    volume (closedBall x r) = ENNReal.ofReal (2 * r) := by
  rw [AddCircle.volume_closedBall, min_eq_right (by linarith)]

theorem volumeReal_window {r : ℝ} (x : Circle) (hr₀ : 0 ≤ r) (hr : r ≤ 1 / 2) :
    volume.real (closedBall x r) = 2 * r := by
  rw [measureReal_def, volume_window x hr, ENNReal.toReal_ofReal (by positivity)]

/-- Collision at radius `2*r` removes the whole window, including an endpoint contact. -/
def collision (s : Finset ι) (r : ℝ) (x : ι → Circle) (i : ι) : Prop :=
  ∃ j ∈ s, j ≠ i ∧ dist (x i) (x j) ≤ 2 * r

noncomputable def retained (s : Finset ι) (r : ℝ) (x : ι → Circle) : Finset ι := by
  classical
  exact s.filter (fun i => ¬ collision s r x i)

theorem retained_subset (s : Finset ι) (r : ℝ) (x : ι → Circle) : retained s r x ⊆ s := by
  classical
  exact Finset.filter_subset _ _

theorem retained_pairwiseDisjoint (s : Finset ι) (r : ℝ) (x : ι → Circle) :
    PairwiseDisjoint (↑(retained s r x) : Set ι) (fun i => closedBall (x i) r) := by
  classical
  intro i hi j hj hij
  have hni := (Finset.mem_filter.mp (show i ∈ retained s r x from hi)).2
  apply closedBall_disjoint_closedBall
  rw [← two_mul]
  exact lt_of_not_ge (fun hle => hni ⟨j, retained_subset s r x hj, hij.symm, hle⟩)

theorem retained_mass {r : ℝ} (hr₀ : 0 ≤ r) (hr : r ≤ 1 / 2) (s : Finset ι)
    (x : ι → Circle) (hcount : (15 : ℝ) * s.card / 16 ≤ (retained s r x).card) :
    15 * (s.card * (2 * r)) / 16 ≤ ∑ i ∈ retained s r x, volume.real (closedBall (x i) r) := by
  simp only [volumeReal_window _ hr₀ hr, Finset.sum_const, nsmul_eq_mul]
  calc
    _ = (15 * s.card / 16) * (2 * r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)

/-- Uniform sampling from a circle gate of positive measure. -/
def gateLaw (G : Set Circle) : Measure Circle := (volume G)⁻¹ • volume.restrict G

theorem gateLaw_apply {G U : Set Circle} (hU : MeasurableSet U) :
    gateLaw G U = volume (U ∩ G) / volume G := by
  rw [gateLaw, smul_apply, Measure.restrict_apply hU, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem isProbabilityMeasure_gateLaw {G : Set Circle} (hg : volume G ≠ 0) :
    IsProbabilityMeasure (gateLaw G) := by
  constructor
  rw [gateLaw_apply MeasurableSet.univ, univ_inter, ENNReal.div_self hg (measure_ne_top _ _)]

theorem measurePreserving_real_gate {G : Set Circle} (hG : MeasurableSet G) :
    let G₀ := ((↑) : ℝ → Circle) ⁻¹' G ∩ Ioc 0 1
    MeasurePreserving ((↑) : ℝ → Circle) (volume.restrict G₀) (volume.restrict G) := by
  intro G₀
  have h := (UnitAddCircle.measurePreserving_mk 0).restrict_preimage hG
  rw [Measure.restrict_restrict (AddCircle.measurable_mk' hG), zero_add] at h
  exact h

theorem volume_real_gate {G : Set Circle} (hG : MeasurableSet G) :
    (volume : Measure ℝ) (((↑) : ℝ → Circle) ⁻¹' G ∩ Ioc 0 1) = volume G := by
  have h := measurePreserving_real_gate hG
  have h' := congrArg (fun m : Measure Circle => m univ) h.map_eq
  rw [Measure.map_apply h.measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h'
  exact h'

/-- Pulling a circular gate back to a fundamental interval gives the same normalized law. -/
theorem map_real_gateLaw {G : Set Circle} (hG : MeasurableSet G) :
    let G₀ := ((↑) : ℝ → Circle) ⁻¹' G ∩ Ioc 0 1
    Measure.map ((↑) : ℝ → Circle) ((volume G₀)⁻¹ • volume.restrict G₀) = gateLaw G := by
  intro G₀
  have h := measurePreserving_real_gate hG
  rw [Measure.map_smul _ h.measurable.aemeasurable, h.map_eq, volume_real_gate hG, gateLaw]

section Collision

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

private theorem measurableSet_near {x y : Ω → Circle} (hx : Measurable x)
    (hy : Measurable y) (r : ℝ) : MeasurableSet {ω | dist (x ω) (y ω) ≤ r} :=
  measurableSet_le (hx.dist hy) measurable_const

/-- For a fixed center, the chance of a second uniform center landing within `2*r`
is at most `4*r / volume G`. This is uniform in the location of the first center. -/
theorem gateLaw_near_le {G : Set Circle} {r : ℝ} (hr : r ≤ 1 / 4) (x : Circle) :
    gateLaw G (closedBall x (2 * r)) ≤ ENNReal.ofReal (4 * r) / volume G := by
  rw [gateLaw_apply measurableSet_closedBall]
  apply ENNReal.div_le_div_right
  calc
    _ ≤ volume (closedBall x (2 * r)) := measure_mono inter_subset_left
    _ = _ := by rw [volume_window x (by linarith), show 2 * (2 * r) = 4 * r by ring]

/-- Independent centers satisfy the same pairwise bound, by conditioning on the first one. -/
theorem measure_near_le {G : Set Circle} {r : ℝ} (hr : r ≤ 1 / 4)
    {x y : Ω → Circle} (hx : Measurable x) (hy : Measurable y)
    (hindep : ProbabilityTheory.IndepFun x y P) (hymap : P.map y = gateLaw G) :
    P {ω | dist (x ω) (y ω) ≤ 2 * r} ≤ ENNReal.ofReal (4 * r) / volume G := by
  let S : Set (Circle × Circle) := {z | dist z.1 z.2 ≤ 2 * r}
  have hS : MeasurableSet S := measurableSet_le (measurable_fst.dist measurable_snd) measurable_const
  have hmp : Measurable (fun ω => (x ω, y ω)) := hx.prodMk hy
  calc
    _ = (P.map (fun ω => (x ω, y ω))) S := (Measure.map_apply hmp hS).symm
    _ = ∫⁻ z, gateLaw G (closedBall z (2 * r)) ∂(P.map x) := by
      rw [hindep.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable, hymap]
      let : IsFiniteMeasure (gateLaw G) := hymap ▸ inferInstanceAs (IsFiniteMeasure (P.map y))
      rw [Measure.prod_apply hS]
      exact lintegral_congr fun z => by
        congr 1
        ext u
        simp [S, mem_closedBall, dist_comm]
    _ ≤ ∫⁻ _, ENNReal.ofReal (4 * r) / volume G ∂(P.map x) :=
      lintegral_mono (gateLaw_near_le hr)
    _ = _ := by rw [lintegral_const, Measure.map_apply hx MeasurableSet.univ, preimage_univ,
      measure_univ, mul_one]

theorem measurableSet_collision (s : Finset ι) (r : ℝ) (x : ι → Ω → Circle)
    (hx : ∀ j ∈ s, Measurable (x j)) {i : ι} (hi : i ∈ s) :
    MeasurableSet {ω | collision s r (fun j => x j ω) i} := by
  classical
  have h : {ω | collision s r (fun j => x j ω) i} =
      ⋃ j ∈ s.erase i, {ω | dist (x i ω) (x j ω) ≤ 2 * r} := by
    ext ω
    simp only [collision, mem_ofPred_eq, mem_iUnion, Finset.mem_erase]
    tauto
  rw [h]
  exact (s.erase i).measurableSet_biUnion fun j hj =>
    measurableSet_near (hx i hi) (hx j (Finset.mem_of_mem_erase hj)) _

/-- Union over the other centers. The coarser factor `s.card` avoids exceptional `M=0,1`
conventions and is the collision budget used in the asymptotic argument. -/
theorem measure_collision_le {G : Set Circle} {r : ℝ} (hr : r ≤ 1 / 4) (s : Finset ι)
    (x : ι → Ω → Circle) (hx : ∀ j ∈ s, Measurable (x j))
    (hindep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ProbabilityTheory.IndepFun (x i) (x j) P)
    (hmap : ∀ j ∈ s, P.map (x j) = gateLaw G) {i : ι} (hi : i ∈ s) :
    P {ω | collision s r (fun j => x j ω) i} ≤ s.card * (ENNReal.ofReal (4 * r) / volume G) := by
  classical
  have h : {ω | collision s r (fun j => x j ω) i} =
      ⋃ j ∈ s.erase i, {ω | dist (x i ω) (x j ω) ≤ 2 * r} := by
    ext ω
    simp only [collision, mem_ofPred_eq, mem_iUnion, Finset.mem_erase]
    tauto
  rw [h]
  calc
    _ ≤ ∑ j ∈ s.erase i, P {ω | dist (x i ω) (x j ω) ≤ 2 * r} :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ s.erase i, ENNReal.ofReal (4 * r) / volume G := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
      exact measure_near_le P hr (hx i hi) (hx j hjs) (hindep i hi j hjs hji.symm) (hmap j hjs)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact Finset.erase_subset i s

omit [MeasurableSpace Ω] in
/-- The sum of the collision indicators is the number removed. -/
theorem sum_indicator_collision_eq (s : Finset ι) (r : ℝ) (x : ι → Ω → Circle) (ω : Ω) :
    (∑ i ∈ s, ({ω | collision s r (fun j => x j ω) i} : Set Ω).indicator
      (fun _ => (1 : ℝ≥0∞)) ω) = (s.card - (retained s r (fun j => x j ω)).card : ℕ) := by
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.eq_sub_of_add_eq (Finset.card_filter_add_card_filter_not (s := s)
    (fun i => collision s r (fun j => x j ω) i))

/-- The expected number of removed centers is at most `M` times the individual
collision bound. -/
theorem lintegral_collision_count_le {G : Set Circle} {r : ℝ} (hr : r ≤ 1 / 4) (s : Finset ι)
    (x : ι → Ω → Circle) (hx : ∀ j ∈ s, Measurable (x j))
    (hindep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ProbabilityTheory.IndepFun (x i) (x j) P)
    (hmap : ∀ j ∈ s, P.map (x j) = gateLaw G) :
    (∫⁻ ω, ((s.card - (retained s r (fun j => x j ω)).card : ℕ) : ℝ≥0∞) ∂P) ≤
      s.card * (s.card * (ENNReal.ofReal (4 * r) / volume G)) := by
  simp_rw [← sum_indicator_collision_eq (Ω := Ω) s r x]
  rw [lintegral_finsetSum _ fun i hi => measurable_const.indicator
    (measurableSet_collision s r x hx hi)]
  calc
    _ ≤ ∑ _ ∈ s, s.card * (ENNReal.ofReal (4 * r) / volume G) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [lintegral_indicator_const (measurableSet_collision s r x hx hi) 1, one_mul]
      exact measure_collision_le P hr s x hx hindep hmap hi
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Collision

section GateLoss

/-- At a fixed shift the lost mass is controlled by the one-sided translation
loss of `G` and the overlap of the exclusion with `G`. -/
theorem gateLaw_bad_offset_le {G E : Set Circle} (hG : MeasurableSet G)
    (hE : MeasurableSet E) (hg : volume G ≠ 0) (u : Circle) {η ε : ℝ≥0∞}
    (hstable : volume (G \ (shift u ⁻¹' G)) ≤ η * volume G)
    (hexcluded : volume (E ∩ G) ≤ ε * volume G) :
    gateLaw G {x | x + u ∉ G \ E} ≤ η + ε := by
  have hm : MeasurableSet {x : Circle | x + u ∉ G \ E} :=
    (hG.diff hE).compl.preimage (measurable_id.add_const u)
  have hsub : {x : Circle | x + u ∉ G \ E} ∩ G ⊆
      (G \ (shift u ⁻¹' G)) ∪ (shift u ⁻¹' (E ∩ G)) := by
    intro x hx
    by_cases hxG : x + u ∈ G
    · right
      have hxE : x + u ∈ E := by
        by_contra hn
        exact hx.1 ⟨hxG, hn⟩
      simpa [add_comm u x] using (show x + u ∈ E ∩ G from ⟨hxE, hxG⟩)
    · left
      exact ⟨hx.2, by simpa [add_comm u x] using hxG⟩
  rw [gateLaw_apply hm]
  apply (ENNReal.div_le_iff_le_mul (Or.inl hg) (Or.inl (measure_ne_top _ _))).2
  calc
    _ ≤ volume ((G \ (shift u ⁻¹' G)) ∪ (shift u ⁻¹' (E ∩ G))) := measure_mono hsub
    _ ≤ volume (G \ (shift u ⁻¹' G)) + volume (shift u ⁻¹' (E ∩ G)) := measure_union_le _ _
    _ ≤ _ := by
      rw [(measurePreserving_shift u).measure_preimage (hE.inter hG).nullMeasurableSet, add_mul]
      exact add_le_add hstable hexcluded

/-- The portion of a circular window outside `A` is the mass of the failed common offsets. -/
theorem window_loss_eq_lintegral {A : Set Circle} (hA : MeasurableSet A)
    (x : Circle) (r : ℝ) :
    volume (closedBall x r \ A) = ∫⁻ u in closedBall 0 r,
      ({u : Circle | x + u ∉ A} : Set Circle).indicator (fun _ => (1 : ℝ≥0∞)) u := by
  have hbad : MeasurableSet {u : Circle | x + u ∉ A} :=
    hA.compl.preimage (measurable_const.add measurable_id)
  rw [lintegral_indicator_const hbad 1, one_mul, Measure.restrict_apply hbad,
    ← (measurePreserving_shift x).measure_preimage
      (measurableSet_closedBall.diff hA).nullMeasurableSet]
  congr 1
  ext u
  have hball : shift x u ∈ closedBall x r ↔ u ∈ closedBall 0 r := by
    rw [← shift_image_closedBall x r, (shift x).injective.mem_set_image]
  simp only [mem_preimage, mem_sdiff, mem_inter_iff, mem_ofPred_eq]
  rw [hball, shift_apply]
  exact and_comm

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

private theorem measurable_indicator_bad_offset {A : Set Circle} (hA : MeasurableSet A)
    {x : Ω → Circle} (hx : Measurable x) :
    Measurable (Function.uncurry (fun ω u =>
      ({u : Circle | x ω + u ∉ A} : Set Circle).indicator (fun _ => (1 : ℝ≥0∞)) u)) := by
  let B : Set (Ω × Circle) := {z | x z.1 + z.2 ∉ A}
  have hB : MeasurableSet B := hA.compl.preimage ((hx.comp measurable_fst).add measurable_snd)
  exact measurable_const.indicator hB

theorem measurable_window_loss {A : Set Circle} (hA : MeasurableSet A)
    {x : Ω → Circle} (hx : Measurable x) (r : ℝ) :
    Measurable (fun ω => volume (closedBall (x ω) r \ A)) := by
  simp_rw [window_loss_eq_lintegral hA]
  exact (measurable_indicator_bad_offset hA hx).lintegral_prod_right

/-- The expected lost offset mass in one window, using Tonelli and the common
gate law for the sampled center. -/
theorem lintegral_window_loss_le {G E : Set Circle} (hG : MeasurableSet G)
    (hE : MeasurableSet E) (hg : volume G ≠ 0) {r : ℝ} (hr : r ≤ 1 / 2)
    {x : Ω → Circle} (hx : Measurable x) (hmap : P.map x = gateLaw G) {η ε : ℝ≥0∞}
    (hstable : ∀ u ∈ closedBall (0 : Circle) r,
      volume (G \ (shift u ⁻¹' G)) ≤ η * volume G)
    (hexcluded : volume (E ∩ G) ≤ ε * volume G) :
    (∫⁻ ω, volume (closedBall (x ω) r \ (G \ E)) ∂P) ≤
      ENNReal.ofReal (2 * r) * (η + ε) := by
  simp_rw [window_loss_eq_lintegral (hG.diff hE)]
  rw [lintegral_lintegral_swap (measurable_indicator_bad_offset (hG.diff hE) hx).aemeasurable]
  calc
    _ ≤ ∫⁻ _ in closedBall (0 : Circle) r, (η + ε) := by
      apply setLIntegral_mono' measurableSet_closedBall
      intro u hu
      have hbad : MeasurableSet {y : Circle | y + u ∉ G \ E} :=
        (hG.diff hE).compl.preimage (measurable_id.add_const u)
      have hpre : MeasurableSet {ω | x ω + u ∉ G \ E} := hbad.preimage hx
      have heq (ω : Ω) : ({u : Circle | x ω + u ∉ G \ E} : Set Circle).indicator
          (fun _ => (1 : ℝ≥0∞)) u =
          ({ω | x ω + u ∉ G \ E} : Set Ω).indicator (fun _ => (1 : ℝ≥0∞)) ω := rfl
      simp_rw [heq]
      rw [lintegral_indicator_const hpre 1, one_mul]
      change P (x ⁻¹' {y : Circle | y + u ∉ G \ E}) ≤ η + ε
      rw [← Measure.map_apply hx hbad, hmap]
      exact gateLaw_bad_offset_le hG hE hg u (hstable u hu) hexcluded
    _ = _ := by rw [setLIntegral_const, volume_window 0 hr, mul_comm]

/-- Sum over all centers, before discarding the collided ones. -/
theorem lintegral_sum_window_loss_le {G E : Set Circle} (hG : MeasurableSet G)
    (hE : MeasurableSet E) (hg : volume G ≠ 0) {r : ℝ} (hr : r ≤ 1 / 2) (s : Finset ι)
    (x : ι → Ω → Circle) (hx : ∀ j ∈ s, Measurable (x j))
    (hmap : ∀ j ∈ s, P.map (x j) = gateLaw G) {η ε : ℝ≥0∞}
    (hstable : ∀ u ∈ closedBall (0 : Circle) r,
      volume (G \ (shift u ⁻¹' G)) ≤ η * volume G)
    (hexcluded : volume (E ∩ G) ≤ ε * volume G) :
    (∫⁻ ω, ∑ i ∈ s, volume (closedBall (x i ω) r \ (G \ E)) ∂P) ≤
      (s.card * ENNReal.ofReal (2 * r)) * (η + ε) := by
  rw [lintegral_finsetSum _ fun i hi => measurable_window_loss (hG.diff hE) (hx i hi) r]
  calc
    _ ≤ ∑ _ ∈ s, ENNReal.ofReal (2 * r) * (η + ε) :=
      Finset.sum_le_sum fun i hi => lintegral_window_loss_le P hG hE hg hr (hx i hi)
        (hmap i hi) hstable hexcluded
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end GateLoss

section FailureEvents

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem measure_event_le_sixteen {f : Ω → ℝ≥0∞} (hf : Measurable f)
    {event : Set Ω} {V b : ℝ≥0∞} (hV₀ : V ≠ 0) (hVtop : V ≠ ⊤)
    (hevent : event ⊆ {ω | V / 16 ≤ f ω}) (hbound : (∫⁻ ω, f ω ∂P) ≤ V * b) :
    P event ≤ 16 * b := by
  have h16 : (16 : ℝ≥0∞) ≠ 0 := by norm_num
  have h16t : (16 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hV16₀ : V / 16 ≠ 0 := (ENNReal.div_pos hV₀ h16t).ne'
  have hV16top : V / 16 ≠ ⊤ := ENNReal.div_ne_top hVtop h16
  apply (ENNReal.mul_le_mul_iff_right hV16₀ hV16top).mp
  calc
    V / 16 * P event ≤ V / 16 * P {ω | V / 16 ≤ f ω} := by gcongr
    _ ≤ V * b := (mul_meas_ge_le_lintegral hf _).trans hbound
    _ = (V / 16) * (16 * b) := by
      have h : V / 16 * 16 = V := by
        rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel h16 h16t, mul_one]
      rw [← mul_assoc, h]

/-- Markov's inequality turns the collision expectation into the failure probability
at the exact retained-count threshold used by the deterministic window assembly. -/
theorem measure_insufficient_retained_le {G : Set Circle} {r : ℝ} (hr : r ≤ 1 / 4)
    (s : Finset ι) (hs : s.Nonempty) (x : ι → Ω → Circle)
    (hx : ∀ j ∈ s, Measurable (x j))
    (hindep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ProbabilityTheory.IndepFun (x i) (x j) P)
    (hmap : ∀ j ∈ s, P.map (x j) = gateLaw G) :
    P {ω | (retained s r (fun j => x j ω)).card < (15 : ℝ) * s.card / 16} ≤
      16 * (s.card * (ENNReal.ofReal (4 * r) / volume G)) := by
  have hc : s.card ≠ 0 := hs.card_ne_zero
  have hm : Measurable (fun ω => ((s.card - (retained s r (fun j => x j ω)).card : ℕ) : ℝ≥0∞)) := by
    simp_rw [← sum_indicator_collision_eq s r x]
    exact Finset.measurable_sum _ fun i hi => measurable_const.indicator (measurableSet_collision s r x hx hi)
  refine measure_event_le_sixteen P (V := (s.card : ℝ≥0∞)) hm ?_ (ENNReal.natCast_ne_top _) ?_ ?_
  · exact_mod_cast hc
  · intro ω hω
    change (↑s.card : ℝ≥0∞) / 16 ≤
      ((s.card - (retained s r (fun j => x j ω)).card : ℕ) : ℝ≥0∞)
    have hle : (retained s r (fun j => x j ω)).card ≤ s.card :=
      Finset.card_le_card (retained_subset s r _)
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by norm_num))
      (ENNReal.natCast_ne_top _)).mp
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_sub hle]
    norm_num
    change ((retained s r (fun j => x j ω)).card : ℝ) < 15 * s.card / 16 at hω
    linarith
  · exact lintegral_collision_count_le P hr s x hx hindep hmap

/-- Markov's inequality for the total offset loss, before discarding any centers. -/
theorem measure_excess_window_loss_le {G E : Set Circle} (hG : MeasurableSet G)
    (hE : MeasurableSet E) (hg : volume G ≠ 0) {r : ℝ} (hr₀ : 0 < r) (hr : r ≤ 1 / 2)
    (s : Finset ι) (hs : s.Nonempty) (x : ι → Ω → Circle)
    (hx : ∀ j ∈ s, Measurable (x j)) (hmap : ∀ j ∈ s, P.map (x j) = gateLaw G)
    {η ε : ℝ≥0∞} (hstable : ∀ u ∈ closedBall (0 : Circle) r,
      volume (G \ (shift u ⁻¹' G)) ≤ η * volume G)
    (hexcluded : volume (E ∩ G) ≤ ε * volume G) :
    P {ω | (s.card : ℝ) * (2 * r) / 16 <
      ∑ i ∈ s, volume.real (closedBall (x i ω) r \ (G \ E))} ≤ 16 * (η + ε) := by
  let V : ℝ≥0∞ := s.card * ENNReal.ofReal (2 * r)
  have hV₀ : V ≠ 0 := by
    dsimp [V]
    apply mul_ne_zero
    · exact_mod_cast hs.card_ne_zero
    · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hVtop : V ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hm : Measurable (fun ω => ∑ i ∈ s, volume (closedBall (x i ω) r \ (G \ E))) :=
    Finset.measurable_sum _ fun i hi => measurable_window_loss (hG.diff hE) (hx i hi) r
  refine measure_event_le_sixteen P (V := V) hm hV₀ hVtop ?_ ?_
  · intro ω hω
    change V / 16 ≤ ∑ i ∈ s, volume (closedBall (x i ω) r \ (G \ E))
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top hVtop (by norm_num))
      (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)).mp
    rw [ENNReal.toReal_div, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    simp only [V, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity :
      0 ≤ 2 * r), measureReal_def] at *
    norm_num
    exact hω.le
  · exact lintegral_sum_window_loss_le P hG hE hg hr s x hx hmap hstable hexcluded

/-- The deterministic loss bound remains true when collided windows are discarded. -/
theorem sum_retained_window_loss_le (s : Finset ι) (r : ℝ) (x : ι → Circle) (A : Set Circle) :
    (∑ i ∈ retained s r x, volume.real (closedBall (x i) r \ A)) ≤
      ∑ i ∈ s, volume.real (closedBall (x i) r \ A) :=
  Finset.sum_le_sum_of_subset_of_nonneg (retained_subset s r x) (fun _ _ _ => measureReal_nonneg)

end FailureEvents

end

end ClassMassGateGeometry

#print axioms ClassMassGateGeometry.measurePreserving_short_window
#print axioms ClassMassGateGeometry.map_real_gateLaw
#print axioms ClassMassGateGeometry.retained_pairwiseDisjoint
#print axioms ClassMassGateGeometry.retained_mass
#print axioms ClassMassGateGeometry.measure_insufficient_retained_le
#print axioms ClassMassGateGeometry.measure_excess_window_loss_le
#print axioms ClassMassGateGeometry.sum_retained_window_loss_le
