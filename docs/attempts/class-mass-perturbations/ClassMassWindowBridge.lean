import ClassMassGateGeometry

/-! Integrating on circular windows of radius less than half a turn is equivalent to
integrating their translates over a common interval of real offsets. -/

open MeasureTheory Set Metric
open scoped BigOperators

namespace ClassMassWindowBridge

open ClassMassGateGeometry

private theorem continuous_offset (center : UnitAddCircle) :
    Continuous (fun u : ℝ => center + (u : UnitAddCircle)) :=
  continuous_const.add (AddCircle.continuous_mk' (1 : ℝ))

/-- Translate a short closed arc to the origin and lift it to a real interval. -/
theorem integral_closedBall_eq_real_offsets (center : UnitAddCircle) {r : ℝ}
    (hr : r < 1 / 2) {f : UnitAddCircle → ℝ} (hf : Continuous f) :
    (∫ t in closedBall center r, f t) =
      ∫ u in Icc (-r) r, f (center + (u : UnitAddCircle)) := by
  have ht : Continuous (fun t : UnitAddCircle => f (center + t)) :=
    hf.comp (continuous_const.add continuous_id)
  have hshort := measurePreserving_short_window hr
  calc
    (∫ t in closedBall center r, f t) =
        ∫ t in closedBall (0 : UnitAddCircle) r, f (center + t) := by
      rw [← shift_image_closedBall center r]
      exact (measurePreserving_shift center).setIntegral_image_emb
        (shift center).measurableEmbedding f _
    _ = ∫ u in closedBall (0 : ℝ) r, f (center + (u : UnitAddCircle)) := by
      rw [← hshort.map_eq]
      exact integral_map hshort.measurable.aemeasurable ht.aestronglyMeasurable
    _ = _ := by rw [Real.closedBall_eq_Icc, zero_sub, zero_add]

/-- The real offset can be added before taking the circle quotient. -/
theorem integral_closedBall_eq_integral_offset (center : ℝ) {r : ℝ}
    (hr : r < 1 / 2) {f : UnitAddCircle → ℝ} (hf : Continuous f) :
    (∫ t in closedBall (center : UnitAddCircle) r, f t) =
      ∫ u in Icc (-r) r, f ((center + u : ℝ) : UnitAddCircle) := by
  simpa only [AddCircle.coe_add] using integral_closedBall_eq_real_offsets
    (center : UnitAddCircle) hr hf

/-- An estimate on the common-offset sum over all centers bounds the total integral
over any subcollection of the windows when the energies are nonnegative. -/
theorem sum_window_integrals_le_of_common_offset {J : Type*} (s kept : Finset J)
    (hkept : kept ⊆ s) (center : J → UnitAddCircle) {r B : ℝ}
    (hr₀ : 0 ≤ r) (hr : r < 1 / 2) (f : J → UnitAddCircle → ℝ)
    (hf : ∀ j ∈ s, Continuous (f j)) (hn : ∀ j ∈ s, ∀ t, 0 ≤ f j t)
    (hbound : ∀ u ∈ Icc (-r) r, ∑ j ∈ s, f j (center j + (u : UnitAddCircle)) ≤ B) :
    (∑ j ∈ kept, ∫ t in closedBall (center j) r, f j t) ≤ 2 * r * B := by
  have hint (j : J) (hj : j ∈ kept) :
      IntegrableOn (fun u : ℝ => f j (center j + (u : UnitAddCircle))) (Icc (-r) r) :=
    ((hf j (hkept hj)).comp (continuous_offset (center j))).integrableOn_Icc
  calc
    _ = ∑ j ∈ kept, ∫ u in Icc (-r) r, f j (center j + (u : UnitAddCircle)) :=
      Finset.sum_congr rfl fun j hj =>
        integral_closedBall_eq_real_offsets (center j) hr (hf j (hkept hj))
    _ = ∫ u in Icc (-r) r, ∑ j ∈ kept, f j (center j + (u : UnitAddCircle)) :=
      (integral_finsetSum kept hint).symm
    _ ≤ ∫ _ in Icc (-r) r, B := by
      apply setIntegral_mono_on (integrable_finsetSum kept hint) (integrable_const _) measurableSet_Icc
      intro u hu
      exact (Finset.sum_le_sum_of_subset_of_nonneg hkept (fun j hj _ => hn j hj _)).trans (hbound u hu)
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ r - -r)]
      ring

end ClassMassWindowBridge
