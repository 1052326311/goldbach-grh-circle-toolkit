import GoldbachCircleToolkit.ContinuousParsevalTrigKit
import ClassMassPeakAssembly
import ClassMassRandomSigns

/-! The class projection and its correction energy for the shared center and sign laws. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace ClassMassProjectionBudget

open ClassMassPeakAssembly (classMean)
open GoldbachCircleToolkit.ContinuousParseval
open GoldbachCircleToolkit.ClassMassRandomSigns

noncomputable section

variable {ι κ J Γ Ω : Type*}

/-- The weighted class mean of the cosine vector at one center. -/
def classCos (s : Finset ι) (w : ι → ℝ) (freq : ι → ℤ) (t : ℝ) : ℝ :=
  classMean s w (fun p => Real.cos (2 * Real.pi * (freq p : ℝ) * t))

theorem continuous_classCos (s : Finset ι) (w : ι → ℝ) (freq : ι → ℤ) :
    Continuous (classCos s w freq) := by
  unfold classCos classMean
  fun_prop

private theorem eChar_re (k : ℤ) (t : ℝ) :
    (eChar ((k : ℝ) * t)).re = Real.cos (2 * Real.pi * (k : ℝ) * t) := by
  unfold eChar
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ↑((k : ℝ) * t) =
      (↑(2 * Real.pi * (k : ℝ) * t) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

/-- Parseval bounds one weighted class mean, including classes of unequal total weight. -/
theorem setAverage_classMean_cos_sq_le (s : Finset ι) (w : ι → ℝ) (freq : ι → ℤ)
    (hf : Set.InjOn freq s) (hw : ∀ p ∈ s, 0 ≤ w p)
    (hW : 0 < ∑ p ∈ s, w p) (H : ℝ) (hH : ∀ p ∈ s, w p ≤ H)
    {G : Set ℝ} (hG : G ⊆ Ioc 0 1) :
    (⨍ t in G, (∑ p ∈ s, w p) * classCos s w freq t ^ 2) ≤
      H / volume.real G := by
  let W := ∑ p ∈ s, w p
  let F : ℝ → ℂ := fun t => ∑ p ∈ s, (w p : ℂ) * eChar ((freq p : ℝ) * t)
  have hcont : Continuous F := by
    unfold F
    exact continuous_finsetSum _ fun p _ =>
      continuous_const.mul (continuous_eChar.comp (continuous_const.mul continuous_id))
  have hre (t : ℝ) : (F t).re = ∑ p ∈ s, w p * Real.cos (2 * Real.pi * (freq p : ℝ) * t) := by
    simp [F, Complex.re_sum, Complex.mul_re, eChar_re]
  have hpoint (t : ℝ) : W * classCos s w freq t ^ 2 ≤ ‖F t‖ ^ 2 / W := by
    rw [classCos, classMean, ← hre]
    change W * ((F t).re / W) ^ 2 ≤ _
    rw [le_div_iff₀ hW]
    have hcancel : W * ((F t).re / W) ^ 2 * W = (F t).re ^ 2 := by
      field_simp [show W ≠ 0 from hW.ne']
    rw [hcancel]
    rw [← sq_abs (F t).re]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hint₁ : IntegrableOn (fun t => W * classCos s w freq t ^ 2) G :=
    ((continuous_classCos s w freq).pow 2 |>.const_mul W).integrableOn_Ioc.mono_set hG
  have hint₂ : IntegrableOn (fun t => ‖F t‖ ^ 2 / W) (Ioc (0 : ℝ) 1) :=
    ((hcont.norm.pow 2).div_const W).integrableOn_Ioc
  have hparseval : (∫ t in Ioc (0 : ℝ) 1, ‖F t‖ ^ 2) = ∑ p ∈ s, w p ^ 2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, ← zero_add (1 : ℝ)]
    unfold F
    rw [continuous_parseval_general 0 s freq hf]
    simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsum : (∑ p ∈ s, w p ^ 2) ≤ H * W := by
    dsimp [W]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hH p hp) (hw p hp)
  rw [setAverage_eq, smul_eq_mul, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
  calc
    (∫ t in G, W * classCos s w freq t ^ 2) ≤ ∫ t in G, ‖F t‖ ^ 2 / W :=
      integral_mono hint₁ (hint₂.mono_set hG) hpoint
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, ‖F t‖ ^ 2 / W :=
      setIntegral_mono_set hint₂ (ae_of_all _ fun _ => div_nonneg (sq_nonneg _) hW.le)
        (ae_of_all _ hG)
    _ = (∑ p ∈ s, w p ^ 2) / W := by rw [integral_div, hparseval]
    _ ≤ H := (div_le_iff₀ hW).mpr hsum

/-- The common vector planted with the same signs and centers at each frequency.
The amplitude parameter is the paper's `2 * a`. -/
def plantedCosines (S : Finset J) (freq : ι → ℤ) (A : ℝ)
    (center : J → Γ → ℝ) (sign : J → Ω → ℝ) (c : Γ) (ω : Ω) (p : ι) : ℝ :=
  ∑ j ∈ S, (A * Real.cos (2 * Real.pi * (freq p : ℝ) * center j c)) * sign j ω

/-- Squared weighted norm of the class-constant projection. -/
def projectedEnergy (classes : Finset κ) (members : κ → Finset ι)
    (w x : ι → ℝ) : ℝ :=
  ∑ k ∈ classes, (∑ p ∈ members k, w p) * classMean (members k) w x ^ 2

private theorem classMean_plantedCosines (s : Finset ι) (w : ι → ℝ) (S : Finset J)
    (freq : ι → ℤ) (A : ℝ) (center : J → Γ → ℝ) (sign : J → Ω → ℝ) (c : Γ) (ω : Ω) :
    classMean s w (plantedCosines S freq A center sign c ω) =
      ∑ j ∈ S, (A * classCos s w freq (center j c)) * sign j ω := by
  unfold classMean plantedCosines classCos
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [show ∀ p : ι,
    w p * (A * Real.cos (2 * Real.pi * (freq p : ℝ) * center j c) * sign j ω) =
      A * (w p * Real.cos (2 * Real.pi * (freq p : ℝ) * center j c)) * sign j ω by
    intro p
    ring]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  unfold classMean
  ring

private theorem abs_sign_eq_one {x : ℝ} (h : x ^ 2 = 1) : |x| = 1 := by
  simpa using (sq_eq_sq_iff_abs_eq_abs x (1 : ℝ)).mp (by simpa using h)

private theorem abs_classCos_le_one (s : Finset ι) (w : ι → ℝ) (freq : ι → ℤ) (t : ℝ)
    (hw : ∀ p ∈ s, 0 ≤ w p) (hW : 0 < ∑ p ∈ s, w p) :
    |classCos s w freq t| ≤ 1 := by
  rw [classCos, classMean, abs_div, abs_of_pos hW, div_le_one hW]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [abs_mul, abs_of_nonneg (hw p hp)]
  exact mul_le_of_le_one_right (hw p hp) (Real.abs_cos_le_one _)

private theorem memLp_plantedCosines
    {Δ : Type*} [MeasurableSpace Δ] {ν : Measure Δ} [IsFiniteMeasure ν]
    (S : Finset J) (freq : ι → ℤ) (A : ℝ) (center sign : J → Δ → ℝ)
    (hc : ∀ j ∈ S, Measurable (center j)) (hs : ∀ j ∈ S, Measurable (sign j))
    (hsq : ∀ j ∈ S, ∀ x : Δ, sign j x ^ 2 = 1) (p : ι) :
    MemLp (fun x => plantedCosines S freq A center sign x x p) 2 ν := by
  unfold plantedCosines
  apply memLp_finsetSum S
  intro j hj
  have hcm := hc j hj
  have hsm := hs j hj
  apply MemLp.of_bound (C := |A|) (by fun_prop)
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_sign_eq_one (hsq j hj x), mul_one]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private theorem memLp_classMean {Δ : Type*} [MeasurableSpace Δ] {ν : Measure Δ}
    (s : Finset ι) (w : ι → ℝ) (X : Δ → ι → ℝ)
    (hX : ∀ p ∈ s, MemLp (fun x => X x p) 2 ν) :
    MemLp (fun x => classMean s w (X x)) 2 ν := by
  simpa only [classMean, div_eq_mul_inv, mul_comm _ ((∑ p ∈ s, w p)⁻¹)] using
    (memLp_finsetSum s fun p hp => (hX p hp).const_mul (w p)).const_mul ((∑ p ∈ s, w p)⁻¹)

private theorem integrable_projectedEnergy {Δ : Type*} [MeasurableSpace Δ] {ν : Measure Δ}
    (classes : Finset κ) (members : κ → Finset ι) (w : ι → ℝ) (X : Δ → ι → ℝ)
    (hX : ∀ p, MemLp (fun x => X x p) 2 ν) :
    Integrable (fun x => projectedEnergy classes members w (X x)) ν := by
  unfold projectedEnergy
  exact integrable_finsetSum classes fun k _ =>
    (memLp_classMean (members k) w X (fun p _ => hX p)).integrable_sq.const_mul _

/-- The coordinatewise symmetric clipping used in the correction. -/
def clipped (B : ℝ) (x : ι → ℝ) (p : ι) : ℝ := max (-B) (min B (x p))

/-- Squared error from clipping before restoring any class totals. -/
def clippingEnergy (classes : Finset κ) (members : κ → Finset ι)
    (w : ι → ℝ) (B : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ k ∈ classes, ∑ p ∈ members k, w p * (clipped B x p - x p) ^ 2

/-- Squared energy of the correction from the raw perturbation to the centered clipped vector. -/
def correctionEnergy (classes : Finset κ) (members : κ → Finset ι)
    (w : ι → ℝ) (B : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ k ∈ classes, ∑ p ∈ members k,
    w p * ((clipped B x p - classMean (members k) w (clipped B x)) - x p) ^ 2

private theorem memLp_clipped {Δ : Type*} [MeasurableSpace Δ] {ν : Measure Δ}
    [IsFiniteMeasure ν] (X : Δ → ι → ℝ) (p : ι) {B : ℝ} (hB : 0 ≤ B)
    (hX : MemLp (fun x => X x p) 2 ν) :
    MemLp (fun x => clipped B (X x) p) 2 ν := by
  have hm := hX.aestronglyMeasurable.aemeasurable
  apply MemLp.of_bound (C := B)
  · exact (aemeasurable_const.max (aemeasurable_const.min hm)).aestronglyMeasurable
  · refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem integrable_clippingEnergy {Δ : Type*} [MeasurableSpace Δ] {ν : Measure Δ}
    [IsFiniteMeasure ν] (classes : Finset κ) (members : κ → Finset ι) (w : ι → ℝ)
    (X : Δ → ι → ℝ) (hX : ∀ p, MemLp (fun x => X x p) 2 ν) {B : ℝ} (hB : 0 ≤ B) :
    Integrable (fun x => clippingEnergy classes members w B (X x)) ν := by
  unfold clippingEnergy
  exact integrable_finsetSum classes fun k _ => integrable_finsetSum (members k) fun p _ =>
    ((memLp_clipped X p hB (hX p)).sub (hX p)).integrable_sq.const_mul _

theorem integrable_correctionEnergy {Δ : Type*} [MeasurableSpace Δ] {ν : Measure Δ}
    [IsFiniteMeasure ν] (classes : Finset κ) (members : κ → Finset ι) (w : ι → ℝ)
    (X : Δ → ι → ℝ) (hX : ∀ p, MemLp (fun x => X x p) 2 ν) {B : ℝ} (hB : 0 ≤ B) :
    Integrable (fun x => correctionEnergy classes members w B (X x)) ν := by
  have hm (p : ι) := memLp_clipped X p hB (hX p)
  unfold correctionEnergy
  refine integrable_finsetSum classes fun k _ => integrable_finsetSum (members k) fun p _ => ?_
  have hmean := memLp_classMean (members k) w (fun x => clipped B (X x)) (fun q _ => hm q)
  exact (((hm p).sub hmean).sub (hX p)).integrable_sq.const_mul _

theorem correctionEnergy_le (classes : Finset κ) (members : κ → Finset ι) (w : ι → ℝ)
    (B : ℝ) (x : ι → ℝ) (hW : ∀ k ∈ classes, 0 < ∑ p ∈ members k, w p) :
    correctionEnergy classes members w B x ≤
      clippingEnergy classes members w B x + projectedEnergy classes members w x := by
  unfold correctionEnergy clippingEnergy projectedEnergy
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k hk =>
    ClassMassPeakAssembly.correction_energy_le (members k) w (clipped B x) x (hW k hk)

section CenterSign

variable [MeasurableSpace Γ] [MeasurableSpace Ω]
variable {ρ : Measure Γ} [IsProbabilityMeasure ρ] {μ : Measure Ω}

set_option maxHeartbeats 1000000 in
theorem memLp_plantedCosines_prod [IsFiniteMeasure μ]
    (S : Finset J) (freq : ι → ℤ) (A : ℝ) (center : J → Γ → ℝ) (sign : J → Ω → ℝ)
    (hc : ∀ j ∈ S, Measurable (center j)) (hs : ∀ j, Measurable (sign j))
    (hsq : ∀ j ∈ S, ∀ ω, sign j ω ^ 2 = 1) (p : ι) :
    MemLp (fun x : Γ × Ω => plantedCosines S freq A center sign x.1 x.2 p) 2 (ρ.prod μ) :=
  memLp_plantedCosines S freq A (ν := ρ.prod μ)
    (fun j (x : Γ × Ω) => center j x.1) (fun j (x : Γ × Ω) => sign j x.2)
    (fun j hj => (hc j hj).comp measurable_fst) (fun j _ => (hs j).comp measurable_snd)
    (fun j hj x => hsq j hj x.2) p

set_option maxHeartbeats 1000000 in
/-- Mean-square projected energy on the joint product law. Only the center marginals
enter this estimate, so the centers need not be independent for this step. -/
theorem integral_projectedEnergy_le
    (classes : Finset κ) (members : κ → Finset ι) (w : ι → ℝ) (freq : ι → ℤ)
    (hf : ∀ k ∈ classes, Set.InjOn freq (members k))
    (hw : ∀ k ∈ classes, ∀ p ∈ members k, 0 ≤ w p)
    (hW : ∀ k ∈ classes, 0 < ∑ p ∈ members k, w p)
    (H : ℝ) (hH : ∀ k ∈ classes, ∀ p ∈ members k, w p ≤ H)
    (S : Finset J) (A : ℝ) {G : Set ℝ} (hG : G ⊆ Ioc 0 1)
    (center : J → Γ → ℝ) (sign : J → Ω → ℝ)
    (hc : ∀ j ∈ S, MeasurePreserving (center j) ρ ((volume G)⁻¹ • volume.restrict G))
    (hi : iIndepFun sign μ) (hs : ∀ j, Measurable (sign j))
    (hsq : ∀ j ∈ S, ∀ ω, sign j ω ^ 2 = 1)
    (hzero : ∀ j ∈ S, (∫ ω, sign j ω ∂μ) = 0) :
    (∫ x : Γ × Ω, projectedEnergy classes members w
      (plantedCosines S freq A center sign x.1 x.2) ∂ρ.prod μ) ≤
      A ^ 2 * S.card * H * classes.card / volume.real G := by
  let _ : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  let W : κ → ℝ := fun k => ∑ p ∈ members k, w p
  let X : Γ → Ω → ι → ℝ := plantedCosines S freq A center sign
  have hm (j) := (hs j).aemeasurable (μ := μ)
  have hinner (c : Γ) :
      (∫ ω, projectedEnergy classes members w (X c ω) ∂μ) =
        ∑ k ∈ classes, W k *
          (∑ j ∈ S, (A * classCos (members k) w freq (center j c)) ^ 2) := by
    have hX (p : ι) : MemLp (fun ω => X c ω p) 2 μ :=
      memLp_plantedCosines S freq A (fun j (_ : Ω) => center j c) sign
        (fun _ _ => measurable_const) (fun j _ => hs j) hsq p
    unfold projectedEnergy
    rw [integral_finsetSum classes (fun k _ =>
      (memLp_classMean (members k) w (X c) (fun p _ => hX p)).integrable_sq.const_mul _)]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul]
    simp_rw [X, classMean_plantedCosines]
    congr 1
    simpa only [add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      integral_signed_sum_add_sq hi S (fun j => A * classCos (members k) w freq (center j c))
        0 hm (fun j hj => ae_of_all _ (hsq j hj)) hzero
  have hterm (k) (hk : k ∈ classes) (j) (hj : j ∈ S) :
      Integrable (fun c => (A * classCos (members k) w freq (center j c)) ^ 2) ρ := by
    have hmc := (hc j hj).measurable
    have hcos := (continuous_classCos (members k) w freq).measurable
    apply MemLp.integrable_sq
    apply MemLp.of_bound (C := |A|) ((hcos.comp hmc).const_mul A).aestronglyMeasurable
    refine ae_of_all _ fun c => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (abs_classCos_le_one _ _ _ _ (hw k hk) (hW k hk))
  rw [integral_prod _ (integrable_projectedEnergy classes members w _
    (memLp_plantedCosines_prod S freq A center sign (fun j hj => (hc j hj).measurable) hs hsq))]
  change (∫ c, ∫ ω, projectedEnergy classes members w (X c ω) ∂μ ∂ρ) ≤ _
  simp_rw [hinner]
  rw [integral_finsetSum classes (fun k hk => (integrable_finsetSum S (hterm k hk)).const_mul _)]
  calc
    _ ≤ ∑ k ∈ classes, ∑ _ ∈ S, A ^ 2 * (H / volume.real G) := by
      apply Finset.sum_le_sum
      intro k hk
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum S (fun j hj => (hterm k hk j hj).const_mul _)]
      apply Finset.sum_le_sum
      intro j hj
      have heq (t : ℝ) : W k * (A * classCos (members k) w freq t) ^ 2 =
          A ^ 2 * (W k * classCos (members k) w freq t ^ 2) := by ring
      simp_rw [heq]
      rw [integral_const_mul, ← integral_map (μ := ρ)
        (f := fun t : ℝ => W k * classCos (members k) w freq t ^ 2)
        (hc j hj).measurable.aemeasurable
        (((continuous_classCos (members k) w freq).pow 2).const_mul (W k)).aestronglyMeasurable,
        (hc j hj).map_eq, ← setAverage_eq']
      exact mul_le_mul_of_nonneg_left
        (setAverage_classMean_cos_sq_le (members k) w freq (hf k hk) (hw k hk)
          (hW k hk) H (hH k hk) hG) (sq_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

set_option maxHeartbeats 1000000 in
/-- The shared experiment has an additive correction budget from clipping and class projection. -/
theorem integral_correctionEnergy_le
    (classes : Finset κ) (members : κ → Finset ι) (w : ι → ℝ) (freq : ι → ℤ)
    (hf : ∀ k ∈ classes, Set.InjOn freq (members k))
    (hw : ∀ k ∈ classes, ∀ p ∈ members k, 0 ≤ w p)
    (hW : ∀ k ∈ classes, 0 < ∑ p ∈ members k, w p)
    (H : ℝ) (hH : ∀ k ∈ classes, ∀ p ∈ members k, w p ≤ H)
    (S : Finset J) (A : ℝ) {G : Set ℝ} (hG : G ⊆ Ioc 0 1)
    (center : J → Γ → ℝ) (sign : J → Ω → ℝ)
    (hc : ∀ j ∈ S, MeasurePreserving (center j) ρ ((volume G)⁻¹ • volume.restrict G))
    (hi : iIndepFun sign μ) (hs : ∀ j, Measurable (sign j))
    (hsq : ∀ j ∈ S, ∀ ω, sign j ω ^ 2 = 1)
    (hzero : ∀ j ∈ S, (∫ ω, sign j ω ∂μ) = 0)
    {B v : ℝ} (hB : 0 < B) (hv : 0 < v) (hproxy : A ^ 2 * S.card ≤ v) :
    (∫ x : Γ × Ω, correctionEnergy classes members w B
      (plantedCosines S freq A center sign x.1 x.2) ∂ρ.prod μ) ≤
      (∑ k ∈ classes, ∑ p ∈ members k, w p) * (4 * v ^ 2 / B ^ 2 *
        Real.exp (-B ^ 2 / (2 * v))) + A ^ 2 * S.card * H * classes.card / volume.real G := by
  let _ : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  let X : Γ × Ω → ι → ℝ := fun x => plantedCosines S freq A center sign x.1 x.2
  let C : ℝ := 4 * v ^ 2 / B ^ 2 * Real.exp (-B ^ 2 / (2 * v))
  have hX (p : ι) : MemLp (fun x : Γ × Ω => X x p) 2 (ρ.prod μ) :=
    memLp_plantedCosines_prod S freq A center sign (fun j hj => (hc j hj).measurable) hs hsq p
  have hclip := integrable_clippingEnergy classes members w X hX hB.le
  have hcorr := integrable_correctionEnergy classes members w X hX hB.le
  have hproj := integrable_projectedEnergy classes members w X hX
  have hinner (c : Γ) :
      (∫ ω, clippingEnergy classes members w B (X (c, ω)) ∂μ) ≤
        (∑ k ∈ classes, ∑ p ∈ members k, w p) * C := by
    have hXc (p : ι) : MemLp (fun ω => X (c, ω) p) 2 μ :=
      memLp_plantedCosines S freq A (fun j (_ : Ω) => center j c) sign
        (fun _ _ => measurable_const) (fun j _ => hs j) hsq p
    have hbound (j : J) (hj : j ∈ S) :
        ∀ᵐ ω ∂μ, sign j ω ∈ Icc (-1 : ℝ) 1 :=
      ae_of_all _ fun ω => abs_le.mp (abs_sign_eq_one (hsq j hj ω)).le
    have hvar (p : ι) :
        (∑ j ∈ S, (A * Real.cos (2 * Real.pi * (freq p : ℝ) * center j c)) ^ 2) ≤ v := by
      calc
        _ ≤ ∑ _ ∈ S, A ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          rw [mul_pow]
          apply mul_le_of_le_one_right (sq_nonneg _)
          simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _)
            (Real.abs_cos_le_one (2 * Real.pi * (freq p : ℝ) * center j c)) 2
        _ ≤ v := by simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using hproxy
    have hterm (p : ι) :
        Integrable (fun ω => w p * (clipped B (X (c, ω)) p - X (c, ω) p) ^ 2) μ :=
      ((memLp_clipped (fun ω => X (c, ω)) p hB.le (hXc p)).sub
        (hXc p)).integrable_sq.const_mul _
    unfold clippingEnergy
    rw [integral_finsetSum classes (fun k _ => integrable_finsetSum (members k)
      (fun p _ => hterm p)), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    exact integral_weighted_signed_clip_error_sq_le hi S (members k)
      (fun p j => A * Real.cos (2 * Real.pi * (freq p : ℝ) * center j c))
      w (hw k hk) (fun j => (hs j).aemeasurable) hbound hzero (fun p _ => hvar p) hv hB
  have hclipBound : (∫ x : Γ × Ω, clippingEnergy classes members w B (X x) ∂ρ.prod μ) ≤
      (∑ k ∈ classes, ∑ p ∈ members k, w p) * C := by
    rw [integral_prod _ hclip]
    calc
      _ ≤ ∫ _ : Γ, (∑ k ∈ classes, ∑ p ∈ members k, w p) * C ∂ρ :=
        integral_mono hclip.integral_prod_left (integrable_const _) hinner
      _ = _ := by simp
  calc
    (∫ x : Γ × Ω, correctionEnergy classes members w B (X x) ∂ρ.prod μ) ≤
        ∫ x : Γ × Ω, (clippingEnergy classes members w B (X x) +
          projectedEnergy classes members w (X x)) ∂ρ.prod μ :=
      integral_mono hcorr (hclip.add hproj) fun x =>
        correctionEnergy_le classes members w B (X x) hW
    _ ≤ _ := by
      rw [integral_add hclip hproj]
      exact add_le_add hclipBound
        (integral_projectedEnergy_le classes members w freq hf hw hW H hH S A hG center sign
          hc hi hs hsq hzero)

end CenterSign

section Fibers

variable [Fintype ι] [DecidableEq κ]

/-- The clipped coefficient with its own class mean subtracted. -/
def centeredClipped (cls : ι → κ) (w : ι → ℝ) (B : ℝ) (x : ι → ℝ) (p : ι) : ℝ :=
  clipped B x p - classMean (Finset.univ.filter (fun q => cls q = cls p)) w (clipped B x)

private theorem sum_classFibers (cls : ι → κ) (f : ι → ℝ) :
    (∑ k ∈ Finset.univ.image cls, ∑ p ∈ Finset.univ.filter (fun p => cls p = k), f p) =
      ∑ p, f p :=
  Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem cls) f

theorem correctionEnergy_fibers (cls : ι → κ) (w : ι → ℝ) (B : ℝ) (x : ι → ℝ) :
    correctionEnergy (Finset.univ.image cls)
      (fun k => Finset.univ.filter (fun p => cls p = k)) w B x =
        ∑ p, w p * (centeredClipped cls w B x p - x p) ^ 2 := by
  rw [← sum_classFibers cls]
  unfold correctionEnergy
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro p hp
  rw [centeredClipped, (Finset.mem_filter.mp hp).2]

theorem integrable_centeredClipped_error {Δ : Type*} [MeasurableSpace Δ] {ν : Measure Δ}
    [IsFiniteMeasure ν] (cls : ι → κ) (w : ι → ℝ) (X : Δ → ι → ℝ)
    (hX : ∀ p, MemLp (fun x => X x p) 2 ν) {B : ℝ} (hB : 0 ≤ B) :
    Integrable (fun x => ∑ p, w p * (centeredClipped cls w B (X x) p - X x p) ^ 2) ν := by
  simpa only [correctionEnergy_fibers] using integrable_correctionEnergy (Finset.univ.image cls)
    (fun k => Finset.univ.filter (fun p => cls p = k)) w X hX hB

variable [MeasurableSpace Γ] [MeasurableSpace Ω]
variable {ρ : Measure Γ} [IsProbabilityMeasure ρ] {μ : Measure Ω}

set_option maxHeartbeats 1000000 in
/-- Correction budget on the original support when every frequency has a prescribed class. -/
theorem integral_correctionEnergy_fibers_le
    (cls : ι → κ) (w : ι → ℝ) (freq : ι → ℤ) (hf : Function.Injective freq)
    (hw : ∀ p, 0 < w p) (H : ℝ) (hH : ∀ p, w p ≤ H)
    (S : Finset J) (A : ℝ) {G : Set ℝ} (hG : G ⊆ Ioc 0 1)
    (center : J → Γ → ℝ) (sign : J → Ω → ℝ)
    (hc : ∀ j ∈ S, MeasurePreserving (center j) ρ ((volume G)⁻¹ • volume.restrict G))
    (hi : iIndepFun sign μ) (hs : ∀ j, Measurable (sign j))
    (hsq : ∀ j ∈ S, ∀ ω, sign j ω ^ 2 = 1)
    (hzero : ∀ j ∈ S, (∫ ω, sign j ω ∂μ) = 0)
    {B v : ℝ} (hB : 0 < B) (hv : 0 < v) (hproxy : A ^ 2 * S.card ≤ v) :
    (∫ x : Γ × Ω, ∑ p, w p *
      (centeredClipped cls w B (plantedCosines S freq A center sign x.1 x.2) p -
        plantedCosines S freq A center sign x.1 x.2 p) ^ 2 ∂ρ.prod μ) ≤
      (∑ p, w p) * (4 * v ^ 2 / B ^ 2 * Real.exp (-B ^ 2 / (2 * v))) +
        A ^ 2 * S.card * H * (Finset.univ.image cls).card / volume.real G := by
  have hW (k : κ) (hk : k ∈ Finset.univ.image cls) :
      0 < ∑ p ∈ Finset.univ.filter (fun p => cls p = k), w p := by
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hk
    exact Finset.sum_pos' (fun q _ => (hw q).le) ⟨p, Finset.mem_filter.mpr ⟨hp, heq⟩, hw p⟩
  simpa only [correctionEnergy_fibers, sum_classFibers] using
    integral_correctionEnergy_le (Finset.univ.image cls)
      (fun k => Finset.univ.filter (fun p => cls p = k)) w freq (fun _ _ => hf.injOn)
      (fun _ _ p _ => (hw p).le) hW H (fun _ _ p _ => hH p) S A hG center sign
      hc hi hs hsq hzero hB hv hproxy

end Fibers

end

end ClassMassProjectionBudget
