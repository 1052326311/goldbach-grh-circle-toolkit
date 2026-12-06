import ClassMassAsymptotics
import Mathlib.Tactic

/-! Uniform choice of the scalar parameters for the planted Fourier peaks. -/

open Filter Topology

namespace ClassMassBudgetScales

noncomputable def logScale (n : ℕ) : ℝ := 1 + Real.log (n : ℝ)

noncomputable def windowRadius : ℝ := 1 / 1000

noncomputable def sampleMultiplier (K : ℝ) : ℝ := 2 * (K + 1) / windowRadius

noncomputable def sampleCount (K : ℝ) (n : ℕ) (T : ℝ) : ℕ :=
  ⌈sampleMultiplier K * (n : ℝ) ^ 2 / (T ^ 2 * logScale n ^ 2)⌉₊

noncomputable def plantingAmplitude (T W : ℝ) : ℝ := (6 / 5) * T / W

noncomputable def signProxy (T W : ℝ) (M : ℕ) : ℝ := 4 * plantingAmplitude T W ^ 2 * M

noncomputable def clippingMoment (W v b : ℝ) : ℝ :=
  W * (4 * v ^ 2 / b ^ 2 * Real.exp (-b ^ 2 / (2 * v)))

noncomputable def correctionBudget (A B H W T g : ℝ) (M d : ℕ) : ℝ :=
  A * W / ((M : ℝ) * T ^ 2) *
    (clippingMoment W (signProxy T W M) (B / H) + signProxy T W M * H * d / g)

structure ScalarBudgets (K A B cutoff : ℝ) (n : ℕ) (W T g : ℝ) (d : ℕ) : Prop where
  n_pos : 0 < n
  W_pos : 0 < W
  T_pos : 0 < T
  gate_pos : 0 < g
  count_pos : 0 < sampleCount K n T
  clip_lt_half : 2 * B < logScale n
  base_noise : logScale n * W / (g * T ^ 2) < cutoff
  sampling : (sampleCount K n T : ℝ) * logScale n / (g * W) < cutoff
  sampling_le_threshold : (sampleCount K n T : ℝ) * logScale n / (g * W) ≤ A
  collision : (sampleCount K n T : ℝ) / ((n : ℝ) * g) < cutoff
  chernoff : (n : ℝ) * (Real.exp 1 *
    ((sampleCount K n T : ℝ) * logScale n / (g * W)) / A) ^ A < cutoff
  correction : correctionBudget A B (logScale n) W T g (sampleCount K n T) d < cutoff
  half_window : K * (n : ℝ) / (T ^ 2 * logScale n ^ 2) <
    windowRadius * (sampleCount K n T : ℝ) / (n : ℝ)

private theorem logScale_one_le {n : ℕ} (hn : 0 < n) : 1 ≤ logScale n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold logScale
  linarith [Real.log_nonneg h]

private theorem tendsto_logScale : Tendsto logScale atTop atTop := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact tendsto_atTop_add_const_left _ 1 hlog

private theorem tendsto_logScale_mul_neg_rpow {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => logScale n * (n : ℝ) ^ (-γ)) atTop (𝓝 0) := by
  have hlog := (isLittleO_log_rpow_atTop hγ).tendsto_div_nhds_zero
  have hlog' : Tendsto (fun x : ℝ => Real.log x * x ^ (-γ)) atTop (𝓝 0) := by
    apply hlog.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_neg hx, div_eq_mul_inv]
  have hsum : Tendsto (fun x : ℝ => (1 + Real.log x) * x ^ (-γ)) atTop (𝓝 0) := by
    simpa only [zero_add, add_mul, one_mul] using (tendsto_rpow_neg_atTop hγ).add hlog'
  exact hsum.comp (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem tendsto_logScale_six_mul_neg_rpow {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => logScale n ^ 6 * (n : ℝ) ^ (-γ)) atTop (𝓝 0) := by
  have h := (tendsto_logScale_mul_neg_rpow (γ := γ / 6) (by positivity)).pow 6
  simp only [zero_pow (by decide : (6 : ℕ) ≠ 0)] at h
  apply h.congr
  intro n
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  congr 2
  push_cast
  ring

private theorem sampleCount_bounds {K T : ℝ} {n : ℕ}
    (hK : 0 < K) (hn : 0 < n) (hT : 0 < T)
    (hbig : T ^ 2 * logScale n ^ 2 ≤ sampleMultiplier K * (n : ℝ) ^ 2) :
    let c := sampleMultiplier K
    let M : ℝ := sampleCount K n T
    c * (n : ℝ) ^ 2 ≤ M * T ^ 2 * logScale n ^ 2 ∧
    M * T ^ 2 * logScale n ^ 2 ≤ 2 * c * (n : ℝ) ^ 2 := by
  dsimp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hH : 0 < logScale n := zero_lt_one.trans_le (logScale_one_le hn)
  have hc : 0 < sampleMultiplier K := by unfold sampleMultiplier windowRadius; positivity
  have hden : 0 < T ^ 2 * logScale n ^ 2 := by positivity
  have hratio : 1 ≤ sampleMultiplier K * (n : ℝ) ^ 2 / (T ^ 2 * logScale n ^ 2) :=
    (le_div_iff₀ hden).2 (by simpa using hbig)
  have hceil : sampleMultiplier K * (n : ℝ) ^ 2 / (T ^ 2 * logScale n ^ 2) ≤
    (sampleCount K n T : ℝ) := Nat.le_ceil _
  have hceil' : (sampleCount K n T : ℝ) <
    sampleMultiplier K * (n : ℝ) ^ 2 / (T ^ 2 * logScale n ^ 2) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  constructor
  · simpa only [mul_assoc] using (div_le_iff₀ hden).1 hceil
  · have hh : (sampleCount K n T : ℝ) ≤
      2 * (sampleMultiplier K * (n : ℝ) ^ 2 / (T ^ 2 * logScale n ^ 2)) := by linarith
    rw [← mul_div_assoc] at hh
    simpa only [mul_assoc] using (le_div_iff₀ hden).1 hh

private theorem one_div_rpow_mul {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    x / (x ^ a * x ^ b) = x ^ (1 - a - b) := by
  calc
    x / (x ^ a * x ^ b) = x ^ (1 : ℝ) / (x ^ a * x ^ b) := by rw [Real.rpow_one]
    _ = x ^ (1 - a - b) := by
      rw [← Real.rpow_add hx, ← Real.rpow_sub hx]
      congr 1
      ring

private theorem rpow_div_one_mul_rpow {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    x ^ a / (x * x ^ b) = x ^ (a - 1 - b) := by
  calc
    x ^ a / (x * x ^ b) = x ^ a / (x ^ (1 : ℝ) * x ^ b) := by rw [Real.rpow_one]
    _ = x ^ (a - 1 - b) := by
      rw [← Real.rpow_add hx, ← Real.rpow_sub hx]
      congr 1
      ring

private theorem eventually_const_mul_lt {f : ℕ → ℝ} {z : ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (c : ℝ) (hz : 0 < z) :
    ∀ᶠ n in atTop, c * f n < z := by
  have h : Tendsto (fun n => c * f n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hf.const_mul c
  exact h.eventually_lt_const hz

private theorem clipping_and_projection_bounds
    {A B H W T g V R : ℝ} {M d : ℕ} (hA : 0 < A) (hB : 0 < B) (hH : 0 < H)
    (hW : 0 < W) (hT : 0 < T) (hg : 0 < g) (hM : 0 < M)
    (hproxy : signProxy T W M * H ^ 2 ≤ V)
    (hvariance : W ^ 2 / ((M : ℝ) * T ^ 2 * H ^ 2) ≤ R) :
    correctionBudget A B H W T g M d ≤
      A * R * (4 * V ^ 2 / B ^ 2) + (4 * (6 / 5 : ℝ) ^ 2 * A) * (H * d / (g * W)) := by
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hv : 0 < signProxy T W M := by unfold signProxy plantingAmplitude; positivity
  have hb : 0 < B / H := by positivity
  have hexp : Real.exp (-(B / H) ^ 2 / (2 * signProxy T W M)) ≤ 1 := by
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have hclip : clippingMoment W (signProxy T W M) (B / H) ≤
      W / H ^ 2 * (4 * V ^ 2 / B ^ 2) := calc
    _ ≤ W * (4 * signProxy T W M ^ 2 / (B / H) ^ 2 * 1) := by
      unfold clippingMoment
      gcongr
    _ = W / H ^ 2 * (4 * (signProxy T W M * H ^ 2) ^ 2 / B ^ 2) := by
      field_simp
    _ ≤ _ := by gcongr
  unfold correctionBudget
  rw [mul_add]
  refine add_le_add ?_ (le_of_eq ?_)
  · calc
      _ ≤ (A * W / ((M : ℝ) * T ^ 2)) * (W / H ^ 2 * (4 * V ^ 2 / B ^ 2)) := by gcongr
      _ = A * (W ^ 2 / ((M : ℝ) * T ^ 2 * H ^ 2)) * (4 * V ^ 2 / B ^ 2) := by ring
      _ ≤ _ := by gcongr
  · unfold signProxy plantingAmplitude
    field_simp

private theorem scale_bounds {K α τ ε w₀ w₁ t₀ g₀ W T g : ℝ} {n : ℕ}
    (hK : 0 < K) (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (ht₀ : 0 < t₀) (hg₀ : 0 < g₀)
    (hn : 0 < n) (hT : 0 < T) (hwlo : w₀ * n ≤ W) (hwhi : W ≤ w₁ * n)
    (htlo : t₀ * (n : ℝ) ^ τ * logScale n ^ 4 ≤ T ^ 2)
    (hglo : g₀ * (n : ℝ) ^ (-α) ≤ g)
    (hbig : T ^ 2 * logScale n ^ 2 ≤ sampleMultiplier K * (n : ℝ) ^ 2) :
    let H := logScale n
    let c := sampleMultiplier K
    let M := sampleCount K n T
    let ρ := τ - 1 - α
    let C := 2 * c / t₀
    0 < M ∧ H * W / (g * T ^ 2) ≤ w₁ / (g₀ * t₀) * (n : ℝ) ^ (-ρ) ∧
    (M : ℝ) * H / (g * W) ≤ C / (g₀ * w₀) * (n : ℝ) ^ (-ρ) ∧
    (M : ℝ) / ((n : ℝ) * g) ≤ C / g₀ * (n : ℝ) ^ (-ρ) ∧
    signProxy T W M * H ^ 2 ≤ 4 * (6 / 5 : ℝ) ^ 2 * (2 * c / w₀ ^ 2) ∧
    W ^ 2 / ((M : ℝ) * T ^ 2 * H ^ 2) ≤ w₁ ^ 2 / c ∧
    K * (n : ℝ) / (T ^ 2 * H ^ 2) < windowRadius * (M : ℝ) / (n : ℝ) ∧
    ∀ d : ℕ, (d : ℝ) ≤ (n : ℝ) ^ (1 - α - ε) →
      H * d / (g * W) ≤ (1 / (g₀ * w₀)) * (H * (n : ℝ) ^ (-ε)) := by
  let H := logScale n
  let c := sampleMultiplier K
  let M := sampleCount K n T
  let ρ := τ - 1 - α
  let C := 2 * c / t₀
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hH : 1 ≤ H := logScale_one_le hn
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have hc : 0 < c := by unfold c sampleMultiplier windowRadius; positivity
  have hw : 0 < W := (by positivity : 0 < w₀ * (n : ℝ)).trans_le hwlo
  have hg : 0 < g := (by positivity : 0 < g₀ * (n : ℝ) ^ (-α)).trans_le hglo
  obtain ⟨hceil, hceil'⟩ := sampleCount_bounds hK hn hT hbig
  change c * (n : ℝ) ^ 2 ≤ (M : ℝ) * T ^ 2 * H ^ 2 at hceil
  change (M : ℝ) * T ^ 2 * H ^ 2 ≤ 2 * c * (n : ℝ) ^ 2 at hceil'
  have hM : 0 < M := by
    by_contra! hM'
    have heq : M = 0 := Nat.eq_zero_of_le_zero hM'
    rw [heq, Nat.cast_zero, zero_mul, zero_mul] at hceil
    exact (not_lt_of_ge hceil) (by positivity)
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hM_le : (M : ℝ) ≤ C * (n : ℝ) ^ (2 - τ) / H ^ 6 := calc
    _ ≤ 2 * c * (n : ℝ) ^ 2 / (T ^ 2 * H ^ 2) := by
      exact (le_div_iff₀ (by positivity)).2 (by simpa [mul_assoc] using hceil')
    _ ≤ 2 * c * (n : ℝ) ^ 2 / ((t₀ * (n : ℝ) ^ τ * H ^ 4) * H ^ 2) := by gcongr
    _ = C * ((n : ℝ) ^ (2 : ℕ) / (n : ℝ) ^ τ) / H ^ 6 := by
      unfold C
      field_simp
    _ = _ := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn']
      norm_num
  have hbase : H * W / (g * T ^ 2) ≤ w₁ / (g₀ * t₀) * (n : ℝ) ^ (-ρ) := calc
    _ ≤ H * (w₁ * n) / ((g₀ * (n : ℝ) ^ (-α)) * (t₀ * (n : ℝ) ^ τ * H ^ 4)) := by gcongr
    _ = (w₁ / (g₀ * t₀)) * ((n : ℝ) / ((n : ℝ) ^ (-α) * (n : ℝ) ^ τ)) / H ^ 3 := by
      field_simp
    _ = (w₁ / (g₀ * t₀)) * (n : ℝ) ^ (-ρ) / H ^ 3 := by
      rw [one_div_rpow_mul hn']
      congr 3
      unfold ρ
      ring
    _ ≤ _ := div_le_self (by positivity) (one_le_pow₀ hH)
  have hsample : (M : ℝ) * H / (g * W) ≤ C / (g₀ * w₀) * (n : ℝ) ^ (-ρ) := calc
    _ ≤ (C * (n : ℝ) ^ (2 - τ) / H ^ 6) * H / ((g₀ * (n : ℝ) ^ (-α)) * (w₀ * n)) := by
      gcongr
    _ = (C / (g₀ * w₀)) * ((n : ℝ) ^ (2 - τ) / ((n : ℝ) * (n : ℝ) ^ (-α))) / H ^ 5 := by
      field_simp
    _ = (C / (g₀ * w₀)) * (n : ℝ) ^ (-ρ) / H ^ 5 := by
      rw [rpow_div_one_mul_rpow hn']
      congr 3
      unfold ρ
      ring
    _ ≤ _ := div_le_self (by unfold C; positivity) (one_le_pow₀ hH)
  have hcollision : (M : ℝ) / ((n : ℝ) * g) ≤ C / g₀ * (n : ℝ) ^ (-ρ) := calc
    _ ≤ (C * (n : ℝ) ^ (2 - τ) / H ^ 6) / ((n : ℝ) * (g₀ * (n : ℝ) ^ (-α))) := by
      gcongr
    _ = (C / g₀) * ((n : ℝ) ^ (2 - τ) / ((n : ℝ) * (n : ℝ) ^ (-α))) / H ^ 6 := by
      field_simp
    _ = (C / g₀) * (n : ℝ) ^ (-ρ) / H ^ 6 := by
      rw [rpow_div_one_mul_rpow hn']
      congr 3
      unfold ρ
      ring
    _ ≤ _ := div_le_self (by unfold C; positivity) (one_le_pow₀ hH)
  have hproxy : signProxy T W M * H ^ 2 ≤ 4 * (6 / 5 : ℝ) ^ 2 * (2 * c / w₀ ^ 2) := calc
    _ = (4 * (6 / 5 : ℝ) ^ 2) * (((M : ℝ) * T ^ 2 * H ^ 2) / W ^ 2) := by
      unfold signProxy plantingAmplitude
      ring
    _ ≤ (4 * (6 / 5 : ℝ) ^ 2) * ((2 * c * (n : ℝ) ^ 2) / (w₀ * n) ^ 2) := by gcongr
    _ = _ := by field_simp
  have hvariance : W ^ 2 / ((M : ℝ) * T ^ 2 * H ^ 2) ≤ w₁ ^ 2 / c := calc
    _ ≤ (w₁ * (n : ℝ)) ^ 2 / (c * (n : ℝ) ^ 2) := by gcongr
    _ = _ := by field_simp
  have hwindow : K * (n : ℝ) / (T ^ 2 * H ^ 2) < windowRadius * (M : ℝ) / (n : ℝ) := by
    apply (div_lt_div_iff₀ (by positivity) hn').2
    have hscaled := mul_le_mul_of_nonneg_left hceil (show 0 ≤ windowRadius by norm_num [windowRadius])
    have heq : windowRadius * c = 2 * (K + 1) := by
      unfold c sampleMultiplier windowRadius
      ring
    rw [← mul_assoc, heq] at hscaled
    calc
      K * (n : ℝ) * n < (2 * (K + 1)) * (n : ℝ) ^ 2 := by
        nlinarith [mul_pos (show 0 < K + 2 by linarith) (sq_pos_of_pos hn')]
      _ ≤ windowRadius * (M : ℝ) * (T ^ 2 * H ^ 2) := by simpa [mul_assoc] using hscaled
  refine ⟨hM, hbase, hsample, hcollision, hproxy, hvariance, hwindow, ?_⟩
  intro d hd
  calc
    _ ≤ H * (n : ℝ) ^ (1 - α - ε) / ((g₀ * (n : ℝ) ^ (-α)) * (w₀ * n)) := by gcongr
    _ = (1 / (g₀ * w₀)) * (H * ((n : ℝ) ^ (1 - α - ε) / ((n : ℝ) * (n : ℝ) ^ (-α)))) := by
      field_simp
    _ = _ := by
      rw [rpow_div_one_mul_rpow hn']
      congr 3
      ring

/-- The sample count is the stated natural ceiling. A sampling threshold and
clipping width chosen from the comparison constants work eventually, uniformly
over every admissible number of classes. Each displayed normalized error budget
can be made smaller than the same arbitrary positive tolerance. -/
theorem budgets_eventually {K α τ ε cutoff w₀ w₁ t₀ t₁ g₀ : ℝ}
    (hK : 0 < K) (hgap : 1 + α < τ) (hτ : τ < 2) (hε : 0 < ε) (hcutoff : 0 < cutoff)
    (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (ht₀ : 0 < t₀) (_ht₁ : 0 < t₁) (hg₀ : 0 < g₀)
    {W T g : ℕ → ℝ}
    (hw : ∀ᶠ n : ℕ in atTop, w₀ * n ≤ W n ∧ W n ≤ w₁ * n)
    (ht : ∀ᶠ n : ℕ in atTop, 0 < T n ∧ t₀ * (n : ℝ) ^ τ * logScale n ^ 4 ≤ T n ^ 2 ∧
      T n ^ 2 ≤ t₁ * (n : ℝ) ^ τ * logScale n ^ 4)
    (hg : ∀ᶠ n : ℕ in atTop, g₀ * (n : ℝ) ^ (-α) ≤ g n) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ d : ℕ, (d : ℝ) ≤ (n : ℝ) ^ (1 - α - ε) →
        ScalarBudgets K A B cutoff n (W n) (T n) (g n) d := by
  let ρ := τ - 1 - α
  let A : ℝ := 3 / ρ
  let c := sampleMultiplier K
  let C := 2 * c / t₀
  let V := 4 * (6 / 5 : ℝ) ^ 2 * (2 * c / w₀ ^ 2)
  let R := w₁ ^ 2 / c
  have hρ : 0 < ρ := by unfold ρ; linarith
  have hA : 0 < A := by unfold A; positivity
  have hρA : 1 < ρ * A := by
    have h : ρ * A = 3 := by unfold A; field_simp
    linarith
  have hc : 0 < c := by unfold c sampleMultiplier windowRadius; positivity
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨B, hB⟩ := exists_gt (max 1 (A * R * (4 * V ^ 2) / (cutoff / 2)))
  have hB1 : 1 < B := (le_max_left _ _).trans_lt hB
  have hB0 : 0 < B := zero_lt_one.trans hB1
  have hclip : A * R * (4 * V ^ 2 / B ^ 2) < cutoff / 2 := by
    have hBc : A * R * (4 * V ^ 2) / (cutoff / 2) < B := (le_max_right _ _).trans_lt hB
    have hBs : B ≤ B ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hB1.le) hB0.le]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (sq_pos_of_pos hB0)).2
    calc
      _ < B * (cutoff / 2) := (div_lt_iff₀ (by positivity)).1 hBc
      _ ≤ (cutoff / 2) * B ^ 2 := by rw [mul_comm B]; gcongr
  have hH_ev := tendsto_logScale.eventually_gt_atTop (2 * B)
  have hceil_ev := eventually_const_mul_lt (tendsto_logScale_six_mul_neg_rpow (sub_pos.mpr hτ)) t₁ hc
  have hp := (tendsto_rpow_neg_atTop hρ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hbase_ev := eventually_const_mul_lt hp (w₁ / (g₀ * t₀)) hcutoff
  have hsample_ev := eventually_const_mul_lt hp (C / (g₀ * w₀)) hcutoff
  have hsample_threshold_ev := eventually_const_mul_lt hp (C / (g₀ * w₀)) hA
  have hcollision_ev := eventually_const_mul_lt hp (C / g₀) hcutoff
  have hclass_ev := eventually_const_mul_lt (tendsto_logScale_mul_neg_rpow hε)
    ((4 * (6 / 5 : ℝ) ^ 2 * A) * (1 / (g₀ * w₀)))
      (show 0 < cutoff / 2 by positivity)
  have hchernoff_ev := ((ClassMassAsymptotics.tendsto_dimension_mul_chernoff_envelope
    (c := C / (g₀ * w₀)) (by positivity) hA hρA).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_lt_const hcutoff
  refine ⟨A, B, hA, hB0, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), hw, ht, hg, hH_ev, hceil_ev, hbase_ev,
    hsample_ev, hsample_threshold_ev, hcollision_ev, hclass_ev, hchernoff_ev] with
      n hn hw' ht' hg' hH hceil hbase_ev' hsample_ev' hsample_threshold' hcollision_ev'
      hclass_ev' hchernoff_ev'
  intro d hd
  let H := logScale n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hH' : 0 < H := zero_lt_one.trans_le (logScale_one_le hn)
  have hW : 0 < W n := (by positivity : 0 < w₀ * (n : ℝ)).trans_le hw'.1
  have hgpos : 0 < g n := (by positivity : 0 < g₀ * (n : ℝ) ^ (-α)).trans_le hg'
  have hpow : (n : ℝ) ^ (-(2 - τ)) * (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ τ := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn']
    congr 1
    push_cast
    ring
  have hbig : T n ^ 2 * H ^ 2 ≤ c * (n : ℝ) ^ 2 := calc
    _ ≤ (t₁ * (n : ℝ) ^ τ * H ^ 4) * H ^ 2 := by gcongr; exact ht'.2.2
    _ = (t₁ * (H ^ 6 * (n : ℝ) ^ (-(2 - τ)))) * (n : ℝ) ^ 2 := by
      rw [← hpow]
      ring
    _ ≤ _ := by gcongr
  obtain ⟨hM, hbase, hsample, hcollision, hproxy, hvariance, hwindow, hclass⟩ :=
    scale_bounds (ε := ε) hK hw₀ hw₁ ht₀ hg₀ hn ht'.1 hw'.1 hw'.2 ht'.2.1 hg' hbig
  have hcorr :=
    clipping_and_projection_bounds (d := d) hA hB0 hH' hW ht'.1 hgpos hM hproxy hvariance
  refine ⟨hn, hW, ht'.1, hgpos, hM, hH, hbase.trans_lt hbase_ev',
    hsample.trans_lt hsample_ev', (hsample.trans_lt hsample_threshold').le,
    hcollision.trans_lt hcollision_ev', ?_, ?_, hwindow⟩
  · calc
      _ ≤ (n : ℝ) * (Real.exp 1 * ((C / (g₀ * w₀)) * (n : ℝ) ^ (-ρ)) / A) ^ A := by
        gcongr
      _ = (n : ℝ) * (Real.exp 1 * (C / (g₀ * w₀)) / A * (n : ℝ) ^ (-ρ)) ^ A := by
        congr 2
        ring
      _ < _ := hchernoff_ev'
  · refine hcorr.trans_lt ?_
    have hclass' : (4 * (6 / 5 : ℝ) ^ 2 * A) * (H * d / (g n * W n)) < cutoff / 2 := by
      exact (mul_le_mul_of_nonneg_left (hclass d hd) (by positivity)).trans_lt
        (by simpa only [mul_assoc] using hclass_ev')
    calc
      _ < cutoff / 2 + cutoff / 2 := add_lt_add hclip hclass'
      _ = cutoff := by ring

end ClassMassBudgetScales
