import Mathlib
import Conjectures.Goldbach.BulkNearShiftBound

-- Goldbach cut L-goldbach-cut-56fe4d3c93ba2d0b10e28a6b, L3, subagent cut-b2.
-- Part A: machine-check the platform module Conjectures.Goldbach.BulkNearShiftBound
-- and restate it with named versions of the frozen definitions.
-- Part B: the constant accounting, i.e. the frozen bound with H = n^(1/4) is
-- eventually below n / 1152.

open Filter
open scoped BigOperators

noncomputable section

namespace CutB2

/-! ## Part A -/

/-- The frozen weight w k = log k if k is prime, else 0. -/
def W (k : ℕ) : ℝ := if k.Prime then Real.log (k : ℝ) else 0

/-- The frozen exponential E x = exp (2 pi i x). -/
def E (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- The frozen cutoff Q n = (Nat.log 2 (n+2))^2. -/
def Q (n : ℕ) : ℕ := (Nat.log 2 (n + 2))^2

/-- The frozen set of arcs. -/
def arcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}

/-- The frozen low part: the weight of n-small k. -/
def low (n k : ℕ) : ℝ := if k^3 ≤ n then W k else 0

/-- The frozen high part. -/
def high (n k : ℕ) : ℝ := W k - low n k

/-- The frozen minor-arc kernel K. -/
def Knear (n : ℕ) (d : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (arcs n)ᶜ.indicator (fun u => E ((d : ℝ) * u)) t

/-- The frozen near-shift sum T. -/
def Tnear (n H : ℕ) : ℂ :=
  ∑ p ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
    let d : ℤ := (p : ℤ) + (r : ℤ) - (n : ℤ)
    if d ≠ 0 ∧ |d| ≤ (H : ℤ) then (high n p : ℂ) * (high n r : ℂ) * Knear n d else 0

#check @Conjectures.Goldbach.BulkNearShiftBound

/-- The frozen statement with all `let`s unfolded to the named definitions above. -/
example (n H : ℕ) (h2 : 2 ≤ n) (hQ : 2 * (Q n)^2 < n) (h1 : 1 ≤ H) (hH : H ≤ n) :
    ‖Tnear n H‖ ≤ 4 * Real.log 4 * (H : ℝ) * (Q n : ℝ) * (1 + Real.log (Q n : ℝ))^2 *
      (Real.log 4 + 1 + Real.log ((n : ℝ) / (H : ℝ)) + 2 * Real.log (Q n : ℝ)) := by
  simpa only [Tnear, Knear, E, arcs, high, low, W, Q] using
    (Conjectures.Goldbach.BulkNearShiftBound n H h2 hQ h1 hH)

/-- Named wrapper theorem: the platform bound with the frozen definitions inlined. -/
theorem near_bound (n H : ℕ) (h2 : 2 ≤ n) (hQ : 2 * (Q n)^2 < n) (h1 : 1 ≤ H) (hH : H ≤ n) :
    ‖Tnear n H‖ ≤ 4 * Real.log 4 * (H : ℝ) * (Q n : ℝ) * (1 + Real.log (Q n : ℝ))^2 *
      (Real.log 4 + 1 + Real.log ((n : ℝ) / (H : ℝ)) + 2 * Real.log (Q n : ℝ)) := by
  simpa only [Tnear, Knear, E, arcs, high, low, W, Q] using
    (Conjectures.Goldbach.BulkNearShiftBound n H h2 hQ h1 hH)

/-! ## Part B: constant accounting -/

/-- Real surrogate of the cutoff: `Qr n = (log (n+2) / log 2)^2`. -/
def Qr (n : ℕ) : ℝ := (Real.log ((n : ℝ) + 2) / Real.log 2)^2

/-- The same expression as a function of a real variable. -/
def QrR (x : ℝ) : ℝ := (Real.log (x + 2) / Real.log 2)^2

/-- The left-hand side of the frozen bound at `H = n^(1/4)`, as a function of `x`. -/
def LHSR (x : ℝ) : ℝ :=
  4 * Real.log 4 * x^(1/4 : ℝ) * QrR x * (1 + Real.log (QrR x))^2 *
    (Real.log 4 + 1 + Real.log (x / x^(1/4 : ℝ)) + 2 * Real.log (QrR x))

lemma log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  nlinarith [Real.log_two_gt_d9]

lemma log_sixteen : Real.log 16 = 4 * Real.log 2 := by
  have h : (16 : ℝ) = 2 ^ 4 := by norm_num
  rw [h, Real.log_pow]
  norm_num

lemma one_lt_log_sixteen : 1 < Real.log 16 := by
  rw [log_sixteen]
  nlinarith [Real.log_two_gt_d9]

lemma log_sixteen_le_three : Real.log 16 ≤ 3 := by
  rw [log_sixteen]
  nlinarith [Real.log_two_lt_d9]

lemma exp_one_lt_log_sixteen : Real.exp 1 < Real.log 16 := by
  rw [log_sixteen]
  nlinarith [Real.log_two_gt_d9, Real.exp_one_lt_d9]

lemma log_four_lt_two : Real.log 4 < 2 := by
  have h : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h, Real.log_pow]
  push_cast
  nlinarith [Real.log_two_lt_d9]

lemma one_le_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) : 1 ≤ Real.log x := by
  have h : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  linarith [one_lt_log_sixteen]

lemma one_le_log_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) :
    1 ≤ Real.log (Real.log x) := by
  have hlog1 : 1 ≤ Real.log x := one_le_log_of_sixteen_le hx
  have hpos : 0 < Real.log x := by linarith
  have hle : Real.exp 1 ≤ Real.log x := by
    have h : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith [exp_one_lt_log_sixteen]
  exact (Real.le_log_iff_exp_le hpos).mpr hle

lemma QrR_pos {x : ℝ} (hx : 16 ≤ x) : 0 < QrR x := by
  have hx2 : (0 : ℝ) < x + 2 := by linarith
  have hlog : 0 < Real.log (x + 2) := Real.log_pos (by linarith)
  unfold QrR
  exact pow_pos (div_pos hlog log_two_pos) 2

lemma QrR_one_le {x : ℝ} (hx : 16 ≤ x) : 1 ≤ QrR x := by
  have hx2 : (0 : ℝ) < x + 2 := by linarith
  have hdiv : (1 : ℝ) ≤ Real.log (x + 2) / Real.log 2 := by
    rw [le_div_iff₀ log_two_pos]
    have h : Real.log 2 ≤ Real.log (x + 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith
  unfold QrR
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ (Real.log (x + 2) / Real.log 2) * (Real.log (x + 2) / Real.log 2) :=
        mul_le_mul hdiv hdiv (by norm_num) (by linarith)
    _ = (Real.log (x + 2) / Real.log 2)^2 := by ring

lemma QrR_le_sixteen_sq {x : ℝ} (hx : 16 ≤ x) : QrR x ≤ 16 * (Real.log x)^2 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx0 : 0 ≤ Real.log x := by
    linarith [one_le_log_of_sixteen_le hx]
  have hlog2x : Real.log (x + 2) ≤ 2 * Real.log x := by
    have h1 : Real.log (x + 2) ≤ Real.log (2 * x) := by
      apply Real.log_le_log (by linarith)
      linarith
    have h2 : Real.log (2 * x) = Real.log 2 + Real.log x := by
      rw [Real.log_mul (by norm_num) (ne_of_gt hx0)]
    have h3 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hdiv : Real.log (x + 2) / Real.log 2 ≤ 4 * Real.log x := by
    rw [div_le_iff₀ log_two_pos]
    nlinarith [hlog2x, hlogx0, half_lt_log_two]
  have hdiv0 : 0 ≤ Real.log (x + 2) / Real.log 2 :=
    div_nonneg (le_of_lt (Real.log_pos (by linarith))) (le_of_lt log_two_pos)
  unfold QrR
  have h := pow_le_pow_left₀ hdiv0 hdiv 2
  calc (Real.log (x + 2) / Real.log 2)^2 ≤ (4 * Real.log x)^2 := h
    _ = 16 * (Real.log x)^2 := by ring

lemma log_QrR_le {x : ℝ} (hx : 16 ≤ x) :
    Real.log (QrR x) ≤ 3 + 2 * Real.log (Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx1 : 1 ≤ Real.log x := one_le_log_of_sixteen_le hx
  have hpos := QrR_pos hx
  have hQ := QrR_le_sixteen_sq hx
  have hmono : Real.log (QrR x) ≤ Real.log (16 * (Real.log x)^2) :=
    Real.log_le_log hpos hQ
  have hlogx0 : (0 : ℝ) < Real.log x := by linarith
  have hsq : Real.log ((Real.log x)^2) = 2 * Real.log (Real.log x) := by
    rw [Real.log_pow]
    norm_num
  have hsplit : Real.log (16 * (Real.log x)^2) =
      Real.log 16 + 2 * Real.log (Real.log x) := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 (ne_of_gt hlogx0)), hsq]
  have h16 : Real.log 16 ≤ 3 := log_sixteen_le_three
  linarith

lemma one_add_log_QrR_le {x : ℝ} (hx : 16 ≤ x) :
    1 + Real.log (QrR x) ≤ 6 * Real.log (Real.log x) := by
  have h := log_QrR_le hx
  have hll := one_le_log_log_of_sixteen_le hx
  nlinarith

lemma log_div_fourth_root {x : ℝ} (hx : 0 < x) :
    Real.log (x / x^(1/4 : ℝ)) = (3/4) * Real.log x := by
  have hrw : x / x^(1/4 : ℝ) = x^((3 : ℝ)/4) := by
    have h := Real.rpow_sub hx (1 : ℝ) (1/4)
    rw [Real.rpow_one] at h
    have h1 : (1 : ℝ) - 1/4 = 3/4 := by norm_num
    rw [h1] at h
    exact h.symm
  rw [hrw, Real.log_rpow hx]

lemma F4_le {x : ℝ} (hx : 16 ≤ x) :
    Real.log 4 + 1 + Real.log (x / x^(1/4 : ℝ)) + 2 * Real.log (QrR x) ≤
      14 * Real.log x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx1 : 1 ≤ Real.log x := one_le_log_of_sixteen_le hx
  have hlogx0 : 0 ≤ Real.log x := by linarith
  have hll : Real.log (Real.log x) ≤ Real.log x := Real.log_le_self hlogx0
  have hq := log_QrR_le hx
  have hdiv := log_div_fourth_root hx0
  have h4 : Real.log 4 < 2 := log_four_lt_two
  nlinarith

lemma LHSR_le_poly {x : ℝ} (hx : 16 ≤ x) :
    LHSR x ≤ 4 * Real.log 4 * x^(1/4 : ℝ) * (16 * (Real.log x)^2) *
      (36 * (Real.log (Real.log x))^2) * (14 * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx0 : 0 ≤ Real.log x := by
    linarith [one_le_log_of_sixteen_le hx]
  have hQ := QrR_le_sixteen_sq hx
  have hinner := one_add_log_QrR_le hx
  have hF4 := F4_le hx
  have hQpos := QrR_pos hx
  have hQ1 : 1 ≤ QrR x := QrR_one_le hx
  have hlogQ0 : 0 ≤ Real.log (QrR x) := Real.log_nonneg hQ1
  have hD : (1 + Real.log (QrR x))^2 ≤ 36 * (Real.log (Real.log x))^2 := by
    have h0 : 0 ≤ 1 + Real.log (QrR x) := by linarith
    have h := pow_le_pow_left₀ h0 hinner 2
    calc (1 + Real.log (QrR x))^2 ≤ (6 * Real.log (Real.log x))^2 := h
      _ = 36 * (Real.log (Real.log x))^2 := by ring
  have hF4nonneg : 0 ≤
      Real.log 4 + 1 + Real.log (x / x^(1/4 : ℝ)) + 2 * Real.log (QrR x) := by
    have hL : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hdiv0 : 0 ≤ Real.log (x / x^(1/4 : ℝ)) := by
      rw [log_div_fourth_root hx0]
      linarith
    linarith
  unfold LHSR
  gcongr

lemma isLittleO_fourth_root_poly :
    (fun x : ℝ => x^(1/4 : ℝ) * ((Real.log x)^3 * (Real.log (Real.log x))^2))
      =o[atTop] (fun x : ℝ => x) := by
  have h1r : (fun x : ℝ => (Real.log x)^(3 : ℝ)) =o[atTop]
      (fun x : ℝ => x^(3/8 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop (s := (3/8 : ℝ)) (r := (3 : ℝ)) (by norm_num)
  have h1e : (fun x : ℝ => (Real.log x)^(3 : ℝ)) =ᶠ[atTop]
      (fun x : ℝ => (Real.log x)^3) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact Real.rpow_natCast (Real.log x) 3
  have h1 : (fun x : ℝ => (Real.log x)^3) =o[atTop] (fun x : ℝ => x^(3/8 : ℝ)) :=
    h1r.congr' h1e (by filter_upwards with x; rfl)
  have h2 : (fun x : ℝ => (Real.log (Real.log x))^2) =o[atTop]
      (fun x : ℝ => x^(3/8 : ℝ)) := by
    have hbaser : (fun y : ℝ => (Real.log y)^(2 : ℝ)) =o[atTop]
        (fun y : ℝ => y^(3/8 : ℝ)) :=
      isLittleO_log_rpow_rpow_atTop (s := (3/8 : ℝ)) (r := (2 : ℝ)) (by norm_num)
    have hbasee : (fun y : ℝ => (Real.log y)^(2 : ℝ)) =ᶠ[atTop]
        (fun y : ℝ => (Real.log y)^2) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      exact Real.rpow_natCast (Real.log y) 2
    have hbase : (fun y : ℝ => (Real.log y)^2) =o[atTop] (fun y : ℝ => y^(3/8 : ℝ)) :=
      hbaser.congr' hbasee (by filter_upwards with y; rfl)
    have hcomp : (fun x : ℝ => (Real.log (Real.log x))^2) =o[atTop]
        (fun x : ℝ => (Real.log x)^(3/8 : ℝ)) :=
      hbase.comp_tendsto Real.tendsto_log_atTop
    have hmid : (fun x : ℝ => (Real.log x)^(3/8 : ℝ)) =o[atTop]
        (fun x : ℝ => x^(3/8 : ℝ)) :=
      isLittleO_log_rpow_rpow_atTop (s := (3/8 : ℝ)) (r := (3/8 : ℝ)) (by norm_num)
    exact hcomp.trans hmid
  have hmul : (fun x : ℝ => (Real.log x)^3 * (Real.log (Real.log x))^2) =o[atTop]
      (fun x : ℝ => x^(3/8 : ℝ) * x^(3/8 : ℝ)) := h1.mul h2
  have hright : (fun x : ℝ => x^(3/8 : ℝ) * x^(3/8 : ℝ)) =ᶠ[atTop]
      (fun x : ℝ => x^(3/4 : ℝ)) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_add hx (3/8) (3/8)]
    norm_num
  have hmul' : (fun x : ℝ => (Real.log x)^3 * (Real.log (Real.log x))^2) =o[atTop]
      (fun x : ℝ => x^(3/4 : ℝ)) := hmul.trans_eventuallyEq hright
  have hx4 : (fun x : ℝ => x^(1/4 : ℝ)) =O[atTop] (fun x : ℝ => x^(1/4 : ℝ)) :=
    Asymptotics.isBigO_refl _ _
  have hprod : (fun x : ℝ => (Real.log x)^3 * (Real.log (Real.log x))^2 * x^(1/4 : ℝ))
      =o[atTop] (fun x : ℝ => x^(3/4 : ℝ) * x^(1/4 : ℝ)) := hmul'.mul_isBigO hx4
  have hleft : (fun x : ℝ => (Real.log x)^3 * (Real.log (Real.log x))^2 * x^(1/4 : ℝ))
      =ᶠ[atTop]
      (fun x : ℝ => x^(1/4 : ℝ) * ((Real.log x)^3 * (Real.log (Real.log x))^2)) := by
    filter_upwards with x
    ring
  have hright2 : (fun x : ℝ => x^(3/4 : ℝ) * x^(1/4 : ℝ)) =ᶠ[atTop] (fun x : ℝ => x) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_add hx (3/4) (1/4)]
    have h : (3 : ℝ)/4 + 1/4 = 1 := by norm_num
    rw [h, Real.rpow_one]
  exact hprod.congr' hleft hright2

lemma isLittleO_const_mul_poly (K : ℝ) :
    (fun x : ℝ => K * (x^(1/4 : ℝ) * ((Real.log x)^3 * (Real.log (Real.log x))^2)))
      =o[atTop] (fun x : ℝ => x) :=
  isLittleO_fourth_root_poly.const_mul_left K

lemma LHSR_eventually_le : ∀ᶠ x : ℝ in atTop, LHSR x ≤ x/1152 := by
  have hK := isLittleO_const_mul_poly (4 * Real.log 4 * 16 * 36 * 14)
  have hb := (Asymptotics.isLittleO_iff.mp hK) (c := (1 : ℝ)/1152) (by norm_num)
  filter_upwards [hb, Filter.eventually_ge_atTop (16 : ℝ)] with x hx hx16
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx1 : 1 ≤ Real.log x := one_le_log_of_sixteen_le hx16
  have hnonneg : (0 : ℝ) ≤
      4 * Real.log 4 * 16 * 36 * 14 *
        (x^(1/4 : ℝ) * ((Real.log x)^3 * (Real.log (Real.log x))^2)) := by
    have hL : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hr : (0 : ℝ) ≤ x^(1/4 : ℝ) := Real.rpow_nonneg (le_of_lt hx0) _
    have hl3 : (0 : ℝ) ≤ (Real.log x)^3 := pow_nonneg (by linarith) 3
    have hll2 : (0 : ℝ) ≤ (Real.log (Real.log x))^2 := sq_nonneg _
    have hinner0 : (0 : ℝ) ≤
        x^(1/4 : ℝ) * ((Real.log x)^3 * (Real.log (Real.log x))^2) :=
      mul_nonneg hr (mul_nonneg hl3 hll2)
    have hKpos : (0 : ℝ) ≤ 4 * Real.log 4 * 16 * 36 * 14 := by positivity
    exact mul_nonneg hKpos hinner0
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (le_of_lt hx0)] at hx
  have hpoly := LHSR_le_poly (x := x) hx16
  have heq : 4 * Real.log 4 * x^(1/4 : ℝ) * (16 * (Real.log x)^2) *
        (36 * (Real.log (Real.log x))^2) * (14 * Real.log x) =
      4 * Real.log 4 * 16 * 36 * 14 *
        (x^(1/4 : ℝ) * ((Real.log x)^3 * (Real.log (Real.log x))^2)) := by
    ring
  have hfin : 4 * Real.log 4 * 16 * 36 * 14 *
        (x^(1/4 : ℝ) * ((Real.log x)^3 * (Real.log (Real.log x))^2)) ≤ x/1152 := by
    calc 4 * Real.log 4 * 16 * 36 * 14 *
          (x^(1/4 : ℝ) * ((Real.log x)^3 * (Real.log (Real.log x))^2))
        ≤ (1 : ℝ)/1152 * x := hx
      _ = x/1152 := by ring
  exact le_trans hpoly (by rw [heq]; exact hfin)

/-- The real surrogate dominates the integer cutoff: `Q n ≤ Qr n`. -/
lemma Q_le_Qr (n : ℕ) : (Q n : ℝ) ≤ Qr n := by
  have hpow : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 :=
    Nat.pow_log_le_self 2 (by omega)
  have hcast : (2 : ℝ) ^ (Nat.log 2 (n + 2)) ≤ (n : ℝ) + 2 := by
    have h : ((2 ^ Nat.log 2 (n + 2) : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast hpow
    have h2 : ((2 ^ Nat.log 2 (n + 2) : ℕ) : ℝ) =
        (2 : ℝ) ^ (Nat.log 2 (n + 2)) := by
      push_cast
      ring
    rw [h2] at h
    push_cast at h
    exact h
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 (n + 2)) := by positivity
  have hlog := Real.log_le_log hpos hcast
  rw [Real.log_pow] at hlog
  have hk : (Nat.log 2 (n + 2) : ℝ) ≤ Real.log ((n : ℝ) + 2) / Real.log 2 := by
    rw [le_div_iff₀ log_two_pos]
    linarith
  have hk0 : (0 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := Nat.cast_nonneg _
  unfold Q Qr
  push_cast
  exact pow_le_pow_left₀ hk0 hk 2

/-- Constant accounting: with `H = n^(1/4)` and `Q` replaced by its real
surrogate `Qr`, the frozen right-hand side is eventually at most `n / 1152`. -/
theorem choose_H_eventually : ∃ N : ℕ, ∀ n ≥ N,
    4*Real.log 4 * ((n:ℝ)^(1/4 : ℝ)) * (Qr n) * (1+Real.log (Qr n))^2 *
      (Real.log 4 + 1 + Real.log ((n:ℝ)/((n:ℝ)^(1/4 : ℝ))) + 2*Real.log (Qr n))
        ≤ (n:ℝ)/1152 := by
  have hnat : ∀ᶠ n : ℕ in atTop, LHSR (n : ℝ) ≤ (n : ℝ)/1152 :=
    tendsto_natCast_atTop_atTop.eventually LHSR_eventually_le
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hnat
  exact ⟨N, fun n hn => hN n hn⟩

/-- The frozen right-hand side with `H = n^(1/4)` and the integer cutoff `Q`,
eventually at most `n / 1152` (this is the form the platform bound consumes). -/
theorem frozen_bound_eventually : ∃ N : ℕ, ∀ n ≥ N,
    4 * Real.log 4 * ((n:ℝ)^(1/4 : ℝ)) * (Q n : ℝ) * (1 + Real.log (Q n : ℝ))^2 *
      (Real.log 4 + 1 + Real.log ((n:ℝ) / ((n:ℝ)^(1/4 : ℝ))) + 2 * Real.log (Q n : ℝ))
        ≤ (n:ℝ)/1152 := by
  obtain ⟨N₁, hN₁⟩ := choose_H_eventually
  refine ⟨max N₁ 2, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk : 1 ≤ Nat.log 2 (n + 2) := by
    apply Nat.le_log_of_pow_le (b := 2) (by norm_num)
    have h2 : (2 : ℕ) ^ 1 = 2 := by norm_num
    rw [h2]
    omega
  have hQ1nat : 1 ≤ Q n := by
    unfold Q
    calc (1 : ℕ) = 1 ^ 2 := by norm_num
      _ ≤ (Nat.log 2 (n + 2)) ^ 2 := pow_le_pow_left₀ (Nat.zero_le 1) hk 2
  have hQ1 : (1 : ℝ) ≤ (Q n : ℝ) := by exact_mod_cast hQ1nat
  have hQpos : (0 : ℝ) < (Q n : ℝ) := by linarith
  have hQle : (Q n : ℝ) ≤ Qr n := Q_le_Qr n
  have hlog : Real.log (Q n : ℝ) ≤ Real.log (Qr n) := Real.log_le_log hQpos hQle
  have hlog0 : 0 ≤ Real.log (Q n : ℝ) := Real.log_nonneg hQ1
  have hinner : 1 + Real.log (Q n : ℝ) ≤ 1 + Real.log (Qr n) := by linarith
  have hD : (1 + Real.log (Q n : ℝ))^2 ≤ (1 + Real.log (Qr n))^2 := by
    have h0 : 0 ≤ 1 + Real.log (Q n : ℝ) := by linarith
    exact pow_le_pow_left₀ h0 hinner 2
  have hnpos : 0 ≤ Real.log (n : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ n)
  have hF4 : Real.log 4 + 1 + Real.log ((n:ℝ) / ((n:ℝ)^(1/4 : ℝ))) + 2 * Real.log (Q n : ℝ)
      ≤ Real.log 4 + 1 + Real.log ((n:ℝ) / ((n:ℝ)^(1/4 : ℝ))) + 2 * Real.log (Qr n) := by
    linarith
  have hF4n : 0 ≤
      Real.log 4 + 1 + Real.log ((n:ℝ) / ((n:ℝ)^(1/4 : ℝ))) + 2 * Real.log (Q n : ℝ) := by
    have hL : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hdiv : 0 ≤ Real.log ((n:ℝ) / ((n:ℝ)^(1/4 : ℝ))) := by
      rw [log_div_fourth_root hn0]
      linarith
    linarith
  have hQr0 : 0 ≤ Qr n := le_trans (by linarith : (0:ℝ) ≤ (Q n : ℝ)) hQle
  have hnonneg1 : 0 ≤ 4 * Real.log 4 * (n:ℝ)^(1/4 : ℝ) * Qr n := by
    have hL : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hr : 0 ≤ (n:ℝ)^(1/4 : ℝ) := Real.rpow_nonneg (le_of_lt hn0) _
    have h4 : (0:ℝ) ≤ 4 := by norm_num
    exact mul_nonneg (mul_nonneg (mul_nonneg h4 hL) hr) hQr0
  have hmono :
      4 * Real.log 4 * ((n:ℝ)^(1/4 : ℝ)) * (Q n : ℝ) *
          (1 + Real.log (Q n : ℝ))^2 *
          (Real.log 4 + 1 + Real.log ((n:ℝ) / ((n:ℝ)^(1/4 : ℝ))) + 2 * Real.log (Q n : ℝ))
        ≤ 4 * Real.log 4 * ((n:ℝ)^(1/4 : ℝ)) * Qr n * (1 + Real.log (Qr n))^2 *
          (Real.log 4 + 1 + Real.log ((n:ℝ) / ((n:ℝ)^(1/4 : ℝ))) + 2 * Real.log (Qr n)) := by
    gcongr
  exact le_trans hmono (hN₁ n hn1)

end CutB2

#check @CutB2.near_bound
#check @CutB2.Q_le_Qr
#check @CutB2.choose_H_eventually
#check @CutB2.frozen_bound_eventually
