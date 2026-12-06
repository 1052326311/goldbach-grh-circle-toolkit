/-
Explicit scalar tail budgets for logarithmic square-root error envelopes.
Main results: tail_budget, theta_error_of_bounds.

The log_pow_div_sqrt_antitone calculus proof is adapted from socralee's
Conjectures.Cuts.Taskce118ba595c8acdefcfb4802 at commit
da8d48f7cc2cc3bf7c68256664b339a95aaa69ca:
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/da8d48f7cc2cc3bf7c68256664b339a95aaa69ca/lean/Conjectures/Cuts/Taskce118ba595c8acdefcfb4802.lean
The original file has no file-specific copyright or license notice;
its repository is Apache-2.0. The remaining scalar estimates and transfer
interface were developed with Codex assistance for this contribution.
Model: unknown (exact model/version not exposed).
Harness: Codex desktop (version unknown).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib

namespace GoldbachCircleToolkit.ExplicitApThetaTailBudgetKit

lemma log_pow_div_sqrt_antitone {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hloga : 2 * (k : ℝ) ≤ Real.log a) (hab : a ≤ b) :
    (Real.log b) ^ k / Real.sqrt b ≤ (Real.log a) ^ k / Real.sqrt a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hrewrite : ∀ {x : ℝ}, 0 < x →
      (Real.log x) ^ k / Real.sqrt x = (Real.log x) ^ k * Real.exp (-(Real.log x) / 2) := by
    intro x hx
    have hsq : Real.sqrt x = Real.exp (Real.log x / 2) := by
      refine (Real.sqrt_eq_iff_mul_self_eq hx.le (Real.exp_pos _).le).mpr ?_
      rw [← Real.exp_add]
      have hhalf : Real.log x / 2 + Real.log x / 2 = Real.log x := by ring
      rw [hhalf, Real.exp_log hx]
    rw [hsq, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  rw [hrewrite ha, hrewrite hb]
  let f : ℝ → ℝ := fun u => u ^ k * Real.exp (-u / 2)
  have hderiv : ∀ u : ℝ,
      HasDerivAt f (((k : ℝ) - u / 2) * u ^ (k - 1) * Real.exp (-u / 2)) u := by
    intro u
    have h1 := hasDerivAt_pow k u
    have h2 : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2 : ℝ) u := by
      simpa using ((hasDerivAt_id u).neg.div_const (2 : ℝ))
    have h3 := h2.exp
    convert h1.mul h3 using 1
    cases k with
    | zero => omega
    | succ m => simp only [Nat.succ_sub_one, pow_succ]; ring
  have hanti : AntitoneOn f (Set.Ici (2 * (k : ℝ))) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · exact (Differentiable.continuous fun u => (hderiv u).differentiableAt).continuousOn
    · exact fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici, Set.mem_Ioi] at hu
      have hu0 : 0 ≤ u := by
        linarith only [hu, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
      rw [(hderiv u).deriv]
      have hfac : (k : ℝ) - u / 2 ≤ 0 := by linarith only [hu]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hfac (pow_nonneg hu0 _)) (Real.exp_pos _).le
  have hlog_le := Real.log_le_log ha hab
  exact hanti hloga (hloga.trans hlog_le) hlog_le

lemma log_base_bounds :
    6 ≤ Real.log (200000000000000 : ℝ) ∧
    Real.log (200000000000000 : ℝ) ≤ 33 := by
  have hlow := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 12)
    (by norm_num : (2 : ℝ) ^ 12 ≤ 200000000000000)
  rw [Real.log_pow] at hlow
  have hpow := Real.log_le_log (by norm_num : (0 : ℝ) < 10 ^ 31)
    (by norm_num : (10 : ℝ) ^ 31 ≤ 2 ^ 103)
  rw [Real.log_pow, Real.log_pow] at hpow
  norm_num at hlow hpow
  have heq : Real.log (200000000000000 : ℝ) = Real.log 2 + 14 * Real.log 10 := by
    rw [show (200000000000000 : ℝ) = 2 * 10 ^ 14 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  constructor
  · nlinarith only [hlow, Real.log_two_gt_d9]
  · nlinarith only [heq, hpow, Real.log_two_lt_d9]

lemma log_modulus_le {q : ℝ} (hq : 1 ≤ q) (h105 : q ≤ 105) : Real.log q ≤ 5 := by
  have h := Real.log_le_log (by linarith : 0 < q)
    (show q ≤ (2 : ℝ) ^ 7 by norm_num; linarith)
  rw [Real.log_pow] at h
  norm_num at h
  nlinarith only [h, Real.log_two_lt_d9]

lemma cubic_root_le_sqrt {x : ℝ} (hx : 200000000000000 ≤ x) :
    200 * x ^ (1 / 3 : ℝ) ≤ Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hpow : (200 : ℝ) ^ 6 ≤ x := by norm_num; linarith
  have hroot := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 200 ^ 6)
    hpow (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have hroot_eq : ((200 : ℝ) ^ 6) ^ (1 / 6 : ℝ) = 200 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 200)]
    norm_num
  rw [hroot_eq] at hroot
  have hprod : x ^ (1 / 3 : ℝ) * x ^ (1 / 6 : ℝ) = Real.sqrt x := by
    rw [← Real.rpow_add hx0, show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by ring,
      ← Real.sqrt_eq_rpow]
  have h := mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hx0.le (1 / 3 : ℝ))
  rw [hprod] at h
  nlinarith only [h]

lemma polynomial_budget {x : ℝ} (hx : 200000000000000 ≤ x) :
    Real.sqrt x * ((Real.log x) ^ 2 / 24 + (481 / 300 : ℝ) * Real.log x + 13 / 2) ≤
      x / (3360 * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hb0 : (0 : ℝ) < 200000000000000 := by norm_num
  obtain ⟨hlo, hhi⟩ := log_base_bounds
  have hs0 : (14000000 : ℝ) ≤ Real.sqrt 200000000000000 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hanti1 := log_pow_div_sqrt_antitone (k := 1) (by norm_num) hb0
    (by push_cast; linarith only [hlo]) hx
  have hanti2 := log_pow_div_sqrt_antitone (k := 2) (by norm_num) hb0
    (by push_cast; linarith only [hlo]) hx
  have hanti3 := log_pow_div_sqrt_antitone (k := 3) (by norm_num) hb0
    (by push_cast; linarith only [hlo]) hx
  have hpoint (k : ℕ) :
      (Real.log (200000000000000 : ℝ)) ^ k / Real.sqrt 200000000000000 ≤
        33 ^ k / 14000000 := by
    have hp := pow_le_pow_left₀ (by linarith only [hlo]) hhi k
    calc
      _ ≤ 33 ^ k / Real.sqrt 200000000000000 := by gcongr
      _ ≤ 33 ^ k / 14000000 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hs0
  have h1 := hanti1.trans (hpoint 1)
  have h2 := hanti2.trans (hpoint 2)
  have h3 := hanti3.trans (hpoint 3)
  simp only [pow_one] at h1
  norm_num only [Nat.reducePow] at h1 h2 h3
  have hr : (Real.log x) ^ 3 / Real.sqrt x / 24 +
      (481 / 300 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
      (13 / 2 : ℝ) * (Real.log x / Real.sqrt x) ≤ 1 / 3360 := by
    linarith only [h1, h2, h3]
  have hc : Real.log x *
      ((Real.log x) ^ 2 / 24 + (481 / 300 : ℝ) * Real.log x + 13 / 2) /
      Real.sqrt x ≤ 1 / 3360 := by
    convert hr using 1; ring
  have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hc' := (div_le_iff₀ hspos).mp hc
  have hscaled : ((Real.log x) ^ 2 / 24 + (481 / 300 : ℝ) * Real.log x + 13 / 2) *
      (3360 * Real.log x) ≤ Real.sqrt x := by nlinarith only [hc']
  have hlogpos : 0 < Real.log x := by
    have h := Real.log_le_log hb0 hx
    linarith only [h, hlo]
  apply (le_div_iff₀ (by positivity : 0 < 3360 * Real.log x)).mpr
  have h := mul_le_mul_of_nonneg_left hscaled (Real.sqrt_nonneg x)
  have hsquare : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  nlinarith only [h, hsquare]

end GoldbachCircleToolkit.ExplicitApThetaTailBudgetKit

theorem GoldbachCircleToolkit.ExplicitApThetaTailBudgetKit.tail_budget {x q : ℝ}
    (hx : 200000000000000 ≤ x) (hq : 1 ≤ q) (hq105 : q ≤ 105) :
    Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
      Real.log q * Real.log x / (2 * Real.pi) + (3 / 4 : ℝ) * Real.log x +
      (1 / 2 : ℝ) * Real.log q) +
      2 * (Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x) ≤
      x / (3360 * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hqlog := GoldbachCircleToolkit.ExplicitApThetaTailBudgetKit.log_modulus_le hq hq105
  have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  have h1 : (Real.log x) ^ 2 / (8 * Real.pi) ≤ (Real.log x) ^ 2 / 24 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
  have h2 : Real.log q * Real.log x / (2 * Real.pi) ≤ 5 * Real.log x / 6 := by
    calc
      _ ≤ 5 * Real.log x / (2 * Real.pi) := by gcongr
      _ ≤ 5 * Real.log x / 6 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have h3 := GoldbachCircleToolkit.ExplicitApThetaTailBudgetKit.cubic_root_le_sqrt hx
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    nlinarith only [Real.log_two_lt_d9]
  have hinner : (Real.log x) ^ 2 / (8 * Real.pi) +
      Real.log q * Real.log x / (2 * Real.pi) + (3 / 4 : ℝ) * Real.log x +
      (1 / 2 : ℝ) * Real.log q ≤
      (Real.log x) ^ 2 / 24 + (5 / 6 + 3 / 4 : ℝ) * Real.log x + 5 / 2 := by
    linarith only [h1, h2, hqlog]
  have hd : 2 * (Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x) ≤
      4 * Real.sqrt x + (1 / 50 : ℝ) * Real.sqrt x * Real.log x := by
    have ha := mul_le_mul_of_nonneg_right h3 hlog0
    have hb := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg x)
    nlinarith only [ha, hb]
  calc
    _ ≤ Real.sqrt x * ((Real.log x) ^ 2 / 24 +
        (5 / 6 + 3 / 4 : ℝ) * Real.log x + 5 / 2) +
        (4 * Real.sqrt x + (1 / 50 : ℝ) * Real.sqrt x * Real.log x) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hinner (Real.sqrt_nonneg x)) hd
    _ = Real.sqrt x * ((Real.log x) ^ 2 / 24 +
        (481 / 300 : ℝ) * Real.log x + 13 / 2) := by ring
    _ ≤ _ := GoldbachCircleToolkit.ExplicitApThetaTailBudgetKit.polynomial_budget hx

namespace GoldbachCircleToolkit.ExplicitApThetaTailBudgetKit

lemma theta_error_of_bounds {psi theta mu x q : ℝ}
    (hx : 200000000000000 ≤ x) (hq : 1 ≤ q) (hq105 : q ≤ 105)
    (hpsi : |psi - mu| ≤ Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
      Real.log q * Real.log x / (2 * Real.pi) + (3 / 4 : ℝ) * Real.log x +
      (1 / 2 : ℝ) * Real.log q))
    (hcorrection : |theta - psi| ≤
      Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x) :
    |theta - mu| ≤ x / (3360 * Real.log x) -
      (Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x) := by
  have hbudget := GoldbachCircleToolkit.ExplicitApThetaTailBudgetKit.tail_budget hx hq hq105
  have htriangle := abs_sub_le theta psi mu
  linarith only [htriangle, hpsi, hcorrection, hbudget]

end GoldbachCircleToolkit.ExplicitApThetaTailBudgetKit
