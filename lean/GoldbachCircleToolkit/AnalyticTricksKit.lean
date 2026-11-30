/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 distilled analytic number theory tricks toolkit.
Depends ONLY on Mathlib (zero external axioms; strictly [propext, Classical.choice, Quot.sound]).

Attribution & Inspiration (see ATTRIBUTION.md for details):
  - Section 1 (Simultaneous Phase Recurrence): simplified & distilled from the Kronecker/Bohr
    recurrence pattern used in `goldbach-proofs` (`Conjectures.Cuts.Refute4e48e364488d66608d49c449`).
  - Section 2 (Trigonometry-Free Unit-Circle & Root-of-Unity Bounds): simplified & distilled from
    `goldbach-proofs` (`Conjectures.Goldbach.DigitSetIntrinsicSquareRoot`).
  - Section 3 (AddCircle Kernel Algebra & Exponentially-Tilted Dirichlet Kernel): simplified &
    distilled from `goldbach-proofs` (`Conjectures.Goldbach.PrimeSquareDenominatorCancellation`).
-/
import Mathlib

section AnalyticTricksKitSection

open Filter Finset MeasureTheory AddCircle
open scoped Topology BigOperators

namespace GoldbachCircleToolkit

/-! ## Section 1: Simultaneous Phase Recurrence (Kronecker / Bohr Oscillation Engine) -/

/-- Countably many unit phases on `Circle` simultaneously return arbitrarily close to `1`
along an arbitrarily late sequence of integer shifts. -/
theorem simultaneous_phase_recurrence {ι : Type*} [Countable ι] (phase : ι → Circle) :
    ∃ shift : ℕ → ℕ, (∀ n, n ≤ shift n) ∧
      ∀ i, Tendsto (fun n => phase i ^ shift n) atTop (𝓝 1) := by
  let orbit : ℕ → ι → Circle := fun n i => phase i ^ n
  obtain ⟨z, k, hk, hlimit⟩ := SeqCompactSpace.tendsto_subseq orbit
  let shift : ℕ → ℕ := fun n => k (n + n) - k n
  have hlarge : ∀ n, n ≤ shift n := fun n =>
    Nat.le_sub_of_add_le (hk.add_le_nat n n)
  refine ⟨shift, hlarge, fun i => ?_⟩
  have hsub : Tendsto (fun n => phase i ^ k n) atTop (𝓝 (z i)) :=
    tendsto_pi_nhds.mp hlimit i
  have hdouble : Tendsto (fun n : ℕ => n + n) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop b).mono fun n hn => by omega
  have hquot := (hsub.comp hdouble).mul hsub.inv
  have hpoint : ∀ n, phase i ^ shift n = phase i ^ k (n + n) * (phase i ^ k n)⁻¹ := fun n =>
    pow_sub _ (hk.monotone (by omega))
  simp only [Function.comp_apply, mul_inv_cancel] at hquot
  simpa only [hpoint] using hquot

/-- An absolutely summable phase-twisted series returns arbitrarily close to its initial value
`∑' i, a i` along arbitrarily late integer shifts. -/
theorem tsum_phase_recurrence {ι : Type*} [Countable ι] (phase : ι → Circle) (a : ι → ℂ)
    (ha : Summable (fun i => ‖a i‖)) :
    ∃ shift : ℕ → ℕ, (∀ n, n ≤ shift n) ∧
      Tendsto (fun n => ∑' i, a i * ((phase i ^ shift n : Circle) : ℂ)) atTop
        (𝓝 (∑' i, a i)) := by
  obtain ⟨shift, hshift, hphase⟩ := simultaneous_phase_recurrence phase
  refine ⟨shift, hshift, ?_⟩
  apply tendsto_tsum_of_dominated_convergence ha
  · intro i
    have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    simpa using ((hc.tendsto (1 : Circle)).comp (hphase i)).const_mul (a i)
  · exact Eventually.of_forall fun n i => by simp

/-- Oscillation / refutation witness: if a real observable eventually stays within `E` of the real
part of an absolutely summable phase-twisted series whose initial real part exceeds `B + E`, then
the observable exceeds `B` at arbitrarily late indices. -/
theorem observable_arbitrarily_late_above {ι : Type*} [Countable ι] (phase : ι → Circle)
    (a : ι → ℂ) (ha : Summable (fun i => ‖a i‖)) (observable : ℕ → ℝ) (B E : ℝ)
    (hgap : B + E < (∑' i, a i).re)
    (herror : ∀ᶠ n in atTop,
      |observable n - (∑' i, a i * ((phase i ^ n : Circle) : ℂ)).re| ≤ E) :
    ∀ N : ℕ, ∃ n ≥ N, B < observable n := by
  obtain ⟨shift, hshift, hseries⟩ := tsum_phase_recurrence phase a ha
  have hshift_top : Tendsto shift atTop atTop :=
    tendsto_atTop.mpr fun N => (eventually_ge_atTop N).mono fun n hn => hn.trans (hshift n)
  have hre : Tendsto (fun n => (∑' i, a i * ((phase i ^ shift n : Circle) : ℂ)).re)
      atTop (𝓝 (∑' i, a i).re) :=
    (Complex.continuous_re.tendsto _).comp hseries
  have hclose : ∀ᶠ n in atTop, B + E < (∑' i, a i * ((phase i ^ shift n : Circle) : ℂ)).re :=
    hre.eventually (Ioi_mem_nhds hgap)
  have herr_shift : ∀ᶠ n in atTop,
      |observable (shift n) - (∑' i, a i * ((phase i ^ shift n : Circle) : ℂ)).re| ≤ E :=
    hshift_top.eventually herror
  intro N
  have hev := (hclose.and herr_shift).and (eventually_ge_atTop N)
  obtain ⟨n, ⟨h1, h2⟩, hn⟩ := hev.exists
  refine ⟨shift n, hn.trans (hshift n), ?_⟩
  linarith [(abs_le.mp h2).1]

/-! ## Section 2: Trigonometry-Free Unit-Circle & Root-of-Unity Bounds -/

/-- Any two distinct unit-modulus terms `f a, f c` in a finite sum force a quadratic cancellation
deficit `‖f a - f c‖² / 4` below the trivial triangle-inequality bound `D.card`, proved purely via
the parallelogram law without `Real.sqrt` or `Real.cos`. -/
theorem unit_sum_pair_deficit {α : Type*} [DecidableEq α] (D : Finset α) (f : α → ℂ)
    (hf : ∀ x, ‖f x‖ = 1) {a c : α} (ha : a ∈ D) (hc : c ∈ D) (hne : a ≠ c) :
    ‖∑ d ∈ D, f d‖ ≤ (D.card : ℝ) - ‖f a - f c‖ ^ 2 / 4 := by
  let rest := (D.erase a).erase c
  have hc' : c ∈ D.erase a := Finset.mem_erase.mpr ⟨hne.symm, hc⟩
  have hcard : rest.card + 2 = D.card := by
    have h1 := Finset.card_erase_add_one ha
    have h2 := Finset.card_erase_add_one hc'
    dsimp [rest]
    omega
  have hcardR : (rest.card : ℝ) + 2 = (D.card : ℝ) := by exact_mod_cast hcard
  have hsum : (∑ d ∈ D, f d) = (f a + f c) + ∑ d ∈ rest, f d := by
    rw [← Finset.add_sum_erase D f ha, ← Finset.add_sum_erase (D.erase a) f hc', add_assoc]
  have hrest : ‖∑ d ∈ rest, f d‖ ≤ (rest.card : ℝ) :=
    (norm_sum_le _ _).trans (by simp [hf])
  have hpara := parallelogram_law_with_norm ℂ (f a) (f c)
  rw [hf, hf] at hpara
  rw [hsum]
  have htri : ‖(f a + f c) + ∑ d ∈ rest, f d‖ ≤ ‖f a + f c‖ + (rest.card : ℝ) :=
    (norm_add_le _ _).trans (add_le_add le_rfl hrest)
  nlinarith [sq_nonneg (‖f a + f c‖ - 2)]

/-- Purely algebraic lower bound `1 / q ≤ ‖t - 1‖` for any non-trivial `q`-th root of unity
(`t ^ q = 1`, `‖t‖ = 1`, `t ≠ 1`), avoiding all trigonometry (`Real.sin`, `Real.pi`). -/
theorem unit_root_norm_gap {q : ℕ} (hq : 0 < q) {t : ℂ} (ht : t ^ q = 1)
    (ht1 : ‖t‖ = 1) (hne : t ≠ 1) :
    1 / (q : ℝ) ≤ ‖t - 1‖ := by
  have hgeom : (∑ i ∈ Finset.range q, t ^ i) = 0 := by simp [geom_sum_eq hne, ht]
  have hstep : ∀ i : ℕ, ‖t ^ i - 1‖ ≤ (i : ℝ) * ‖t - 1‖ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        ‖t ^ (i + 1) - 1‖ = ‖t ^ i * (t - 1) + (t ^ i - 1)‖ := by rw [pow_succ]; congr 1; ring
        _ ≤ ‖t ^ i * (t - 1)‖ + ‖t ^ i - 1‖ := norm_add_le _ _
        _ ≤ ‖t ^ i * (t - 1)‖ + (i : ℝ) * ‖t - 1‖ := by gcongr
        _ = ((i + 1 : ℕ) : ℝ) * ‖t - 1‖ := by
          simp [norm_pow, ht1, add_mul, add_comm]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hsum : (q : ℝ) ≤ (q : ℝ) * ((q : ℝ) * ‖t - 1‖) := calc
    (q : ℝ) = ‖(q : ℂ)‖ := by simp
    _ = ‖∑ i ∈ Finset.range q, (t ^ i - 1)‖ := by
      simp [Finset.sum_sub_distrib, hgeom]
    _ ≤ ∑ i ∈ Finset.range q, ‖t ^ i - 1‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range q, (q : ℝ) * ‖t - 1‖ := by
      apply Finset.sum_le_sum
      intro i hi
      exact (hstep i).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hi).le) (norm_nonneg _))
    _ = (q : ℝ) * ((q : ℝ) * ‖t - 1‖) := by simp
  rw [div_le_iff₀ hqR]
  nlinarith

/-! ## Section 3: AddCircle Kernel Algebra & Exponentially-Tilted Dirichlet Kernel -/

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Standard major/minor-arc decay kernel `g δ t = 1 / (δ + ‖t‖)` on `AddCircle 1`. -/
noncomputable def circleKernel (δ : ℝ) (t : AddCircle (1 : ℝ)) : ℝ :=
  1 / (δ + ‖t‖)

theorem circleKernel_pos {δ : ℝ} (hδ : 0 < δ) (t : AddCircle (1 : ℝ)) :
    0 < circleKernel δ t := by
  have := norm_nonneg t
  unfold circleKernel
  positivity

/-- Convolution-splitting inequality `g δ s * g δ t ≤ g δ (s + t) * (g δ s + g δ t)` on
`AddCircle 1`, used to bound convolutions of `1 / (δ + ‖·‖)` profiles cleanly. -/
theorem circleKernel_mul_le {δ : ℝ} (hδ : 0 < δ) (s t : AddCircle (1 : ℝ)) :
    circleKernel δ s * circleKernel δ t ≤
      circleKernel δ (s + t) * (circleKernel δ s + circleKernel δ t) := by
  unfold circleKernel
  have hs := norm_nonneg s
  have ht := norm_nonneg t
  have hst := norm_nonneg (s + t)
  have htri := norm_add_le s t
  have ha : 0 < δ + ‖s‖ := by positivity
  have hb : 0 < δ + ‖t‖ := by positivity
  have hc : 0 < δ + ‖s + t‖ := by positivity
  rw [div_add_div _ _ ha.ne' hb.ne', div_mul_div_comm, div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : 0 < (δ + ‖s‖) * (δ + ‖t‖) := by positivity
  nlinarith

/-- Lift any `t : AddCircle 1` to its canonical representative `y ∈ [-1/2, 1/2]` with `‖t‖ = |y|`. -/
theorem addCircle_lift_half (t : AddCircle (1 : ℝ)) :
    ∃ y : ℝ, (y : AddCircle (1 : ℝ)) = t ∧ ‖t‖ = |y| ∧ |y| ≤ 1 / 2 := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective t
  refine ⟨z - round z, ?_, ?_, abs_sub_round z⟩
  · rw [AddCircle.coe_sub]
    have h0 : ((round z : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨round z, by simp⟩
    rw [h0, sub_zero]
  · simpa using (AddCircle.norm_eq (p := (1 : ℝ)) (x := z))

/-- Lower bound `4 * ‖t‖ ≤ ‖e(t) - 1‖` on `AddCircle 1`. -/
theorem fourier_one_sub_norm_ge (t : AddCircle (1 : ℝ)) :
    4 * ‖t‖ ≤ ‖(fourier 1 t : ℂ) - 1‖ := by
  obtain ⟨y, rfl, hn, hy⟩ := addCircle_lift_half t
  rw [hn, fourier_coe_apply]
  have he : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (y : ℂ) / ((1 : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * y : ℝ) : ℂ) := by
    push_cast; ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  have he2 : 2 * Real.pi * y / 2 = Real.pi * y := by ring
  rw [he2, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hp := Real.pi_pos
  have hsin := Real.mul_le_sin (x := Real.pi * |y|) (by positivity) (by nlinarith)
  have he3 : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by field_simp
  rw [he3] at hsin
  have he4 : |Real.sin (Real.pi * y)| = |Real.sin (Real.pi * |y|)| := by
    rcases abs_cases y with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    rw [mul_neg, Real.sin_neg, abs_neg]
  rw [he4]
  linarith [le_abs_self (Real.sin (Real.pi * |y|))]

/-- Exponentially-tilted Dirichlet kernel `D N t = ∑_{m < N} exp(m / N) e(m t)`.
Convolving `D N` against an exponentially damped series `∑ a(m) exp(-m / N) e(m t)` recovers
the sharp-cutoff sum `∑_{m < N} a(m) e(m x)` without Perron step integrals. -/
noncomputable def tiltedDirichletKernel (N : ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
  ∑ m ∈ range N, ((Real.exp ((m : ℝ) / N) : ℝ) : ℂ) * (fourier (m : ℤ) t : ℂ)

theorem tiltedDirichletKernel_continuous (N : ℕ) : Continuous (tiltedDirichletKernel N) := by
  unfold tiltedDirichletKernel
  exact continuous_finsetSum _ fun m _ => continuous_const.mul (fourier (m : ℤ)).continuous

/-- Sharp `O(1 / (1/N + ‖t‖))` bound on the exponentially-tilted Dirichlet kernel. -/
theorem tiltedDirichletKernel_norm_le {N : ℕ} (hN : 0 < N) (t : AddCircle (1 : ℝ)) :
    ‖tiltedDirichletKernel N t‖ ≤ 4 * circleKernel (1 / (N : ℝ)) t := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h1 : ‖tiltedDirichletKernel N t‖ ≤ 3 * N := by
    unfold tiltedDirichletKernel
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ m ∈ range N,
        ‖((Real.exp ((m : ℝ) / N) : ℝ) : ℂ) * (fourier (m : ℤ) t : ℂ)‖ ≤ 3 := by
      intro m hm
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hf : ‖(fourier (m : ℤ) t : ℂ)‖ = 1 := by simp
      rw [hf, mul_one]
      refine (Real.exp_le_exp.mpr ?_).trans he
      rw [div_le_one hN']
      exact_mod_cast (mem_range.mp hm).le
    exact (sum_le_sum hterm).trans (by simp; linarith)
  have hfpow : ∀ m : ℕ, (fourier (m : ℤ) t : ℂ) = (fourier 1 t : ℂ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← ih, Nat.cast_succ, fourier_add]
  let z : ℂ := ((Real.exp (1 / (N : ℝ)) : ℝ) : ℂ) * (fourier 1 t : ℂ)
  have hz : tiltedDirichletKernel N t = ∑ m ∈ range N, z ^ m := by
    unfold tiltedDirichletKernel
    refine sum_congr rfl fun m _ => ?_
    dsimp only [z]
    rw [mul_pow, ← hfpow, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 3; ring
  have hmul : tiltedDirichletKernel N t * (z - 1) = z ^ N - 1 := by
    rw [hz]; exact geom_sum_mul z N
  have hw : ‖(fourier 1 t : ℂ)‖ = 1 := by simp
  have hzN : ‖z ^ N - 1‖ ≤ 4 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_one]
    dsimp only [z]
    rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
    have hcancel : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp
    rw [hcancel]; linarith
  have hz1 : 4 * ‖t‖ ≤ ‖z - 1‖ := by
    refine (fourier_one_sub_norm_ge t).trans ?_
    set w : ℂ := (fourier 1 t : ℂ)
    set r : ℝ := Real.exp (1 / (N : ℝ))
    have hr1 : 1 ≤ r := Real.one_le_exp (by positivity)
    have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h := Complex.sq_norm w
      rw [hw, Complex.normSq_apply] at h
      nlinarith
    have hre : w.re ≤ 1 := by nlinarith [sq_nonneg w.im]
    have h2 : ‖w - 1‖ ^ 2 ≤ ‖z - 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      have hzz : z = (r : ℂ) * w := rfl
      have hzr : (z - 1).re = r * w.re - 1 := by
        rw [hzz, Complex.sub_re, Complex.re_ofReal_mul, Complex.one_re]
      have hzi : (z - 1).im = r * w.im := by
        rw [hzz, Complex.sub_im, Complex.im_ofReal_mul, Complex.one_im, sub_zero]
      rw [hzr, hzi]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
      nlinarith [sq_nonneg (r - 1), mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hre)]
    exact le_of_sq_le_sq h2 (norm_nonneg _)
  have h2 : ‖t‖ * ‖tiltedDirichletKernel N t‖ ≤ 1 := by
    have hprod : ‖tiltedDirichletKernel N t‖ * ‖z - 1‖ ≤ 4 := by
      rw [← norm_mul, hmul]; exact hzN
    nlinarith [mul_le_mul_of_nonneg_left hz1 (norm_nonneg (tiltedDirichletKernel N t))]
  unfold circleKernel
  have ht := norm_nonneg t
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  have h1' : ‖tiltedDirichletKernel N t‖ * (1 / (N : ℝ)) ≤ 3 := by
    rw [mul_one_div, div_le_iff₀ hN']; exact h1
  nlinarith

end GoldbachCircleToolkit

end AnalyticTricksKitSection
