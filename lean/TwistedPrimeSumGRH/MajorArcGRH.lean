import TwistedPrimeSumGRH.TwistedPrimeSumGRH

/-!
# Major arcs under GRH

Built on `TwistedPrimeSumGRH`. GRH is the hypothesis `TwistedGRH.GRHH`; with the pinned GRH
package pass `LFunction_ne_zero_of_half_lt_re`. Notation: `e(t) = TwistedGRHResidue.ex t`,
`Λ` is `ArithmeticFunction.vonMangoldt`, `θ(n) = log n` for primes and `0` otherwise.

* `SP L U α = ∑_{L ≤ n < U} Λ(n) e(nα)`, `SPp L U α = ∑_{L ≤ n < U} θ(n) e(nα)`,
  `TI L U η = ∑_{L ≤ n < U} e(nη)` (the model), `mq q = μ(q)/φ(q)`,
  `cq q m = ∑_{a < q, (a,q) = 1} e(-m a/q)`, `rad N Q q = Q/(qN)` (arc radius),
  `rho L₁ U₁ L₂ U₂ m = #{(n₁, n₂) ∈ [L₁, U₁) × [L₂, U₂) : n₁ + n₂ = m}`, `Km = 825012`.
* `model_Ico` : on the arc `|η| ≤ 1`, `q ≤ N`, `(a, q) = 1`, every segment `[L, U) ⊆ [0, N)`:
  `‖SP L U (a/q + η) - μ(q)/φ(q) · TI L U η‖ ≤ 2 Km (√q + 2) log² N (√N + √|η| N)`.
* `major_arc_integral` (and `_prime` for `θ`) : for `Q ≤ N` and any weight `Φ` with `‖Φ‖ ≤ B`,
  `‖∑_{q ≤ Q} ∑_{a < q, (a,q)=1} ∫_{|α - a/q| ≤ Q/(qN)} (S₁ S₂ - (μ(q)/φ(q))² T₁ T₂) Φ‖
    ≤ 24 Km B Q² √Q √N log² N (log N + 1)` (`Km + 1` for `θ`).
* `singular_integral` : `‖∫_{-r}^{r} T₁ T₂ e(-mη) dη - ρ(m)‖ ≤ 1/(2r)` for `0 < r ≤ 1/2`.
* `major_arc_binary` (and `_prime`) : for `2Q ≤ N`,
  `‖∑_arcs ∫ S₁ S₂ e(-mα) - ρ(m) ∑_{q ≤ Q} (μ(q)/φ(q))² c_q(m)‖ ≤
    24 Km Q² √Q √N log² N (log N + 1) + ∑_{q ≤ Q} ‖(μ(q)/φ(q))² c_q(m)‖ · qN/(2Q)`.
* `binary_of` : the same passage from any arc-error bound `E`, for any continuous sums.

Arcs are `|α - a/q| ≤ Q/(qN)` with `0 ≤ a < q`; for `q = 1` this is the arc around `0`.
-/

open Complex Finset MeasureTheory TwistedGRH TwistedGRHResidue

namespace MajorArcGRH

/-- Prime exponential sum over `[L, U)` with von Mangoldt weights. -/
noncomputable def SP (L U : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Ico L U, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex (n * α)

/-- Integer exponential sum over `[L, U)`, the model for `SP` on a major arc. -/
noncomputable def TI (L U : ℕ) (η : ℝ) : ℂ := ∑ n ∈ Ico L U, ex (n * η)

/-- The major-arc coefficient `μ(q)/φ(q)`. -/
noncomputable def mq (q : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)

/-- Ramanujan-type sum `c_q(m) = ∑_{a < q, (a, q) = 1} e(-m a / q)`. -/
noncomputable def cq (q : ℕ) (m : ℤ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), ex (-((m : ℝ) * ((a : ℝ) / q)))

/-- Arc radius `Q / (q N)`. -/
noncomputable def rad (N Q q : ℕ) : ℝ := (Q : ℝ) / ((q : ℝ) * N)

lemma continuous_ex : Continuous ex := by
  unfold ex
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)

lemma continuous_SP (L U : ℕ) : Continuous (SP L U) := by
  unfold SP
  exact continuous_finsetSum _ fun n _ =>
    continuous_const.mul (continuous_ex.comp (continuous_const.mul continuous_id))

lemma continuous_TI (L U : ℕ) : Continuous (TI L U) := by
  unfold TI
  exact continuous_finsetSum _ fun n _ => continuous_ex.comp (continuous_const.mul continuous_id)

lemma norm_mq_le {q : ℕ} (hq : 0 < q) : ‖mq q‖ ≤ 1 := by
  unfold mq
  rw [norm_div]
  have h1 : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h2 : (1 : ℝ) ≤ ‖((q.totient : ℕ) : ℂ)‖ := by
    rw [Complex.norm_natCast]; exact_mod_cast Nat.totient_pos.mpr hq
  rw [div_le_one (by linarith)]; linarith

lemma norm_ex_sub_one (u : ℝ) : ‖ex u - 1‖ ≤ 2 * Real.pi * |u| := by
  have h : ex u = Complex.exp (Complex.I * ((2 * Real.pi * u : ℝ) : ℂ)) := by
    unfold ex; rw [mul_comm]
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_two]
  have := Real.abs_sin_le_abs (x := 2 * Real.pi * u / 2)
  have e : |2 * Real.pi * u / 2| = Real.pi * |u| := by
    rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]; ring
  rw [e] at this
  nlinarith [Real.pi_pos, abs_nonneg u]

lemma norm_ex_sub_ex (x y : ℝ) : ‖ex x - ex y‖ ≤ 2 * Real.pi * |x - y| := by
  have : ex x - ex y = ex y * (ex (x - y) - 1) := by
    rw [mul_sub, ← ex_add, mul_one]; congr 2; ring
  rw [this, norm_mul, norm_ex, one_mul]
  exact norm_ex_sub_one _

lemma norm_SP_le {L U N : ℕ} (hU : U ≤ N) (α : ℝ) : ‖SP L U α‖ ≤ N * Real.log N := by
  unfold SP
  calc _ ≤ ∑ n ∈ Ico L U, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex (n * α)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ico L U, Real.log N := by
        refine sum_le_sum fun n hn => ?_
        rw [norm_mul, norm_ex, mul_one, norm_vM]
        exact vM_le_log ((mem_Ico.mp hn).2.trans_le hU)
    _ = (U - L : ℕ) * Real.log N := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ N * Real.log N := by
        rcases Nat.eq_zero_or_pos N with h | h
        · subst h; simp
        · have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast h)
          have : ((U - L : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.sub_le U L).trans hU
          exact mul_le_mul_of_nonneg_right this hlog

lemma norm_TI_le {L U N : ℕ} (hU : U ≤ N) (η : ℝ) : ‖TI L U η‖ ≤ N := by
  unfold TI
  calc _ ≤ ∑ n ∈ Ico L U, ‖ex (n * η)‖ := norm_sum_le _ _
    _ = (U - L : ℕ) := by simp [norm_ex]
    _ ≤ N := by exact_mod_cast (Nat.sub_le U L).trans hU

lemma continuous_hth' (N H c θ : ℝ) : Continuous (hth N H c θ) := by
  unfold hth
  exact ((continuous_wt N H).comp Real.continuous_exp).mul
    (Real.continuous_cos.comp ((continuous_const.mul Real.continuous_exp).sub continuous_const))

lemma laplace_one_eq {N H c θ : ℝ} (hH : 0 < H) (hN : 3 / 2 ≤ N) :
    GoldbachR581.laplaceTransform (hth N H c θ) 1 =
      ∫ s in Real.log (3 / 2)..Real.log N, ((hth N H c θ s * Real.exp s : ℝ) : ℂ) := by
  have hN0 : 0 < N := by linarith
  have hab : Real.log (3 / 2) ≤ Real.log N := Real.log_le_log (by norm_num) hN
  unfold GoldbachR581.laplaceTransform
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Ioc (Real.log (3 / 2)) (Real.log N)) (fun s hs => by
      rw [hth_eq_zero hH hN0 hs, Complex.ofReal_zero, zero_mul]),
    ← intervalIntegral.integral_of_le hab]
  congr 1; ext s; rw [one_mul, ← Complex.ofReal_exp]; push_cast; ring

/-- `Wm` is the integral of the weight against `e(η t)`. -/
theorem Wm_eq_integral {N H η : ℝ} (hH : 0 < H) (hN : 3 / 2 ≤ N) :
    Wm N H η = ∫ t in (3 / 2 : ℝ)..N, (wt N H t : ℂ) * ex (η * t) := by
  have hN0 : 0 < N := by linarith
  have hc : ∀ θ, Continuous fun s => ((hth N H (2 * Real.pi * η) θ s * Real.exp s : ℝ) : ℂ) :=
    fun θ => Complex.continuous_ofReal.comp ((continuous_hth' N H _ θ).mul Real.continuous_exp)
  have hg : Continuous fun t : ℝ => (wt N H t : ℂ) * ex (η * t) :=
    (Complex.continuous_ofReal.comp (continuous_wt N H)).mul
      (continuous_ex.comp (continuous_const.mul continuous_id))
  unfold Wm
  rw [laplace_one_eq hH hN, laplace_one_eq hH hN, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hc 0).intervalIntegrable _ _)
      ((show Continuous fun s => Complex.I *
          ((hth N H (2 * Real.pi * η) (Real.pi / 2) s * Real.exp s : ℝ) : ℂ) from
        continuous_const.mul (hc _)).intervalIntegrable _ _)]
  have hpt : ∀ s, ((hth N H (2 * Real.pi * η) 0 s * Real.exp s : ℝ) : ℂ) +
      Complex.I * ((hth N H (2 * Real.pi * η) (Real.pi / 2) s * Real.exp s : ℝ) : ℂ) =
      Real.exp s • ((fun t : ℝ => (wt N H t : ℂ) * ex (η * t)) ∘ Real.exp) s := by
    intro s
    have e1 : 2 * Real.pi * (η * Real.exp s) = 2 * Real.pi * η * Real.exp s := by ring
    simp only [hth, Function.comp, Complex.real_smul, sub_zero, Real.cos_sub_pi_div_two, ex, e1]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [intervalIntegral.integral_congr (fun s _ => hpt s),
    intervalIntegral.integral_deriv_smul_comp (fun x _ => Real.hasDerivAt_exp x)
      Real.continuous_exp.continuousOn hg,
    Real.exp_log (by norm_num), Real.exp_log hN0]

lemma integral_unit_sub (η : ℝ) (n : ℕ) :
    ‖(∫ t in (n : ℝ)..((n : ℝ) + 1), ex (η * t)) - ex (n * η)‖ ≤ 2 * Real.pi * |η| := by
  have hc : Continuous fun t : ℝ => ex (η * t) := continuous_ex.comp (continuous_const.mul continuous_id)
  have hconst : ex (n * η) = ∫ _t in (n : ℝ)..((n : ℝ) + 1), ex (n * η) := by
    rw [intervalIntegral.integral_const]; simp
  rw [hconst, ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (n : ℝ)) (b := (n : ℝ) + 1) (C := 2 * Real.pi * |η|)
    (f := fun t => ex (η * t) - ex (n * η)) (fun t ht => by
      rw [Set.uIoc_of_le (by linarith)] at ht
      refine (norm_ex_sub_ex _ _).trans ?_
      have : |η * t - n * η| ≤ |η| := by
        rw [show η * t - n * η = η * (t - n) by ring, abs_mul]
        have : |t - n| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
        nlinarith [abs_nonneg η]
      nlinarith [Real.pi_pos])
  simpa using h

lemma integral_sum_sub (η : ℝ) (N : ℕ) :
    ‖(∫ t in (0 : ℝ)..N, ex (η * t)) - TI 0 N η‖ ≤ 2 * Real.pi * |η| * N := by
  have hc : Continuous fun t : ℝ => ex (η * t) := continuous_ex.comp (continuous_const.mul continuous_id)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := fun t => ex (η * t))
    (μ := volume) (a := fun k : ℕ => (k : ℝ)) (n := N) (fun k _ => hc.intervalIntegrable _ _)
  simp only [Nat.cast_zero, Nat.cast_succ] at hsum
  rw [← hsum]
  unfold TI
  rw [← Finset.range_eq_Ico, ← sum_sub_distrib]
  calc _ ≤ ∑ k ∈ range N, ‖(∫ t in (k : ℝ)..((k : ℝ) + 1), ex (η * t)) - ex (k * η)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ range N, 2 * Real.pi * |η| := sum_le_sum fun k _ => integral_unit_sub η k
    _ = 2 * Real.pi * |η| * N := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- `Wm N H η` differs from the integer sum `∑_{n<N} e(nη)` by at most `2 + H + 2π|η|N`. -/
theorem norm_Wm_sub_TI {N : ℕ} {H η : ℝ} (hH : 0 < H) (hNH : 2 + H ≤ N) :
    ‖Wm N H η - TI 0 N η‖ ≤ 2 + H + 2 * Real.pi * |η| * N := by
  have hN : (3 / 2 : ℝ) ≤ N := by linarith
  have hc : Continuous fun t : ℝ => ex (η * t) := continuous_ex.comp (continuous_const.mul continuous_id)
  have hcw : Continuous fun t : ℝ => (wt N H t : ℂ) * ex (η * t) - ex (η * t) :=
    ((Complex.continuous_ofReal.comp (continuous_wt N H)).mul hc).sub hc
  rw [Wm_eq_integral hH hN]
  have hsplit : (∫ t in (0 : ℝ)..N, ex (η * t)) =
      (∫ t in (0 : ℝ)..(3 / 2), ex (η * t)) + ∫ t in (3 / 2 : ℝ)..N, ex (η * t) :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  have hdiff : (∫ t in (3 / 2 : ℝ)..N, (wt N H t : ℂ) * ex (η * t)) - TI 0 N η =
      (∫ t in (3 / 2 : ℝ)..N, ((wt N H t : ℂ) * ex (η * t) - ex (η * t))) -
        (∫ t in (0 : ℝ)..(3 / 2), ex (η * t)) +
        ((∫ t in (0 : ℝ)..N, ex (η * t)) - TI 0 N η) := by
    have hw : Continuous fun t : ℝ => (wt N H t : ℂ) * ex (η * t) :=
      (Complex.continuous_ofReal.comp (continuous_wt N H)).mul hc
    rw [intervalIntegral.integral_sub (f := fun t : ℝ => (wt N H t : ℂ) * ex (η * t))
      (g := fun t : ℝ => ex (η * t)) (hw.intervalIntegrable _ _) (hc.intervalIntegrable _ _), hsplit]
    ring
  rw [hdiff]
  -- the piece where the weight is not one
  have hA : ‖∫ t in (3 / 2 : ℝ)..N, ((wt N H t : ℂ) * ex (η * t) - ex (η * t))‖ ≤ 1 / 2 + H := by
    have hpt : ∀ t, ‖(wt N H t : ℂ) * ex (η * t) - ex (η * t)‖ ≤ 1 := by
      intro t
      rw [show (wt N H t : ℂ) * ex (η * t) - ex (η * t) = ((wt N H t - 1 : ℝ) : ℂ) * ex (η * t) by
        push_cast; ring, norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [wt_nonneg N H t, wt_le_one N H t]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2) (hcw.intervalIntegrable _ _)
      (hcw.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (a := 2) (b := N - H)
        (hcw.intervalIntegrable _ _) (hcw.intervalIntegrable _ _)]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 3 / 2) (b := 2) (C := 1)
      (f := fun t => (wt N H t : ℂ) * ex (η * t) - ex (η * t)) (fun t _ => hpt t)
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 2) (b := N - H) (C := 0)
      (f := fun t => (wt N H t : ℂ) * ex (η * t) - ex (η * t)) (fun t ht => by
        rw [Set.uIoc_of_le (by linarith)] at ht
        rw [wt_eq_one hH ht.1.le ht.2]; simp)
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := N - H) (b := N) (C := 1)
      (f := fun t => (wt N H t : ℂ) * ex (η * t) - ex (η * t)) (fun t _ => hpt t)
    rw [show |(2 : ℝ) - 3 / 2| = 1 / 2 by norm_num] at h1
    rw [show |(N : ℝ) - ((N : ℝ) - H)| = H by rw [sub_sub_cancel, abs_of_pos hH]] at h3
    refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
    linarith [abs_nonneg ((N : ℝ) - H - 2)]
  have hB : ‖∫ t in (0 : ℝ)..(3 / 2), ex (η * t)‖ ≤ 3 / 2 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 3 / 2) (C := 1)
      (f := fun t => ex (η * t)) (fun t _ => by rw [norm_ex])
    rw [show |(3 / 2 : ℝ) - 0| = 3 / 2 by norm_num] at this; linarith
  have hC := integral_sum_sub η N
  calc _ ≤ ‖∫ t in (3 / 2 : ℝ)..N, ((wt N H t : ℂ) * ex (η * t) - ex (η * t))‖ +
        ‖∫ t in (0 : ℝ)..(3 / 2), ex (η * t)‖ +
        ‖(∫ t in (0 : ℝ)..N, ex (η * t)) - TI 0 N η‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ (1 / 2 + H) + 3 / 2 + 2 * Real.pi * |η| * N := by gcongr
    _ = 2 + H + 2 * Real.pi * |η| * N := by ring

end MajorArcGRH

namespace MajorArcGRH

/-- Constant of the pointwise major-arc model bound. -/
noncomputable def Km : ℝ := 825000 + 12

lemma one_le_Km : (1 : ℝ) ≤ Km := by unfold Km; norm_num

lemma two_le_log {N : ℕ} (hN : 16 ≤ N) : 2 ≤ Real.log N := by
  have h16 : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  rw [Real.le_log_iff_exp_le hN0]
  have h1 := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos 1]

lemma four_le_sqrt {N : ℕ} (hN : 16 ≤ N) : 4 ≤ Real.sqrt N := by
  have h16 : (16 : ℝ) ≤ N := by exact_mod_cast hN
  rw [show (4 : ℝ) = Real.sqrt 16 by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt h16

lemma abs_le_sqrt_abs {η : ℝ} (hη : |η| ≤ 1) : |η| ≤ Real.sqrt |η| := by
  have h0 := abs_nonneg η
  have hs := Real.sq_sqrt h0
  have hs1 : Real.sqrt |η| ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hη
  nlinarith [Real.sqrt_nonneg |η|]

/-- Pointwise model on a major arc, for every initial segment `n < X` with `X ≤ N`:
`∑_{n<X} Λ(n) e(n(a/q + η)) ≈ μ(q)/φ(q) · ∑_{n<X} e(nη)`. -/
theorem model_range (hGRH : GRHH) {N : ℕ} (hN : 16 ≤ N) {η : ℝ} (hη : |η| ≤ 1) {q : ℕ}
    (hq : 0 < q) (hqN : q ≤ N) {a : ℕ} (ha : a.Coprime q) {X : ℕ} (hX : X ≤ N) :
    ‖SP 0 X ((a : ℝ) / q + η) - mq q * TI 0 X η‖ ≤
      Km * (Real.sqrt q + 2) * (Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N)) := by
  have hL := two_le_log hN
  have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hsN := four_le_sqrt hN
  have hsq0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have hseta : 0 ≤ Real.sqrt |η| := Real.sqrt_nonneg _
  have hKm := one_le_Km
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsq1 : 1 ≤ Real.sqrt q := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hq1
  set R := Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) with hR
  have hetaN : 0 ≤ Real.sqrt |η| * N := by positivity
  have hRge : Real.log N ^ 2 * Real.sqrt N ≤ R := by
    rw [hR]; nlinarith [sq_nonneg (Real.log N)]
  have hR0 : 0 ≤ R := by positivity
  by_cases hbig : 16 ≤ X ∧ q ≤ X
  · obtain ⟨h16X, hqX⟩ := hbig
    have hX16 : (16 : ℝ) ≤ X := by exact_mod_cast h16X
    have hXN : (X : ℝ) ≤ N := by exact_mod_cast hX
    have hmaj := major_arc_explicit hGRH X η h16X hη q hq hqX (a : ℤ) (by simpa using ha)
    have hSP : SP 0 X ((a : ℝ) / q + η) = ∑ n ∈ range X,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex (n * (((a : ℤ) : ℝ) / q + η)) := by
      unfold SP; rw [Finset.range_eq_Ico]; push_cast; rfl
    have hsX := four_le_sqrt h16X
    have h2X : 2 + Real.sqrt X ≤ X := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ X by linarith)
      nlinarith
    have hWT := norm_Wm_sub_TI (N := X) (H := Real.sqrt X) (η := η) (by linarith) h2X
    have hdec : SP 0 X ((a : ℝ) / q + η) - mq q * TI 0 X η =
        (SP 0 X ((a : ℝ) / q + η) - mq q * Wm X (Real.sqrt X) η) +
          mq q * (Wm X (Real.sqrt X) η - TI 0 X η) := by ring
    rw [hdec]
    have h1 : ‖SP 0 X ((a : ℝ) / q + η) - mq q * Wm X (Real.sqrt X) η‖ ≤
        (825000 + 4) * (Real.sqrt q + 2) * R := by
      rw [hSP]
      refine hmaj.trans ?_
      have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
      have hlXN : Real.log X ≤ Real.log N := Real.log_le_log (by linarith) hXN
      have hsXN : Real.sqrt X ≤ Real.sqrt N := Real.sqrt_le_sqrt hXN
      have hpow : Real.log X ^ 2 ≤ Real.log N ^ 2 := pow_le_pow_left₀ hlogX hlXN 2
      have hin : Real.sqrt X + Real.sqrt |η| * X ≤ Real.sqrt N + Real.sqrt |η| * N := by
        gcongr
      have : Real.log X ^ 2 * (Real.sqrt X + Real.sqrt |η| * X) ≤ R := by
        rw [hR]; gcongr
      gcongr
    have h2 : ‖mq q * (Wm X (Real.sqrt X) η - TI 0 X η)‖ ≤ 8 * (Real.sqrt q + 2) * R := by
      rw [norm_mul]
      have hm := norm_mq_le hq
      have hb : ‖Wm X (Real.sqrt X) η - TI 0 X η‖ ≤ 7 * (Real.sqrt N + Real.sqrt |η| * N) := by
        refine hWT.trans ?_
        have hae := abs_le_sqrt_abs hη
        have hsXN : Real.sqrt X ≤ Real.sqrt N := Real.sqrt_le_sqrt hXN
        have : |η| * X ≤ Real.sqrt |η| * N := by
          calc |η| * X ≤ Real.sqrt |η| * X := by gcongr
            _ ≤ Real.sqrt |η| * N := by gcongr
        have hX0 : (0 : ℝ) ≤ |η| * X := by positivity
        have hp : Real.pi * (|η| * X) ≤ 3.15 * (Real.sqrt |η| * N) := by
          nlinarith [Real.pi_lt_d2, Real.pi_pos]
        have e : 2 * Real.pi * |η| * X = 2 * (Real.pi * (|η| * X)) := by ring
        rw [e]
        linarith
      have hR4 : 4 * (Real.sqrt N + Real.sqrt |η| * N) ≤ R := by
        rw [hR]
        have : (4 : ℝ) ≤ Real.log N ^ 2 := by nlinarith
        nlinarith
      calc ‖mq q‖ * ‖Wm X (Real.sqrt X) η - TI 0 X η‖
          ≤ 1 * (7 * (Real.sqrt N + Real.sqrt |η| * N)) := by gcongr
        _ ≤ 8 * (Real.sqrt q + 2) * R := by nlinarith
    calc _ ≤ ‖SP 0 X ((a : ℝ) / q + η) - mq q * Wm X (Real.sqrt X) η‖ +
          ‖mq q * (Wm X (Real.sqrt X) η - TI 0 X η)‖ := norm_add_le _ _
      _ ≤ (825000 + 4) * (Real.sqrt q + 2) * R + 8 * (Real.sqrt q + 2) * R := by gcongr
      _ = Km * (Real.sqrt q + 2) * R := by unfold Km; ring
  · -- small or short segment: trivial bound
    have hXN : (X : ℝ) ≤ N := by exact_mod_cast hX
    have hS := norm_SP_le (L := 0) (U := X) (N := N) hX ((a : ℝ) / q + η)
    have hT := norm_TI_le (L := 0) (U := X) (N := X) le_rfl η
    have hm := norm_mq_le hq
    have htriv : ‖SP 0 X ((a : ℝ) / q + η) - mq q * TI 0 X η‖ ≤ X * (Real.log N + 1) := by
      have hS' : ‖SP 0 X ((a : ℝ) / q + η)‖ ≤ X * Real.log N := by
        have := norm_SP_le (L := 0) (U := X) (N := X) le_rfl ((a : ℝ) / q + η)
        rcases Nat.eq_zero_or_pos X with h0 | hpos
        · subst h0; simpa using this
        · have hlX : Real.log X ≤ Real.log N := Real.log_le_log (by exact_mod_cast hpos) hXN
          have hX0 : (0 : ℝ) ≤ X := by positivity
          nlinarith
      calc _ ≤ ‖SP 0 X ((a : ℝ) / q + η)‖ + ‖mq q * TI 0 X η‖ := norm_sub_le _ _
        _ ≤ X * Real.log N + 1 * X := by
            rw [norm_mul]; gcongr
        _ = X * (Real.log N + 1) := by ring
    refine htriv.trans ?_
    have hgoal : (X : ℝ) * (Real.log N + 1) ≤ (Real.sqrt q + 2) * (Real.log N ^ 2 * Real.sqrt N) := by
      rcases not_and_or.mp hbig with hX16 | hqX
      · have hX16' : (X : ℝ) ≤ 16 := by
          have : X < 16 := by omega
          exact_mod_cast this.le
        have hX0 : (0 : ℝ) ≤ X := by positivity
        have h34 : Real.log N + 1 ≤ 3 / 4 * Real.log N ^ 2 := by nlinarith
        calc (X : ℝ) * (Real.log N + 1) ≤ (4 * Real.sqrt N) * (3 / 4 * Real.log N ^ 2) := by
              gcongr; linarith
          _ = 3 * (Real.log N ^ 2 * Real.sqrt N) := by ring
          _ ≤ (Real.sqrt q + 2) * (Real.log N ^ 2 * Real.sqrt N) := by
              gcongr; linarith
      · have hXq : (X : ℝ) ≤ q := by
          have : X < q := by omega
          exact_mod_cast this.le
        have hqN' : (q : ℝ) ≤ N := by exact_mod_cast hqN
        have hsqN : Real.sqrt q ≤ Real.sqrt N := Real.sqrt_le_sqrt hqN'
        have hqsq : (q : ℝ) = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt (by linarith)).symm
        have hX0 : (0 : ℝ) ≤ X := by positivity
        have hL1 : Real.log N + 1 ≤ Real.log N ^ 2 := by nlinarith
        calc (X : ℝ) * (Real.log N + 1) ≤ (Real.sqrt q * Real.sqrt N) * Real.log N ^ 2 := by
              gcongr
              calc (X : ℝ) ≤ q := hXq
                _ = Real.sqrt q * Real.sqrt q := hqsq
                _ ≤ Real.sqrt q * Real.sqrt N := by gcongr
          _ ≤ (Real.sqrt q + 2) * (Real.log N ^ 2 * Real.sqrt N) := by
              have : 0 ≤ Real.log N ^ 2 * Real.sqrt N := by positivity
              nlinarith
    calc (X : ℝ) * (Real.log N + 1) ≤ (Real.sqrt q + 2) * (Real.log N ^ 2 * Real.sqrt N) := hgoal
      _ ≤ 1 * (Real.sqrt q + 2) * R := by rw [one_mul]; gcongr
      _ ≤ Km * (Real.sqrt q + 2) * R := by gcongr

lemma SP_Ico_eq {L U : ℕ} (h : L ≤ U) (α : ℝ) : SP L U α = SP 0 U α - SP 0 L α := by
  unfold SP
  rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le L) h]; ring

lemma TI_Ico_eq {L U : ℕ} (h : L ≤ U) (η : ℝ) : TI L U η = TI 0 U η - TI 0 L η := by
  unfold TI
  rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le L) h]; ring

/-- Pointwise model on a major arc for any segment `L ≤ n < U` with `U ≤ N`. -/
theorem model_Ico (hGRH : GRHH) {N : ℕ} (hN : 16 ≤ N) {η : ℝ} (hη : |η| ≤ 1) {q : ℕ}
    (hq : 0 < q) (hqN : q ≤ N) {a : ℕ} (ha : a.Coprime q) {L U : ℕ} (hLU : L ≤ U) (hU : U ≤ N) :
    ‖SP L U ((a : ℝ) / q + η) - mq q * TI L U η‖ ≤
      2 * Km * (Real.sqrt q + 2) * (Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N)) := by
  have h1 := model_range hGRH hN hη hq hqN ha hU
  have h2 := model_range hGRH hN hη hq hqN ha (hLU.trans hU)
  rw [SP_Ico_eq hLU, TI_Ico_eq hLU]
  calc _ = ‖(SP 0 U ((a : ℝ) / q + η) - mq q * TI 0 U η) -
          (SP 0 L ((a : ℝ) / q + η) - mq q * TI 0 L η)‖ := by ring_nf
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

end MajorArcGRH

namespace MajorArcGRH

lemma rad_nonneg (N Q q : ℕ) : 0 ≤ rad N Q q := by unfold rad; positivity

lemma rad_le_one {N Q q : ℕ} (hq : 1 ≤ q) (hQN : Q ≤ N) : rad N Q q ≤ 1 := by
  unfold rad
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hN' : (0 : ℝ) < N := by exact_mod_cast h
  have hQN' : (Q : ℝ) ≤ N := by exact_mod_cast hQN
  rw [div_le_one (by positivity)]
  nlinarith

/-- On the arc `|η| ≤ Q/(qN)`: `(√q + 2)(√N + √|η| N) ≤ 6 √Q √N`. -/
lemma factor_bound {q Q N : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) (hN : 0 < N) {η : ℝ}
    (hη : |η| ≤ rad N Q q) :
    (Real.sqrt q + 2) * (Real.sqrt N + Real.sqrt |η| * N) ≤ 6 * Real.sqrt Q * Real.sqrt N := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQq : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hu1 : 1 ≤ Real.sqrt q := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hq1
  have huv : Real.sqrt q ≤ Real.sqrt Q := Real.sqrt_le_sqrt hQq
  have hw : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hww : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hseta : Real.sqrt |η| ≤ Real.sqrt Q / (Real.sqrt q * Real.sqrt N) := by
    calc Real.sqrt |η| ≤ Real.sqrt (rad N Q q) := Real.sqrt_le_sqrt hη
      _ = Real.sqrt Q / (Real.sqrt q * Real.sqrt N) := by
          unfold rad
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  have hw0 : Real.sqrt N ≠ 0 := hw.ne'
  have hu0' : Real.sqrt q ≠ 0 := by linarith
  have h1 : Real.sqrt |η| * N ≤ Real.sqrt Q * Real.sqrt N / Real.sqrt q := by
    calc Real.sqrt |η| * N = Real.sqrt |η| * (Real.sqrt N * Real.sqrt N) := by rw [hww]
      _ ≤ Real.sqrt Q / (Real.sqrt q * Real.sqrt N) * (Real.sqrt N * Real.sqrt N) := by gcongr
      _ = Real.sqrt Q * Real.sqrt N / Real.sqrt q := by field_simp
  have h2 : Real.sqrt Q / Real.sqrt q ≤ Real.sqrt Q := div_le_self (Real.sqrt_nonneg _) hu1
  have hv1 : 1 ≤ Real.sqrt Q := hu1.trans huv
  have hu0 : Real.sqrt q ≠ 0 := by linarith
  calc (Real.sqrt q + 2) * (Real.sqrt N + Real.sqrt |η| * N)
      ≤ (Real.sqrt q + 2) * (Real.sqrt N + Real.sqrt Q * Real.sqrt N / Real.sqrt q) := by
        gcongr
    _ = Real.sqrt N * (Real.sqrt q + 2 + Real.sqrt Q + 2 * (Real.sqrt Q / Real.sqrt q)) := by
        field_simp; ring
    _ ≤ Real.sqrt N * (6 * Real.sqrt Q) := by gcongr; linarith
    _ = 6 * Real.sqrt Q * Real.sqrt N := by ring

/-- Pointwise bound for the product of two segment sums against its model on the arc at `a/q`. -/
theorem arc_point (hGRH : GRHH) {N Q : ℕ} (hN : 16 ≤ N) (hQN : Q ≤ N)
    {L₁ U₁ L₂ U₂ : ℕ} (h₁ : L₁ ≤ U₁) (hU₁ : U₁ ≤ N) (h₂ : L₂ ≤ U₂) (hU₂ : U₂ ≤ N)
    {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) {a : ℕ} (ha : a.Coprime q) {α : ℝ}
    (hα : |α - a / q| ≤ rad N Q q) :
    ‖SP L₁ U₁ α * SP L₂ U₂ α - mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q))‖ ≤
      12 * Km * Real.sqrt Q * Real.sqrt N * (Real.log N ^ 2 * (N * (Real.log N + 1))) := by
  set η := α - (a : ℝ) / q with hηdef
  have hN0 : 0 < N := by omega
  have hqN : q ≤ N := hqQ.trans hQN
  have hη1 : |η| ≤ 1 := hα.trans (rad_le_one hq hQN)
  have hαe : α = (a : ℝ) / q + η := by rw [hηdef]; ring
  have hL := two_le_log hN
  have hKm := one_le_Km
  have hfac := factor_bound hq hqQ hN0 hα
  have hE : ∀ {L U : ℕ}, L ≤ U → U ≤ N → ‖SP L U α - mq q * TI L U η‖ ≤
      12 * Km * Real.sqrt Q * Real.sqrt N * Real.log N ^ 2 := by
    intro L U hLU hUN
    rw [hαe]
    refine (model_Ico hGRH hN hη1 hq hqN ha hLU hUN).trans ?_
    have : 0 ≤ Real.log N ^ 2 := sq_nonneg _
    calc 2 * Km * (Real.sqrt q + 2) * (Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N))
        = 2 * Km * Real.log N ^ 2 * ((Real.sqrt q + 2) * (Real.sqrt N + Real.sqrt |η| * N)) := by
          ring
      _ ≤ 2 * Km * Real.log N ^ 2 * (6 * Real.sqrt Q * Real.sqrt N) := by
          gcongr
      _ = 12 * Km * Real.sqrt Q * Real.sqrt N * Real.log N ^ 2 := by ring
  have hE1 := hE h₁ hU₁
  have hE2 := hE h₂ hU₂
  have hS2 := norm_SP_le (L := L₂) hU₂ α
  have hT1 := norm_TI_le (L := L₁) hU₁ η
  have hm := norm_mq_le (show 0 < q by omega)
  have hdec : SP L₁ U₁ α * SP L₂ U₂ α - mq q ^ 2 * (TI L₁ U₁ η * TI L₂ U₂ η) =
      (SP L₁ U₁ α - mq q * TI L₁ U₁ η) * SP L₂ U₂ α +
        (mq q * TI L₁ U₁ η) * (SP L₂ U₂ α - mq q * TI L₂ U₂ η) := by ring
  rw [hdec]
  set E := 12 * Km * Real.sqrt Q * Real.sqrt N * Real.log N ^ 2 with hEdef
  have hE0 : 0 ≤ E := by
    rw [hEdef]; have := Real.sqrt_nonneg Q; have := Real.sqrt_nonneg N; positivity
  have hmT : ‖mq q * TI L₁ U₁ η‖ ≤ N := by
    rw [norm_mul]; calc ‖mq q‖ * ‖TI L₁ U₁ η‖ ≤ 1 * N := by gcongr
      _ = N := one_mul _
  calc _ ≤ ‖(SP L₁ U₁ α - mq q * TI L₁ U₁ η) * SP L₂ U₂ α‖ +
        ‖(mq q * TI L₁ U₁ η) * (SP L₂ U₂ α - mq q * TI L₂ U₂ η)‖ := norm_add_le _ _
    _ ≤ E * (N * Real.log N) + N * E := by
        rw [norm_mul, norm_mul]; gcongr
    _ = 12 * Km * Real.sqrt Q * Real.sqrt N * (Real.log N ^ 2 * (N * (Real.log N + 1))) := by
        rw [hEdef]; ring

/-- **Major-arc integral under GRH.** Summed over the arcs `|α - a/q| ≤ Q/(qN)` with `q ≤ Q`,
`a < q` coprime to `q`, replacing two segment prime sums by their models
`μ(q)/φ(q) · ∑ e(n(α - a/q))` against any weight `Φ` with `‖Φ‖ ≤ B` costs at most
`24 Km B Q^{5/2} √N log² N (log N + 1)`. -/
theorem major_arc_integral (hGRH : GRHH) {N Q : ℕ} (hN : 16 ≤ N) (hQN : Q ≤ N)
    {L₁ U₁ L₂ U₂ : ℕ} (h₁ : L₁ ≤ U₁) (hU₁ : U₁ ≤ N) (h₂ : L₂ ≤ U₂) (hU₂ : U₂ ≤ N)
    (Φ : ℝ → ℂ) {B : ℝ} (hB : ∀ α, ‖Φ α‖ ≤ B) :
    ‖∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ α in ((a : ℝ) / q - rad N Q q)..((a : ℝ) / q + rad N Q q),
          (SP L₁ U₁ α * SP L₂ U₂ α -
            mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q))) * Φ α‖ ≤
      24 * Km * B * ((Q : ℝ) ^ 2 * Real.sqrt Q) * Real.sqrt N *
        (Real.log N ^ 2 * (Real.log N + 1)) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hKm := one_le_Km
  have hL := two_le_log hN
  set C := 12 * Km * Real.sqrt Q * Real.sqrt N * (Real.log N ^ 2 * (N * (Real.log N + 1)))
    with hC
  have hC0 : 0 ≤ C := by
    rw [hC]; have := Real.sqrt_nonneg Q; have := Real.sqrt_nonneg N
    have : 0 ≤ Km := by linarith
    positivity
  have harc : ∀ q ∈ Icc 1 Q, ∀ a ∈ (range q).filter (fun a => a.Coprime q),
      ‖∫ α in ((a : ℝ) / q - rad N Q q)..((a : ℝ) / q + rad N Q q),
          (SP L₁ U₁ α * SP L₂ U₂ α -
            mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q))) * Φ α‖ ≤
        C * B * (2 * rad N Q q) := by
    intro q hq a ha
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    have hac := (mem_filter.mp ha).2
    have hr0 := rad_nonneg N Q q
    calc _ ≤ C * B * |((a : ℝ) / q + rad N Q q) - ((a : ℝ) / q - rad N Q q)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun α hα => by
            rw [Set.uIoc_of_le (by linarith)] at hα
            have habs : |α - a / q| ≤ rad N Q q :=
              abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩
            rw [norm_mul]
            exact mul_le_mul (arc_point hGRH hN hQN h₁ hU₁ h₂ hU₂ hq1 hqQ hac habs) (hB α)
              (norm_nonneg _) hC0
      _ = C * B * (2 * rad N Q q) := by
          rw [show ((a : ℝ) / q + rad N Q q) - ((a : ℝ) / q - rad N Q q) = 2 * rad N Q q by ring,
            abs_of_nonneg (by linarith)]
  calc _ ≤ ∑ q ∈ Icc 1 Q, ‖∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ α in ((a : ℝ) / q - rad N Q q)..((a : ℝ) / q + rad N Q q),
          (SP L₁ U₁ α * SP L₂ U₂ α -
            mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q))) * Φ α‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ _a ∈ (range q).filter (fun a => a.Coprime q),
          C * B * (2 * rad N Q q) :=
        sum_le_sum fun q hq => (norm_sum_le _ _).trans (sum_le_sum fun a ha => harc q hq a ha)
    _ ≤ ∑ _q ∈ Icc 1 Q, C * B * (2 * Q / N) := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hq1, _⟩ := mem_Icc.mp hq
        have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
        rw [sum_const, nsmul_eq_mul]
        have hcard : ((((range q).filter (fun a => a.Coprime q)).card : ℕ) : ℝ) ≤ q := by
          exact_mod_cast (card_filter_le _ _).trans (card_range q).le
        have hr : (q : ℝ) * (2 * rad N Q q) = 2 * Q / N := by
          unfold rad; field_simp
        have hCB : 0 ≤ C * B * (2 * rad N Q q) := by
          have := rad_nonneg N Q q; positivity
        calc _ ≤ (q : ℝ) * (C * B * (2 * rad N Q q)) := by gcongr
          _ = C * B * (2 * Q / N) := by rw [← hr]; ring
    _ = Q * (C * B * (2 * Q / N)) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ = 24 * Km * B * ((Q : ℝ) ^ 2 * Real.sqrt Q) * Real.sqrt N *
          (Real.log N ^ 2 * (Real.log N + 1)) := by
        rw [hC]; field_simp; ring

end MajorArcGRH

namespace MajorArcGRH

/-- Number of pairs `(n₁, n₂) ∈ [L₁, U₁) × [L₂, U₂)` with `n₁ + n₂ = m`. -/
noncomputable def rho (L₁ U₁ L₂ U₂ : ℕ) (m : ℤ) : ℕ :=
  ((Ico L₁ U₁ ×ˢ Ico L₂ U₂).filter (fun p : ℕ × ℕ => ((p.1 + p.2 : ℕ) : ℤ) = m)).card

lemma continuous_ex_neg (m : ℤ) : Continuous fun α : ℝ => ex (-((m : ℝ) * α)) :=
  continuous_ex.comp (continuous_const.mul continuous_id).neg

lemma ex_neg_mul_add (m : ℤ) (x y : ℝ) :
    ex (-((m : ℝ) * (x + y))) = ex (-((m : ℝ) * x)) * ex (-((m : ℝ) * y)) := by
  rw [← ex_add]; congr 1; ring

/-- Shifting an arc to the origin: the model integral is `(μ(q)/φ(q))² e(-m a/q) J`. -/
lemma arc_model_shift (q a : ℕ) (r : ℝ) (m : ℤ) (L₁ U₁ L₂ U₂ : ℕ) :
    ∫ α in ((a : ℝ) / q - r)..((a : ℝ) / q + r),
        mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q)) * ex (-((m : ℝ) * α)) =
      mq q ^ 2 * ex (-((m : ℝ) * ((a : ℝ) / q))) *
        ∫ η in (-r)..r, TI L₁ U₁ η * TI L₂ U₂ η * ex (-((m : ℝ) * η)) := by
  have h := intervalIntegral.integral_comp_add_left
    (fun α => mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q)) * ex (-((m : ℝ) * α)))
    ((a : ℝ) / q) (a := -r) (b := r)
  rw [← sub_eq_add_neg] at h
  beta_reduce at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  congr 1; ext η
  rw [show (a : ℝ) / q + η - a / q = η by ring, ex_neg_mul_add]; ring

/-- Splitting one arc integral into the error against the model and the shifted model. -/
lemma piece_split_gen (F₁ F₂ : ℝ → ℂ) (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    (q a : ℕ) (r : ℝ) (m : ℤ) (L₁ U₁ L₂ U₂ : ℕ) :
    (∫ α in ((a : ℝ) / q - r)..((a : ℝ) / q + r), F₁ α * F₂ α * ex (-((m : ℝ) * α))) =
      (∫ α in ((a : ℝ) / q - r)..((a : ℝ) / q + r),
          (F₁ α * F₂ α -
            mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q))) * ex (-((m : ℝ) * α))) +
        mq q ^ 2 * ex (-((m : ℝ) * ((a : ℝ) / q))) *
          ∫ η in (-r)..r, TI L₁ U₁ η * TI L₂ U₂ η * ex (-((m : ℝ) * η)) := by
  have hT : ∀ L U : ℕ, Continuous fun α : ℝ => TI L U (α - a / q) :=
    fun L U => (continuous_TI L U).comp (continuous_id.sub continuous_const)
  have hM : Continuous fun α : ℝ =>
      mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q)) * ex (-((m : ℝ) * α)) :=
    (continuous_const.mul ((hT L₁ U₁).mul (hT L₂ U₂))).mul (continuous_ex_neg m)
  have hD : Continuous fun α : ℝ =>
      (F₁ α * F₂ α - mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q))) *
        ex (-((m : ℝ) * α)) :=
    (((hF₁.mul hF₂).sub
      (continuous_const.mul ((hT L₁ U₁).mul (hT L₂ U₂))))).mul (continuous_ex_neg m)
  rw [← arc_model_shift, ← intervalIntegral.integral_add (hD.intervalIntegrable _ _)
    (hM.intervalIntegrable _ _)]
  congr 1; ext α; ring

/-- Orthogonality on `[-1/2, 1/2]`. -/
lemma integral_ex_int (k : ℤ) :
    ∫ η in (-(1 / 2 : ℝ))..(1 / 2), ex ((k : ℝ) * η) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [ex]; norm_num
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hc : ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hk'
    have hfun : (fun η : ℝ => ex ((k : ℝ) * η)) =
        fun η : ℝ => Complex.exp ((((2 * Real.pi * k : ℝ) : ℂ) * Complex.I) * η) := by
      ext η; unfold ex; congr 1; push_cast; ring
    rw [hfun, integral_exp_mul_complex hc]
    have e1 : Complex.exp ((((2 * Real.pi * k : ℝ) : ℂ) * Complex.I) * ((1 / 2 : ℝ) : ℂ)) =
        ex ((k : ℝ) / 2) := by unfold ex; congr 1; push_cast; ring
    have e2 : Complex.exp ((((2 * Real.pi * k : ℝ) : ℂ) * Complex.I) * ((-(1 / 2) : ℝ) : ℂ)) =
        ex (-(k : ℝ) / 2) := by unfold ex; congr 1; push_cast; ring
    rw [e1, e2]
    have e3 : ex ((k : ℝ) / 2) = ex (-(k : ℝ) / 2) := by
      rw [← ex_add_int (-(k : ℝ) / 2) k]; congr 1; ring
    rw [e3, sub_self, zero_div]

lemma TI_mul_expand (L₁ U₁ L₂ U₂ : ℕ) (m : ℤ) (η : ℝ) :
    TI L₁ U₁ η * TI L₂ U₂ η * ex (-((m : ℝ) * η)) =
      ∑ n₁ ∈ Ico L₁ U₁, ∑ n₂ ∈ Ico L₂ U₂, ex ((((n₁ + n₂ : ℕ) : ℤ) - m : ℤ) * η) := by
  unfold TI
  rw [sum_mul_sum, sum_mul]
  refine sum_congr rfl fun n₁ _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun n₂ _ => ?_
  rw [← ex_add, ← ex_add]; congr 1; push_cast; ring

/-- The complete singular integral counts representations: `∫_{-1/2}^{1/2} T₁ T₂ e(-mη) = ρ(m)`. -/
lemma integral_full (L₁ U₁ L₂ U₂ : ℕ) (m : ℤ) :
    ∫ η in (-(1 / 2 : ℝ))..(1 / 2), TI L₁ U₁ η * TI L₂ U₂ η * ex (-((m : ℝ) * η)) =
      rho L₁ U₁ L₂ U₂ m := by
  simp_rw [TI_mul_expand]
  have hc : ∀ k : ℤ, Continuous fun η : ℝ => ex ((k : ℝ) * η) :=
    fun k => continuous_ex.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_finsetSum fun n₁ _ =>
    (continuous_finsetSum _ fun n₂ _ => hc _).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_finsetSum fun n₂ _ => (hc _).intervalIntegrable _ _,
    integral_ex_int, sub_eq_zero]
  rw [← Finset.sum_product' (f := fun n₁ n₂ => if (((n₁ + n₂ : ℕ) : ℤ) = m) then (1 : ℂ) else 0),
    Finset.sum_boole]
  rfl

lemma norm_ex_sub_one_ge {η : ℝ} (hη : |η| ≤ 1 / 2) : 4 * |η| ≤ ‖ex η - 1‖ := by
  have h : ex η = Complex.exp (Complex.I * ((2 * Real.pi * η : ℝ) : ℂ)) := by
    unfold ex; rw [mul_comm]
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two, show 2 * Real.pi * η / 2 = Real.pi * η by ring]
  have hx0 : 0 ≤ Real.pi * |η| := by positivity
  have hx1 : Real.pi * |η| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hj := Real.mul_le_sin hx0 hx1
  have hj' : 2 * |η| ≤ Real.sin (Real.pi * |η|) := by
    have : 2 / Real.pi * (Real.pi * |η|) = 2 * |η| := by field_simp
    linarith
  have hs : Real.sin (Real.pi * |η|) ≤ |Real.sin (Real.pi * η)| := by
    rcases le_total 0 η with h0 | h0
    · rw [abs_of_nonneg h0]; exact le_abs_self _
    · rw [abs_of_nonpos h0, show Real.pi * -η = -(Real.pi * η) by ring, Real.sin_neg]
      exact neg_le_abs _
  linarith

/-- `‖∑_{L ≤ n < U} e(nη)‖ ≤ 1/(2|η|)` for `0 < |η| ≤ 1/2`. -/
lemma norm_TI_le_inv {L U : ℕ} {η : ℝ} (h0 : η ≠ 0) (hη : |η| ≤ 1 / 2) :
    ‖TI L U η‖ ≤ 1 / (2 * |η|) := by
  have hpos : 0 < |η| := abs_pos.mpr h0
  have hge := norm_ex_sub_one_ge hη
  have hne : ex η ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hge; linarith
  have hT : TI L U η = ex (L * η) * ∑ k ∈ range (U - L), ex η ^ k := by
    unfold TI
    rw [Finset.sum_Ico_eq_sum_range, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← ex_nat_mul, ← ex_add]; congr 1; push_cast; ring
  rw [hT, geom_sum_eq hne, norm_mul, norm_ex, one_mul, norm_div]
  have hnum : ‖ex η ^ (U - L) - 1‖ ≤ 2 := by
    calc _ ≤ ‖ex η ^ (U - L)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_ex, one_pow, norm_one]; norm_num
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

lemma norm_F_le {L₁ U₁ L₂ U₂ : ℕ} (m : ℤ) {η : ℝ} (h0 : η ≠ 0) (hη : |η| ≤ 1 / 2) :
    ‖TI L₁ U₁ η * TI L₂ U₂ η * ex (-((m : ℝ) * η))‖ ≤ (1 / 4 : ℝ) * (η ^ 2)⁻¹ := by
  rw [norm_mul, norm_mul, norm_ex, mul_one]
  have h1 := norm_TI_le_inv (L := L₁) (U := U₁) h0 hη
  have h2 := norm_TI_le_inv (L := L₂) (U := U₂) h0 hη
  have hpos : 0 < |η| := abs_pos.mpr h0
  calc _ ≤ (1 / (2 * |η|)) * (1 / (2 * |η|)) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (1 / 4 : ℝ) * (η ^ 2)⁻¹ := by rw [← sq_abs η]; field_simp; ring

lemma intervalIntegrable_inv_sq {a b : ℝ} (h : ∀ x ∈ Set.uIcc a b, x ≠ 0) :
    IntervalIntegrable (fun x : ℝ => (1 / 4 : ℝ) * (x ^ 2)⁻¹) volume a b :=
  ContinuousOn.intervalIntegrable
    (continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun x hx => pow_ne_zero 2 (h x hx)))

lemma integral_inv_sq' {a b : ℝ} (h : ∀ x ∈ Set.uIcc a b, x ≠ 0) :
    ∫ x in a..b, (1 / 4 : ℝ) * (x ^ 2)⁻¹ = (1 / 4) * (a⁻¹ - b⁻¹) := by
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => -(1 / 4 : ℝ) * y⁻¹) ((1 / 4 : ℝ) * (x ^ 2)⁻¹) x := by
    intro x hx
    have := (hasDerivAt_inv (h x hx)).const_mul (-(1 / 4 : ℝ))
    convert this using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_inv_sq h)]; ring

/-- **Singular integral.** For `0 < r ≤ 1/2`, the truncated integral
`∫_{-r}^{r} T₁(η) T₂(η) e(-mη) dη` differs from the representation count `ρ(m)` by at most
`1/(2r)`. -/
theorem singular_integral (L₁ U₁ L₂ U₂ : ℕ) (m : ℤ) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) :
    ‖(∫ η in (-r)..r, TI L₁ U₁ η * TI L₂ U₂ η * ex (-((m : ℝ) * η))) - rho L₁ U₁ L₂ U₂ m‖ ≤
      1 / (2 * r) := by
  have hfull := integral_full L₁ U₁ L₂ U₂ m
  have hFc : Continuous fun η : ℝ => TI L₁ U₁ η * TI L₂ U₂ η * ex (-((m : ℝ) * η)) :=
    ((continuous_TI _ _).mul (continuous_TI _ _)).mul (continuous_ex_neg m)
  have hsplit : (∫ η in (-(1 / 2 : ℝ))..(1 / 2), TI L₁ U₁ η * TI L₂ U₂ η * ex (-((m : ℝ) * η))) =
      (∫ η in (-(1 / 2 : ℝ))..(-r), TI L₁ U₁ η * TI L₂ U₂ η * ex (-((m : ℝ) * η))) +
        (∫ η in (-r)..r, TI L₁ U₁ η * TI L₂ U₂ η * ex (-((m : ℝ) * η))) +
        ∫ η in r..(1 / 2), TI L₁ U₁ η * TI L₂ U₂ η * ex (-((m : ℝ) * η)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable _ _)
        (hFc.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable _ _)
        (hFc.intervalIntegrable _ _)]
  have hJ : (∫ η in (-r)..r, TI L₁ U₁ η * TI L₂ U₂ η * ex (-((m : ℝ) * η))) -
      (rho L₁ U₁ L₂ U₂ m : ℂ) =
      -((∫ η in (-(1 / 2 : ℝ))..(-r), TI L₁ U₁ η * TI L₂ U₂ η * ex (-((m : ℝ) * η))) +
        ∫ η in r..(1 / 2), TI L₁ U₁ η * TI L₂ U₂ η * ex (-((m : ℝ) * η))) := by
    rw [← hfull, hsplit]; ring
  rw [hJ, norm_neg]
  have ht1 : ‖∫ η in r..(1 / 2), TI L₁ U₁ η * TI L₂ U₂ η * ex (-((m : ℝ) * η))‖ ≤
      1 / (4 * r) - 1 / 2 := by
    have hne : ∀ x ∈ Set.uIcc r (1 / 2), x ≠ 0 := by
      intro x hx; rw [Set.uIcc_of_le hr2] at hx; exact (lt_of_lt_of_le hr hx.1).ne'
    calc _ ≤ ∫ η in r..(1 / 2), (1 / 4 : ℝ) * (η ^ 2)⁻¹ :=
          intervalIntegral.norm_integral_le_of_norm_le hr2 (Filter.Eventually.of_forall
            fun η hη => norm_F_le m (lt_of_lt_of_le hr hη.1.le).ne' (by
              rw [abs_of_pos (lt_of_lt_of_le hr hη.1.le)]; exact hη.2))
            (intervalIntegrable_inv_sq hne)
      _ = 1 / (4 * r) - 1 / 2 := by rw [integral_inv_sq' hne]; field_simp; ring
  have ht2 : ‖∫ η in (-(1 / 2 : ℝ))..(-r), TI L₁ U₁ η * TI L₂ U₂ η * ex (-((m : ℝ) * η))‖ ≤
      1 / (4 * r) - 1 / 2 := by
    have hab : -(1 / 2 : ℝ) ≤ -r := by linarith
    have hne : ∀ x ∈ Set.uIcc (-(1 / 2 : ℝ)) (-r), x ≠ 0 := by
      intro x hx; rw [Set.uIcc_of_le hab] at hx; linarith [hx.2]
    calc _ ≤ ∫ η in (-(1 / 2 : ℝ))..(-r), (1 / 4 : ℝ) * (η ^ 2)⁻¹ :=
          intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall
            fun η hη => norm_F_le m (by linarith [hη.2]) (by
              rw [abs_of_neg (by linarith [hη.2])]; linarith [hη.1]))
            (intervalIntegrable_inv_sq hne)
      _ = 1 / (4 * r) - 1 / 2 := by rw [integral_inv_sq' hne]; field_simp; ring
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (1 / (4 * r) - 1 / 2) + (1 / (4 * r) - 1 / 2) := add_le_add ht2 ht1
    _ ≤ 1 / (2 * r) := by
        have : 1 / (4 * r) + 1 / (4 * r) = 1 / (2 * r) := by field_simp; ring
        linarith

lemma alg_sum (s : Finset ℕ) (A ρ : ℂ) (x J : ℕ → ℂ) :
    (A + ∑ q ∈ s, x q * J q) - ρ * ∑ q ∈ s, x q = A + ∑ q ∈ s, x q * (J q - ρ) := by
  rw [mul_sum]
  simp_rw [mul_sub]
  rw [sum_sub_distrib]
  have : ∑ q ∈ s, ρ * x q = ∑ q ∈ s, x q * ρ := sum_congr rfl fun q _ => mul_comm _ _
  rw [this]; ring

/-- From an arc-error bound `E` to the binary main term, for any continuous sums `F₁`, `F₂`. -/
theorem binary_of {N Q : ℕ} (hN0 : 0 < N) (hQ : 1 ≤ Q) (h2QN : 2 * Q ≤ N)
    (F₁ F₂ : ℝ → ℂ) (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) (L₁ U₁ L₂ U₂ : ℕ) (m : ℤ)
    {E : ℝ} (hA : ‖∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ α in ((a : ℝ) / q - rad N Q q)..((a : ℝ) / q + rad N Q q),
          (F₁ α * F₂ α -
            mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q))) *
              ex (-((m : ℝ) * α))‖ ≤ E) :
    ‖(∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ α in ((a : ℝ) / q - rad N Q q)..((a : ℝ) / q + rad N Q q),
          F₁ α * F₂ α * ex (-((m : ℝ) * α))) -
      (rho L₁ U₁ L₂ U₂ m : ℂ) * ∑ q ∈ Icc 1 Q, mq q ^ 2 * cq q m‖ ≤
      E + ∑ q ∈ Icc 1 Q, ‖mq q ^ 2 * cq q m‖ * ((q : ℝ) * N / (2 * Q)) := by
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  simp_rw [piece_split_gen F₁ F₂ hF₁ hF₂ _ _ _ m L₁ U₁ L₂ U₂, sum_add_distrib]
  have hinner : ∀ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      mq q ^ 2 * ex (-((m : ℝ) * ((a : ℝ) / q))) *
        (∫ η in (-rad N Q q)..(rad N Q q), TI L₁ U₁ η * TI L₂ U₂ η * ex (-((m : ℝ) * η))) =
      mq q ^ 2 * cq q m *
        ∫ η in (-rad N Q q)..(rad N Q q), TI L₁ U₁ η * TI L₂ U₂ η * ex (-((m : ℝ) * η)) := by
    intro q _
    unfold cq
    rw [← sum_mul, ← mul_sum]
  rw [sum_congr rfl hinner, alg_sum]
  refine (norm_add_le _ _).trans (add_le_add hA ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
  obtain ⟨hq1, _⟩ := mem_Icc.mp hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hr0 : 0 < rad N Q q := by unfold rad; positivity
  have hr2 : rad N Q q ≤ 1 / 2 := by
    unfold rad
    have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have h2' : 2 * (Q : ℝ) ≤ N := by exact_mod_cast h2QN
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((singular_integral L₁ U₁ L₂ U₂ m hr0 hr2).trans
    (le_of_eq ?_)) (norm_nonneg _)
  unfold rad; field_simp

/-- **Binary major arcs under GRH.** For `16 ≤ N`, `1 ≤ Q`, `2Q ≤ N`, segments inside `[0, N)`
and any integer `m`, the major-arc integral of `S₁(α) S₂(α) e(-mα)` equals
`ρ(m) · ∑_{q ≤ Q} (μ(q)/φ(q))² c_q(m)` up to
`24 Km Q^{5/2} √N log² N (log N + 1) + ∑_{q ≤ Q} ‖(μ(q)/φ(q))² c_q(m)‖ · qN/(2Q)`. -/
theorem major_arc_binary (hGRH : GRHH) {N Q : ℕ} (hN : 16 ≤ N) (hQ : 1 ≤ Q) (h2QN : 2 * Q ≤ N)
    {L₁ U₁ L₂ U₂ : ℕ} (h₁ : L₁ ≤ U₁) (hU₁ : U₁ ≤ N) (h₂ : L₂ ≤ U₂) (hU₂ : U₂ ≤ N) (m : ℤ) :
    ‖(∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ α in ((a : ℝ) / q - rad N Q q)..((a : ℝ) / q + rad N Q q),
          SP L₁ U₁ α * SP L₂ U₂ α * ex (-((m : ℝ) * α))) -
      (rho L₁ U₁ L₂ U₂ m : ℂ) * ∑ q ∈ Icc 1 Q, mq q ^ 2 * cq q m‖ ≤
      24 * Km * ((Q : ℝ) ^ 2 * Real.sqrt Q) * Real.sqrt N * (Real.log N ^ 2 * (Real.log N + 1)) +
        ∑ q ∈ Icc 1 Q, ‖mq q ^ 2 * cq q m‖ * ((q : ℝ) * N / (2 * Q)) := by
  have hA := major_arc_integral hGRH (Q := Q) hN (by omega) h₁ hU₁ h₂ hU₂ (fun α => ex (-((m : ℝ) * α)))
    (B := 1) (fun α => (norm_ex _).le)
  beta_reduce at hA
  rw [mul_one] at hA
  exact binary_of (by omega) hQ h2QN (SP L₁ U₁) (SP L₂ U₂) (continuous_SP _ _)
    (continuous_SP _ _) L₁ U₁ L₂ U₂ m hA

end MajorArcGRH

namespace MajorArcGRH

/-- Prime-only sum over `[L, U)`: `∑_{L ≤ n < U} θ(n) e(nα)` with `θ(n) = log n` for primes
and `0` otherwise. -/
noncomputable def SPp (L U : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Ico L U, ((if n.Prime then Real.log n else 0 : ℝ) : ℂ) * ex (n * α)

lemma continuous_SPp (L U : ℕ) : Continuous (SPp L U) := by
  unfold SPp
  exact continuous_finsetSum _ fun n _ =>
    continuous_const.mul (continuous_ex.comp (continuous_const.mul continuous_id))

/-- Dropping prime powers: `‖S - S_prime‖ ≤ 2 √N log N`. -/
lemma norm_SP_sub_SPp {L U N : ℕ} (hU : U ≤ N) (α : ℝ) :
    ‖SP L U α - SPp L U α‖ ≤ 2 * Real.sqrt N * Real.log N := by
  unfold SP SPp
  rw [← sum_sub_distrib]
  have hterm : ∀ n ∈ Ico L U, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex (n * α) -
      ((if n.Prime then Real.log n else 0 : ℝ) : ℂ) * ex (n * α)‖ ≤
      if ¬ n.Prime then ArithmeticFunction.vonMangoldt n else 0 := by
    intro n _
    by_cases hp : n.Prime
    · rw [if_pos hp, if_neg (not_not.mpr hp), ArithmeticFunction.vonMangoldt_apply_prime hp,
        sub_self, norm_zero]
    · rw [if_neg hp, if_pos hp, Complex.ofReal_zero, zero_mul, sub_zero]
      exact TwistedGRHResidue.norm_term_le n α
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ fun n hn =>
    mem_range.mpr ((mem_Ico.mp hn).2.trans_le hU))
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans ?_
  exact TwistedGRHResidue.nonprime_sum_le N

/-- Bounding a sum of arc integrals by a pointwise bound on the arcs. -/
lemma arc_sum_bound {N Q : ℕ} (hN0 : 0 < N) (f : ℕ → ℕ → ℝ → ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hf : ∀ q ∈ Icc 1 Q, ∀ a ∈ (range q).filter (fun a => a.Coprime q), ∀ α : ℝ,
      |α - a / q| ≤ rad N Q q → ‖f q a α‖ ≤ C) :
    ‖∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ α in ((a : ℝ) / q - rad N Q q)..((a : ℝ) / q + rad N Q q), f q a α‖ ≤
      C * (2 * (Q : ℝ) ^ 2 / N) := by
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have harc : ∀ q ∈ Icc 1 Q, ∀ a ∈ (range q).filter (fun a => a.Coprime q),
      ‖∫ α in ((a : ℝ) / q - rad N Q q)..((a : ℝ) / q + rad N Q q), f q a α‖ ≤
        C * (2 * rad N Q q) := by
    intro q hq a ha
    have hr0 := rad_nonneg N Q q
    calc _ ≤ C * |((a : ℝ) / q + rad N Q q) - ((a : ℝ) / q - rad N Q q)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun α hα => by
            rw [Set.uIoc_of_le (by linarith)] at hα
            exact hf q hq a ha α (abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩)
      _ = C * (2 * rad N Q q) := by
          rw [show ((a : ℝ) / q + rad N Q q) - ((a : ℝ) / q - rad N Q q) = 2 * rad N Q q by ring,
            abs_of_nonneg (by linarith)]
  calc _ ≤ ∑ q ∈ Icc 1 Q, ‖∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ α in ((a : ℝ) / q - rad N Q q)..((a : ℝ) / q + rad N Q q), f q a α‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ _a ∈ (range q).filter (fun a => a.Coprime q),
          C * (2 * rad N Q q) :=
        sum_le_sum fun q hq => (norm_sum_le _ _).trans (sum_le_sum fun a ha => harc q hq a ha)
    _ ≤ ∑ _q ∈ Icc 1 Q, C * (2 * Q / N) := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hq1, _⟩ := mem_Icc.mp hq
        have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
        rw [sum_const, nsmul_eq_mul]
        have hcard : ((((range q).filter (fun a => a.Coprime q)).card : ℕ) : ℝ) ≤ q := by
          exact_mod_cast (card_filter_le _ _).trans (card_range q).le
        have hr : (q : ℝ) * (2 * rad N Q q) = 2 * Q / N := by
          unfold rad; field_simp
        have hCB : 0 ≤ C * (2 * rad N Q q) := by
          have := rad_nonneg N Q q; positivity
        calc _ ≤ (q : ℝ) * (C * (2 * rad N Q q)) := by gcongr
          _ = C * (2 * Q / N) := by rw [← hr]; ring
    _ = Q * (C * (2 * Q / N)) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ = C * (2 * (Q : ℝ) ^ 2 / N) := by ring

/-- Pointwise arc bound for prime-only sums. -/
theorem arc_point_prime (hGRH : GRHH) {N Q : ℕ} (hN : 16 ≤ N) (hQN : Q ≤ N)
    {L₁ U₁ L₂ U₂ : ℕ} (h₁ : L₁ ≤ U₁) (hU₁ : U₁ ≤ N) (h₂ : L₂ ≤ U₂) (hU₂ : U₂ ≤ N)
    {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) {a : ℕ} (ha : a.Coprime q) {α : ℝ}
    (hα : |α - a / q| ≤ rad N Q q) :
    ‖SPp L₁ U₁ α * SPp L₂ U₂ α - mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q))‖ ≤
      12 * (Km + 1) * Real.sqrt Q * Real.sqrt N * (Real.log N ^ 2 * (N * (Real.log N + 1))) := by
  have hA := arc_point hGRH hN hQN h₁ hU₁ h₂ hU₂ hq hqQ ha hα
  have hL := two_le_log hN
  have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hsN := four_le_sqrt hN
  have hsQ : 1 ≤ Real.sqrt Q := by
    have : (1 : ℝ) ≤ Q := by exact_mod_cast (hq.trans hqQ)
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt this
  have hww : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
  have hd1 := norm_SP_sub_SPp (L := L₁) hU₁ α
  have hd2 := norm_SP_sub_SPp (L := L₂) hU₂ α
  have hS1 := norm_SP_le (L := L₁) hU₁ α
  have hS2 := norm_SP_le (L := L₂) hU₂ α
  set D := 2 * Real.sqrt N * Real.log N with hD
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hDle : D ≤ N * Real.log N := by
    rw [hD]; nlinarith
  have hP1 : ‖SPp L₁ U₁ α‖ ≤ 2 * (N * Real.log N) := by
    have : ‖SPp L₁ U₁ α‖ ≤ ‖SP L₁ U₁ α‖ + ‖SP L₁ U₁ α - SPp L₁ U₁ α‖ := by
      have := norm_sub_le (SP L₁ U₁ α) (SP L₁ U₁ α - SPp L₁ U₁ α)
      rwa [sub_sub_cancel] at this
    linarith
  have hdiff : ‖SP L₁ U₁ α * SP L₂ U₂ α - SPp L₁ U₁ α * SPp L₂ U₂ α‖ ≤
      6 * (N * Real.sqrt N * Real.log N ^ 2) := by
    have e : SP L₁ U₁ α * SP L₂ U₂ α - SPp L₁ U₁ α * SPp L₂ U₂ α =
        (SP L₁ U₁ α - SPp L₁ U₁ α) * SP L₂ U₂ α + SPp L₁ U₁ α * (SP L₂ U₂ α - SPp L₂ U₂ α) := by
      ring
    rw [e]
    calc _ ≤ ‖(SP L₁ U₁ α - SPp L₁ U₁ α) * SP L₂ U₂ α‖ +
          ‖SPp L₁ U₁ α * (SP L₂ U₂ α - SPp L₂ U₂ α)‖ := norm_add_le _ _
      _ ≤ D * (N * Real.log N) + 2 * (N * Real.log N) * D := by
          rw [norm_mul, norm_mul]; gcongr
      _ = 6 * (N * Real.sqrt N * Real.log N ^ 2) := by rw [hD]; ring
  have hsplit : SPp L₁ U₁ α * SPp L₂ U₂ α -
      mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q)) =
      (SP L₁ U₁ α * SP L₂ U₂ α - mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q))) -
        (SP L₁ U₁ α * SP L₂ U₂ α - SPp L₁ U₁ α * SPp L₂ U₂ α) := by ring
  rw [hsplit]
  have hextra : 6 * (N * Real.sqrt N * Real.log N ^ 2) ≤
      12 * Real.sqrt Q * Real.sqrt N * (Real.log N ^ 2 * (N * (Real.log N + 1))) := by
    have h0 : 0 ≤ N * Real.sqrt N * Real.log N ^ 2 := by positivity
    have : N * Real.sqrt N * Real.log N ^ 2 ≤
        Real.sqrt Q * Real.sqrt N * (Real.log N ^ 2 * (N * (Real.log N + 1))) := by
      have e2 : Real.sqrt Q * Real.sqrt N * (Real.log N ^ 2 * (N * (Real.log N + 1))) =
          (Real.sqrt Q * (Real.log N + 1)) * (N * Real.sqrt N * Real.log N ^ 2) := by ring
      rw [e2]
      have : 1 ≤ Real.sqrt Q * (Real.log N + 1) := by nlinarith
      nlinarith
    linarith
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ 12 * Km * Real.sqrt Q * Real.sqrt N * (Real.log N ^ 2 * (N * (Real.log N + 1))) +
        6 * (N * Real.sqrt N * Real.log N ^ 2) := add_le_add hA hdiff
    _ ≤ _ := by nlinarith

/-- **Major-arc integral for prime-only sums** (`θ` weights, as in most desk statements). -/
theorem major_arc_integral_prime (hGRH : GRHH) {N Q : ℕ} (hN : 16 ≤ N) (hQN : Q ≤ N)
    {L₁ U₁ L₂ U₂ : ℕ} (h₁ : L₁ ≤ U₁) (hU₁ : U₁ ≤ N) (h₂ : L₂ ≤ U₂) (hU₂ : U₂ ≤ N)
    (Φ : ℝ → ℂ) {B : ℝ} (hB : ∀ α, ‖Φ α‖ ≤ B) :
    ‖∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ α in ((a : ℝ) / q - rad N Q q)..((a : ℝ) / q + rad N Q q),
          (SPp L₁ U₁ α * SPp L₂ U₂ α -
            mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q))) * Φ α‖ ≤
      24 * (Km + 1) * B * ((Q : ℝ) ^ 2 * Real.sqrt Q) * Real.sqrt N *
        (Real.log N ^ 2 * (Real.log N + 1)) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hN0 : 0 < N := by omega
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hKm := one_le_Km
  have hL := two_le_log hN
  set C := 12 * (Km + 1) * Real.sqrt Q * Real.sqrt N * (Real.log N ^ 2 * (N * (Real.log N + 1)))
    with hC
  have hC0 : 0 ≤ C := by
    rw [hC]; have := Real.sqrt_nonneg Q; have := Real.sqrt_nonneg N
    have : 0 ≤ Km + 1 := by linarith
    positivity
  refine (arc_sum_bound hN0 (fun q a α => (SPp L₁ U₁ α * SPp L₂ U₂ α -
      mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q))) * Φ α)
    (C := C * B) (by positivity) fun q hq a ha α hα => ?_).trans (le_of_eq ?_)
  · obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    rw [norm_mul]
    exact mul_le_mul (arc_point_prime hGRH hN hQN h₁ hU₁ h₂ hU₂ hq1 hqQ (mem_filter.mp ha).2 hα)
      (hB α) (norm_nonneg _) hC0
  · rw [hC]; field_simp; ring

/-- **Binary major arcs for prime-only sums under GRH.** -/
theorem major_arc_binary_prime (hGRH : GRHH) {N Q : ℕ} (hN : 16 ≤ N) (hQ : 1 ≤ Q)
    (h2QN : 2 * Q ≤ N) {L₁ U₁ L₂ U₂ : ℕ} (h₁ : L₁ ≤ U₁) (hU₁ : U₁ ≤ N) (h₂ : L₂ ≤ U₂)
    (hU₂ : U₂ ≤ N) (m : ℤ) :
    ‖(∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ α in ((a : ℝ) / q - rad N Q q)..((a : ℝ) / q + rad N Q q),
          SPp L₁ U₁ α * SPp L₂ U₂ α * ex (-((m : ℝ) * α))) -
      (rho L₁ U₁ L₂ U₂ m : ℂ) * ∑ q ∈ Icc 1 Q, mq q ^ 2 * cq q m‖ ≤
      24 * (Km + 1) * ((Q : ℝ) ^ 2 * Real.sqrt Q) * Real.sqrt N *
          (Real.log N ^ 2 * (Real.log N + 1)) +
        ∑ q ∈ Icc 1 Q, ‖mq q ^ 2 * cq q m‖ * ((q : ℝ) * N / (2 * Q)) := by
  have hA := major_arc_integral_prime hGRH (Q := Q) hN (by omega) h₁ hU₁ h₂ hU₂
    (fun α => ex (-((m : ℝ) * α))) (B := 1) (fun α => (norm_ex _).le)
  beta_reduce at hA
  rw [mul_one] at hA
  exact binary_of (by omega) hQ h2QN (SPp L₁ U₁) (SPp L₂ U₂) (continuous_SPp _ _)
    (continuous_SPp _ _) L₁ U₁ L₂ U₂ m hA

end MajorArcGRH
