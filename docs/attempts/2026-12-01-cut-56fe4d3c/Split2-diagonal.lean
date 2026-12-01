import Mathlib

namespace SplitCut

open MeasureTheory
open scoped BigOperators

noncomputable section

/-- The additive character `E t = exp(2 pi i t)`. -/
def E (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

/-- `Q n = (Nat.log 2 (n+2))^2`. -/
def Q (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2

/-- The frozen minor arcs. -/
def arcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}

/-- The exponential sum `S n u t = sum_{k <= n} u k E (k t)`. -/
def S (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (u k : ℂ) * E ((k : ℝ) * t)

/-- The prime weight `w k = log k` on primes, `0` elsewhere. -/
def w (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0

/-- The low (cubic-cutoff) part of the weight. -/
def low (n k : ℕ) : ℝ := if k ^ 3 ≤ n then w k else 0

/-- The high part of the weight. -/
def high (n k : ℕ) : ℝ := w k - low n k

/-- The frozen minor-arc integral. -/
def Jminor (n : ℕ) (u v : ℕ → ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (arcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n : ℝ) * x)) t

/-- The arithmetic main term for the high part. -/
def Rhigh (n : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
    if a + b = n then high n a * high n b else 0

/-- The integer phase `a + b - n`. -/
def ph (n a b : ℕ) : ℤ := (a : ℤ) + (b : ℤ) - (n : ℤ)

/-! ### S1: measurability of the minor arcs -/

theorem arcs_measurable (n : ℕ) : MeasurableSet (arcs n) := by
  have hset : arcs n = ⋃ q : ℕ, ⋃ a : ℕ,
      {t : ℝ | 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))} := by
    ext t
    simp only [arcs, Set.mem_iUnion, Set.mem_setOf_eq]
  rw [hset]
  refine MeasurableSet.iUnion (fun q => MeasurableSet.iUnion (fun a => ?_))
  by_cases h : 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q
  · have heq : {t : ℝ | 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}
        = Set.Icc ((a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
            ((a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ))) := by
      ext t
      constructor
      · intro ht
        obtain ⟨-, -, -, -, habs⟩ := ht
        obtain ⟨h1, h2⟩ := abs_le.mp habs
        exact ⟨by linarith, by linarith⟩
      · intro ht
        rw [Set.mem_Icc] at ht
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2,
          abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    rw [heq]
    exact measurableSet_Icc
  · have heq : {t : ℝ | 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))} = ∅ := by
      ext t
      constructor
      · intro ht
        exact h ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1⟩
      · intro ht
        exact absurd ht (by simp)
    rw [heq]
    exact MeasurableSet.empty

/-! ### Basic properties of `E`, `S` and single-frequency integrals -/

theorem norm_E (y : ℝ) : ‖E y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * y)

theorem continuous_E : Continuous E := by
  unfold E
  fun_prop

theorem E_add (x y : ℝ) : E x * E y = E (x + y) := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem E_three (n a b : ℕ) (t : ℝ) :
    E ((a : ℝ) * t) * E ((b : ℝ) * t) * E (-(n : ℝ) * t)
      = E (((ph n a b : ℤ) : ℝ) * t) := by
  unfold ph
  rw [E_add, E_add]
  congr 1
  push_cast
  ring

theorem continuous_S (n : ℕ) (u : ℕ → ℝ) : Continuous (S n u) := by
  classical
  unfold S E
  fun_prop

theorem S_add (n : ℕ) (a b : ℕ → ℝ) : S n (a + b) = S n a + S n b := by
  classical
  funext t
  simp [S, Finset.sum_add_distrib, add_mul]

theorem intervalIntegrable_phase (m : ℤ) :
    IntervalIntegrable (fun t : ℝ => E ((m : ℝ) * t)) volume (0 : ℝ) 1 := by
  have hc : Continuous fun t : ℝ => (m : ℝ) * t := by fun_prop
  exact (continuous_E.comp hc).intervalIntegrable 0 1

theorem intervalIntegrable_integrand (n : ℕ) (u v : ℕ → ℝ) :
    IntervalIntegrable (fun t : ℝ => S n u t * S n v t * E (-(n : ℝ) * t))
      volume (0 : ℝ) 1 := by
  have h3 : Continuous fun t : ℝ => E (-(n : ℝ) * t) := by
    apply continuous_E.comp
    fun_prop
  exact (((continuous_S n u).mul (continuous_S n v)).mul h3).intervalIntegrable 0 1

theorem intervalIntegrable_sum_range (n : ℕ) (f : ℕ → ℝ → ℂ)
    (h : ∀ b, IntervalIntegrable (f b) volume (0 : ℝ) 1) :
    IntervalIntegrable (fun t : ℝ => ∑ b ∈ Finset.range (n + 1), f b t) volume (0 : ℝ) 1 := by
  have key : (fun t : ℝ => ∑ b ∈ Finset.range (n + 1), f b t)
      = ∑ b ∈ Finset.range (n + 1), f b := by
    funext t
    simp
  rw [key]
  exact IntervalIntegrable.sum (Finset.range (n + 1)) (fun b _ => h b)

theorem integral_E_int (m : ℤ) :
    (∫ x in (0 : ℝ)..1, E ((m : ℝ) * x)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [E, intervalIntegral.integral_const]
  · have hif : (if m = 0 then (1 : ℂ) else 0) = 0 := by simp [hm]
    rw [hif]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    have hc : ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) ≠ 0 := mul_ne_zero hmc h2
    have hpt : ∀ x : ℝ,
        E ((m : ℝ) * x) = Complex.exp (((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (x : ℂ)) := by
      intro x
      unfold E
      congr 1
      push_cast
      ring
    simp only [hpt]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have h0 : Complex.exp (((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * ((0 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [h1, h0]
    simp

/-! ### S2: the full/arc decomposition of `Jminor` -/

theorem Jminor_eq_full_sub_arc (n : ℕ) (u v : ℕ → ℝ) :
    Jminor n u v =
      (∫ t in (0 : ℝ)..1, S n u t * S n v t * E (-(n : ℝ) * t)) -
      ∫ t in (0 : ℝ)..1, (arcs n).indicator
        (fun x => S n u x * S n v x * E (-(n : ℝ) * x)) t := by
  unfold Jminor
  rw [Set.indicator_compl]
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub]
  · exact intervalIntegrable_integrand n u v
  · exact ⟨(intervalIntegrable_integrand n u v).1.indicator (arcs_measurable n),
      (intervalIntegrable_integrand n u v).2.indicator (arcs_measurable n)⟩

/-! ### S3: orthogonality of the full-circle integral -/

theorem ph_eq_zero (n a b : ℕ) : ph n a b = 0 ↔ a + b = n := by
  unfold ph
  have hcast : ((a : ℤ) + (b : ℤ) - (n : ℤ)) = (((a + b : ℕ)) : ℤ) - ((n : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hcast, sub_eq_zero]
  exact Nat.cast_inj

private theorem integral_inner (n : ℕ) (u v : ℕ → ℝ) (a : ℕ) :
    (∫ t in (0 : ℝ)..1, ∑ b ∈ Finset.range (n + 1),
        ((u a : ℂ) * (v b : ℂ)) * E (((ph n a b : ℤ) : ℝ) * t))
      = ∑ b ∈ Finset.range (n + 1),
          ((u a : ℂ) * (v b : ℂ)) * (if ph n a b = 0 then 1 else 0) := by
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro b _
    rw [intervalIntegral.integral_const_mul, integral_E_int]
  · intro b _
    exact (intervalIntegrable_phase (ph n a b)).const_mul _

set_option maxHeartbeats 800000 in
theorem integral_S_mul_S (n : ℕ) (u v : ℕ → ℝ) :
    (∫ t in (0 : ℝ)..1, S n u t * S n v t * E (-(n : ℝ) * t))
      = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          ((u a * v b : ℝ) : ℂ) * (if a + b = n then 1 else 0) := by
  have hpt : ∀ t : ℝ, S n u t * S n v t * E (-(n : ℝ) * t)
      = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          ((u a : ℂ) * (v b : ℂ)) * E (((ph n a b : ℤ) : ℝ) * t) := by
    intro t
    have h1 : S n u t * S n v t
        = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
            ((u a : ℂ) * E ((a : ℝ) * t)) * ((v b : ℂ) * E ((b : ℝ) * t)) := by
      unfold S
      rw [Finset.sum_mul_sum]
    rw [h1]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [← E_three n a b t]
    ring
  rw [intervalIntegral.integral_congr (fun t _ => hpt t)]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro a _
    exact intervalIntegrable_sum_range n (fun b t => ((u a : ℂ) * (v b : ℂ)) *
      E (((ph n a b : ℤ) : ℝ) * t)) (fun b => (intervalIntegrable_phase (ph n a b)).const_mul _)
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_inner]
  apply Finset.sum_congr rfl
  intro b _
  have hiff : (ph n a b = 0) ↔ a + b = n := ph_eq_zero n a b
  by_cases h : a + b = n
  · have hp : ph n a b = 0 := hiff.mpr h
    rw [if_pos hp, if_pos h]
    push_cast
    ring
  · have hp : ph n a b ≠ 0 := fun hc => h (hiff.mp hc)
    rw [if_neg hp, if_neg h, mul_zero, mul_zero]

/-! ### S3': the arithmetic main term equals the double sum -/

theorem sum_ite_cast_Rhigh (n : ℕ) :
    (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        ((high n a * high n b : ℝ) : ℂ) * (if a + b = n then 1 else 0)) = (Rhigh n : ℂ) := by
  have hterm : ∀ a b : ℕ,
      ((high n a * high n b : ℝ) : ℂ) * (if a + b = n then (1 : ℂ) else 0)
        = ((if a + b = n then high n a * high n b else 0 : ℝ) : ℂ) := by
    intro a b
    by_cases h : a + b = n
    · simp [h]
    · simp [h]
  simp only [hterm]
  unfold Rhigh
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Complex.ofReal_sum]

/-! ### S4: the frozen decomposition of the frozen minor integral -/

set_option maxHeartbeats 1600000 in
theorem Jminor_eq_Rhigh_sub_arc (n : ℕ) :
    Jminor n (high n) (high n) =
      (Rhigh n : ℂ) - ∫ t in (0 : ℝ)..1, (arcs n).indicator
        (fun x => (S n (high n) x) ^ 2 * E (-(n : ℝ) * x)) t := by
  have hfun : (fun x : ℝ => S n (high n) x * S n (high n) x * E (-(n : ℝ) * x))
      = fun x : ℝ => (S n (high n) x) ^ 2 * E (-(n : ℝ) * x) := by
    funext x
    rw [sq]
  rw [Jminor_eq_full_sub_arc, integral_S_mul_S, sum_ite_cast_Rhigh]
  congr 1
  simp only [hfun]

/-! ### S5: pointwise splitting of `S` into high and low parts -/

theorem S_high_split (n : ℕ) : S n (high n) = S n w - S n (low n) := by
  have h : high n + low n = w := by
    funext k
    simp only [high, Pi.add_apply, Pi.sub_apply]
    ring
  have hsum : S n w = S n (high n) + S n (low n) := by
    rw [← h, S_add]
  rw [hsum]
  abel

/-! ### S6: bounds for the low part -/

theorem w_nonneg (k : ℕ) : 0 ≤ w k := by
  unfold w
  by_cases h : Nat.Prime k
  · rw [if_pos h]
    exact Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_le h))
  · rw [if_neg h]

theorem low_nonneg (n k : ℕ) : 0 ≤ low n k := by
  unfold low
  by_cases h : k ^ 3 ≤ n
  · rw [if_pos h]
    exact w_nonneg k
  · rw [if_neg h]

theorem low_le_log (n k : ℕ) (hn : 1 ≤ n) (h : k ^ 3 ≤ n) : low n k ≤ Real.log n := by
  unfold low
  rw [if_pos h]
  unfold w
  by_cases hk : Nat.Prime k
  · rw [if_pos hk]
    have hk1 : 1 ≤ k := Nat.Prime.one_le hk
    have hk3 : k ≤ k ^ 3 := le_self_pow hk1 (by norm_num)
    have hkn : k ≤ n := le_trans hk3 h
    have hpos : (0 : ℝ) < (k : ℝ) := by
      have hk0 : 0 < k := Nat.Prime.pos hk
      exact_mod_cast hk0
    have hle : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    exact Real.log_le_log hpos hle
  · rw [if_neg hk]
    exact Real.log_nonneg (by exact_mod_cast hn)

theorem S_low_bound (n : ℕ) (t : ℝ) :
    ‖S n (low n) t‖ ≤ ∑ k ∈ Finset.range (n + 1), low n k := by
  calc ‖S n (low n) t‖
      = ‖∑ k ∈ Finset.range (n + 1), (low n k : ℂ) * E ((k : ℝ) * t)‖ := rfl
    _ ≤ ∑ k ∈ Finset.range (n + 1), ‖(low n k : ℂ) * E ((k : ℝ) * t)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (n + 1), low n k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_of_nonneg (low_nonneg n k)]

theorem sum_low_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), low n k ≤ ((n : ℝ) + 1) * Real.log n := by
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  calc ∑ k ∈ Finset.range (n + 1), low n k
      ≤ ∑ k ∈ Finset.range (n + 1), Real.log n := by
        apply Finset.sum_le_sum
        intro k _
        by_cases h : k ^ 3 ≤ n
        · exact low_le_log n k hn h
        · rw [low, if_neg h]
          exact hlog
    _ = ((n : ℝ) + 1) * Real.log n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-! ### S6': the sharper cube-root bound for the low part -/

theorem rpow_third (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = x := by
  rw [← Real.rpow_mul hx (1 / 3 : ℝ) 3]
  norm_num [Real.rpow_one]

theorem rpow_cube_third (x : ℝ) (hx : 0 ≤ x) : ((x ^ 3 : ℝ)) ^ (1 / 3 : ℝ) = x := by
  rw [← Real.rpow_natCast x 3]
  rw [← Real.rpow_mul hx ((3 : ℕ) : ℝ) (1 / 3 : ℝ)]
  norm_num [Real.rpow_one]

theorem lt_cube_of_third_lt {n k : ℕ} (h : (n : ℝ) ^ (1 / 3 : ℝ) < (k : ℝ)) : n < k ^ 3 := by
  have hx : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hy : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h3 := (Real.rpow_lt_rpow_iff hx hy (by norm_num : (0 : ℝ) < 3)).2 h
  rw [rpow_third (n : ℝ) (Nat.cast_nonneg n)] at h3
  exact_mod_cast h3

theorem le_third_of_cube_le {n k : ℕ} (h : k ^ 3 ≤ n) : (k : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
  have hk3n : ((k : ℝ)) ^ 3 ≤ ((n : ℝ)) := by exact_mod_cast h
  have h1 : (((k : ℝ)) ^ 3) ^ (1 / 3 : ℝ) ≤ ((n : ℝ)) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hk3n (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rwa [rpow_cube_third ((k : ℝ)) (Nat.cast_nonneg k)] at h1

theorem sum_low_le_cuberoot (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), low n k
      ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) * Real.log n := by
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hx0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hstep : ∑ k ∈ Finset.range (n + 1), low n k
      = ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ^ 3 ≤ n), w k := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    unfold low
    by_cases h : k ^ 3 ≤ n <;> simp [h]
  rw [hstep]
  -- discard the two indices `0` and `1`, whose weight is `0`
  have hdrop : ∑ k ∈ ((Finset.range (n + 1)).filter (fun k => k ^ 3 ≤ n)).filter (fun k => 2 ≤ k), w k
      = ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ^ 3 ≤ n), w k := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : 2 ≤ k
    · simp [h]
    · have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with hk | hk
      · subst hk
        simp [w, h]
      · subst hk
        simp [w, h]
  rw [← hdrop]
  -- the surviving indices are exactly the integers `2 <= k <= n^(1/3)`
  have hcard : (((Finset.range (n + 1)).filter (fun k => k ^ 3 ≤ n)).filter
      (fun k => 2 ≤ k)).card ≤ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ := by
    have hsub : ((Finset.range (n + 1)).filter (fun k => k ^ 3 ≤ n)).filter (fun k => 2 ≤ k)
        ⊆ Finset.Icc 2 ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact Finset.mem_Icc.mpr ⟨hk.2, Nat.le_floor (le_third_of_cube_le hk.1.2)⟩
    calc (((Finset.range (n + 1)).filter (fun k => k ^ 3 ≤ n)).filter (fun k => 2 ≤ k)).card
        ≤ (Finset.Icc 2 ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊).card := Finset.card_le_card hsub
      _ = ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ + 1 - 2 := Nat.card_Icc _ _
      _ ≤ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ := by omega
  have hsum : ∑ k ∈ ((Finset.range (n + 1)).filter (fun k => k ^ 3 ≤ n)).filter (fun k => 2 ≤ k), w k
      ≤ (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * Real.log n := by
    calc ∑ k ∈ ((Finset.range (n + 1)).filter (fun k => k ^ 3 ≤ n)).filter (fun k => 2 ≤ k), w k
        ≤ ∑ k ∈ ((Finset.range (n + 1)).filter (fun k => k ^ 3 ≤ n)).filter (fun k => 2 ≤ k),
            Real.log n := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [Finset.mem_filter] at hk
          have hw : w k = low n k := by
            unfold low
            rw [if_pos hk.1.2]
          rw [hw]
          exact low_le_log n k hn hk.1.2
      _ = (((Finset.range (n + 1)).filter (fun k => k ^ 3 ≤ n)).filter
            (fun k => 2 ≤ k)).card * Real.log n := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * Real.log n := by
          apply mul_le_mul_of_nonneg_right _ hlog
          exact_mod_cast hcard
  refine le_trans hsum ?_
  exact mul_le_mul_of_nonneg_right (Nat.floor_le hx0) hlog

/-! ### L1: diagonal / off-diagonal decomposition -/

/-- `arcVol n` is the measure of the frozen minor arcs inside `[0,1]`. -/
def arcVol (n : ℕ) : ℝ := (MeasureTheory.volume (arcs n ∩ Set.Ioc 0 1)).toReal

/-- `Kc n d` is the `d`-th Fourier coefficient of the complement of the minor arcs. -/
def Kc (n : ℕ) (d : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, (arcs n)ᶜ.indicator (fun y => E ((d : ℝ) * y)) x

/-- `Tcoef n d` is the total high-band weight of the pairs `(a,b)` with `a + b - n = d`. -/
def Tcoef (n : ℕ) (d : ℤ) : ℝ :=
  ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
    if (a : ℤ) + (b : ℤ) - (n : ℤ) = d then high n a * high n b else 0

/-- The `arcVol` definition, rewritten with the `measureReal` API. -/
theorem arcVol_eq_measureReal (n : ℕ) :
    arcVol n = volume.real (arcs n ∩ Set.Ioc 0 1) :=
  (MeasureTheory.measureReal_def volume (arcs n ∩ Set.Ioc 0 1)).symm

/-- Pointwise expansion of `S_high t * S_high t * E (-(n t))` as a double sum. -/
private theorem Ssq_expand (n : ℕ) (t : ℝ) :
    S n (high n) t * S n (high n) t * E (-(n : ℝ) * t)
      = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          ((high n a : ℂ) * (high n b : ℂ)) * E (((ph n a b : ℤ) : ℝ) * t) := by
  have h1 : S n (high n) t * S n (high n) t
      = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          ((high n a : ℂ) * E ((a : ℝ) * t)) * ((high n b : ℂ) * E ((b : ℝ) * t)) := by
    unfold S
    rw [Finset.sum_mul_sum]
  rw [h1]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [← E_three n a b t]
  ring

/-- The indicator of the arc complement of a single character is interval-integrable. -/
theorem intervalIntegrable_indicator_phase (n : ℕ) (m : ℤ) :
    IntervalIntegrable (fun t : ℝ => (arcs n)ᶜ.indicator (fun y => E ((m : ℝ) * y)) t)
      volume (0 : ℝ) 1 :=
  ⟨(intervalIntegrable_phase m).1.indicator (arcs_measurable n).compl,
    (intervalIntegrable_phase m).2.indicator (arcs_measurable n).compl⟩

set_option maxHeartbeats 800000 in
/-- Pointwise: the integrand of `Jminor` unfolds into the `Kc`-integrands. -/
theorem indicator_integrand_expand (n : ℕ) (t : ℝ) :
    (arcs n)ᶜ.indicator (fun x => S n (high n) x * S n (high n) x * E (-(n : ℝ) * x)) t
      = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          (((high n a * high n b : ℝ)) : ℂ) *
            (arcs n)ᶜ.indicator (fun y => E (((ph n a b : ℤ) : ℝ) * y)) t := by
  by_cases ht : t ∈ (arcs n)ᶜ
  · rw [Set.indicator_of_mem ht, Ssq_expand]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [Set.indicator_of_mem ht]
    push_cast
    ring
  · have hz : ∀ (d : ℤ), (arcs n)ᶜ.indicator (fun y => E ((d : ℝ) * y)) t = 0 :=
      fun d => Set.indicator_of_notMem ht _
    rw [Set.indicator_of_notMem ht]
    simp [hz]

set_option maxHeartbeats 1600000 in
/-- The pair expansion of `Jminor` before regrouping the shifts. -/
theorem Jminor_eq_sum_pairs (n : ℕ) :
    Jminor n (high n) (high n)
      = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          (((high n a * high n b : ℝ)) : ℂ) * Kc n (ph n a b) := by
  unfold Jminor
  rw [intervalIntegral.integral_congr (fun t _ => indicator_integrand_expand n t)]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a _
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro b _
      rw [intervalIntegral.integral_const_mul]
      rfl
    · intro b _
      exact IntervalIntegrable.const_mul (intervalIntegrable_indicator_phase n (ph n a b)) _
  · intro a _
    exact intervalIntegrable_sum_range n
      (fun b t => (((high n a * high n b : ℝ)) : ℂ) *
        (arcs n)ᶜ.indicator (fun y => E (((ph n a b : ℤ) : ℝ) * y)) t)
      (fun b => IntervalIntegrable.const_mul (intervalIntegrable_indicator_phase n (ph n a b)) _)

theorem ph_mem_Icc (n a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
    ph n a b ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
  rw [Finset.mem_Icc]
  unfold ph
  constructor <;> omega

theorem ofReal_Tcoef_eq (n : ℕ) (d : ℤ) :
    ((Tcoef n d : ℝ) : ℂ)
      = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          ((if ph n a b = d then high n a * high n b else 0 : ℝ) : ℂ) := by
  simp only [Tcoef, ph, Complex.ofReal_sum]
  rfl

set_option maxHeartbeats 1600000 in
/-- Regrouping the pair sum by the value of the shift `a + b - n`. -/
theorem sum_pairs_eq_sum_Tcoef_mul_Kc (n : ℕ) :
    (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        (((high n a * high n b : ℝ)) : ℂ) * Kc n (ph n a b))
      = ∑ d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (Tcoef n d : ℂ) * Kc n d := by
  classical
  have hmem : ∀ a ∈ Finset.range (n + 1), ∀ b ∈ Finset.range (n + 1),
      ph n a b ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    intro a ha b hb
    rw [Finset.mem_range] at ha hb
    exact ph_mem_Icc n a b (by omega) (by omega)
  have hA : ∀ a ∈ Finset.range (n + 1), ∀ b ∈ Finset.range (n + 1),
      (((high n a * high n b : ℝ)) : ℂ) * Kc n (ph n a b)
        = ∑ d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (if ph n a b = d then (((high n a * high n b : ℝ)) : ℂ) * Kc n d else 0) := by
    intro a ha b hb
    rw [Finset.sum_ite_eq, if_pos (hmem a ha b hb)]
  have hcast : ∀ d : ℤ, (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        (if ph n a b = d then (((high n a * high n b : ℝ)) : ℂ) else 0)) = (Tcoef n d : ℂ) := by
    intro d
    rw [ofReal_Tcoef_eq]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : ph n a b = d <;> simp [h]
  calc (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        (((high n a * high n b : ℝ)) : ℂ) * Kc n (ph n a b))
      = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          ∑ d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (if ph n a b = d then (((high n a * high n b : ℝ)) : ℂ) * Kc n d else 0) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        exact hA a ha b hb
    _ = ∑ a ∈ Finset.range (n + 1),
          ∑ d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            ∑ b ∈ Finset.range (n + 1),
              (if ph n a b = d then (((high n a * high n b : ℝ)) : ℂ) * Kc n d else 0) := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          ∑ a ∈ Finset.range (n + 1),
            ∑ b ∈ Finset.range (n + 1),
              (if ph n a b = d then (((high n a * high n b : ℝ)) : ℂ) * Kc n d else 0) := by
        exact Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          ((∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
            (if ph n a b = d then (((high n a * high n b : ℝ)) : ℂ) else 0)) * Kc n d) := by
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b _
        by_cases h : ph n a b = d <;> simp [h]
    _ = ∑ d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (Tcoef n d : ℂ) * Kc n d := by
        apply Finset.sum_congr rfl
        intro d _
        rw [hcast d]

/-- L1, step 1: `Jminor` as a sum of shift coefficients times arc-complement integrals. -/
theorem Jminor_eq_sum_Kc (n : ℕ) :
    Jminor n (high n) (high n)
      = ∑ d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (Tcoef n d : ℂ) * Kc n d :=
  (Jminor_eq_sum_pairs n).trans (sum_pairs_eq_sum_Tcoef_mul_Kc n)

/-- The `d = 0` coefficient is the arithmetic main term. -/
theorem Tcoef_zero (n : ℕ) : Tcoef n 0 = Rhigh n := by
  unfold Tcoef Rhigh
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have hiff : ((a : ℤ) + (b : ℤ) - (n : ℤ) = 0) ↔ a + b = n := ph_eq_zero n a b
  by_cases h : a + b = n
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]

/-- L1, step 2: the zero-th coefficient is `1 - arcVol`. -/
theorem Kc_zero (n : ℕ) : Kc n 0 = (1 - arcVol n : ℂ) := by
  have hE : (fun y : ℝ => E (((0 : ℤ) : ℝ) * y)) = fun _ => (1 : ℂ) := by
    funext y
    have hy : (((0 : ℤ) : ℝ) * y) = 0 := by push_cast; ring
    rw [hy]
    simp [E]
  have hInt : Kc n 0 = ∫ x in (0 : ℝ)..1, (arcs n)ᶜ.indicator (fun _ => (1 : ℂ)) x := by
    simp only [Kc, hE]
  rw [hInt, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [MeasureTheory.setIntegral_indicator (arcs_measurable n).compl]
  have hval : (∫ x in Set.Ioc (0 : ℝ) 1 ∩ (arcs n)ᶜ, (fun _ => (1 : ℂ)) x)
      = ((volume.real (Set.Ioc (0 : ℝ) 1 ∩ (arcs n)ᶜ) : ℝ) : ℂ) := by
    have h := MeasureTheory.setIntegral_const (μ := volume)
      (s := Set.Ioc (0 : ℝ) 1 ∩ (arcs n)ᶜ) (1 : ℂ)
    simpa [Complex.real_smul] using h
  rw [hval]
  have hone : volume.real (Set.Ioc (0 : ℝ) 1) = 1 := by
    rw [MeasureTheory.Measure.real_def, Real.volume_Ioc]
    norm_num
  have hkey : volume.real (Set.Ioc (0 : ℝ) 1 ∩ (arcs n)ᶜ)
      = 1 - volume.real (arcs n ∩ Set.Ioc 0 1) := by
    have htop : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by
      rw [Real.volume_Ioc]
      simp
    have hsplit := MeasureTheory.measureReal_inter_add_sdiff
      (μ := volume) (s := Set.Ioc (0 : ℝ) 1) (t := arcs n) (arcs_measurable n) htop
    rw [hone, Set.inter_comm (Set.Ioc (0 : ℝ) 1) (arcs n)] at hsplit
    have hstep : volume.real (Set.Ioc (0 : ℝ) 1 ∩ (arcs n)ᶜ)
        = volume.real (Set.Ioc (0 : ℝ) 1 \ arcs n) := by
      rw [Set.sdiff_eq_compl_inter, Set.inter_comm]
    rw [hstep]
    linarith
  rw [hkey, arcVol_eq_measureReal]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
/-- L1, step 3: diagonal plus off-diagonal decomposition. -/
theorem Jminor_eq_diag_add_off (n : ℕ) :
    Jminor n (high n) (high n) = ((1 - arcVol n) * Rhigh n : ℂ) +
      ∑ d ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun d => d ≠ 0),
        (Tcoef n d : ℂ) * Kc n d := by
  classical
  have hsingle : (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun d => d = 0) = {0} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨-, rfl⟩
      rfl
    · rintro rfl
      exact ⟨⟨by omega, by omega⟩, rfl⟩
  have hdiag : (∑ d ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun d => d = 0),
      (Tcoef n d : ℂ) * Kc n d) = ((1 - arcVol n) * Rhigh n : ℂ) := by
    rw [hsingle, Finset.sum_singleton, Tcoef_zero, Kc_zero]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := Finset.Icc (-(n : ℤ)) (n : ℤ)) (p := fun d : ℤ => d = 0)
    (f := fun d => (Tcoef n d : ℂ) * Kc n d)
  rw [Jminor_eq_sum_Kc, ← hsplit, hdiag]

/-! ### L2: near / far split of the off-diagonal part -/

/-- The off-diagonal part of the shift decomposition. -/
def offdiag (n : ℕ) : ℂ :=
  ∑ d ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun d => d ≠ 0),
    (Tcoef n d : ℂ) * Kc n d

/-- The near shifts `0 < |d| <= H`. -/
def near (n H : ℕ) : ℂ :=
  ∑ d ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun d => d ≠ 0 ∧ |d| ≤ (H : ℤ)),
    (Tcoef n d : ℂ) * Kc n d

/-- The far shifts `H < |d|`. -/
def far (n H : ℕ) : ℂ :=
  ∑ d ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun d => (H : ℤ) < |d|),
    (Tcoef n d : ℂ) * Kc n d

/-- L2: the off-diagonal part splits into near and far shifts. -/
theorem offdiag_eq_near_add_far (n H : ℕ) : offdiag n = near n H + far n H := by
  classical
  have hnear : (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun d : ℤ => d ≠ 0 ∧ |d| ≤ (H : ℤ))
      = ((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun d : ℤ => d ≠ 0)).filter
          (fun d : ℤ => |d| ≤ (H : ℤ)) := by
    rw [Finset.filter_filter]
  have hfar : (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun d : ℤ => (H : ℤ) < |d|)
      = ((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun d : ℤ => d ≠ 0)).filter
          (fun d : ℤ => ¬ |d| ≤ (H : ℤ)) := by
    rw [Finset.filter_filter]
    ext d
    simp only [Finset.mem_filter, not_le]
    constructor
    · rintro ⟨hS, hlt⟩
      refine ⟨hS, ?_, hlt⟩
      rintro rfl
      simp only [abs_zero] at hlt
      have h0 : (0 : ℤ) ≤ (H : ℤ) := Int.natCast_nonneg H
      omega
    · rintro ⟨hS, -, hlt⟩
      exact ⟨hS, hlt⟩
  unfold offdiag near far
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun d : ℤ => d ≠ 0))
    (p := fun d : ℤ => |d| ≤ (H : ℤ))]
  rw [hnear, hfar]

/-- The reduced target: diagonal term plus near plus far. -/
theorem target_reduce (n H : ℕ) :
    Jminor n (high n) (high n) = ((1 - arcVol n) * Rhigh n : ℂ) + near n H + far n H := by
  have hoff : (∑ d ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun d => d ≠ 0),
      (Tcoef n d : ℂ) * Kc n d) = near n H + far n H := offdiag_eq_near_add_far n H
  rw [Jminor_eq_diag_add_off, hoff]
  ring

end

end SplitCut
