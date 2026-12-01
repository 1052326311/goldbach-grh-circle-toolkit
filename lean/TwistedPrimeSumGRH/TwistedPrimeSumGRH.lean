import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula

/-!
# Twisted prime sums under GRH, with explicit constants

All results take GRH as the hypothesis `TwistedGRH.GRHH`, which has exactly the shape of
`DirichletLNonvanishingRightOfHalf`; with the pinned GRH package pass `LFunction_ne_zero_of_half_lt_re`.
Notation: `exo t = exp (2 π i t)`, `Λ = ArithmeticFunction.vonMangoldt`,
`wt N H t = S 0 (2 t - 3) * S 0 ((N - t) / H)` where `S 0` is the explicit C⁴ step
`S 0 x = (1/120) ∑_{j ≤ 5} (-1)^j (5 choose j) (5x - j)₊⁵` (integrated cardinal B-spline): zero for
`t ≤ 3/2` and `t ≥ N`, one on `[2, N - H]`, with `|S k| ≤ 50000` for `k ≤ 3` (`S_bound`).

Explicit constant: `twisted_prim_explicit : TP 825000`, i.e. `K = 825000` below.
* `TwistedGRH.twisted_prim_explicit` : primitive `χ` mod `q ≤ N`, smooth weight, main term `Wm` for
  `q = 1`: `‖∑ χ(n) Λ(n) wt(n) e(nη) - [q = 1] Wm‖ ≤ 825000 log² N (√N + √|η| N)`.
* `TwistedGRH.sharp_twisted_bound_explicit` : any `χ ≠ 1` mod `q ≤ N`, sharp cutoff `n < N`,
  constant `825000 + 4`.
* `TwistedGRH.residue_twisted_bound_explicit` : residue class `n ≡ a (mod q)` minus `1/φ(q)` times the
  coprime sum, constant `825000 + 4`.
* `TwistedGRH.major_arc_explicit` : at `a/q + η`, minus `μ(q)/φ(q) · Wm N √N η`, error
  `(825000 + 4)(√q + 2) log² N (√N + √|η| N)`.
* `TwistedGRH.main_bound_explicit` : near `a/q` with `q² ≤ N`, `|β - a/q| ≤ 1/(q√N)`:
  `‖∑_{n<N} Λ(n) e(nβ)‖ ≤ (4 · 825000 + 10) log² N · N / √(max q (q N |β - a/q|))`.
* `TwistedGRH.all_beta_bound_explicit` : every real `β` (Dirichlet approximation), same constant.
* `TwistedGRH.exp_twisted_bound_explicit` : weight `e^{-n/X}`, any `χ ≠ 1`, any truncation:
  constant `2 · 1921 · (8 (825000 + 4) + 34)` times `log² X (√X + √|η| X) + q log X`.
* `TwistedGRH.eps_bound` : the `N^ε` form of the rational-shift bound, and the prime-only form.
* The `_of` versions take any constant `K` with `TP K`; `Kexp = 2 · Kc 50000 Czeta ≤ 825000`.

Route: explicit formula `GoldbachR581.mangoldtSum_eq_full_zero_sums_of_cubic` applied to
`w(e^s) cos(2π η e^s - θ)` (cubic Laplace decay from three integrations by parts), van der Corput
first and second derivative tests per zero, window zero counts from `GoldbachZeroCount` with the two
lowest windows of `ζ` counted explicitly by Jensen (`zeta_small_window_order_le`); residue
decomposition by Parseval over characters for the rational shift.
-/


section TwistedGRHResidueSection

open Complex Finset
open scoped BigOperators

namespace TwistedGRHResidue

/-- Orthogonality in the form needed for Parseval: for `s` a unit,
`∑ χ, χ r * conj (χ s) = φ(q) * [r = s]`. -/
lemma sum_char_mul_conj {q : ℕ} [NeZero q] (r : ZMod q) {s : ZMod q} (hs : IsUnit s) :
    ∑ χ : DirichletCharacter ℂ q, χ r * (starRingEnd ℂ) (χ s) =
      if r = s then (q.totient : ℂ) else 0 := by
  have h1 : ∀ χ : DirichletCharacter ℂ q, χ r * (starRingEnd ℂ) (χ s) = χ (Ring.inverse s * r) := by
    intro χ
    have : (starRingEnd ℂ) (χ s) = χ (Ring.inverse s) := by
      have h := MulChar.star_apply' χ s
      rw [MulChar.inv_apply] at h
      simpa using h
    rw [this, ← map_mul, mul_comm]
  simp_rw [h1]
  rw [DirichletCharacter.sum_characters_eq]
  congr 1
  apply propext
  constructor
  · intro h
    have := congrArg (fun t => s * t) h
    simp only [mul_one] at this
    rw [← mul_assoc, Ring.mul_inverse_cancel s hs, one_mul] at this
    exact this
  · rintro rfl
    exact Ring.inverse_mul_cancel r hs

/-- Parseval over the units. -/
lemma parseval {q : ℕ} [NeZero q] (A : ZMod q → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ r, A r * χ r‖ ^ 2 =
      (q.totient : ℝ) * ∑ r ∈ univ.filter IsUnit, ‖A r‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hsq : ∀ z : ℂ, ((‖z‖ : ℂ)) ^ 2 = z * (starRingEnd ℂ) z := by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  simp_rw [hsq]
  have hexp : ∀ χ : DirichletCharacter ℂ q,
      (∑ r, A r * χ r) * (starRingEnd ℂ) (∑ r, A r * χ r) =
        ∑ r, ∑ s, A r * (starRingEnd ℂ) (A s) * (χ r * (starRingEnd ℂ) (χ s)) := by
    intro χ
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := DirichletCharacter ℂ q)]
  have hinner : ∀ r s : ZMod q,
      ∑ χ : DirichletCharacter ℂ q, A r * (starRingEnd ℂ) (A s) * (χ r * (starRingEnd ℂ) (χ s)) =
        if IsUnit s ∧ r = s then (q.totient : ℂ) * (A r * (starRingEnd ℂ) (A s)) else 0 := by
    intro r s
    rw [← Finset.mul_sum]
    by_cases hs : IsUnit s
    · rw [sum_char_mul_conj r hs]
      by_cases hrs : r = s
      · simp [hs, hrs]; ring
      · simp [hs, hrs]
    · have : ∀ χ : DirichletCharacter ℂ q, χ s = 0 := fun χ => MulChar.map_nonunit χ hs
      simp [this, hs]
  simp_rw [hinner]
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : IsUnit r
  · rw [Finset.sum_eq_single r]
    · simp [hr]
    · intro s _ hsr
      rw [if_neg]; rintro ⟨-, rfl⟩; exact hsr rfl
    · intro h; exact absurd (Finset.mem_univ r) h
  · rw [if_neg hr]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [if_neg]; rintro ⟨hs, rfl⟩; exact hr hs


lemma card_units_filter {q : ℕ} [NeZero q] :
    ((univ : Finset (ZMod q)).filter IsUnit).card = q.totient := by
  have : (univ.filter (IsUnit : ZMod q → Prop)) =
      (univ : Finset (ZMod q)ˣ).map ⟨Units.val, Units.val_injective⟩ := by
    ext x; simp [IsUnit]
  rw [this, card_map, card_univ, ZMod.card_units_eq_totient]

/-- The additive character `t ↦ e(t)`. -/
noncomputable def ex (t : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * t) * Complex.I)

lemma norm_ex (t : ℝ) : ‖ex t‖ = 1 := by
  unfold ex; rw [Complex.norm_exp_ofReal_mul_I]

lemma ex_add (s t : ℝ) : ex (s + t) = ex s * ex t := by
  unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ex_int (k : ℤ) : ex k = 1 := by
  unfold ex
  rw [Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩

lemma ex_add_int (t : ℝ) (k : ℤ) : ex (t + k) = ex t := by
  rw [ex_add, ex_int, mul_one]

lemma ex_nat_mul (n : ℕ) (t : ℝ) : ex (n * t) = ex t ^ n := by
  induction n with
  | zero => simp [ex]
  | succ n ih => rw [pow_succ, ← ih, ← ex_add]; congr 1; push_cast; ring

lemma ex_eq_one_iff (t : ℝ) : ex t = 1 ↔ ∃ k : ℤ, t = k := by
  unfold ex
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : ((t : ℂ)) * (2 * Real.pi * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [← hk]; push_cast; ring
    have := mul_right_cancel₀ hpi h2
    exact_mod_cast this
  · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩

/-- A geometric sum of a nontrivial `m`-th root of unity vanishes. -/
lemma geom_ex_zero (m : ℕ) (t : ℝ) (hm : ∃ k : ℤ, (m : ℝ) * t = k) (hne : ¬ ∃ k : ℤ, t = k) :
    ∑ n ∈ range m, ex (n * t) = 0 := by
  have hz : ex t ≠ 1 := fun h => hne ((ex_eq_one_iff t).mp h)
  have hzm : ex t ^ m = 1 := by
    obtain ⟨k, hk⟩ := hm; rw [← ex_nat_mul, hk, ex_int]
  simp_rw [ex_nat_mul]
  rw [geom_sum_eq hz, hzm, sub_self, zero_div]

/-- For `q = p²` and `p ∤ a`, the exponential sum over reduced residues vanishes. -/
lemma unit_exp_sum_zero (p : ℕ) (hp : p.Prime) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    ∑ n ∈ (range (p ^ 2)).filter (fun n => ¬ p ∣ n), ex (n * ((a : ℝ) / (p ^ 2 : ℕ))) = 0 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hfull : ∑ n ∈ range (p ^ 2), ex (n * ((a : ℝ) / (p ^ 2 : ℕ))) = 0 := by
    apply geom_ex_zero
    · refine ⟨a, ?_⟩; push_cast; field_simp
    · rintro ⟨k, hk⟩
      apply ha
      refine ⟨p * k, ?_⟩
      have : (a : ℝ) = (p : ℝ) ^ 2 * k := by
        push_cast at hk; field_simp at hk; linarith
      have : (a : ℝ) = ((p * (p * k) : ℤ) : ℝ) := by push_cast; rw [this]; ring
      exact_mod_cast this
  have hmult : ∑ n ∈ (range (p ^ 2)).filter (fun n => p ∣ n), ex (n * ((a : ℝ) / (p ^ 2 : ℕ))) = 0 := by
    have himg : (range (p ^ 2)).filter (fun n => p ∣ n) = (range p).image (fun s => p * s) := by
      ext n; simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hn, s, rfl⟩
        refine ⟨s, ?_, rfl⟩
        have : p * s < p * p := by nlinarith
        exact Nat.lt_of_mul_lt_mul_left this
      · rintro ⟨s, hs, rfl⟩
        exact ⟨by nlinarith, dvd_mul_right p s⟩
    rw [himg, sum_image (fun x _ y _ h => mul_right_injective₀ hp.ne_zero h)]
    have : ∀ s : ℕ, ex (((p * s : ℕ) : ℝ) * ((a : ℝ) / (p ^ 2 : ℕ))) = ex (s * ((a : ℝ) / p)) := by
      intro s; congr 1; push_cast; field_simp
    simp_rw [this]
    apply geom_ex_zero
    · exact ⟨a, by field_simp⟩
    · rintro ⟨k, hk⟩
      apply ha
      refine ⟨k, ?_⟩
      have : (a : ℝ) = p * k := by field_simp at hk; linarith
      exact_mod_cast this
  have hsplit := sum_filter_add_sum_filter_not (range (p ^ 2)) (fun n => p ∣ n)
    (fun n : ℕ => ex (n * ((a : ℝ) / (p ^ 2 : ℕ))))
  rw [hfull, hmult, zero_add] at hsplit
  exact hsplit

/-- The prime-power part: `∑_{n < N, p ∣ n} (ArithmeticFunction.vonMangoldt n) ≤ log N`. -/
lemma pp_part_le (p : ℕ) (hp : p.Prime) (N : ℕ) :
    ∑ n ∈ (range N).filter (fun n => p ∣ n), (ArithmeticFunction.vonMangoldt n) ≤ Real.log N := by
  rcases Nat.lt_or_ge N 2 with hN | hN
  · have h0 : ∑ n ∈ (range N).filter (fun n => p ∣ n), (ArithmeticFunction.vonMangoldt n) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      simp only [mem_filter, mem_range] at hn
      have : n = 0 := by omega
      subst this; simp
    rw [h0]; exact Real.log_natCast_nonneg N
  set K := Nat.log p (N - 1)
  have hpK : p ^ K ≤ N - 1 := Nat.pow_log_le_self p (by omega)
  have hsub : ((range N).filter (fun n => p ∣ n)).filter (fun n => (ArithmeticFunction.vonMangoldt n) ≠ 0) ⊆ (p ^ K).divisors := by
    intro n hn
    simp only [mem_filter, mem_range] at hn
    obtain ⟨⟨hnN, hpn⟩, hΛ⟩ := hn
    rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
    obtain ⟨p', k, hp', hk, rfl⟩ := hΛ
    have : p = p' := (Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow hpn)
    subst this
    rw [Nat.mem_divisors]
    refine ⟨Nat.pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt (by omega)), pow_ne_zero K hp.ne_zero⟩
  calc ∑ n ∈ (range N).filter (fun n => p ∣ n), (ArithmeticFunction.vonMangoldt n)
      = ∑ n ∈ ((range N).filter (fun n => p ∣ n)).filter (fun n => (ArithmeticFunction.vonMangoldt n) ≠ 0), (ArithmeticFunction.vonMangoldt n) := by
        rw [sum_filter_ne_zero]
    _ ≤ ∑ n ∈ (p ^ K).divisors, (ArithmeticFunction.vonMangoldt n) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log (p ^ K : ℕ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ Real.log N := by
        apply Real.log_le_log (by exact_mod_cast pow_pos hp.pos K)
        exact_mod_cast (show p ^ K ≤ N by omega)


lemma card_chars (q : ℕ) [NeZero q] :
    (univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
  rw [card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]


/-- Twisting bound over the reduced residues: the deviation from the mean is controlled by the
nontrivial character sums, the mean contributes `|mean| * |∑ e|`. -/
lemma mean_bound {q : ℕ} [NeZero q] (A e : ZMod q → ℂ)
    (he1 : ∀ r, IsUnit r → ‖e r‖ = 1) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ r, A r * χ r‖ ≤ B) :
    ‖∑ r ∈ univ.filter IsUnit, A r * e r‖ ≤ Real.sqrt q.totient * B +
      ‖(∑ r ∈ univ.filter IsUnit, A r) / (q.totient : ℂ)‖ * ‖∑ r ∈ univ.filter IsUnit, e r‖ := by
  classical
  set U : Finset (ZMod q) := univ.filter IsUnit with hU
  have hUcard : U.card = q.totient := by rw [hU, card_units_filter]
  have hm0 : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hm0' : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  set Abar : ℂ := (∑ r ∈ U, A r) / (q.totient : ℂ) with hAbar
  set A' : ZMod q → ℂ := fun r => if IsUnit r then A r - Abar else 0 with hA'
  have hS : ∑ r ∈ U, A r * e r = ∑ r ∈ U, A' r * e r + Abar * ∑ r ∈ U, e r := by
    have h : ∑ r ∈ U, A' r * e r = ∑ r ∈ U, A r * e r - Abar * ∑ r ∈ U, e r := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hu : IsUnit r := (Finset.mem_filter.mp hr).2
      simp only [hA', if_pos hu]; ring
    rw [h]; ring
  have hhat : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∑ r, A' r * χ r = ∑ r, A r * χ r := by
    intro χ hχ
    have h0 : ∑ r, χ r = 0 := MulChar.sum_eq_zero_of_ne_one hχ
    have h : ∀ r, A' r * χ r = A r * χ r - Abar * χ r := by
      intro r; by_cases hu : IsUnit r
      · simp only [hA', if_pos hu]; ring
      · simp only [hA', if_neg hu, MulChar.map_nonunit χ hu]; ring
    simp_rw [h]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h0, mul_zero, sub_zero]
  have hhat1 : ∑ r, A' r * (1 : DirichletCharacter ℂ q) r = 0 := by
    have h : ∀ r, A' r * (1 : DirichletCharacter ℂ q) r = if IsUnit r then A r - Abar else 0 := by
      intro r; by_cases hu : IsUnit r
      · simp only [hA', if_pos hu, MulChar.one_apply hu, mul_one]
      · simp only [hA', if_neg hu, zero_mul]
    simp_rw [h]
    rw [← Finset.sum_filter, ← hU, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hUcard,
      hAbar]
    field_simp
    ring
  have hsum : ∑ χ : DirichletCharacter ℂ q, ‖∑ r, A' r * χ r‖ ^ 2 ≤ q.totient * B ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)), hhat1,
      norm_zero, sq, mul_zero, zero_add]
    calc ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ‖∑ r, A' r * χ r‖ ^ 2
        ≤ ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), B ^ 2 := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hχ1 : χ ≠ 1 := Finset.ne_of_mem_erase hχ
          rw [hhat χ hχ1]
          exact pow_le_pow_left₀ (norm_nonneg _) (hB χ hχ1) 2
      _ = ((univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) * B ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ q.totient * B ^ 2 := by
          gcongr
          have := Finset.card_erase_le (s := (univ : Finset (DirichletCharacter ℂ q))) (a := 1)
          rw [card_chars] at this
          exact_mod_cast this
  have hvar : ∑ r ∈ U, ‖A' r‖ ^ 2 ≤ B ^ 2 := by
    have hP := parseval A'
    rw [hP] at hsum
    exact le_of_mul_le_mul_left hsum hm0
  have hnn : 0 ≤ ∑ r ∈ U, ‖A' r‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hdev : ‖∑ r ∈ U, A' r * e r‖ ≤ Real.sqrt q.totient * B := by
    calc ‖∑ r ∈ U, A' r * e r‖ ≤ ∑ r ∈ U, ‖A' r‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun r hr => ?_))
          rw [norm_mul, he1 r (Finset.mem_filter.mp hr).2, mul_one]
      _ ≤ Real.sqrt q.totient * B := by
          have h1 : (∑ r ∈ U, ‖A' r‖) ^ 2 ≤ U.card * ∑ r ∈ U, ‖A' r‖ ^ 2 :=
            sq_sum_le_card_mul_sum_sq
          rw [hUcard] at h1
          have h2 : (∑ r ∈ U, ‖A' r‖) ^ 2 ≤ (Real.sqrt q.totient * B) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hm0.le]
            calc _ ≤ _ := h1
              _ ≤ (q.totient : ℝ) * B ^ 2 := by gcongr
          exact (pow_le_pow_iff_left₀ hnn (by positivity) (by norm_num)).mp h2
  rw [hS]
  refine (norm_add_le _ _).trans (add_le_add hdev (le_of_eq (norm_mul _ _)))

/-- The large-modulus GRH character bound, as a hypothesis. -/
def BigQBound : Prop :=
  ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (10 : ℝ) ^ (8 : ℕ) ≤ x2 →
    (3 : ℕ) ≤ x3 → (↑x3 : ℝ) ≤ x2 → x5 ≠ (1 : DirichletCharacter ℂ x3) →
    ‖∑ x10 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x10) * x5 ↑x10‖ ≤
      √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) +
        (3 / 4 : ℝ) * Real.log x2 + (2 : ℝ) * Real.log ↑x3)

lemma log_ge_18 {x : ℝ} (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) : (18 : ℝ) ≤ Real.log x := by
  have h26 : (2 : ℝ) ^ (26 : ℕ) ≤ x := le_trans (by norm_num) hx
  have := Real.log_le_log (by positivity) h26
  rw [Real.log_pow] at this
  push_cast at this
  linarith [Real.log_two_gt_d9]

/-- The character bound applied to the sum over `range M`, simplified. -/
lemma char_sum_range_big (hB : BigQBound) {q M : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 3 ≤ q) (hM : 10 ^ 8 + 1 ≤ M) (hqM : q < M) (hχ : χ ≠ 1) :
    ‖∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n‖ ≤
      Real.sqrt M * Real.log M ^ 2 / 2 := by
  have hMR : (10 : ℝ) ^ (8 : ℕ) + 1 ≤ (M : ℝ) := by exact_mod_cast hM
  set x : ℝ := (M : ℝ) - 1 / 2 with hx
  have hM1 : 1 ≤ M := by omega
  have hcast : (((M - 1 : ℕ)) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM1]; simp
  have hfloor : ⌊x⌋₊ = M - 1 := by
    rw [Nat.floor_eq_iff (by rw [hx]; linarith)]
    rw [hcast, hx]
    constructor <;> linarith
  have hx8 : (10 : ℝ) ^ (8 : ℕ) ≤ x := by rw [hx]; linarith
  have hqx : (q : ℝ) ≤ x := by
    have : (q : ℝ) ≤ (M : ℝ) - 1 := by
      have h1 : q ≤ M - 1 := by omega
      have h2 : ((q : ℕ) : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rwa [hcast] at h2
    rw [hx]; linarith
  have htool := hB x q χ hx8 hq hqx hχ
  rw [hfloor] at htool
  have hrange : ∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n =
      ∑ n ∈ Finset.Icc 1 (M - 1), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n := by
    have h1 : range M = insert 0 (Finset.Icc 1 (M - 1)) := by
      ext n; simp only [mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h1, Finset.sum_insert (by simp)]
    simp
  rw [hrange]
  refine htool.trans ?_
  -- numerics
  have hx0 : 0 < x := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hxM : x ≤ M := by rw [hx]; linarith
  have hℓ : (18 : ℝ) ≤ Real.log x := log_ge_18 hx8
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hlq : Real.log q ≤ Real.log x := Real.log_le_log hq0 hqx
  have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  set ℓ := Real.log x with hℓdef
  have hbr : ℓ ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log q * ℓ / ((2 : ℝ) * Real.pi) +
      (3 / 4 : ℝ) * ℓ + (2 : ℝ) * Real.log q ≤ ℓ ^ 2 / 2 := by
    have h1 : ℓ ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) ≤ ℓ ^ 2 / 24 := by
      apply div_le_div_of_nonneg_left (sq_nonneg ℓ) (by norm_num); linarith
    have h2 : Real.log q * ℓ / ((2 : ℝ) * Real.pi) ≤ ℓ ^ 2 / 6 := by
      have hlq : Real.log q * ℓ ≤ ℓ ^ 2 := by nlinarith
      calc Real.log q * ℓ / ((2 : ℝ) * Real.pi) ≤ ℓ ^ 2 / ((2 : ℝ) * Real.pi) :=
            div_le_div_of_nonneg_right hlq (by positivity)
        _ ≤ ℓ ^ 2 / 6 := by
            apply div_le_div_of_nonneg_left (sq_nonneg ℓ) (by norm_num); linarith
    have h3 : (3 / 4 : ℝ) * ℓ + (2 : ℝ) * Real.log q ≤ ℓ ^ 2 / 6 := by nlinarith
    linarith
  have hsx : Real.sqrt x ≤ Real.sqrt M := Real.sqrt_le_sqrt hxM
  have hlx : ℓ ≤ Real.log M := Real.log_le_log hx0 hxM
  calc √x * (ℓ ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log q * ℓ / ((2 : ℝ) * Real.pi) +
        (3 / 4 : ℝ) * ℓ + (2 : ℝ) * Real.log q)
      ≤ Real.sqrt x * (ℓ ^ 2 / 2) := mul_le_mul_of_nonneg_left hbr (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt M * (Real.log M ^ 2 / 2) := by
        apply mul_le_mul hsx _ (by positivity) (Real.sqrt_nonneg _)
        have : ℓ ^ 2 ≤ Real.log M ^ 2 := pow_le_pow_left₀ (by linarith) hlx 2
        linarith
    _ = Real.sqrt M * Real.log M ^ 2 / 2 := by ring

/-- The number of distinct prime factors is at most `log q / log 2`. -/
lemma card_primeFactors_le (q : ℕ) (hq : 1 ≤ q) :
    (q.primeFactors.card : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2, ← Real.log_pow]
  have hpow_le_q : 2 ^ q.primeFactors.card ≤ q := by
    have h1' : 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by
      rw [Finset.prod_const]
    have h2' : ∏ _p ∈ q.primeFactors, 2 ≤ ∏ p ∈ q.primeFactors, p :=
      Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    have h3' : ∏ p ∈ q.primeFactors, p ≤ q :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
    omega
  have hpow_le_qR : (2 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) := by exact_mod_cast hpow_le_q
  exact Real.log_le_log (by positivity) hpow_le_qR

/-- Prime powers sharing a factor with `q` contribute at most `ω(q) log M`. -/
lemma nonunit_part_le {q : ℕ} (hq : 1 ≤ q) (M : ℕ) :
    ∑ n ∈ (range M).filter (fun n => ¬ n.Coprime q), ArithmeticFunction.vonMangoldt n ≤
      (Real.log q / Real.log 2) * Real.log M := by
  have hnn : ∀ n, 0 ≤ ArithmeticFunction.vonMangoldt n := fun n => ArithmeticFunction.vonMangoldt_nonneg
  have h1 : ∑ n ∈ (range M).filter (fun n => ¬ n.Coprime q), ArithmeticFunction.vonMangoldt n ≤
      ∑ p ∈ q.primeFactors, ∑ n ∈ (range M).filter (fun n => p ∣ n), ArithmeticFunction.vonMangoldt n := by
    rw [Finset.sum_filter]
    have h : ∀ p ∈ q.primeFactors, ∑ n ∈ (range M).filter (fun n => p ∣ n),
        ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ range M, if p ∣ n then ArithmeticFunction.vonMangoldt n else 0 :=
      fun p _ => Finset.sum_filter _ _
    rw [Finset.sum_congr rfl h, Finset.sum_comm]
    refine Finset.sum_le_sum fun n _ => ?_
    have hRnn : 0 ≤ ∑ p' ∈ q.primeFactors,
        (if p' ∣ n then ArithmeticFunction.vonMangoldt n else 0) :=
      Finset.sum_nonneg fun p' _ => ite_nonneg (hnn n) le_rfl
    by_cases hnc : n.Coprime q
    · rw [if_neg (not_not.mpr hnc)]; exact hRnn
    · rw [if_pos hnc]
      obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      have hpmem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, by omega⟩
      have hle := Finset.single_le_sum
        (f := fun p' => if p' ∣ n then ArithmeticFunction.vonMangoldt n else 0)
        (fun i _ => ite_nonneg (hnn n) le_rfl) hpmem
      simp only [if_pos hpn] at hle
      exact hle
  have h2 : ∑ p ∈ q.primeFactors, ∑ n ∈ (range M).filter (fun n => p ∣ n),
      ArithmeticFunction.vonMangoldt n ≤ q.primeFactors.card * Real.log M := by
    calc _ ≤ ∑ p ∈ q.primeFactors, Real.log M :=
          Finset.sum_le_sum fun p hp => pp_part_le p (Nat.prime_of_mem_primeFactors hp) M
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hlogM : 0 ≤ Real.log M := Real.log_natCast_nonneg M
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ (Real.log q / Real.log 2) * Real.log M :=
        mul_le_mul_of_nonneg_right (card_primeFactors_le q hq) hlogM

/-- Crude Chebyshev bound. -/
lemma vonMangoldt_sum_le (M : ℕ) :
    ∑ n ∈ range M, ArithmeticFunction.vonMangoldt n ≤ M * Real.log M := by
  calc ∑ n ∈ range M, ArithmeticFunction.vonMangoldt n ≤ ∑ _n ∈ range M, Real.log M := by
        refine Finset.sum_le_sum fun n hn => ?_
        refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · subst h0; simp [Real.log_natCast_nonneg]
        · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast (mem_range.mp hn).le)
    _ = M * Real.log M := by rw [Finset.sum_const, card_range, nsmul_eq_mul]

-- Ramanujan sums and a lower bound for the totient.

-- Basic facts about the additive character `ex`.

theorem aux_ex_zero : ex 0 = 1 := by
  simp [ex]

theorem aux_ex_nat_mul (n : ℕ) (t : ℝ) : ex ((n : ℝ) * t) = ex t ^ n := by
  unfold ex
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem aux_ex_intCast (k : ℤ) : ex (k : ℝ) = 1 := by
  unfold ex
  rw [Complex.exp_eq_one_iff]
  exact ⟨k, by push_cast; ring⟩

theorem aux_ex_eq_one_iff (t : ℝ) : ex t = 1 ↔ ∃ k : ℤ, t = k := by
  constructor
  · intro h
    unfold ex at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    have h2 : ((2 * Real.pi * t : ℝ) : ℂ) = ((2 * Real.pi * k : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hk]
      push_cast
      ring
    have h3 : 2 * Real.pi * t = 2 * Real.pi * k := Complex.ofReal_injective h2
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    exact mul_left_cancel₀ hpi h3
  · rintro ⟨k, rfl⟩
    exact aux_ex_intCast k

/-- A complete geometric sum of `ex` vanishes when the frequency is not an integer. -/
theorem aux_sum_range_ex_eq_zero (m : ℕ) (a : ℤ) (h : ¬ (m : ℤ) ∣ a) :
    ∑ s ∈ range m, ex ((s : ℝ) * ((a : ℝ) / (m : ℝ))) = 0 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp_rw [aux_ex_nat_mul]
  have hz : ex ((a : ℝ) / (m : ℝ)) ≠ 1 := by
    intro hz1
    rw [aux_ex_eq_one_iff] at hz1
    obtain ⟨k, hk⟩ := hz1
    apply h
    refine ⟨k, ?_⟩
    have h1 : (a : ℝ) = (m : ℝ) * (k : ℝ) := by
      rw [← hk]
      field_simp
    exact_mod_cast h1
  have hzm : ex ((a : ℝ) / (m : ℝ)) ^ m = 1 := by
    rw [← aux_ex_nat_mul]
    have h1 : (m : ℝ) * ((a : ℝ) / (m : ℝ)) = (a : ℝ) := by
      field_simp
    rw [h1]
    exact aux_ex_intCast a
  rw [geom_sum_eq hz, hzm, sub_self, zero_div]

-- Möbius bookkeeping: detecting coprimality and reindexing the sums.

/-- The Möbius function detects coprimality: summing `μ d` over the divisors `d` of `q`
that also divide `n` gives `1` if `n` and `q` are coprime and `0` otherwise. -/
theorem aux_sum_moebius_dvd_eq (n q : ℕ) (hq : q ≠ 0) :
    ∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0) =
      if n.Coprime q then 1 else 0 := by
  rw [← Finset.sum_filter]
  have h1 : q.divisors.filter (fun d => d ∣ n) = (Nat.gcd n q).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdq, _⟩, hdn⟩
      exact ⟨⟨hdn, hdq⟩, Nat.gcd_ne_zero_right hq⟩
    · rintro ⟨⟨hdn, hdq⟩, _⟩
      exact ⟨⟨hdq, hq⟩, hdn⟩
  rw [h1]
  have h2 := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd n q))
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h2
  have h3 : ∑ d ∈ (Nat.gcd n q).divisors, (ArithmeticFunction.moebius d : ℂ) =
      ((∑ d ∈ (Nat.gcd n q).divisors, ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    push_cast
    rfl
  rw [h3, h2]
  unfold Nat.Coprime
  split_ifs <;> simp

/-- Units of `ZMod q` correspond, via `ZMod.val`, to the residues `n < q` coprime to `q`. -/
theorem aux_sum_units_eq_sum_coprime {q : ℕ} [NeZero q] (f : ℕ → ℂ) :
    ∑ r ∈ (univ : Finset (ZMod q)).filter IsUnit, f r.val =
      ∑ n ∈ (range q).filter (fun n => n.Coprime q), f n := by
  refine Finset.sum_nbij' (fun r : ZMod q => r.val) (fun n : ℕ => (n : ZMod q)) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt r, ?_⟩
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hr
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (ZMod.isUnit_iff_coprime n q).mpr hn.2
  · intro r _
    exact ZMod.natCast_zmod_val r
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    exact ZMod.val_cast_of_lt hn.1
  · intro r _
    rfl

/-- The multiples of `d` below `q` are the numbers `d * s` with `s < q / d`. -/
theorem aux_sum_filter_dvd_range {q d : ℕ} (hd : 0 < d) (hdq : d ∣ q) (f : ℕ → ℂ) :
    ∑ n ∈ (range q).filter (fun n => d ∣ n), f n = ∑ s ∈ range (q / d), f (d * s) := by
  obtain ⟨m, rfl⟩ := hdq
  rw [Nat.mul_div_cancel_left m hd]
  refine Finset.sum_nbij' (fun n : ℕ => n / d) (fun s : ℕ => d * s) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_range]
    obtain ⟨hnq, k, rfl⟩ := hn
    rw [Nat.mul_div_cancel_left k hd]
    exact Nat.lt_of_mul_lt_mul_left hnq
  · intro s hs
    simp only [Finset.mem_range] at hs
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mul_lt_mul_of_pos_left hs hd, Dvd.intro s rfl⟩
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro s _
    exact Nat.mul_div_cancel_left s hd
  · intro n hn
    simp only [Finset.mem_filter] at hn
    rw [Nat.mul_div_cancel' hn.2]

/-- Möbius expansion of a sum over the residues coprime to `q`. -/
theorem aux_sum_coprime_eq_sum_divisors {q : ℕ} (hq : q ≠ 0) (f : ℕ → ℂ) :
    ∑ n ∈ (range q).filter (fun n => n.Coprime q), f n =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) * ∑ s ∈ range (q / d), f (d * s) := by
  rw [Finset.sum_filter]
  have step1 : ∀ n ∈ range q, (if n.Coprime q then f n else 0) =
      ∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) * f n else 0) := by
    intro n _
    have h1 : ∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) * f n else 0) =
        (∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0)) * f n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      split_ifs <;> simp
    rw [h1, aux_sum_moebius_dvd_eq n q hq]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [Nat.mem_divisors] at hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hq)
  rw [← Finset.sum_filter, ← Finset.mul_sum, aux_sum_filter_dvd_range hd0 hd.1 f]

-- The Ramanujan sum at a frequency coprime to the modulus.

/-- For `a` coprime to `q`, the Ramanujan sum `c_q(a)` equals `μ q`. -/
theorem ramanujan_units_eq_moebius {q : ℕ} [NeZero q] (a : ℤ) (ha : a.natAbs.Coprime q) :
    ∑ r ∈ (univ : Finset (ZMod q)).filter IsUnit, ex ((r.val : ℝ) * ((a : ℝ) / (q : ℝ))) =
      (ArithmeticFunction.moebius q : ℂ) := by
  have hq : q ≠ 0 := NeZero.ne q
  rw [aux_sum_units_eq_sum_coprime (fun n => ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))),
    aux_sum_coprime_eq_sum_divisors hq]
  have step : ∀ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
      ∑ s ∈ range (q / d), ex (((d * s : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) =
        if d = q then (ArithmeticFunction.moebius d : ℂ) else 0 := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨m, hm⟩, _⟩ := hd
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h
        simp at hm
        exact absurd hm hq
      · exact h
    have hqd : q / d = m := by
      rw [hm]
      exact Nat.mul_div_cancel_left m hd0
    have hterm : ∀ s : ℕ, ex (((d * s : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) =
        ex ((s : ℝ) * ((a : ℝ) / (m : ℝ))) := by
      intro s
      congr 1
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      have hm0 : m ≠ 0 := by
        rintro rfl
        simp at hm
        exact hq hm
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
      rw [hm]
      push_cast
      field_simp
    rw [hqd]
    simp_rw [hterm]
    by_cases hdq : d = q
    · rw [ite_eq_left hdq]
      have hm1 : m = 1 := by
        subst hdq
        have h1 : d * m = d * 1 := by rw [← hm, mul_one]
        exact Nat.eq_of_mul_eq_mul_left hd0 h1
      subst hm1
      simp [aux_ex_zero]
    · rw [ite_eq_right hdq, aux_sum_range_ex_eq_zero m a ?_, mul_zero]
      intro hma
      have h1 : m ∣ a.natAbs := Int.natCast_dvd.mp hma
      have h2 : m ∣ q := ⟨d, by rw [hm, mul_comm]⟩
      have h3 : m = 1 := Nat.eq_one_of_dvd_coprimes ha h1 h2
      apply hdq
      rw [hm, h3, mul_one]
  rw [Finset.sum_congr rfl step, Finset.sum_ite_eq', ite_eq_left (Nat.mem_divisors_self q hq)]

theorem ramanujan_units_norm_le_one {q : ℕ} [NeZero q] (a : ℤ) (ha : a.natAbs.Coprime q) :
    ‖∑ r ∈ (univ : Finset (ZMod q)).filter IsUnit, ex ((r.val : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ≤ 1 := by
  rw [ramanujan_units_eq_moebius a ha, Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

-- A lower bound for the totient.

/-- The sharper multiplicative form: `n ≤ φ(n)^2` for odd `n`, and `n ≤ 2 φ(n)^2` in general. -/
theorem aux_totient_sq (n : ℕ) : n ≤ (if 2 ∣ n then 2 else 1) * n.totient ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp]
    by_cases hp2 : p = 2
    · subst hp2
      rw [ite_eq_left (dvd_pow_self 2 (Nat.succ_ne_zero j))]
      have h1 : 2 ^ j ≤ 2 ^ j * 2 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
      calc 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        _ ≤ 2 * (2 ^ j * 2 ^ j) := Nat.mul_le_mul_left 2 h1
        _ = 2 * (2 ^ j * (2 - 1)) ^ 2 := by ring
    · have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      have h1 : 0 < (if 2 ∣ p ^ (j + 1) then 2 else 1) := by
        split_ifs <;> norm_num
      have h2 : p ≤ (p - 1) ^ 2 := by
        obtain ⟨r, rfl⟩ : ∃ r, p = r + 3 := ⟨p - 3, by omega⟩
        rw [show r + 3 - 1 = r + 2 by omega]
        nlinarith
      have h3 : p ^ j ≤ p ^ j * p ^ j := Nat.le_mul_of_pos_right _ (by positivity)
      calc p ^ (j + 1) = p ^ j * p := by ring
        _ ≤ (p ^ j * p ^ j) * (p - 1) ^ 2 := Nat.mul_le_mul h3 h2
        _ = (p ^ j * (p - 1)) ^ 2 := by ring
        _ ≤ (if 2 ∣ p ^ (j + 1) then 2 else 1) * (p ^ j * (p - 1)) ^ 2 :=
          Nat.le_mul_of_pos_left _ h1
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.totient_mul hab]
    by_cases h2a : 2 ∣ a
    · have h2b : ¬ 2 ∣ b := by
        intro h2b
        have := Nat.eq_one_of_dvd_coprimes hab h2a h2b
        omega
      rw [ite_eq_left h2a] at iha
      rw [ite_eq_right h2b] at ihb
      rw [ite_eq_left (Dvd.dvd.mul_right h2a b)]
      calc a * b ≤ (2 * a.totient ^ 2) * (1 * b.totient ^ 2) := Nat.mul_le_mul iha ihb
        _ = 2 * (a.totient * b.totient) ^ 2 := by ring
    · by_cases h2b : 2 ∣ b
      · rw [ite_eq_right h2a] at iha
        rw [ite_eq_left h2b] at ihb
        rw [ite_eq_left (Dvd.dvd.mul_left h2b a)]
        calc a * b ≤ (1 * a.totient ^ 2) * (2 * b.totient ^ 2) := Nat.mul_le_mul iha ihb
          _ = 2 * (a.totient * b.totient) ^ 2 := by ring
      · rw [ite_eq_right h2a] at iha
        rw [ite_eq_right h2b] at ihb
        have h2ab : ¬ 2 ∣ a * b := by
          intro h
          rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h with h | h
          · exact h2a h
          · exact h2b h
        rw [ite_eq_right h2ab]
        calc a * b ≤ (1 * a.totient ^ 2) * (1 * b.totient ^ 2) := Nat.mul_le_mul iha ihb
          _ = 1 * (a.totient * b.totient) ^ 2 := by ring

theorem le_two_mul_totient_sq (q : ℕ) : (q : ℝ) ≤ 2 * (q.totient : ℝ) ^ 2 := by
  have h1 := aux_totient_sq q
  have h2 : (if 2 ∣ q then 2 else 1) * q.totient ^ 2 ≤ 2 * q.totient ^ 2 := by
    apply Nat.mul_le_mul_right
    split_ifs <;> norm_num
  have h3 : q ≤ 2 * q.totient ^ 2 := le_trans h1 h2
  exact_mod_cast h3


/-- The numerical tail of `expsum_bound`. -/
lemma expsum_numeric {q M φ : ℝ} (hφ0 : 0 < φ) (hφq : φ ≤ q) (htot : q ≤ 2 * φ ^ 2)
    (hq3 : 3 ≤ q) (hqM : q ≤ M) (hM : (10 : ℝ) ^ (8 : ℕ) + 1 ≤ M) (hL : 18 ≤ Real.log M) :
    Real.sqrt φ * (Real.sqrt M * Real.log M ^ 2 / 2) + M * Real.log M / φ +
        (Real.log q / Real.log 2) * Real.log M ≤
      Real.log M ^ 2 * (Real.sqrt (q * M) + M / Real.sqrt q) := by
  set L := Real.log M with hLdef
  have hM0 : (0 : ℝ) < M := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hlogq : Real.log q ≤ L := Real.log_le_log (by linarith) hqM
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hT1 : (Real.log q / Real.log 2) * L ≤ 1.5 * L ^ 2 := by
    have h : Real.log q / Real.log 2 ≤ 1.5 * L := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc _ ≤ (1.5 * L) * L := mul_le_mul_of_nonneg_right h (by linarith)
      _ = 1.5 * L ^ 2 := by ring
  have hsφ : Real.sqrt φ ≤ Real.sqrt q := Real.sqrt_le_sqrt hφq
  have hsqM : Real.sqrt (q * M) = Real.sqrt q * Real.sqrt M := Real.sqrt_mul (by linarith) _
  have hT2 : Real.sqrt φ * (Real.sqrt M * L ^ 2 / 2) ≤ Real.sqrt (q * M) * L ^ 2 / 2 := by
    rw [hsqM]
    calc Real.sqrt φ * (Real.sqrt M * L ^ 2 / 2) ≤ Real.sqrt q * (Real.sqrt M * L ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hsφ (by positivity)
      _ = _ := by ring
  have hsq0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by linarith)
  have hsq_le : Real.sqrt q ≤ 1.5 * φ := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_nonneg φ]⟩
  have hT3 : M * L / φ ≤ (M / Real.sqrt q) * L ^ 2 / 2 := by
    have key : M * L / φ ≤ M * L * 1.5 / Real.sqrt q := by
      rw [div_le_div_iff₀ hφ0 hsq0]
      have := mul_le_mul_of_nonneg_left hsq_le (by positivity : (0 : ℝ) ≤ M * L)
      nlinarith
    have hMq : 0 ≤ M / Real.sqrt q := by positivity
    calc M * L / φ ≤ M * L * 1.5 / Real.sqrt q := key
      _ = (M / Real.sqrt q) * (1.5 * L) := by ring
      _ ≤ (M / Real.sqrt q) * (L ^ 2 / 2) := mul_le_mul_of_nonneg_left (by nlinarith) hMq
      _ = (M / Real.sqrt q) * L ^ 2 / 2 := by ring
  have hsqM_ge : 3 ≤ Real.sqrt (q * M) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  have ht0 : 0 ≤ M / Real.sqrt q := by positivity
  calc _ ≤ Real.sqrt (q * M) * L ^ 2 / 2 + (M / Real.sqrt q) * L ^ 2 / 2 + 1.5 * L ^ 2 := by
        linarith [hT1, hT2, hT3]
    _ ≤ L ^ 2 * (Real.sqrt (q * M) + M / Real.sqrt q) := by
        nlinarith [mul_nonneg (sq_nonneg L) (by linarith : (0 : ℝ) ≤ Real.sqrt (q * M) / 2 - 1.5),
          mul_nonneg (sq_nonneg L) ht0]

/-- Main estimate: for `3 ≤ q < M`, `M > 10^8`, `gcd(a,q) = 1`,
`|∑_{n<M} Λ(n) e(na/q)| ≤ log² M (√(qM) + M/√q)`, given the large-modulus character bound. -/
theorem expsum_bound (hBig : BigQBound) {q M : ℕ} (a : ℤ) (hq : 3 ≤ q) (ha : a.natAbs.Coprime q)
    (hqM : q < M) (hM : 10 ^ 8 + 1 ≤ M) :
    ‖∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ≤
      Real.log M ^ 2 * (Real.sqrt ((q : ℝ) * M) + M / Real.sqrt q) := by
  haveI : NeZero q := ⟨by omega⟩
  set α : ℝ := (a : ℝ) / (q : ℝ) with hα
  have hunitn : ∀ n : ℕ, n.Coprime q → IsUnit ((n : ZMod q)) := fun n h =>
    (ZMod.isUnit_iff_coprime n q).mpr h
  have hnotunit : ∀ n : ℕ, ¬ n.Coprime q → ¬ IsUnit ((n : ZMod q)) := fun n h hu =>
    h ((ZMod.isUnit_iff_coprime n q).mp hu)
  rw [← Finset.sum_filter_add_sum_filter_not (range M) (fun n => n.Coprime q)]
  -- the part sharing a factor with q
  have hNC : ‖∑ n ∈ (range M).filter (fun n => ¬ n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * α)‖ ≤
        (Real.log q / Real.log 2) * Real.log M := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) (nonunit_part_le (by omega) M)
    rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  -- the coprime part, regrouped by residues
  set A : ZMod q → ℂ := fun r => ∑ n ∈ ((range M).filter (fun n => n.Coprime q)).filter
      (fun n : ℕ => ((n : ZMod q)) = r), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) with hA
  set e : ZMod q → ℂ := fun r => ex (((r.val : ℕ) : ℝ) * α) with he
  have hunit : ∑ n ∈ (range M).filter (fun n => n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * α) =
        ∑ r ∈ univ.filter IsUnit, A r * e r := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (range M).filter (fun n => n.Coprime q))
      (t := univ.filter IsUnit) (g := fun n : ℕ => ((n : ZMod q)))]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [hA, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnr : ((n : ZMod q)) = r := (Finset.mem_filter.mp hn).2
      congr 1
      rw [he]
      have hval : r.val = n % q := by rw [← hnr, ZMod.val_natCast]
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have hdecomp : (n : ℝ) * α = ((r.val : ℕ) : ℝ) * α + ((((n / q : ℕ) : ℤ) * a : ℤ) : ℝ) := by
        rw [hval, hα]
        have hn' : (n : ℝ) = ((n % q : ℕ) : ℝ) + (q : ℝ) * ((n / q : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mod_add_div n q).symm
        rw [Int.cast_mul, Int.cast_natCast]
        conv_lhs => rw [hn']
        field_simp
      rw [hdecomp, ex_add_int]
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hunitn n (Finset.mem_filter.mp hn).2
  -- uniform character bound
  set B : ℝ := Real.sqrt M * Real.log M ^ 2 / 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hchar : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ r, A r * χ r‖ ≤ B := by
    intro χ hχ
    have h1 : ∑ r, A r * χ r = ∑ n ∈ (range M).filter (fun n => n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := (range M).filter (fun n => n.Coprime q))
        (t := univ) (g := fun n : ℕ => ((n : ZMod q))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hA, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(Finset.mem_filter.mp hn).2]
    have h2 : ∑ n ∈ (range M).filter (fun n => n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n =
          ∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n := by
      apply Finset.sum_filter_of_ne
      intro n _ hne
      by_contra hpn
      apply hne
      rw [MulChar.map_nonunit χ (hnotunit n hpn), mul_zero]
    rw [h1, h2, hB]
    exact char_sum_range_big hBig χ hq hM hqM hχ
  have hU := mean_bound A e (fun r _ => norm_ex _) B hB0 hchar
  have hram : ‖∑ r ∈ univ.filter IsUnit, e r‖ ≤ 1 := by
    rw [he]; exact ramanujan_units_norm_le_one a ha
  have hmeanA : ‖(∑ r ∈ univ.filter IsUnit, A r) / (q.totient : ℂ)‖ ≤
      M * Real.log M / q.totient := by
    have h1 : ∑ r ∈ univ.filter IsUnit, A r = ∑ n ∈ (range M).filter (fun n => n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
      rw [hA]
      refine Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ => ((n : ZMod q))) ?_ _
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hunitn n (Finset.mem_filter.mp hn).2
    rw [h1, norm_div, Complex.norm_natCast]
    have h2 : ‖∑ n ∈ (range M).filter (fun n => n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤ M * Real.log M := by
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg)]
      calc _ ≤ ∑ n ∈ range M, ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ ≤ _ := vonMangoldt_sum_le M
    exact div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)
  have hcop : ‖∑ n ∈ (range M).filter (fun n => n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * α)‖ ≤
        Real.sqrt q.totient * B + M * Real.log M / q.totient := by
    rw [hunit]
    refine hU.trans (add_le_add le_rfl ?_)
    calc _ ≤ (M * Real.log M / q.totient) * 1 :=
          mul_le_mul hmeanA hram (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have hMR : (10 : ℝ) ^ (8 : ℕ) + 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hL : (18 : ℝ) ≤ Real.log M := log_ge_18 (by linarith)
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hqMR : (q : ℝ) ≤ M := by exact_mod_cast hqM.le
  have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hφpos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hnum := expsum_numeric hφpos hφq (le_two_mul_totient_sq q) hq3 hqMR hMR hL
  calc _ ≤ ‖∑ n ∈ (range M).filter (fun n => n.Coprime q),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * α)‖ +
        ‖∑ n ∈ (range M).filter (fun n => ¬ n.Coprime q),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * α)‖ := norm_add_le _ _
    _ ≤ (Real.sqrt q.totient * B + M * Real.log M / q.totient) +
          (Real.log q / Real.log 2) * Real.log M := add_le_add hcop hNC
    _ ≤ _ := by rw [hB]; exact hnum


/-- Converting the exponential in the statements to `ex`. -/
lemma exp_eq_ex (n : ℕ) (t : ℝ) :
    Complex.exp (↑((2 : ℝ) * Real.pi * ↑n * t) * Complex.I) = ex ((n : ℝ) * t) := by
  unfold ex; congr 2; push_cast; ring

/-- The trivial bound. -/
lemma trivial_bound (M : ℕ) (t : ℝ) :
    ‖∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * t)‖ ≤
      M * Real.log M := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) (vonMangoldt_sum_le M)
  rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

/-- `20 log² N ≤ N^ε` for large `N`. -/
lemma log_sq_absorb (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℝ, (N0 : ℝ) ≤ N → 20 * Real.log N ^ 2 ≤ N ^ ε := by
  refine ⟨⌈(320 / ε ^ 2) ^ (2 / ε)⌉₊ + 1, fun N hN => ?_⟩
  have hbig : (320 / ε ^ 2) ^ (2 / ε) < N := by
    have := Nat.le_ceil ((320 / ε ^ 2) ^ (2 / ε))
    push_cast at hN; linarith
  have hpos : 0 < (320 / ε ^ 2) ^ (2 / ε) := by positivity
  have hN0 : 0 < N := lt_trans hpos hbig
  have hl := Real.log_le_rpow_div hN0.le (show 0 < ε / 4 by linarith)
  have hl0 : 0 ≤ Real.log N := by
    have : (1 : ℝ) ≤ N := by
      have h1 : (1 : ℝ) ≤ ((⌈(320 / ε ^ 2) ^ (2 / ε)⌉₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_left 1 _
      linarith
    exact Real.log_nonneg this
  have hsq : Real.log N ^ 2 ≤ (N ^ (ε / 4) / (ε / 4)) ^ 2 := pow_le_pow_left₀ hl0 hl 2
  have hrw : (N ^ (ε / 4) / (ε / 4)) ^ 2 = 16 / ε ^ 2 * N ^ (ε / 2) := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; field_simp; ring_nf
  have hkey : 320 / ε ^ 2 ≤ N ^ (ε / 2) := by
    have h := Real.rpow_le_rpow hpos.le hbig.le (show (0 : ℝ) ≤ ε / 2 by linarith)
    rwa [← Real.rpow_mul (by positivity), show 2 / ε * (ε / 2) = 1 by field_simp,
      Real.rpow_one] at h
  have hsplit : N ^ ε = N ^ (ε / 2) * N ^ (ε / 2) := by
    rw [← Real.rpow_add hN0]; ring_nf
  rw [hsplit]
  calc 20 * Real.log N ^ 2 ≤ 20 * (16 / ε ^ 2 * N ^ (ε / 2)) := by rw [← hrw]; linarith
    _ = (320 / ε ^ 2) * N ^ (ε / 2) := by ring
    _ ≤ N ^ (ε / 2) * N ^ (ε / 2) := by gcongr

lemma sqrt_le_two_of_le_two {q : ℕ} (hq : q ≤ 2) : Real.sqrt q ≤ 2 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have : (q : ℝ) ≤ 2 := by exact_mod_cast hq
  linarith

/-- Uniform bound at a rational point `α = a/q`. -/
theorem rat_bound (hBig : BigQBound) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ (α : ℚ) (M : ℕ), M ≤ N →
      ‖∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * (α : ℝ))‖ ≤
        (N : ℝ) ^ ε * ((N : ℝ) / Real.sqrt α.den + Real.sqrt ((N : ℝ) * α.den)) := by
  obtain ⟨N1, hN1⟩ := log_sq_absorb ε hε
  refine ⟨N1 + 10 ^ 16, fun N hN α M hMN => ?_⟩
  have hNR : (10 : ℝ) ^ (16 : ℕ) ≤ N := by
    have : 10 ^ 16 ≤ N := le_trans (Nat.le_add_left _ _) hN
    exact_mod_cast this
  have hN1R : (N1 : ℝ) ≤ N := by
    have : N1 ≤ N := le_trans (Nat.le_add_right _ _) hN
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNR
  have habs := hN1 N hN1R
  have hlogN : (18 : ℝ) ≤ Real.log N := log_ge_18 (le_trans (by norm_num) hNR)
  set q := α.den with hqdef
  set a := α.num with hadef
  have hq1 : 1 ≤ q := α.den_pos
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hα : (α : ℝ) = (a : ℝ) / (q : ℝ) := by rw [Rat.cast_def]
  have hcop : a.natAbs.Coprime q := α.reduced
  set T : ℝ := (N : ℝ) / Real.sqrt q + Real.sqrt ((N : ℝ) * q) with hT
  have hsq0 : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hT0 : 0 ≤ T := by positivity
  have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hclaim : ‖∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ex ((n : ℝ) * (α : ℝ))‖ ≤ 2 * Real.log N ^ 2 * T := by
    by_cases hmain : 3 ≤ q ∧ q < M ∧ 100000001 ≤ M
    · obtain ⟨hq3, hqM, hM8⟩ := hmain
      rw [hα]
      refine (expsum_bound hBig a hq3 hcop hqM (by norm_num; omega)).trans ?_
      have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      have hlogM : Real.log M ≤ Real.log N := Real.log_le_log hMpos hMN'
      have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
      have h1 : Real.sqrt ((q : ℝ) * M) ≤ Real.sqrt ((N : ℝ) * q) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have h2 : (M : ℝ) / Real.sqrt q ≤ N / Real.sqrt q := div_le_div_of_nonneg_right hMN' hsq0.le
      have h3 : Real.log M ^ 2 ≤ Real.log N ^ 2 := pow_le_pow_left₀ hlogM0 hlogM 2
      calc Real.log M ^ 2 * (Real.sqrt ((q : ℝ) * M) + M / Real.sqrt q) ≤ Real.log N ^ 2 * T :=
            mul_le_mul h3 (by rw [hT]; linarith) (by positivity) (by positivity)
        _ ≤ 2 * Real.log N ^ 2 * T := by nlinarith [sq_nonneg (Real.log N)]
    · refine (trivial_bound M (α : ℝ)).trans ?_
      have hsqNq : (10 : ℝ) ^ (8 : ℕ) ≤ Real.sqrt ((N : ℝ) * q) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
      have hMle : (M : ℝ) ≤ 2 * T := by
        rcases (show q ≤ 2 ∨ M ≤ q ∨ M ≤ 100000000 by omega) with h | h | h
        · have hs2 := sqrt_le_two_of_le_two h
          have : (N : ℝ) / 2 ≤ N / Real.sqrt q := div_le_div_of_nonneg_left hN0.le hsq0 hs2
          have : (0 : ℝ) ≤ Real.sqrt ((N : ℝ) * q) := Real.sqrt_nonneg _
          rw [hT]; linarith
        · have hMq : (M : ℝ) ≤ q := by exact_mod_cast h
          have : (M : ℝ) ≤ Real.sqrt ((N : ℝ) * q) := by
            rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
          have : (0 : ℝ) ≤ N / Real.sqrt q := by positivity
          rw [hT]; linarith
        · have hM8 : (M : ℝ) ≤ 100000000 := by exact_mod_cast h
          have : (0 : ℝ) ≤ N / Real.sqrt q := by positivity
          have h8 : (100000000 : ℝ) ≤ Real.sqrt ((N : ℝ) * q) := by
            rw [Real.le_sqrt (by norm_num) (by positivity)]
            have : (10 : ℝ) ^ (16 : ℕ) ≤ (N : ℝ) * q := by nlinarith
            norm_num at this ⊢; linarith
          rw [hT]; linarith
      have hlogMN : (M : ℝ) * Real.log M ≤ M * Real.log N := by
        rcases Nat.eq_zero_or_pos M with h0 | hpos
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (by exact_mod_cast hpos) hMN') (by positivity)
      calc (M : ℝ) * Real.log M ≤ M * Real.log N := hlogMN
        _ ≤ (2 * T) * Real.log N := mul_le_mul_of_nonneg_right hMle (by linarith)
        _ ≤ 2 * Real.log N ^ 2 * T := by
            nlinarith [mul_nonneg (mul_nonneg hT0 (by linarith : (0 : ℝ) ≤ Real.log N))
              (by linarith : (0 : ℝ) ≤ Real.log N - 1)]
  calc _ ≤ 2 * Real.log N ^ 2 * T := hclaim
    _ ≤ (N : ℝ) ^ ε * T :=
        mul_le_mul_of_nonneg_right (by nlinarith [habs, sq_nonneg (Real.log N)]) hT0

/-- Summation by parts against `e(nη)` with `N |η| ≤ 1`. -/
lemma abel_bound (N : ℕ) (g : ℕ → ℂ) (η C : ℝ) (hC : ∀ m ≤ N, ‖∑ n ∈ range m, g n‖ ≤ C)
    (hη : (N : ℝ) * |η| ≤ 1) :
    ‖∑ n ∈ range N, g n * ex ((n : ℝ) * η)‖ ≤ (1 + 2 * Real.pi) * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Nat.zero_le _))
  have h := Finset.sum_range_by_parts (fun n : ℕ => ex ((n : ℝ) * η)) g (n := N)
  simp only [smul_eq_mul] at h
  have hcomm : ∑ n ∈ range N, g n * ex ((n : ℝ) * η) = ∑ n ∈ range N, ex ((n : ℝ) * η) * g n :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [hcomm, h]
  have hdiff : ∀ i : ℕ, ‖ex (((i + 1 : ℕ) : ℝ) * η) - ex ((i : ℝ) * η)‖ ≤ 2 * Real.pi * |η| := by
    intro i
    have h1 : ex (((i + 1 : ℕ) : ℝ) * η) = ex ((i : ℝ) * η) * ex η := by
      rw [← ex_add]; congr 1; push_cast; ring
    rw [h1, show ex ((i : ℝ) * η) * ex η - ex ((i : ℝ) * η) = ex ((i : ℝ) * η) * (ex η - 1) by ring,
      norm_mul, norm_ex, one_mul]
    have h2 : ex η = Complex.exp (Complex.I * ((2 * Real.pi * η : ℝ) : ℂ)) := by
      unfold ex; congr 1; ring
    rw [h2]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hNm1 : ((N - 1 : ℕ) : ℝ) * |η| ≤ 1 := by
    have : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    nlinarith [abs_nonneg η]
  calc _ ≤ ‖ex (((N - 1 : ℕ) : ℝ) * η) * ∑ i ∈ range N, g i‖ +
        ‖∑ i ∈ range (N - 1), (ex (((i + 1 : ℕ) : ℝ) * η) - ex ((i : ℝ) * η)) *
          ∑ j ∈ range (i + 1), g j‖ := norm_sub_le _ _
    _ ≤ C + ∑ i ∈ range (N - 1), (2 * Real.pi * |η|) * C := by
        refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_))
        · rw [norm_mul, norm_ex, one_mul]; exact hC N le_rfl
        · rw [norm_mul]
          have hi' : i + 1 ≤ N := by have := Finset.mem_range.mp hi; omega
          exact mul_le_mul (hdiff i) (hC (i + 1) hi') (norm_nonneg _) (by positivity)
    _ = C + ((N - 1 : ℕ) : ℝ) * |η| * (2 * Real.pi) * C := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ C + 1 * (2 * Real.pi) * C := by
        gcongr
    _ = (1 + 2 * Real.pi) * C := by ring

/-- Uniform bound for initial segments at `a/q` with `q² ≤ N`. -/
lemma segment_bound (hBig : BigQBound) {N q : ℕ} (a : ℤ) (hN : 10 ^ 16 ≤ N) (hq0 : 0 < q)
    (hqN : q ^ 2 ≤ N) (hcop : a.natAbs.Coprime q) (m : ℕ) (hm : m ≤ N) :
    ‖∑ n ∈ range m, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * ((a : ℝ) / q))‖ ≤
      2 * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt q) := by
  have hNR : (10 : ℝ) ^ (16 : ℕ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNR
  have hlogN : (18 : ℝ) ≤ Real.log N := log_ge_18 (le_trans (by norm_num) hNR)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hsq0 : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hqN' : (q : ℝ) ^ 2 ≤ N := by exact_mod_cast hqN
  have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm
  have hsqq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt (by linarith)
  have hsqN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hq_le_sqN : (q : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by linarith) hN0.le]; exact hqN'
  have hsq_le_q : Real.sqrt q ≤ q := by nlinarith [Real.sqrt_nonneg (q : ℝ)]
  have hP : 0 ≤ (N : ℝ) / Real.sqrt q := by positivity
  by_cases hmain : 3 ≤ q ∧ q < m ∧ 100000001 ≤ m
  · obtain ⟨hq3, hqm, hm8⟩ := hmain
    refine (expsum_bound hBig a hq3 hcop hqm (by norm_num; omega)).trans ?_
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hlogm : Real.log m ≤ Real.log N := Real.log_le_log hmpos hmN
    have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    have h1 : Real.sqrt ((q : ℝ) * m) ≤ N / Real.sqrt q := by
      rw [le_div_iff₀ hsq0, Real.sqrt_mul (by linarith)]
      have : Real.sqrt m ≤ Real.sqrt N := Real.sqrt_le_sqrt hmN
      calc Real.sqrt q * Real.sqrt m * Real.sqrt q = q * Real.sqrt m := by rw [mul_comm, ← mul_assoc, hsqq]
        _ ≤ Real.sqrt N * Real.sqrt N := mul_le_mul hq_le_sqN this (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = N := hsqN
    have h2 : (m : ℝ) / Real.sqrt q ≤ N / Real.sqrt q := div_le_div_of_nonneg_right hmN hsq0.le
    have h3 : Real.log m ^ 2 ≤ Real.log N ^ 2 := pow_le_pow_left₀ hlogm0 hlogm 2
    calc Real.log m ^ 2 * (Real.sqrt ((q : ℝ) * m) + m / Real.sqrt q)
        ≤ Real.log N ^ 2 * (2 * ((N : ℝ) / Real.sqrt q)) :=
          mul_le_mul h3 (by linarith) (by positivity) (by positivity)
      _ = 2 * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt q) := by ring
  · refine (trivial_bound m _).trans ?_
    have hmle : (m : ℝ) ≤ 2 * ((N : ℝ) / Real.sqrt q) := by
      rcases (show q ≤ 2 ∨ m ≤ q ∨ m ≤ 100000000 by omega) with h | h | h
      · have hs2 := sqrt_le_two_of_le_two h
        have : (N : ℝ) / 2 ≤ N / Real.sqrt q := div_le_div_of_nonneg_left hN0.le hsq0 hs2
        linarith
      · have hmq : (m : ℝ) ≤ q := by exact_mod_cast h
        have : (q : ℝ) ≤ N / Real.sqrt q := by
          rw [le_div_iff₀ hsq0]
          calc (q : ℝ) * Real.sqrt q ≤ q * q := mul_le_mul_of_nonneg_left hsq_le_q (by linarith)
            _ = (q : ℝ) ^ 2 := by ring
            _ ≤ N := hqN'
        linarith
      · have hm8 : (m : ℝ) ≤ 100000000 := by exact_mod_cast h
        have hsN : (100000000 : ℝ) ≤ Real.sqrt N := by
          rw [Real.le_sqrt (by norm_num) hN0.le]; norm_num at hNR ⊢; linarith
        have : Real.sqrt N ≤ N / Real.sqrt q := by
          rw [le_div_iff₀ hsq0]
          have hsqq' : Real.sqrt q ≤ Real.sqrt N := Real.sqrt_le_sqrt (by nlinarith)
          calc Real.sqrt N * Real.sqrt q ≤ Real.sqrt N * Real.sqrt N :=
                mul_le_mul_of_nonneg_left hsqq' (Real.sqrt_nonneg _)
            _ = N := hsqN
        linarith
    have hlogmN : (m : ℝ) * Real.log m ≤ m * Real.log N := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (by exact_mod_cast hpos) hmN) (by positivity)
    calc (m : ℝ) * Real.log m ≤ m * Real.log N := hlogmN
      _ ≤ (2 * ((N : ℝ) / Real.sqrt q)) * Real.log N :=
          mul_le_mul_of_nonneg_right hmle (by linarith)
      _ ≤ 2 * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt q) := by
          nlinarith [mul_nonneg (mul_nonneg hP (by linarith : (0 : ℝ) ≤ Real.log N))
            (by linarith : (0 : ℝ) ≤ Real.log N - 1)]

/-- Bound at `q = p²` for `p³ < M ≤ p⁴`. -/
theorem psq_bound (hBig : BigQBound) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ p : ℕ, p.Prime → N0 ≤ (p ^ 2) ^ 2 → ∀ (a : ℤ), a.natAbs.Coprime (p ^ 2) →
      ∀ M : ℕ, p ^ 3 < M → M ≤ (p ^ 2) ^ 2 →
        ‖∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ex ((n : ℝ) * ((a : ℝ) / ((p ^ 2 : ℕ) : ℝ)))‖ ≤
          (((p ^ 2) ^ 2 : ℕ) : ℝ) ^ ((3 / 4 : ℝ) + ε) := by
  obtain ⟨N1, hN1⟩ := log_sq_absorb ε hε
  refine ⟨N1 + 10 ^ 12, fun p hp hN a ha M hM1 hM2 => ?_⟩
  have hp4 : (p ^ 2) ^ 2 = p ^ 4 := by rw [← pow_mul]
  have hp1000 : 1000 ≤ p := by
    by_contra h
    push_neg at h
    have h1 : p ^ 4 ≤ 999 ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : (999 : ℕ) ^ 4 < 10 ^ 12 := by norm_num
    have h3 : 10 ^ 12 ≤ (p ^ 2) ^ 2 := le_trans (Nat.le_add_left _ _) hN
    rw [hp4] at h3
    omega
  have hp3 : 10 ^ 9 ≤ p ^ 3 := by
    calc 10 ^ 9 = 1000 ^ 3 := by norm_num
      _ ≤ p ^ 3 := Nat.pow_le_pow_left hp1000 3
  have hq3 : 3 ≤ p ^ 2 := by nlinarith
  have hqM : p ^ 2 < M := by
    have : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    omega
  have hM8 : 10 ^ 8 + 1 ≤ M := by
    have : 10 ^ 8 + 1 ≤ 10 ^ 9 := by norm_num
    omega
  have hE := expsum_bound hBig a hq3 ha hqM hM8
  refine hE.trans ?_
  -- numerics
  have hpR : (1000 : ℝ) ≤ p := by exact_mod_cast hp1000
  have hp0 : (0 : ℝ) < p := by linarith
  have hQ : (((p ^ 2) ^ 2 : ℕ) : ℝ) = (p : ℝ) ^ 4 := by push_cast; ring
  have hqR : (((p ^ 2 : ℕ)) : ℝ) = (p : ℝ) ^ 2 := by push_cast; ring
  have hMQ : (M : ℝ) ≤ (p : ℝ) ^ 4 := by
    have : (M : ℝ) ≤ (((p ^ 2) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hM2
    rwa [hQ] at this
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hsq : Real.sqrt (((p ^ 2 : ℕ)) : ℝ) = p := by
    rw [hqR, Real.sqrt_sq hp0.le]
  have hsqM : Real.sqrt (M : ℝ) ≤ (p : ℝ) ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hlogM : Real.log M ≤ Real.log ((p : ℝ) ^ 4) := Real.log_le_log hM0 hMQ
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  set Q : ℝ := (p : ℝ) ^ 4 with hQdef
  have hQ1 : (N1 : ℝ) ≤ Q := by
    have : N1 ≤ (p ^ 2) ^ 2 := le_trans (Nat.le_add_right _ _) hN
    have : (N1 : ℝ) ≤ (((p ^ 2) ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [hQ] at this
  have habs := hN1 Q hQ1
  have hQ0 : 0 < Q := by positivity
  have hQ34 : Q ^ (3 / 4 : ℝ) = (p : ℝ) ^ 3 := by
    rw [hQdef, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
  have hbr : Real.sqrt ((((p ^ 2 : ℕ)) : ℝ) * M) + M / Real.sqrt (((p ^ 2 : ℕ)) : ℝ) ≤ 2 * (p : ℝ) ^ 3 := by
    rw [Real.sqrt_mul (by positivity), hsq]
    have h1 : (p : ℝ) * Real.sqrt M ≤ (p : ℝ) ^ 3 := by
      calc (p : ℝ) * Real.sqrt M ≤ p * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsqM hp0.le
        _ = (p : ℝ) ^ 3 := by ring
    have h2 : (M : ℝ) / p ≤ (p : ℝ) ^ 3 := by
      rw [div_le_iff₀ hp0]; nlinarith
    linarith
  rw [hQ, Real.rpow_add hQ0, hQ34]
  have hl2 : Real.log M ^ 2 ≤ Real.log Q ^ 2 := pow_le_pow_left₀ hlogM0 hlogM 2
  calc Real.log M ^ 2 * (Real.sqrt ((((p ^ 2 : ℕ)) : ℝ) * M) + M / Real.sqrt (((p ^ 2 : ℕ)) : ℝ))
      ≤ Real.log Q ^ 2 * (2 * (p : ℝ) ^ 3) := mul_le_mul hl2 hbr (by positivity) (by positivity)
    _ = (p : ℝ) ^ 3 * (2 * Real.log Q ^ 2) := by ring
    _ ≤ (p : ℝ) ^ 3 * Q ^ ε := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [sq_nonneg (Real.log Q)]



/-- `C log² N ≤ N^ε` for large `N`. -/
lemma log_sq_absorb_gen (C : ℝ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℝ, (N0 : ℝ) ≤ N → C * Real.log N ^ 2 ≤ N ^ ε := by
  have hK : 0 < 16 * C / ε ^ 2 := by positivity
  refine ⟨⌈(16 * C / ε ^ 2) ^ (2 / ε)⌉₊ + 1, fun N hN => ?_⟩
  have hbig : (16 * C / ε ^ 2) ^ (2 / ε) < N := by
    have := Nat.le_ceil ((16 * C / ε ^ 2) ^ (2 / ε))
    push_cast at hN; linarith
  have hpos : 0 < (16 * C / ε ^ 2) ^ (2 / ε) := Real.rpow_pos_of_pos hK _
  have hN0 : 0 < N := lt_trans hpos hbig
  have hl := Real.log_le_rpow_div hN0.le (show 0 < ε / 4 by linarith)
  have hl0 : 0 ≤ Real.log N := by
    have : (1 : ℝ) ≤ N := by
      have h1 : (1 : ℝ) ≤ ((⌈(16 * C / ε ^ 2) ^ (2 / ε)⌉₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_left 1 _
      linarith
    exact Real.log_nonneg this
  have hsq : Real.log N ^ 2 ≤ (N ^ (ε / 4) / (ε / 4)) ^ 2 := pow_le_pow_left₀ hl0 hl 2
  have hrw : (N ^ (ε / 4) / (ε / 4)) ^ 2 = 16 / ε ^ 2 * N ^ (ε / 2) := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; field_simp; ring_nf
  have hkey : 16 * C / ε ^ 2 ≤ N ^ (ε / 2) := by
    have h := Real.rpow_le_rpow hpos.le hbig.le (show (0 : ℝ) ≤ ε / 2 by linarith)
    rwa [← Real.rpow_mul hK.le, show 2 / ε * (ε / 2) = 1 by field_simp,
      Real.rpow_one] at h
  have hsplit : N ^ ε = N ^ (ε / 2) * N ^ (ε / 2) := by
    rw [← Real.rpow_add hN0]; ring_nf
  rw [hsplit]
  calc C * Real.log N ^ 2 ≤ C * (16 / ε ^ 2 * N ^ (ε / 2)) := by
        rw [← hrw]; exact mul_le_mul_of_nonneg_left hsq hC.le
    _ = (16 * C / ε ^ 2) * N ^ (ε / 2) := by ring
    _ ≤ N ^ (ε / 2) * N ^ (ε / 2) := by gcongr

/-- `C log⁴ N ≤ N^ε` for large `N`. -/
lemma log_four_absorb (C : ℝ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℝ, (N0 : ℝ) ≤ N → C * Real.log N ^ 4 ≤ N ^ ε := by
  obtain ⟨A, hA⟩ := log_sq_absorb_gen C hC (ε / 2) (by linarith)
  obtain ⟨B, hB⟩ := log_sq_absorb_gen 1 one_pos (ε / 2) (by linarith)
  refine ⟨A + B + 1, fun N hN => ?_⟩
  have hNA : (A : ℝ) ≤ N := le_trans (by exact_mod_cast (show A ≤ A + B + 1 by omega)) hN
  have hNB : (B : ℝ) ≤ N := le_trans (by exact_mod_cast (show B ≤ A + B + 1 by omega)) hN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by exact_mod_cast (show 0 < A + B + 1 by omega)) hN
  have h1 := hA N hNA
  have h2 := hB N hNB
  calc C * Real.log N ^ 4 = (C * Real.log N ^ 2) * (1 * Real.log N ^ 2) := by ring
    _ ≤ N ^ (ε / 2) * N ^ (ε / 2) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = N ^ ε := by rw [← Real.rpow_add hN0]; ring_nf

/-- The rational-point bound, uniformly over initial segments. -/
lemma uniform_rat_bound (hBig : BigQBound) {N q : ℕ} (a : ℤ) (hN : 10 ^ 16 ≤ N) (hq1 : 1 ≤ q)
    (hcop : a.natAbs.Coprime q) (M : ℕ) (hMN : M ≤ N) :
    ‖∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ≤
      2 * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt q + Real.sqrt ((N : ℝ) * q)) := by
  have hNR : (10 : ℝ) ^ (16 : ℕ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNR
  have hlogN : (18 : ℝ) ≤ Real.log N := log_ge_18 (le_trans (by norm_num) hNR)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  set T : ℝ := (N : ℝ) / Real.sqrt q + Real.sqrt ((N : ℝ) * q) with hT
  have hsq0 : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hT0 : 0 ≤ T := by positivity
  have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
  by_cases hmain : 3 ≤ q ∧ q < M ∧ 100000001 ≤ M
  · obtain ⟨hq3, hqM, hM8⟩ := hmain
    refine (expsum_bound hBig a hq3 hcop hqM (by norm_num; omega)).trans ?_
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hlogM : Real.log M ≤ Real.log N := Real.log_le_log hMpos hMN'
    have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
    have h1 : Real.sqrt ((q : ℝ) * M) ≤ Real.sqrt ((N : ℝ) * q) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have h2 : (M : ℝ) / Real.sqrt q ≤ N / Real.sqrt q := div_le_div_of_nonneg_right hMN' hsq0.le
    have h3 : Real.log M ^ 2 ≤ Real.log N ^ 2 := pow_le_pow_left₀ hlogM0 hlogM 2
    calc Real.log M ^ 2 * (Real.sqrt ((q : ℝ) * M) + M / Real.sqrt q) ≤ Real.log N ^ 2 * T :=
          mul_le_mul h3 (by rw [hT]; linarith) (by positivity) (by positivity)
      _ ≤ 2 * Real.log N ^ 2 * T := by nlinarith [sq_nonneg (Real.log N)]
  · refine (trivial_bound M _).trans ?_
    have hMle : (M : ℝ) ≤ 2 * T := by
      rcases (show q ≤ 2 ∨ M ≤ q ∨ M ≤ 100000000 by omega) with h | h | h
      · have hs2 := sqrt_le_two_of_le_two h
        have : (N : ℝ) / 2 ≤ N / Real.sqrt q := div_le_div_of_nonneg_left hN0.le hsq0 hs2
        have : (0 : ℝ) ≤ Real.sqrt ((N : ℝ) * q) := Real.sqrt_nonneg _
        rw [hT]; linarith
      · have hMq : (M : ℝ) ≤ q := by exact_mod_cast h
        have : (M : ℝ) ≤ Real.sqrt ((N : ℝ) * q) := by
          rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
        have : (0 : ℝ) ≤ N / Real.sqrt q := by positivity
        rw [hT]; linarith
      · have hM8 : (M : ℝ) ≤ 100000000 := by exact_mod_cast h
        have : (0 : ℝ) ≤ N / Real.sqrt q := by positivity
        have h8 : (100000000 : ℝ) ≤ Real.sqrt ((N : ℝ) * q) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          have : (10 : ℝ) ^ (16 : ℕ) ≤ (N : ℝ) * q := by nlinarith
          norm_num at this ⊢; linarith
        rw [hT]; linarith
    have hlogMN : (M : ℝ) * Real.log M ≤ M * Real.log N := by
      rcases Nat.eq_zero_or_pos M with h0 | hpos
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (by exact_mod_cast hpos) hMN') (by positivity)
    calc (M : ℝ) * Real.log M ≤ M * Real.log N := hlogMN
      _ ≤ (2 * T) * Real.log N := mul_le_mul_of_nonneg_right hMle (by linarith)
      _ ≤ 2 * Real.log N ^ 2 * T := by
          nlinarith [mul_nonneg (mul_nonneg hT0 (by linarith : (0 : ℝ) ≤ Real.log N))
            (by linarith : (0 : ℝ) ≤ Real.log N - 1)]

/-- The non-prime prime powers below `N` carry `Λ`-mass at most `2 √N log N`. -/
lemma nonprime_sum_le (N : ℕ) :
    ∑ n ∈ (range N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      2 * Real.sqrt N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp
  have h1 : ∑ n ∈ (range N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      ∑ n ∈ (Finset.Ioc 0 ⌊(N : ℝ)⌋₊).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n := by
    rw [Nat.floor_natCast, ← Finset.sum_filter_ne_zero]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hn ⊢
    obtain ⟨⟨hnN, hnp⟩, hΛ⟩ := hn
    have hn0 : n ≠ 0 := by rintro rfl; simp at hΛ
    exact ⟨⟨by omega, by omega⟩, hnp⟩
  rw [← Chebyshev.psi_sub_theta_eq_sum_not_prime] at h1
  exact h1.trans (Chebyshev.psi_sub_theta_le (by exact_mod_cast hpos))

/-- Passing from all prime powers to primes. -/
lemma prime_sum_norm_le (N : ℕ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ ArithmeticFunction.vonMangoldt n) :
    ‖∑ n ∈ (range N).filter (fun n => Nat.Prime n), f n‖ ≤
      ‖∑ n ∈ range N, f n‖ + 2 * Real.sqrt N * Real.log N := by
  have h := Finset.sum_filter_add_sum_filter_not (range N) (fun n => Nat.Prime n) f
  have h' : ∑ n ∈ (range N).filter (fun n => Nat.Prime n), f n =
      ∑ n ∈ range N, f n - ∑ n ∈ (range N).filter (fun n => ¬ Nat.Prime n), f n := by
    rw [← h]; ring
  rw [h']
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => hf n).trans (nonprime_sum_le N))

lemma norm_term_le (n : ℕ) (t : ℝ) :
    ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * t)‖ ≤
      ArithmeticFunction.vonMangoldt n := by
  rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

lemma sqrt_mul_log_mono {m N : ℕ} (hm : m ≤ N) :
    Real.sqrt m * Real.log m ≤ Real.sqrt N * Real.log N := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg N)
  · have hmR : (0 : ℝ) < m := by exact_mod_cast hpos
    have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm
    exact mul_le_mul (Real.sqrt_le_sqrt hmN) (Real.log_le_log hmR hmN)
      (Real.log_nonneg (by exact_mod_cast hpos)) (Real.sqrt_nonneg _)

/-- Prime sums at rational points, uniformly over initial segments. -/
lemma prime_uniform_bound (hBig : BigQBound) {N q : ℕ} (a : ℤ) (hN : 10 ^ 16 ≤ N) (hq1 : 1 ≤ q)
    (hcop : a.natAbs.Coprime q) (m : ℕ) (hm : m ≤ N) :
    ‖∑ n ∈ (range m).filter (fun n => Nat.Prime n),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ≤
      3 * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt q + Real.sqrt ((N : ℝ) * q)) := by
  have hNR : (10 : ℝ) ^ (16 : ℕ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNR
  have hlogN : (18 : ℝ) ≤ Real.log N := log_ge_18 (le_trans (by norm_num) hNR)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have h1 := prime_sum_norm_le m _ (fun n => norm_term_le n ((a : ℝ) / (q : ℝ)))
  have h2 := uniform_rat_bound hBig a hN hq1 hcop m hm
  have h3 := sqrt_mul_log_mono hm
  have hsN : Real.sqrt N ≤ Real.sqrt ((N : ℝ) * q) := Real.sqrt_le_sqrt (by nlinarith)
  have hP : 0 ≤ (N : ℝ) / Real.sqrt q := by positivity
  have h4 : 2 * Real.sqrt N * Real.log N ≤
      Real.log N ^ 2 * ((N : ℝ) / Real.sqrt q + Real.sqrt ((N : ℝ) * q)) := by
    have : 2 * Real.log N ≤ Real.log N ^ 2 := by nlinarith
    have hs0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    nlinarith [mul_le_mul this hsN hs0 (sq_nonneg _), mul_nonneg (sq_nonneg (Real.log N)) hP]
  linarith

/-- The `qN|β - a/q| ≤ q` regime for the full `Λ`-sum (the core of the `1afec5bb` argument). -/
lemma minor_core (hBig : BigQBound) {N q : ℕ} (a : ℤ) (β : ℝ) (hN16 : 10 ^ 16 ≤ N) (hq0 : 0 < q)
    (hqN : q ^ 2 ≤ N) (hcop : a.natAbs.Coprime q)
    (hη : (q : ℝ) * N * |β - (a : ℝ) / (q : ℝ)| ≤ q) :
    ‖∑ n ∈ range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * β)‖ ≤
      15 * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt q) := by
  have hNR : (10 : ℝ) ^ (16 : ℕ) ≤ N := by exact_mod_cast hN16
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNR
  set η := β - (a : ℝ) / (q : ℝ) with hηdef
  have hsplit : ∀ n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * β) =
      (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))) *
        ex ((n : ℝ) * η) := by
    intro n; rw [mul_assoc, ← ex_add]; congr 2; rw [hηdef]; ring
  rw [Finset.sum_congr rfl (fun n _ => hsplit n)]
  have hq0R : (0 : ℝ) < q := by exact_mod_cast hq0
  have hNη : (N : ℝ) * |η| ≤ 1 := by
    have h1 : (q : ℝ) * ((N : ℝ) * |η|) ≤ (q : ℝ) * 1 := by
      rw [mul_one, ← mul_assoc]; exact hη
    exact le_of_mul_le_mul_left h1 hq0R
  have hA := abel_bound N (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))) η (2 * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt q))
    (fun m hm => segment_bound hBig a hN16 hq0 hqN hcop m hm) hNη
  refine hA.trans ?_
  have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
  have hP : 0 ≤ (N : ℝ) / Real.sqrt q := by positivity
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 13 - 4 * Real.pi)
    (mul_nonneg (sq_nonneg (Real.log N)) hP)]

/-- Prime version of `minor_core`, with the factor `2` of the statements. -/
lemma minor_prime (hBig : BigQBound) {N q : ℕ} (a : ℤ) (β : ℝ) (hN16 : 10 ^ 16 ≤ N) (hq0 : 0 < q)
    (hqN : q ^ 2 ≤ N) (hcop : a.natAbs.Coprime q)
    (hη : (q : ℝ) * N * |β - (a : ℝ) / (q : ℝ)| ≤ q) :
    2 * ‖∑ n ∈ (range N).filter (fun n => Nat.Prime n),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((n : ℝ) * β)‖ ≤
      32 * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt q) := by
  have hNR : (10 : ℝ) ^ (16 : ℕ) ≤ N := by exact_mod_cast hN16
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNR
  have hlogN : (18 : ℝ) ≤ Real.log N := log_ge_18 (le_trans (by norm_num) hNR)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hsq0 : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have h1 := prime_sum_norm_le N _ (fun n => norm_term_le n β)
  have h2 := minor_core hBig a β hN16 hq0 hqN hcop hη
  have hqN' : (q : ℝ) ≤ N := by
    have : q ≤ N := le_trans (Nat.le_self_pow (by norm_num) q) hqN
    exact_mod_cast this
  have hsN : Real.sqrt N ≤ (N : ℝ) / Real.sqrt q := by
    rw [le_div_iff₀ hsq0]
    calc Real.sqrt N * Real.sqrt q ≤ Real.sqrt N * Real.sqrt N :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hqN') (Real.sqrt_nonneg _)
      _ = N := Real.mul_self_sqrt hN0.le
  have hP : 0 ≤ (N : ℝ) / Real.sqrt q := by positivity
  have h4 : 2 * Real.sqrt N * Real.log N ≤ Real.log N ^ 2 * ((N : ℝ) / Real.sqrt q) := by
    have : 2 * Real.log N ≤ Real.log N ^ 2 := by nlinarith
    nlinarith [mul_le_mul this hsN (Real.sqrt_nonneg _) (sq_nonneg _)]
  linarith

/-- Mean square over initial segments. -/
lemma mean_square_le (N : ℕ) (S : ℕ → ℝ) (B : ℝ) (hS : ∀ m ≤ N, S m ≤ B) (hS0 : ∀ m, 0 ≤ S m)
    (hN : 1 ≤ N) :
    S N ^ 2 + (∑ k ∈ range (N - 1), S (k + 1) ^ 2) / N ≤ 2 * B ^ 2 := by
  have hB0 : 0 ≤ B := (hS0 N).trans (hS N le_rfl)
  have h1 : S N ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (hS0 N) (hS N le_rfl) 2
  have h2 : ∑ k ∈ range (N - 1), S (k + 1) ^ 2 ≤ ∑ _k ∈ range (N - 1), B ^ 2 :=
    Finset.sum_le_sum fun k hk => pow_le_pow_left₀ (hS0 _)
      (hS _ (by have := Finset.mem_range.mp hk; omega)) 2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h3 : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
  have h4 : (∑ k ∈ range (N - 1), S (k + 1) ^ 2) / N ≤ B ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg B]
  linarith

/-- Bound at `q = p²` for `p² < M ≤ p⁴`. -/
theorem psq_bound2 (hBig : BigQBound) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ p : ℕ, p.Prime → N0 ≤ (p ^ 2) ^ 2 → ∀ (a : ℤ), a.natAbs.Coprime (p ^ 2) →
      ∀ M : ℕ, p ^ 2 < M → M ≤ (p ^ 2) ^ 2 →
        ‖∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ex ((n : ℝ) * ((a : ℝ) / ((p ^ 2 : ℕ) : ℝ)))‖ ≤
          (((p ^ 2) ^ 2 : ℕ) : ℝ) ^ ((3 / 4 : ℝ) + ε) := by
  obtain ⟨N1, hN1⟩ := log_sq_absorb ε hε
  refine ⟨N1 + 10 ^ 16, fun p hp hN a ha M hM1 hM2 => ?_⟩
  have hp4 : (p ^ 2) ^ 2 = p ^ 4 := by rw [← pow_mul]
  have hp1000 : 10000 ≤ p := by
    by_contra h
    push_neg at h
    have h1 : p ^ 4 ≤ 9999 ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : (9999 : ℕ) ^ 4 < 10 ^ 16 := by norm_num
    have h3 : 10 ^ 16 ≤ (p ^ 2) ^ 2 := le_trans (Nat.le_add_left _ _) hN
    rw [hp4] at h3
    omega
  have hp2 : 10 ^ 8 ≤ p ^ 2 := by
    calc 10 ^ 8 = 10000 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp1000 2
  have hq3 : 3 ≤ p ^ 2 := by omega
  have hqM : p ^ 2 < M := hM1
  have hM8 : 10 ^ 8 + 1 ≤ M := by omega
  have hE := expsum_bound hBig a hq3 ha hqM hM8
  refine hE.trans ?_
  -- numerics
  have hpR : (10000 : ℝ) ≤ p := by exact_mod_cast hp1000
  have hp0 : (0 : ℝ) < p := by linarith
  have hQ : (((p ^ 2) ^ 2 : ℕ) : ℝ) = (p : ℝ) ^ 4 := by push_cast; ring
  have hqR : (((p ^ 2 : ℕ)) : ℝ) = (p : ℝ) ^ 2 := by push_cast; ring
  have hMQ : (M : ℝ) ≤ (p : ℝ) ^ 4 := by
    have : (M : ℝ) ≤ (((p ^ 2) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hM2
    rwa [hQ] at this
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hsq : Real.sqrt (((p ^ 2 : ℕ)) : ℝ) = p := by
    rw [hqR, Real.sqrt_sq hp0.le]
  have hsqM : Real.sqrt (M : ℝ) ≤ (p : ℝ) ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hlogM : Real.log M ≤ Real.log ((p : ℝ) ^ 4) := Real.log_le_log hM0 hMQ
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  set Q : ℝ := (p : ℝ) ^ 4 with hQdef
  have hQ1 : (N1 : ℝ) ≤ Q := by
    have : N1 ≤ (p ^ 2) ^ 2 := le_trans (Nat.le_add_right _ _) hN
    have : (N1 : ℝ) ≤ (((p ^ 2) ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [hQ] at this
  have habs := hN1 Q hQ1
  have hQ0 : 0 < Q := by positivity
  have hQ34 : Q ^ (3 / 4 : ℝ) = (p : ℝ) ^ 3 := by
    rw [hQdef, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
  have hbr : Real.sqrt ((((p ^ 2 : ℕ)) : ℝ) * M) + M / Real.sqrt (((p ^ 2 : ℕ)) : ℝ) ≤ 2 * (p : ℝ) ^ 3 := by
    rw [Real.sqrt_mul (by positivity), hsq]
    have h1 : (p : ℝ) * Real.sqrt M ≤ (p : ℝ) ^ 3 := by
      calc (p : ℝ) * Real.sqrt M ≤ p * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsqM hp0.le
        _ = (p : ℝ) ^ 3 := by ring
    have h2 : (M : ℝ) / p ≤ (p : ℝ) ^ 3 := by
      rw [div_le_iff₀ hp0]; nlinarith
    linarith
  rw [hQ, Real.rpow_add hQ0, hQ34]
  have hl2 : Real.log M ^ 2 ≤ Real.log Q ^ 2 := pow_le_pow_left₀ hlogM0 hlogM 2
  calc Real.log M ^ 2 * (Real.sqrt ((((p ^ 2 : ℕ)) : ℝ) * M) + M / Real.sqrt (((p ^ 2 : ℕ)) : ℝ))
      ≤ Real.log Q ^ 2 * (2 * (p : ℝ) ^ 3) := mul_le_mul hl2 hbr (by positivity) (by positivity)
    _ = (p : ℝ) ^ 3 * (2 * Real.log Q ^ 2) := by ring
    _ ≤ (p : ℝ) ^ 3 * Q ^ ε := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [sq_nonneg (Real.log Q)]


/-- The shifted correlation sum is the sum over ordered pairs `n < m` in the same class. -/
lemma corr_eq_pairs (f : ℕ → ℝ) (M q : ℕ) (hq : 0 < q) :
    ∑ h ∈ Icc 1 ((M - 1) / q), ∑ n ∈ range (M - q * h), f n * f (n + q * h) =
      ∑ x ∈ (range M ×ˢ range M).filter
        (fun x => x.1 < x.2 ∧ ((x.1 : ZMod q) = (x.2 : ZMod q))), f x.1 * f x.2 := by
  rw [Finset.sum_sigma']
  apply Finset.sum_nbij' (fun x => (x.2, x.2 + q * x.1)) (fun y => ⟨(y.2 - y.1) / q, y.1⟩)
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have hpos : 0 < q * x.1 := Nat.mul_pos hq (by omega)
    refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero]
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hy
    obtain ⟨⟨hy1, hy2⟩, hlt, hcls⟩ := hy
    have hd : q ∣ y.2 - y.1 :=
      (Nat.modEq_iff_dvd' hlt.le).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp hcls)
    have hmul : q * ((y.2 - y.1) / q) = y.2 - y.1 := Nat.mul_div_cancel' hd
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
    refine ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hq,
      Nat.div_le_div_right (by omega)⟩, by omega⟩
  · intro x hx
    simp only [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hq]
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hy
    obtain ⟨⟨hy1, hy2⟩, hlt, hcls⟩ := hy
    have hd : q ∣ y.2 - y.1 :=
      (Nat.modEq_iff_dvd' hlt.le).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp hcls)
    have hmul : q * ((y.2 - y.1) / q) = y.2 - y.1 := Nat.mul_div_cancel' hd
    ext
    · rfl
    · simp only; rw [hmul]; omega
  · intro x hx; rfl

/-- Expanding the squares of the residue-class sums. -/
lemma sum_sq_fibers (f : ℕ → ℝ) (M q : ℕ) [NeZero q] :
    ∑ r : ZMod q, (∑ n ∈ (range M).filter (fun n : ℕ => ((n : ZMod q)) = r), f n) ^ 2 =
      ∑ n ∈ range M, f n ^ 2 + 2 * ∑ x ∈ (range M ×ˢ range M).filter
        (fun x => x.1 < x.2 ∧ ((x.1 : ZMod q) = (x.2 : ZMod q))), f x.1 * f x.2 := by
  set T := (range M ×ˢ range M).filter (fun x : ℕ × ℕ => ((x.1 : ZMod q) = (x.2 : ZMod q))) with hT
  have h1 : ∑ r : ZMod q, (∑ n ∈ (range M).filter (fun n : ℕ => ((n : ZMod q)) = r), f n) ^ 2 =
      ∑ x ∈ T, f x.1 * f x.2 := by
    rw [← Finset.sum_fiberwise T (fun x : ℕ × ℕ => ((x.1 : ZMod q))) (fun x => f x.1 * f x.2)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h1, h3⟩, by rw [h2, h4]⟩, h2⟩
    · rintro ⟨⟨⟨h1, h3⟩, h5⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3, by rw [← h5]; exact h2⟩
  rw [h1]
  -- split T into x.1 < x.2, x.1 = x.2, x.1 > x.2
  rw [← Finset.sum_filter_add_sum_filter_not T (fun x : ℕ × ℕ => x.1 < x.2)]
  rw [← Finset.sum_filter_add_sum_filter_not (T.filter (fun x : ℕ × ℕ => ¬ x.1 < x.2))
    (fun x : ℕ × ℕ => x.1 = x.2)]
  have hlt : T.filter (fun x : ℕ × ℕ => x.1 < x.2) = (range M ×ˢ range M).filter
      (fun x => x.1 < x.2 ∧ ((x.1 : ZMod q) = (x.2 : ZMod q))) := by
    ext x; simp only [hT, Finset.mem_filter]; tauto
  have hdiag : ∑ x ∈ (T.filter (fun x : ℕ × ℕ => ¬ x.1 < x.2)).filter (fun x : ℕ × ℕ => x.1 = x.2),
      f x.1 * f x.2 = ∑ n ∈ range M, f n ^ 2 := by
    symm
    apply Finset.sum_nbij' (fun n => (n, n)) (fun x => x.1)
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_range] at hn
      simp [hT, hn]
    · intro x hx
      simp only [Finset.mem_coe, hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      simp only [Finset.mem_coe, Finset.mem_range]
      exact hx.1.1.1.1
    · intro n _; rfl
    · intro x hx
      simp only [Finset.mem_coe, hT, Finset.mem_filter] at hx
      ext
      · rfl
      · exact hx.2
    · intro n _; simp [sq]
  have hgt : ∑ x ∈ (T.filter (fun x : ℕ × ℕ => ¬ x.1 < x.2)).filter (fun x : ℕ × ℕ => ¬ x.1 = x.2),
      f x.1 * f x.2 = ∑ x ∈ T.filter (fun x : ℕ × ℕ => x.1 < x.2), f x.1 * f x.2 := by
    apply Finset.sum_nbij' Prod.swap Prod.swap
    · intro x hx
      simp only [Finset.mem_coe, hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hx
      exact ⟨⟨⟨h2, h1⟩, h3.symm⟩, by simp only [Prod.fst_swap, Prod.snd_swap]; omega⟩
    · intro x hx
      simp only [Finset.mem_coe, hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hx
      exact ⟨⟨⟨⟨h2, h1⟩, h3.symm⟩, by simp only [Prod.fst_swap, Prod.snd_swap]; omega⟩,
        by simp only [Prod.fst_swap, Prod.snd_swap]; omega⟩
    · intro x _; exact Prod.swap_swap x
    · intro x _; exact Prod.swap_swap x
    · intro x _; simp only [Prod.fst_swap, Prod.snd_swap]; ring
  rw [hdiag, hgt, hlt]
  ring


/-- Variance over the reduced residues, controlled by the nontrivial character sums. -/
lemma variance_bound {q : ℕ} [NeZero q] (A : ZMod q → ℂ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ r, A r * χ r‖ ≤ B) :
    ∑ r ∈ univ.filter IsUnit,
      ‖A r - (∑ s ∈ univ.filter IsUnit, A s) / (q.totient : ℂ)‖ ^ 2 ≤ B ^ 2 := by
  classical
  set U : Finset (ZMod q) := univ.filter IsUnit with hU
  have hUcard : U.card = q.totient := by rw [hU, card_units_filter]
  have hm0 : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hm0' : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  set Abar : ℂ := (∑ r ∈ U, A r) / (q.totient : ℂ) with hAbar
  set A' : ZMod q → ℂ := fun r => if IsUnit r then A r - Abar else 0 with hA'
  have hhat : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∑ r, A' r * χ r = ∑ r, A r * χ r := by
    intro χ hχ
    have h0 : ∑ r, χ r = 0 := MulChar.sum_eq_zero_of_ne_one hχ
    have h : ∀ r, A' r * χ r = A r * χ r - Abar * χ r := by
      intro r; by_cases hu : IsUnit r
      · simp only [hA', if_pos hu]; ring
      · simp only [hA', if_neg hu, MulChar.map_nonunit χ hu]; ring
    simp_rw [h]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h0, mul_zero, sub_zero]
  have hhat1 : ∑ r, A' r * (1 : DirichletCharacter ℂ q) r = 0 := by
    have h : ∀ r, A' r * (1 : DirichletCharacter ℂ q) r = if IsUnit r then A r - Abar else 0 := by
      intro r; by_cases hu : IsUnit r
      · simp only [hA', if_pos hu, MulChar.one_apply hu, mul_one]
      · simp only [hA', if_neg hu, zero_mul]
    simp_rw [h]
    rw [← Finset.sum_filter, ← hU, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hUcard,
      hAbar]
    field_simp
    ring
  have hsum : ∑ χ : DirichletCharacter ℂ q, ‖∑ r, A' r * χ r‖ ^ 2 ≤ q.totient * B ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)), hhat1,
      norm_zero, sq, mul_zero, zero_add]
    calc ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ‖∑ r, A' r * χ r‖ ^ 2
        ≤ ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), B ^ 2 := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hχ1 : χ ≠ 1 := Finset.ne_of_mem_erase hχ
          rw [hhat χ hχ1]
          exact pow_le_pow_left₀ (norm_nonneg _) (hB χ hχ1) 2
      _ = ((univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) * B ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ q.totient * B ^ 2 := by
          gcongr
          have := Finset.card_erase_le (s := (univ : Finset (DirichletCharacter ℂ q))) (a := 1)
          rw [card_chars] at this
          exact_mod_cast this
  have hvar : ∑ r ∈ U, ‖A' r‖ ^ 2 ≤ B ^ 2 := by
    have hP := parseval A'
    rw [hP] at hsum
    exact le_of_mul_le_mul_left hsum hm0
  calc ∑ r ∈ U, ‖A r - Abar‖ ^ 2 = ∑ r ∈ U, ‖A' r‖ ^ 2 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        simp only [hA', if_pos (Finset.mem_filter.mp hr).2]
    _ ≤ B ^ 2 := hvar

/-- Real-valued version: `∑ a² - (∑ a)²/φ(q) ≤ B²` over the reduced residues. -/
lemma variance_real {q : ℕ} [NeZero q] (a : ZMod q → ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ r, (a r : ℂ) * χ r‖ ≤ B) :
    ∑ r ∈ univ.filter IsUnit, a r ^ 2 - (∑ r ∈ univ.filter IsUnit, a r) ^ 2 / q.totient ≤ B ^ 2 := by
  have h := variance_bound (fun r => (a r : ℂ)) B hB0 hB
  set U : Finset (ZMod q) := univ.filter IsUnit with hU
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  set m : ℝ := (∑ r ∈ U, a r) / q.totient with hm
  have hcast : ∀ r, ‖(a r : ℂ) - (∑ s ∈ U, (a s : ℂ)) / (q.totient : ℂ)‖ ^ 2 = (a r - m) ^ 2 := by
    intro r
    have e : ((a r - m : ℝ) : ℂ) = (a r : ℂ) - (∑ s ∈ U, (a s : ℂ)) / (q.totient : ℂ) := by
      rw [hm]; push_cast; ring
    rw [← e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [hcast] at h
  have hUc : (U.card : ℝ) = q.totient := by rw [hU, card_units_filter]
  have h2 : ∑ r ∈ U, (a r - m) ^ 2 = ∑ r ∈ U, a r ^ 2 - 2 * m * ∑ r ∈ U, a r + U.card * m ^ 2 := by
    have : ∀ r ∈ U, (a r - m) ^ 2 = a r ^ 2 - 2 * m * a r + m ^ 2 := fun r _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
  have h3 : 2 * m * ∑ r ∈ U, a r - U.card * m ^ 2 = (∑ r ∈ U, a r) ^ 2 / q.totient := by
    rw [hUc, hm]; field_simp; ring
  linarith

/-- The core estimate for the shifted-correlation variance at `q = p²`. -/
lemma var_core (hBig : BigQBound) {N p M : ℕ} (hp : p.Prime) (hN : 10 ^ 16 ≤ N)
    (hpN : (p ^ 2) ^ 2 ≤ N) (hMN : M ≤ N) (hM4 : N ^ 3 < M ^ 4) :
    (∑ h ∈ Icc 1 ((M - 1) / p ^ 2), ∑ n ∈ range (M - p ^ 2 * h),
        (fun n : ℕ => if p ∣ n then (0 : ℝ) else ArithmeticFunction.vonMangoldt n) n *
        (fun n : ℕ => if p ∣ n then (0 : ℝ) else ArithmeticFunction.vonMangoldt n) (n + p ^ 2 * h)) -
      (∑ n ∈ (range M).filter (fun n => ¬ p ∣ n), ArithmeticFunction.vonMangoldt n) ^ 2 /
        ((2 : ℝ) * (p : ℝ) * ((p : ℝ) - 1)) ≤ (N : ℝ) * Real.log N ^ 4 / 8 := by
  set f : ℕ → ℝ := fun n : ℕ => if p ∣ n then (0 : ℝ) else ArithmeticFunction.vonMangoldt n with hf
  have hp2 : 2 ≤ p := hp.two_le
  have hq0 : 0 < p ^ 2 := by positivity
  haveI : NeZero (p ^ 2) := ⟨by positivity⟩
  -- size of M
  have hp3 : p ^ 3 < M := by
    have h1 : (p ^ 3) ^ 4 ≤ N ^ 3 := by
      calc (p ^ 3) ^ 4 = ((p ^ 2) ^ 2) ^ 3 := by ring
        _ ≤ N ^ 3 := Nat.pow_le_pow_left hpN 3
    exact (Nat.pow_lt_pow_iff_left (by norm_num)).mp (lt_of_le_of_lt h1 hM4)
  have hqM : p ^ 2 < M := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by norm_num)) hp3
  have hM8 : 10 ^ 8 + 1 ≤ M := by
    by_contra h
    push_neg at h
    have h1 : M ^ 4 ≤ (10 ^ 8) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : (10 ^ 16) ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hN 3
    have h3 : ((10 : ℕ) ^ 8) ^ 4 ≤ (10 ^ 16) ^ 3 := by norm_num
    omega
  have hq3 : 3 ≤ p ^ 2 := by nlinarith
  rw [corr_eq_pairs f M (p ^ 2) hq0]
  have hsq := sum_sq_fibers f M (p ^ 2)
  -- the residue-class sums
  set a : ZMod (p ^ 2) → ℝ := fun r => ∑ n ∈ (range M).filter (fun n : ℕ => ((n : ZMod (p ^ 2))) = r), f n
    with ha
  have hnu : ∀ n : ℕ, ¬ IsUnit ((n : ZMod (p ^ 2))) → f n = 0 := by
    intro n hn
    have : p ∣ n := by
      rw [ZMod.isUnit_iff_coprime] at hn
      by_contra hpn
      exact hn (Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn).symm)
    simp [hf, this]
  have ha0 : ∀ r : ZMod (p ^ 2), ¬ IsUnit r → a r = 0 := by
    intro r hr
    refine Finset.sum_eq_zero fun n hn => hnu n ?_
    rw [(Finset.mem_filter.mp hn).2]; exact hr
  have hsqU : ∑ r : ZMod (p ^ 2), a r ^ 2 = ∑ r ∈ univ.filter IsUnit, a r ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hr
    · rfl
    · rw [ha0 r hr]; ring
  have hsumU : ∑ r ∈ univ.filter IsUnit, a r =
      ∑ n ∈ (range M).filter (fun n => ¬ p ∣ n), ArithmeticFunction.vonMangoldt n := by
    have h1 : ∑ r ∈ univ.filter IsUnit, a r = ∑ r : ZMod (p ^ 2), a r := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with hr
      · rfl
      · rw [ha0 r hr]
    rw [h1, ha, Finset.sum_fiberwise (range M) (fun n : ℕ => ((n : ZMod (p ^ 2)))) f,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hf]
    split_ifs <;> simp_all
  -- the character bound
  have hchar : ∀ χ : DirichletCharacter ℂ (p ^ 2), χ ≠ 1 →
      ‖∑ r, (a r : ℂ) * χ r‖ ≤ Real.sqrt M * Real.log M ^ 2 / 2 := by
    intro χ hχ
    have h1 : ∑ r, (a r : ℂ) * χ r = ∑ n ∈ range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n := by
      have h2 : ∑ r, (a r : ℂ) * χ r = ∑ n ∈ range M, (f n : ℂ) * χ n := by
        rw [← Finset.sum_fiberwise (range M) (fun n : ℕ => ((n : ZMod (p ^ 2))))
          (fun n => (f n : ℂ) * χ n)]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [ha]; push_cast; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [(Finset.mem_filter.mp hn).2]
      rw [h2]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hpn : p ∣ n
      · have hnu' : ¬ IsUnit ((n : ZMod (p ^ 2))) := by
          rw [ZMod.isUnit_iff_coprime]
          intro hc
          exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd
            (Nat.Coprime.coprime_dvd_right (dvd_pow_self p two_ne_zero) hc).symm hpn)
        rw [MulChar.map_nonunit χ hnu', mul_zero, mul_zero]
      · simp [hf, hpn]
    rw [h1]
    exact char_sum_range_big hBig χ hq3 hM8 hqM hχ
  have hvar := variance_real a _ (by positivity) hchar
  -- totient of p²
  have hφ : ((p ^ 2).totient : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
    rw [Nat.totient_prime_pow hp (by norm_num)]
    have : 1 ≤ p := hp.one_lt.le
    push_cast [Nat.cast_sub this]
    ring
  have hφpos : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    nlinarith
  rw [hφ] at hvar
  rw [hsqU] at hsq
  rw [hsumU] at hvar
  have hf2 : 0 ≤ ∑ n ∈ range M, f n ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  -- numerics
  have hMR : (10 : ℝ) ^ (8 : ℕ) + 1 ≤ (M : ℝ) := by exact_mod_cast hM8
  have hM0 : (0 : ℝ) < M := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hlogMN : Real.log M ≤ Real.log N := Real.log_le_log hM0 hMN'
  have hB2 : (Real.sqrt M * Real.log M ^ 2 / 2) ^ 2 = M * Real.log M ^ 4 / 4 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hM0.le]; ring
  rw [hB2] at hvar
  have hfin : (M : ℝ) * Real.log M ^ 4 ≤ N * Real.log N ^ 4 :=
    mul_le_mul hMN' (pow_le_pow_left₀ hlogM hlogMN 4) (by positivity) (by positivity)
  set S := ∑ n ∈ (range M).filter (fun n => ¬ p ∣ n), ArithmeticFunction.vonMangoldt n
  set P := ∑ x ∈ (range M ×ˢ range M).filter
      (fun x => x.1 < x.2 ∧ ((x.1 : ZMod (p ^ 2)) = (x.2 : ZMod (p ^ 2)))), f x.1 * f x.2
  have hdiv : S ^ 2 / (2 * (p : ℝ) * ((p : ℝ) - 1)) = (S ^ 2 / ((p : ℝ) * ((p : ℝ) - 1))) / 2 := by
    field_simp
  rw [hdiv]
  linarith

end TwistedGRHResidue
end TwistedGRHResidueSection


open Complex MeasureTheory Set Filter Topology

namespace TwistedGRH




lemma norm_cexp_real_I (t : ℝ) : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

/-- Integration by parts for `∫ A e^{iφ}` with `g = φ'` nonvanishing. -/
lemma ibp_osc {A φ g A' g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : ∀ s, HasDerivAt A (A' s) s) (hφ : ∀ s, HasDerivAt φ (g s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s) (hA'c : Continuous A') (hg'c : Continuous g')
    (hg0 : ∀ s ∈ Icc a b, g s ≠ 0) :
    ∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I) =
      ((A b / g b : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ b : ℂ) * Complex.I) -
      ((A a / g a : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ a : ℂ) * Complex.I) -
      ∫ s in a..b, (((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I) *
        Complex.exp ((φ s : ℂ) * Complex.I) := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun s => (hφ s).continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun s => (hA s).continuousAt
  have hud : ∀ s ∈ uIcc a b, HasDerivAt (fun s => ((A s / g s : ℝ) : ℂ) * (-Complex.I))
      ((((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I)) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    exact (((hA s).div (hg s) (hg0 s hs)).ofReal_comp).mul_const (-Complex.I)
  have hvd : ∀ s ∈ uIcc a b, HasDerivAt (fun s => Complex.exp ((φ s : ℂ) * Complex.I))
      (Complex.exp ((φ s : ℂ) * Complex.I) * ((g s : ℂ) * Complex.I)) s := by
    intro s _
    exact (((hφ s).ofReal_comp).mul_const Complex.I).cexp
  have hnum : Continuous (fun s => A' s * g s - A s * g' s) :=
    (hA'c.mul hgc).sub (hAc.mul hg'c)
  have hden : Continuous (fun s => g s ^ 2) := hgc.pow 2
  have hcr : ContinuousOn (fun s => (A' s * g s - A s * g' s) / g s ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hnum.continuousOn.div hden.continuousOn (fun s hs => pow_ne_zero 2 (hg0 s hs))
  have hu'i : IntervalIntegrable
      (fun s => (((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I)) volume a b :=
    ((continuous_ofReal.comp_continuousOn hcr).mul continuousOn_const).intervalIntegrable
  have hv'i : IntervalIntegrable
      (fun s => Complex.exp ((φ s : ℂ) * Complex.I) * ((g s : ℂ) * Complex.I)) volume a b :=
    (by fun_prop : Continuous fun s => Complex.exp ((φ s : ℂ) * Complex.I) *
      ((g s : ℂ) * Complex.I)).intervalIntegrable a b
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hud hvd hu'i hv'i
  have heq : EqOn (fun s => ((A s / g s : ℝ) : ℂ) * (-Complex.I) *
      (Complex.exp ((φ s : ℂ) * Complex.I) * ((g s : ℂ) * Complex.I)))
      (fun s => (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I)) (uIcc a b) := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have hgs : (g s : ℂ) ≠ 0 := by exact_mod_cast hg0 s hs
    simp only
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [intervalIntegral.integral_congr heq] at hparts
  rw [hparts]

/-- `∫ |g'|/g² ≤ 2/λ` when `g'` has constant sign and `|g| ≥ λ`. -/
lemma int_abs_deriv_div_sq_le {g g' : ℝ → ℝ} {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg'c : Continuous g')
    (hsign : (∀ s ∈ Icc a b, 0 ≤ g' s) ∨ (∀ s ∈ Icc a b, g' s ≤ 0))
    (hgl : ∀ s ∈ Icc a b, lam ≤ |g s|) :
    ∫ s in a..b, |g' s| / g s ^ 2 ≤ 2 / lam := by
  have hg0 : ∀ s ∈ Icc a b, g s ≠ 0 := fun s hs h => by
    have := hgl s hs; rw [h, abs_zero] at this; linarith
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  have hrecip : ∀ s ∈ uIcc a b, HasDerivAt (fun s => -(g s)⁻¹) (g' s / g s ^ 2) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have := ((hg s).inv (hg0 s hs)).neg
    convert this using 1
    ring
  have hrc : ContinuousOn (fun s => g' s / g s ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hg'c.continuousOn.div (hgc.pow 2).continuousOn (fun s hs => pow_ne_zero 2 (hg0 s hs))
  have hFTC : ∫ s in a..b, g' s / g s ^ 2 = -(g b)⁻¹ - -(g a)⁻¹ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hrecip hrc.intervalIntegrable
  have hinv : ∀ s ∈ Icc a b, |(g s)⁻¹| ≤ 1 / lam := by
    intro s hs
    rw [abs_inv, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one hlam (hgl s hs)
  obtain ⟨hb1, hb2⟩ := abs_le.mp (hinv b ⟨hab, le_rfl⟩)
  obtain ⟨ha1, ha2⟩ := abs_le.mp (hinv a ⟨le_rfl, hab⟩)
  have h2 : 2 / lam = 1 / lam + 1 / lam := by ring
  rcases hsign with hpos | hneg
  · have : ∫ s in a..b, |g' s| / g s ^ 2 = ∫ s in a..b, g' s / g s ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hab] at hs
      simp only [abs_of_nonneg (hpos s hs)]
    rw [this, hFTC]
    linarith
  · have : ∫ s in a..b, |g' s| / g s ^ 2 = -∫ s in a..b, g' s / g s ^ 2 := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hab] at hs
      simp only [abs_of_nonpos (hneg s hs), neg_div]
    rw [this, hFTC]
    linarith

/-- First-derivative test: if `φ'` is monotone with `|φ'| ≥ λ` on `[a, b]`, then
`|∫ A e^{iφ}| ≤ (4 sup|A| + ∫|A'|)/λ`. -/
theorem vdc_first {A φ g A' g' : ℝ → ℝ} {a b lam MA VA : ℝ} (hab : a ≤ b)
    (hA : ∀ s, HasDerivAt A (A' s) s) (hφ : ∀ s, HasDerivAt φ (g s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s) (hA'c : Continuous A') (hg'c : Continuous g')
    (hlam : 0 < lam)
    (hsign : (∀ s ∈ Icc a b, 0 ≤ g' s) ∨ (∀ s ∈ Icc a b, g' s ≤ 0))
    (hgl : ∀ s ∈ Icc a b, lam ≤ |g s|)
    (hMA : ∀ s ∈ Icc a b, |A s| ≤ MA)
    (hVA : ∫ s in a..b, |A' s| ≤ VA) :
    ‖∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I)‖ ≤ (4 * MA + VA) / lam := by
  have hg0 : ∀ s ∈ Icc a b, g s ≠ 0 := fun s hs h => by
    have := hgl s hs; rw [h, abs_zero] at this; linarith
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun s => (hφ s).continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun s => (hA s).continuousAt
  have hMA0 : 0 ≤ MA := (abs_nonneg _).trans (hMA a ⟨le_rfl, hab⟩)
  rw [ibp_osc hab hA hφ hg hA'c hg'c hg0]
  have hnu : ∀ s ∈ Icc a b, ‖((A s / g s : ℝ) : ℂ) * (-Complex.I) *
      Complex.exp ((φ s : ℂ) * Complex.I)‖ ≤ MA / lam := by
    intro s hs
    rw [norm_mul, norm_cexp_real_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_neg, Complex.norm_I, mul_one, abs_div]
    rw [div_le_div_iff₀ (abs_pos.mpr (hg0 s hs)) hlam]
    exact mul_le_mul (hMA s hs) (hgl s hs) hlam.le hMA0
  have hpt : ∀ s ∈ Icc a b, ‖(((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I) *
      Complex.exp ((φ s : ℂ) * Complex.I)‖ ≤ |A' s| / lam + MA * (|g' s| / g s ^ 2) := by
    intro s hs
    have hgs := hg0 s hs
    have hga : 0 < |g s| := abs_pos.mpr hgs
    rw [norm_mul, norm_cexp_real_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_neg, Complex.norm_I, mul_one]
    have hsq : 0 < g s ^ 2 := by positivity
    rw [abs_div, abs_of_pos hsq]
    have h1 : |A' s * g s - A s * g' s| ≤ |A' s| * |g s| + |A s| * |g' s| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
    have h2 : |A' s| * |g s| / g s ^ 2 = |A' s| / |g s| := by
      rw [← sq_abs (g s)]; field_simp
    have h3 : |A' s| / |g s| ≤ |A' s| / lam :=
      div_le_div_of_nonneg_left (abs_nonneg _) hlam (hgl s hs)
    have h4 : |A s| * |g' s| / g s ^ 2 ≤ MA * (|g' s| / g s ^ 2) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (hMA s hs) (by positivity)
    calc |A' s * g s - A s * g' s| / g s ^ 2
        ≤ (|A' s| * |g s| + |A s| * |g' s|) / g s ^ 2 := div_le_div_of_nonneg_right h1 hsq.le
      _ = |A' s| * |g s| / g s ^ 2 + |A s| * |g' s| / g s ^ 2 := by rw [add_div]
      _ ≤ _ := by rw [h2]; linarith
  have habsint := int_abs_deriv_div_sq_le hab hlam hg hg'c hsign hgl
  have hi1 : IntervalIntegrable (fun s => |A' s| / lam) volume a b :=
    (hA'c.abs.div_const lam).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun s => MA * (|g' s| / g s ^ 2)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact continuousOn_const.mul (hg'c.abs.continuousOn.div (hgc.pow 2).continuousOn
      (fun s hs => pow_ne_zero 2 (hg0 s hs)))
  have hnum : Continuous (fun s => A' s * g s - A s * g' s) :=
    (hA'c.mul hgc).sub (hAc.mul hg'c)
  have hden : Continuous (fun s => g s ^ 2) := hgc.pow 2
  have hcr : ContinuousOn (fun s => (A' s * g s - A s * g' s) / g s ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hnum.continuousOn.div hden.continuousOn (fun s hs => pow_ne_zero 2 (hg0 s hs))
  have hint : ‖∫ s in a..b, (((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I) *
      Complex.exp ((φ s : ℂ) * Complex.I)‖ ≤ VA / lam + MA * (2 / lam) := by
    calc _ ≤ ∫ s in a..b, ‖(((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I) *
          Complex.exp ((φ s : ℂ) * Complex.I)‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ s in a..b, (|A' s| / lam + MA * (|g' s| / g s ^ 2)) := by
          refine intervalIntegral.integral_mono_on hab ?_ (hi1.add hi2) hpt
          refine ContinuousOn.intervalIntegrable ?_
          refine ContinuousOn.norm ?_
          exact ((continuous_ofReal.comp_continuousOn hcr).mul continuousOn_const).mul
            (by fun_prop)
      _ = (∫ s in a..b, |A' s|) / lam + MA * ∫ s in a..b, |g' s| / g s ^ 2 := by
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_div,
            intervalIntegral.integral_const_mul]
      _ ≤ VA / lam + MA * (2 / lam) := by gcongr
  calc _ ≤ ‖((A b / g b : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ b : ℂ) * Complex.I)‖ +
        ‖((A a / g a : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ a : ℂ) * Complex.I)‖ +
        ‖∫ s in a..b, (((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I) *
          Complex.exp ((φ s : ℂ) * Complex.I)‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ MA / lam + MA / lam + (VA / lam + MA * (2 / lam)) := by
        gcongr
        · exact hnu b ⟨hab, le_rfl⟩
        · exact hnu a ⟨le_rfl, hab⟩
    _ = (4 * MA + VA) / lam := by ring


/-- A crossing point of a monotone continuous function. -/
lemma exists_cross {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hgc : Continuous g)
    (hmono : MonotoneOn g (Icc a b)) (L : ℝ) :
    ∃ c ∈ Icc a b, (c = a ∨ ∀ s ∈ Icc a c, g s ≤ L) ∧ (c = b ∨ ∀ s ∈ Icc c b, L ≤ g s) := by
  by_cases h1 : L ≤ g a
  · refine ⟨a, ⟨le_rfl, hab⟩, Or.inl rfl, Or.inr fun s hs => h1.trans
      (hmono ⟨le_rfl, hab⟩ hs hs.1)⟩
  by_cases h2 : g b ≤ L
  · refine ⟨b, ⟨hab, le_rfl⟩, Or.inr fun s hs => (hmono hs ⟨hab, le_rfl⟩ hs.2).trans h2,
      Or.inl rfl⟩
  push_neg at h1 h2
  obtain ⟨c, hc, hgc'⟩ := intermediate_value_Icc hab hgc.continuousOn ⟨h1.le, h2.le⟩
  refine ⟨c, hc, Or.inr fun s hs => ?_, Or.inr fun s hs => ?_⟩
  · rw [← hgc']; exact hmono ⟨hs.1, hs.2.trans hc.2⟩ hc hs.2
  · rw [← hgc']; exact hmono hc ⟨hc.1.trans hs.1, hs.2⟩ hs.1

/-- Second-derivative test: if `φ'' ≥ μ > 0` on `[a, b]`, then
`|∫ A e^{iφ}| ≤ (10 sup|A| + 2∫|A'|)/√μ`. -/
theorem vdc_second {A φ g A' g' : ℝ → ℝ} {a b mu MA VA : ℝ} (hab : a ≤ b)
    (hA : ∀ s, HasDerivAt A (A' s) s) (hφ : ∀ s, HasDerivAt φ (g s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s) (hA'c : Continuous A') (hg'c : Continuous g')
    (hmu : 0 < mu) (hg2 : ∀ s ∈ Icc a b, mu ≤ g' s)
    (hMA : ∀ s ∈ Icc a b, |A s| ≤ MA)
    (hVA : ∫ s in a..b, |A' s| ≤ VA) :
    ‖∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I)‖ ≤
      (10 * MA + 2 * VA) / Real.sqrt mu := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun s => (hφ s).continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun s => (hA s).continuousAt
  have hMA0 : 0 ≤ MA := (abs_nonneg _).trans (hMA a ⟨le_rfl, hab⟩)
  set ε := Real.sqrt mu with hε
  have hε0 : 0 < ε := Real.sqrt_pos.mpr hmu
  -- g - mu * s is monotone on [a, b]
  have hdg : ∀ s, HasDerivAt (fun s => g s - mu * s) (g' s - mu) s := by
    intro s
    have h1 : HasDerivAt (fun s => g s - mu * s) (g' s - mu * 1) s :=
      (hg s).sub ((hasDerivAt_id' s).const_mul mu)
    rw [mul_one] at h1
    exact h1
  have hmono2 : MonotoneOn (fun s => g s - mu * s) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      ((hgc.sub (continuous_const.mul continuous_id)).continuousOn) ?_ ?_
    · intro s _
      exact (hdg s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hdg s).deriv]
      have := hg2 s ⟨hs.1.le, hs.2.le⟩
      linarith
  have hmono : MonotoneOn g (Icc a b) := by
    intro x hx y hy hxy
    have := hmono2 hx hy hxy
    simp only at this
    nlinarith
  have hVA0 : 0 ≤ ∫ s in a..b, |A' s| :=
    intervalIntegral.integral_nonneg hab (fun s _ => abs_nonneg _)
  have hsub : ∀ c d, a ≤ c → c ≤ d → d ≤ b → ∫ s in c..d, |A' s| ≤ VA := by
    intro c d hac hcd hdb
    refine le_trans ?_ hVA
    exact intervalIntegral.integral_mono_interval hac hcd hdb
      (Filter.Eventually.of_forall fun s => abs_nonneg _) (hA'c.abs.intervalIntegrable a b)
  set F : ℝ → ℂ := fun s => (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I) with hF
  have hFc : Continuous F := by simp only [hF]; fun_prop
  have hFi : ∀ c d, IntervalIntegrable F volume c d := fun c d => hFc.intervalIntegrable c d
  have hnF : ∀ s ∈ Icc a b, ‖F s‖ ≤ MA := by
    intro s hs
    simp only [hF, norm_mul, norm_cexp_real_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hMA s hs
  -- the first-derivative piece
  have hpiece : ∀ c d, a ≤ c → c ≤ d → d ≤ b → (∀ s ∈ Icc c d, ε ≤ |g s|) →
      ‖∫ s in c..d, F s‖ ≤ (4 * MA + VA) / ε := by
    intro c d hac hcd hdb hgl
    exact vdc_first hcd hA hφ hg hA'c hg'c hε0
      (Or.inl fun s hs => (hmu.le.trans (hg2 s ⟨hac.trans hs.1, hs.2.trans hdb⟩)))
      hgl (fun s hs => hMA s ⟨hac.trans hs.1, hs.2.trans hdb⟩) (hsub c d hac hcd hdb)
  have hbound0 : 0 ≤ (4 * MA + VA) / ε := by
    have : 0 ≤ VA := hVA0.trans hVA
    positivity
  -- crossing points
  obtain ⟨c1, hc1, hL1, hR1⟩ := exists_cross hab hgc hmono (-ε)
  obtain ⟨c2, hc2, hL2, hR2⟩ := exists_cross hc1.2 hgc (hmono.mono (Icc_subset_Icc hc1.1 le_rfl)) ε
  -- left piece
  have hleft : ‖∫ s in a..c1, F s‖ ≤ (4 * MA + VA) / ε := by
    rcases hL1 with h | h
    · rw [h, intervalIntegral.integral_same, norm_zero]; exact hbound0
    · refine hpiece a c1 le_rfl hc1.1 hc1.2 fun s hs => ?_
      have := h s hs
      rw [abs_of_neg (by linarith)]; linarith
  have hright : ‖∫ s in c2..b, F s‖ ≤ (4 * MA + VA) / ε := by
    rcases hR2 with h | h
    · rw [h, intervalIntegral.integral_same, norm_zero]; exact hbound0
    · refine hpiece c2 b (hc1.1.trans hc2.1) hc2.2 le_rfl fun s hs => ?_
      have := h s hs
      rw [abs_of_pos (by linarith)]; exact this
  -- middle piece
  have hlen : c2 - c1 ≤ 2 / ε := by
    rcases eq_or_lt_of_le hc2.1 with heq | hlt
    · rw [← heq, sub_self]; positivity
    · have hg1 : -ε ≤ g c1 := by
        rcases hR1 with h | h
        · exfalso; have := hc2.2; rw [h] at hlt; linarith
        · exact h c1 ⟨le_rfl, hc1.2⟩
      have hg2' : g c2 ≤ ε := by
        rcases hL2 with h | h
        · exfalso; rw [h] at hlt; exact lt_irrefl _ hlt
        · exact h c2 ⟨hc2.1, le_rfl⟩
      have hm := hmono2 ⟨hc1.1, hc1.2⟩ ⟨hc1.1.trans hc2.1, hc2.2⟩ hc2.1
      simp only at hm
      have hmu_eq : mu = ε * ε := by rw [hε, Real.mul_self_sqrt hmu.le]
      rw [le_div_iff₀ hε0]
      nlinarith
  have hmid : ‖∫ s in c1..c2, F s‖ ≤ MA * (2 / ε) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := c1) (b := c2) (C := MA)
      (f := F) (fun s hs => by
        rw [uIoc_of_le hc2.1] at hs
        exact hnF s ⟨hc1.1.trans hs.1.le, hs.2.trans hc2.2⟩)
    rw [abs_of_nonneg (by linarith [hc2.1])] at h
    exact h.trans (mul_le_mul_of_nonneg_left hlen hMA0)
  have hsplit : ∫ s in a..b, F s = (∫ s in a..c1, F s) + (∫ s in c1..c2, F s) + ∫ s in c2..b, F s := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hFi a c1) (hFi c1 c2),
      intervalIntegral.integral_add_adjacent_intervals (hFi a c2) (hFi c2 b)]
  calc ‖∫ s in a..b, F s‖ ≤ ‖∫ s in a..c1, F s‖ + ‖∫ s in c1..c2, F s‖ + ‖∫ s in c2..b, F s‖ := by
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ (4 * MA + VA) / ε + MA * (2 / ε) + (4 * MA + VA) / ε := by gcongr
    _ = (10 * MA + 2 * VA) / ε := by ring





/-- Truncated power `max u 0 ^ n`. -/
noncomputable def tpow (n : ℕ) (u : ℝ) : ℝ := (max u 0) ^ n

lemma continuous_tpow (n : ℕ) : Continuous (tpow n) :=
  (continuous_id.max continuous_const).pow n

lemma tpow_nonneg (n : ℕ) (u : ℝ) : 0 ≤ tpow n u := pow_nonneg (le_max_right _ _) n

lemma tpow_of_nonpos {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ≤ 0) : tpow n u = 0 := by
  unfold tpow; rw [max_eq_right hu]; exact zero_pow (by omega)

lemma tpow_of_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : tpow n u = u ^ n := by
  unfold tpow; rw [max_eq_left hu]

lemma hasDerivAt_tpow {n : ℕ} (hn : 2 ≤ n) (u : ℝ) :
    HasDerivAt (tpow n) ((n : ℝ) * tpow (n - 1) u) u := by
  have hR : HasDerivWithinAt (tpow n) ((n : ℝ) * tpow (n - 1) u) (Ici 0) u := by
    by_cases hu : 0 ≤ u
    · have h := (hasDerivAt_pow n u).hasDerivWithinAt (s := Ici (0 : ℝ))
      rw [tpow_of_nonneg _ hu]
      exact h.congr (fun y hy => tpow_of_nonneg n hy) (tpow_of_nonneg n hu)
    · have hc : u ∉ closure (Ici (0 : ℝ)) := by
        rw [closure_Ici]; simpa using lt_of_not_ge hu
      exact HasFDerivWithinAt.of_notMem_closure hc
  have hL : HasDerivWithinAt (tpow n) ((n : ℝ) * tpow (n - 1) u) (Iic 0) u := by
    by_cases hu : u ≤ 0
    · rw [tpow_of_nonpos (by omega) hu, mul_zero]
      exact (hasDerivWithinAt_const u (Iic (0 : ℝ)) (0 : ℝ)).congr
        (fun y hy => tpow_of_nonpos (by omega) hy) (tpow_of_nonpos (by omega) hu)
    · have hc : u ∉ closure (Iic (0 : ℝ)) := by
        rw [closure_Iic]; simpa using lt_of_not_ge hu
      exact HasFDerivWithinAt.of_notMem_closure hc
  have h := hL.union hR
  rw [Iic_union_Ici] at h
  exact hasDerivWithinAt_univ.mp h

/-- `S k` is the `k`-th derivative of the explicit C⁴ step
`S 0 x = (1/120) ∑_{j ≤ 5} (-1)^j (5 choose j) (5x - j)₊⁵` (integrated cardinal B-spline):
`0` for `x ≤ 0`, `1` for `x ≥ 1`. Only `k ≤ 4` is used; higher `k` are set to `0`. -/
noncomputable def S (k : ℕ) (x : ℝ) : ℝ :=
  if k ≤ 4 then (5 : ℝ) ^ k * ((Nat.descFactorial 5 k : ℝ) / 120) *
    ∑ j ∈ Finset.range 6, (-1 : ℝ) ^ j * (Nat.choose 5 j : ℝ) * tpow (5 - k) (5 * x - j) else 0

lemma S_formula {k : ℕ} (hk : k ≤ 4) : S k = fun x => (5 : ℝ) ^ k *
    ((Nat.descFactorial 5 k : ℝ) / 120) *
    ∑ j ∈ Finset.range 6, (-1 : ℝ) ^ j * (Nat.choose 5 j : ℝ) * tpow (5 - k) (5 * x - j) := by
  funext x; simp only [S, if_pos hk]

lemma hasDerivAt_S (k : ℕ) (x : ℝ) (hk : k ≤ 3 := by omega) :
    HasDerivAt (S k) (S (k + 1) x) x := by
  have hn : 2 ≤ 5 - k := by omega
  have hlin : ∀ j : ℕ, HasDerivAt (fun x : ℝ => 5 * x - (j : ℝ)) 5 x := fun j => by
    simpa using ((hasDerivAt_id x).const_mul (5 : ℝ)).sub_const (j : ℝ)
  have hterm : ∀ j ∈ Finset.range 6, HasDerivAt
      (fun x : ℝ => (-1 : ℝ) ^ j * (Nat.choose 5 j : ℝ) * tpow (5 - k) (5 * x - j))
      ((-1 : ℝ) ^ j * (Nat.choose 5 j : ℝ) *
        (((5 - k : ℕ) : ℝ) * tpow (5 - k - 1) (5 * x - j) * 5)) x := by
    intro j _
    have hc := HasDerivAt.comp (h₂ := tpow (5 - k)) (h := fun x : ℝ => 5 * x - (j : ℝ)) x
      (hasDerivAt_tpow hn (5 * x - j)) (hlin j)
    exact hc.const_mul _
  have hsum : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range 6,
        (-1 : ℝ) ^ j * (Nat.choose 5 j : ℝ) * tpow (5 - k) (5 * x - j))
      (∑ j ∈ Finset.range 6, (-1 : ℝ) ^ j * (Nat.choose 5 j : ℝ) *
        (((5 - k : ℕ) : ℝ) * tpow (5 - k - 1) (5 * x - j) * 5)) x :=
    HasDerivAt.sum hterm
  have hfull := hsum.const_mul ((5 : ℝ) ^ k * ((Nat.descFactorial 5 k : ℝ) / 120))
  have hval : (5 : ℝ) ^ k * ((Nat.descFactorial 5 k : ℝ) / 120) *
      (∑ j ∈ Finset.range 6, (-1 : ℝ) ^ j * (Nat.choose 5 j : ℝ) *
        (((5 - k : ℕ) : ℝ) * tpow (5 - k - 1) (5 * x - j) * 5)) = S (k + 1) x := by
    simp only [S, if_pos (show k + 1 ≤ 4 by omega)]
    rw [Nat.descFactorial_succ, show 5 - (k + 1) = 5 - k - 1 by omega, Nat.cast_mul,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [S_formula (show k ≤ 4 by omega)]
  exact hfull.congr_deriv hval

lemma continuous_S (k : ℕ) : Continuous (S k) := by
  by_cases hk : k ≤ 4
  · rw [S_formula hk]
    have h : ∀ j ∈ Finset.range 6, Continuous
        (fun x : ℝ => (-1 : ℝ) ^ j * (Nat.choose 5 j : ℝ) * tpow (5 - k) (5 * x - j)) :=
      fun j _ => continuous_const.mul
        ((continuous_tpow _).comp ((continuous_const.mul continuous_id).sub continuous_const))
    exact continuous_const.mul (continuous_finsetSum (Finset.range 6) h)
  · have : S k = fun _ => 0 := by funext x; simp only [S, if_neg hk]
    rw [this]; exact continuous_const

lemma S_eq_zero_of_nonpos (k : ℕ) {x : ℝ} (hx : x ≤ 0) : S k x = 0 := by
  by_cases hk : k ≤ 4
  · rw [S_formula hk]
    simp only
    rw [Finset.sum_eq_zero, mul_zero]
    intro j _
    rw [tpow_of_nonpos (by omega) (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith), mul_zero]
  · simp only [S, if_neg hk]

lemma S_eq_zero_of_neg (k : ℕ) : ∀ x < 0, S k x = 0 := fun x hx => S_eq_zero_of_nonpos k hx.le

lemma S_eq_of_ge_one (k : ℕ) {x : ℝ} (hx : 1 ≤ x) : S k x = if k = 0 then 1 else 0 := by
  by_cases hk : k ≤ 4
  · rw [S_formula hk]
    simp only
    have hnn : ∀ j ∈ Finset.range 6, tpow (5 - k) (5 * x - j) = (5 * x - j) ^ (5 - k) := by
      intro j hj
      have : (j : ℝ) ≤ 5 := by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      exact tpow_of_nonneg _ (by linarith)
    rw [Finset.sum_congr rfl (fun j hj => by rw [hnn j hj])]
    interval_cases k <;>
      simp [Finset.sum_range_succ, Nat.descFactorial, Nat.choose] <;> ring
  · simp only [S, if_neg hk]
    rw [if_neg (by omega)]

lemma S_eq_of_gt_one (k : ℕ) : ∀ x > 1, S k x = if k = 0 then 1 else 0 :=
  fun x hx => S_eq_of_ge_one k hx.le

lemma S_eq_zero_outside {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) : S k x = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · exact S_eq_zero_of_neg k x h
  · rw [S_eq_of_gt_one k x h, if_neg (by omega)]

/-- The cardinal B-spline of degree four (times 24) is nonnegative. -/
lemma M5_nonneg (y : ℝ) : 0 ≤ tpow 4 y - 5 * tpow 4 (y - 1) + 10 * tpow 4 (y - 2) -
    10 * tpow 4 (y - 3) + 5 * tpow 4 (y - 4) - tpow 4 (y - 5) := by
  have h4 : (1 : ℕ) ≤ 4 := by norm_num
  rcases le_or_gt y 0 with h0 | h0
  · rw [tpow_of_nonpos h4 h0, tpow_of_nonpos h4 (by linarith), tpow_of_nonpos h4 (by linarith),
      tpow_of_nonpos h4 (by linarith), tpow_of_nonpos h4 (by linarith),
      tpow_of_nonpos h4 (by linarith)]
    norm_num
  rcases le_or_gt y 1 with h1 | h1
  · rw [tpow_of_nonneg 4 h0.le, tpow_of_nonpos h4 (by linarith), tpow_of_nonpos h4 (by linarith),
      tpow_of_nonpos h4 (by linarith), tpow_of_nonpos h4 (by linarith),
      tpow_of_nonpos h4 (by linarith)]
    have : 0 ≤ y ^ 4 := by positivity
    linarith
  rcases le_or_gt y 2 with h2 | h2
  · rw [tpow_of_nonneg 4 h0.le, tpow_of_nonneg 4 (show 0 ≤ y - 1 by linarith),
      tpow_of_nonpos h4 (by linarith), tpow_of_nonpos h4 (by linarith),
      tpow_of_nonpos h4 (by linarith), tpow_of_nonpos h4 (by linarith)]
    set u := y - 1 with hu
    have hu0 : 0 ≤ u := by linarith
    have hu1 : u ≤ 1 := by linarith
    have hy' : y = 1 + u := by linarith
    have e : y ^ 4 - 5 * u ^ 4 = 1 + 4 * u + 6 * u ^ 2 + 4 * u ^ 3 - 4 * u ^ 4 := by
      rw [hy']; ring
    have h43 : u ^ 4 ≤ u ^ 3 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
    have : 0 ≤ u ^ 2 := by positivity
    have : 0 ≤ u ^ 3 := by positivity
    nlinarith
  rcases le_or_gt y 3 with h3 | h3
  · rw [tpow_of_nonneg 4 h0.le, tpow_of_nonneg 4 (show 0 ≤ y - 1 by linarith),
      tpow_of_nonneg 4 (show 0 ≤ y - 2 by linarith), tpow_of_nonpos h4 (by linarith),
      tpow_of_nonpos h4 (by linarith), tpow_of_nonpos h4 (by linarith)]
    set u := y - 2 with hu
    have hu0 : 0 ≤ u := by linarith
    have hu1 : u ≤ 1 := by linarith
    have hy' : y = 2 + u := by linarith
    have e : y ^ 4 - 5 * (y - 1) ^ 4 + 10 * u ^ 4 =
        11 + 12 * u - 6 * u ^ 2 - 12 * u ^ 3 + 6 * u ^ 4 := by rw [hy']; ring
    have h2' : u ^ 2 ≤ u := by nlinarith
    have h3' : u ^ 3 ≤ u := by nlinarith [pow_le_pow_of_le_one hu0 hu1 (show 1 ≤ 3 by norm_num)]
    have : 0 ≤ u ^ 4 := by positivity
    nlinarith
  rcases le_or_gt y 4 with h4' | h4'
  · rw [tpow_of_nonneg 4 h0.le, tpow_of_nonneg 4 (show 0 ≤ y - 1 by linarith),
      tpow_of_nonneg 4 (show 0 ≤ y - 2 by linarith), tpow_of_nonneg 4 (show 0 ≤ y - 3 by linarith),
      tpow_of_nonpos h4 (by linarith), tpow_of_nonpos h4 (by linarith)]
    set v := 4 - y with hv
    have hv0 : 0 ≤ v := by linarith
    have hv1 : v ≤ 1 := by linarith
    have hy' : y = 4 - v := by linarith
    have e : y ^ 4 - 5 * (y - 1) ^ 4 + 10 * (y - 2) ^ 4 - 10 * (y - 3) ^ 4 =
        1 + 4 * v + 6 * v ^ 2 + 4 * v ^ 3 - 4 * v ^ 4 := by rw [hy']; ring
    have h43 : v ^ 4 ≤ v ^ 3 := pow_le_pow_of_le_one hv0 hv1 (by norm_num)
    have : 0 ≤ v ^ 2 := by positivity
    have : 0 ≤ v ^ 3 := by positivity
    nlinarith
  rcases le_or_gt y 5 with h5 | h5
  · rw [tpow_of_nonneg 4 h0.le, tpow_of_nonneg 4 (show 0 ≤ y - 1 by linarith),
      tpow_of_nonneg 4 (show 0 ≤ y - 2 by linarith), tpow_of_nonneg 4 (show 0 ≤ y - 3 by linarith),
      tpow_of_nonneg 4 (show 0 ≤ y - 4 by linarith), tpow_of_nonpos h4 (by linarith)]
    have e : y ^ 4 - 5 * (y - 1) ^ 4 + 10 * (y - 2) ^ 4 - 10 * (y - 3) ^ 4 + 5 * (y - 4) ^ 4 - 0 =
        (5 - y) ^ 4 := by ring
    rw [e]; positivity
  · rw [tpow_of_nonneg 4 h0.le, tpow_of_nonneg 4 (show 0 ≤ y - 1 by linarith),
      tpow_of_nonneg 4 (show 0 ≤ y - 2 by linarith), tpow_of_nonneg 4 (show 0 ≤ y - 3 by linarith),
      tpow_of_nonneg 4 (show 0 ≤ y - 4 by linarith), tpow_of_nonneg 4 (show 0 ≤ y - 5 by linarith)]
    have e : y ^ 4 - 5 * (y - 1) ^ 4 + 10 * (y - 2) ^ 4 - 10 * (y - 3) ^ 4 + 5 * (y - 4) ^ 4 -
        (y - 5) ^ 4 = 0 := by ring
    rw [e]

/-- The cardinal B-spline is nonnegative: `S 1 ≥ 0`. -/
lemma S1_nonneg (x : ℝ) : 0 ≤ S 1 x := by
  have e : S 1 x = 25 / 120 * (tpow 4 (5 * x) - 5 * tpow 4 (5 * x - 1) +
      10 * tpow 4 (5 * x - 2) - 10 * tpow 4 (5 * x - 3) + 5 * tpow 4 (5 * x - 4) -
      tpow 4 (5 * x - 5)) := by
    simp only [S, if_pos (show 1 ≤ 4 by norm_num), Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.descFactorial, Nat.choose]
    ring
  rw [e]
  exact mul_nonneg (by norm_num) (M5_nonneg (5 * x))

lemma S0_monotone : Monotone (S 0) := by
  apply monotone_of_deriv_nonneg (fun x => (hasDerivAt_S 0 x).differentiableAt)
  intro x
  rw [(hasDerivAt_S 0 x).deriv]
  exact S1_nonneg x

/-- Explicit bound on the first three derivatives of the step. -/
lemma S_bound : ∀ k ≤ 3, ∀ x, |S k x| ≤ 50000 := by
  intro k hk x
  rcases le_or_gt x 0 with h0 | h0
  · rw [S_eq_zero_of_nonpos k h0, abs_zero]; norm_num
  rcases le_or_gt 1 x with h1 | h1
  · rw [S_eq_of_ge_one k h1]; split_ifs <;> norm_num
  have hb : ∀ j : ℕ, tpow (5 - k) (5 * x - j) ≤ 5 ^ (5 - k) := by
    intro j
    unfold tpow
    apply pow_le_pow_left₀ (le_max_right _ _)
    apply max_le _ (by norm_num)
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  rw [S_formula (by omega)]
  simp only
  rw [abs_mul]
  have hsum : |∑ j ∈ Finset.range 6, (-1 : ℝ) ^ j * (Nat.choose 5 j : ℝ) * tpow (5 - k) (5 * x - j)| ≤
      ∑ j ∈ Finset.range 6, (Nat.choose 5 j : ℝ) * 5 ^ (5 - k) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
      abs_of_nonneg (tpow_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hb j) (Nat.cast_nonneg _)
  have hc0 : 0 ≤ |(5 : ℝ) ^ k * ((Nat.descFactorial 5 k : ℝ) / 120)| := abs_nonneg _
  calc _ ≤ |(5 : ℝ) ^ k * ((Nat.descFactorial 5 k : ℝ) / 120)| *
        ∑ j ∈ Finset.range 6, (Nat.choose 5 j : ℝ) * 5 ^ (5 - k) := mul_le_mul_of_nonneg_left hsum hc0
    _ ≤ 50000 := by
      interval_cases k <;> simp [Finset.sum_range_succ, Nat.descFactorial, Nat.choose] <;> norm_num

lemma exists_S_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ k ≤ 3, ∀ x, |S k x| ≤ C :=
  ⟨50000, by norm_num, S_bound⟩

/-- The smooth cutoff weight: `0` below `3/2`, `1` on `[2, N - H]`, `0` above `N`. -/
noncomputable def wt (N H t : ℝ) : ℝ := S 0 (2 * t - 3) * S 0 ((N - t) / H)

/-- Its first three derivatives. -/
noncomputable def W1 (N H t : ℝ) : ℝ :=
  2 * S 1 (2 * t - 3) * S 0 ((N - t) / H) - (1 / H) * (S 0 (2 * t - 3) * S 1 ((N - t) / H))
noncomputable def W2 (N H t : ℝ) : ℝ :=
  4 * S 2 (2 * t - 3) * S 0 ((N - t) / H) - (4 / H) * (S 1 (2 * t - 3) * S 1 ((N - t) / H)) +
    (1 / H ^ 2) * (S 0 (2 * t - 3) * S 2 ((N - t) / H))
noncomputable def W3 (N H t : ℝ) : ℝ :=
  8 * S 3 (2 * t - 3) * S 0 ((N - t) / H) - (12 / H) * (S 2 (2 * t - 3) * S 1 ((N - t) / H)) +
    (6 / H ^ 2) * (S 1 (2 * t - 3) * S 2 ((N - t) / H)) -
    (1 / H ^ 3) * (S 0 (2 * t - 3) * S 3 ((N - t) / H))

lemma hasDerivAt_Su (k : ℕ) (t : ℝ) (hk : k ≤ 3 := by omega) :
    HasDerivAt (fun t => S k (2 * t - 3)) (S (k + 1) (2 * t - 3) * 2) t := by
  have hu : HasDerivAt (fun t : ℝ => 2 * t - 3) 2 t :=
    (((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const 3).congr_deriv (mul_one 2)
  have h := HasDerivAt.comp (h₂ := S k) (h := fun t : ℝ => 2 * t - 3) t
    (hasDerivAt_S k (2 * t - 3) hk) hu
  exact h

lemma hasDerivAt_Sv (k : ℕ) (N H t : ℝ) (hk : k ≤ 3 := by omega) :
    HasDerivAt (fun t => S k ((N - t) / H)) (S (k + 1) ((N - t) / H) * (-(1 / H))) t := by
  have hv : HasDerivAt (fun t : ℝ => (N - t) / H) (-(1 / H)) t :=
    (((hasDerivAt_id' t).const_sub N).div_const H).congr_deriv (by ring)
  have h := HasDerivAt.comp (h₂ := S k) (h := fun t : ℝ => (N - t) / H) t
    (hasDerivAt_S k ((N - t) / H) hk) hv
  exact h

lemma hasDerivAt_wt (N H t : ℝ) : HasDerivAt (wt N H) (W1 N H t) t := by
  have h := (hasDerivAt_Su 0 t).mul (hasDerivAt_Sv 0 N H t)
  convert h using 1
  · funext x; simp only [wt, Pi.mul_apply]
  · simp only [W1, Nat.reduceAdd]; ring

lemma hasDerivAt_W1 (N H t : ℝ) : HasDerivAt (W1 N H) (W2 N H t) t := by
  have h1 := ((hasDerivAt_Su 1 t).mul (hasDerivAt_Sv 0 N H t)).const_mul 2
  have h2 := ((hasDerivAt_Su 0 t).mul (hasDerivAt_Sv 1 N H t)).const_mul (1 / H)
  have h := h1.sub h2
  convert h using 1
  · funext t; simp only [W1, Pi.mul_apply, Pi.sub_apply]; ring
  · simp only [W2, Nat.reduceAdd]; ring

lemma hasDerivAt_W2 (N H t : ℝ) : HasDerivAt (W2 N H) (W3 N H t) t := by
  have h1 := ((hasDerivAt_Su 2 t).mul (hasDerivAt_Sv 0 N H t)).const_mul 4
  have h2 := ((hasDerivAt_Su 1 t).mul (hasDerivAt_Sv 1 N H t)).const_mul (4 / H)
  have h3 := ((hasDerivAt_Su 0 t).mul (hasDerivAt_Sv 2 N H t)).const_mul (1 / H ^ 2)
  have h := (h1.sub h2).add h3
  convert h using 1
  · funext t; simp only [W2, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]; ring
  · simp only [W3, Nat.reduceAdd]; ring


lemma S0_nonneg (x : ℝ) : 0 ≤ S 0 x := by
  have h := S0_monotone (min_le_left x 0)
  rwa [S_eq_zero_of_nonpos 0 (min_le_right x 0)] at h
lemma S0_le_one (x : ℝ) : S 0 x ≤ 1 := by
  have h := S0_monotone (le_max_left x 1)
  rwa [S_eq_of_ge_one 0 (le_max_right x 1), if_pos rfl] at h

lemma S_eq_zero_of_nonpos' (k : ℕ) {x : ℝ} (hx : x < 0) : S k x = 0 := S_eq_zero_of_neg k x hx

lemma wt_nonneg (N H t : ℝ) : 0 ≤ wt N H t := mul_nonneg (S0_nonneg _) (S0_nonneg _)
lemma wt_le_one (N H t : ℝ) : wt N H t ≤ 1 :=
  mul_le_one₀ (S0_le_one _) (S0_nonneg _) (S0_le_one _)

lemma wt_eq_zero_of_le {N H t : ℝ} (ht : t ≤ 3 / 2) : wt N H t = 0 := by
  simp only [wt]
  rw [S_eq_zero_of_nonpos 0 (by linarith), zero_mul]

lemma wt_eq_zero_of_ge {N H t : ℝ} (hH : 0 < H) (ht : N ≤ t) : wt N H t = 0 := by
  simp only [wt]
  rw [S_eq_zero_of_nonpos 0 (div_nonpos_of_nonpos_of_nonneg (by linarith) hH.le), mul_zero]

lemma wt_eq_one {N H t : ℝ} (hH : 0 < H) (h2 : 2 ≤ t) (hNH : t ≤ N - H) : wt N H t = 1 := by
  simp only [wt]
  rw [S_eq_of_ge_one 0 (by linarith), S_eq_of_ge_one 0 (by rw [le_div_iff₀ hH]; linarith),
    if_pos rfl, mul_one]

/-- All the derivatives vanish outside `[3/2, N]`. -/
lemma W_eq_zero_outside {N H t : ℝ} (hH : 0 < H) (ht : t < 3 / 2 ∨ N < t) :
    W1 N H t = 0 ∧ W2 N H t = 0 ∧ W3 N H t = 0 := by
  rcases ht with ht | ht
  · have hu : 2 * t - 3 < 0 := by linarith
    simp only [W1, W2, W3, S_eq_zero_of_neg _ _ hu]
    norm_num
  · have hv : (N - t) / H < 0 := div_neg_of_neg_of_pos (by linarith) hH
    simp only [W1, W2, W3, S_eq_zero_of_neg _ _ hv]
    norm_num

lemma W_bounds {C : ℝ} (hC1 : 1 ≤ C) (hC : ∀ k ≤ 3, ∀ x, |S k x| ≤ C) {N H : ℝ} (hH : 1 ≤ H)
    (t : ℝ) : |W1 N H t| ≤ 3 * C ^ 2 ∧ |W2 N H t| ≤ 9 * C ^ 2 ∧ |W3 N H t| ≤ 27 * C ^ 2 := by
  have hH0 : 0 < H := by linarith
  have b : ∀ k ≤ 3, ∀ j ≤ 3, ∀ x y, |S k x * S j y| ≤ C ^ 2 := by
    intro k hk j hj x y
    rw [abs_mul, sq]
    exact mul_le_mul (hC k hk x) (hC j hj y) (abs_nonneg _) (by linarith)
  have i1 : |1 / H| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact (div_le_one hH0).mpr hH
  have i2 : |1 / H ^ 2| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact (div_le_one (by positivity)).mpr (by nlinarith)
  have i3 : |1 / H ^ 3| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact (div_le_one (by positivity)).mpr (by nlinarith)
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  set u := 2 * t - 3
  set v := (N - t) / H
  have c1 : ∀ (c : ℝ) (k j : ℕ), k ≤ 3 → j ≤ 3 → |c * (S k u * S j v)| ≤ |c| * C ^ 2 := by
    intro c k j hk hj
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (b k hk j hj u v) (abs_nonneg c)
  have h1H : |1 / H| ≤ 1 := i1
  have hH4 : |4 / H| ≤ 4 := by
    rw [show (4 : ℝ) / H = 4 * (1 / H) by ring, abs_mul]; nlinarith [abs_nonneg (1 / H)]
  have hH12 : |12 / H| ≤ 12 := by
    rw [show (12 : ℝ) / H = 12 * (1 / H) by ring, abs_mul]; nlinarith [abs_nonneg (1 / H)]
  have hH6 : |6 / H ^ 2| ≤ 6 := by
    rw [show (6 : ℝ) / H ^ 2 = 6 * (1 / H ^ 2) by ring, abs_mul]; nlinarith [abs_nonneg (1 / H ^ 2)]
  have k2 : |(2 : ℝ)| = 2 := abs_two
  have k4 : |(4 : ℝ)| = 4 := abs_of_pos (by norm_num)
  have k8 : |(8 : ℝ)| = 8 := abs_of_pos (by norm_num)
  have hCs : 0 ≤ C ^ 2 := sq_nonneg C
  refine ⟨?_, ?_, ?_⟩
  · have e1 := c1 2 1 0 (by norm_num) (by norm_num)
    have e2 := c1 (1 / H) 0 1 (by norm_num) (by norm_num)
    have hW : W1 N H t = 2 * (S 1 u * S 0 v) - 1 / H * (S 0 u * S 1 v) := by simp only [W1, u, v]; ring
    rw [hW]
    refine (abs_sub _ _).trans ?_
    nlinarith
  · have e1 := c1 4 2 0 (by norm_num) (by norm_num)
    have e2 := c1 (4 / H) 1 1 (by norm_num) (by norm_num)
    have e3 := c1 (1 / H ^ 2) 0 2 (by norm_num) (by norm_num)
    have hW : W2 N H t = 4 * (S 2 u * S 0 v) - 4 / H * (S 1 u * S 1 v) +
        1 / H ^ 2 * (S 0 u * S 2 v) := by simp only [W2, u, v]; ring
    rw [hW]
    refine (abs_add_le _ _).trans ?_
    have := abs_sub (4 * (S 2 u * S 0 v)) (4 / H * (S 1 u * S 1 v))
    nlinarith
  · have e1 := c1 8 3 0 (by norm_num) (by norm_num)
    have e2 := c1 (12 / H) 2 1 (by norm_num) (by norm_num)
    have e3 := c1 (6 / H ^ 2) 1 2 (by norm_num) (by norm_num)
    have e4 := c1 (1 / H ^ 3) 0 3 (by norm_num) (by norm_num)
    have hW : W3 N H t = 8 * (S 3 u * S 0 v) - 12 / H * (S 2 u * S 1 v) +
        6 / H ^ 2 * (S 1 u * S 2 v) - 1 / H ^ 3 * (S 0 u * S 3 v) := by
      simp only [W3, u, v]; ring
    rw [hW]
    refine (abs_sub _ _).trans ?_
    have h1 := abs_add_le (8 * (S 3 u * S 0 v) - 12 / H * (S 2 u * S 1 v))
      (6 / H ^ 2 * (S 1 u * S 2 v))
    have h2 := abs_sub (8 * (S 3 u * S 0 v)) (12 / H * (S 2 u * S 1 v))
    nlinarith

lemma continuous_W1 (N H : ℝ) : Continuous (W1 N H) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_W1 N H t).continuousAt

lemma continuous_wt (N H : ℝ) : Continuous (wt N H) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_wt N H t).continuousAt

/-- Total variation of the weight on any interval is at most `2`. -/
lemma integral_abs_W1_le {N H c d : ℝ} (hH : 0 < H) (hcd : c ≤ d) :
    ∫ t in c..d, |W1 N H t| ≤ 2 := by
  have hpt : ∀ t, |W1 N H t| ≤ S 1 (2 * t - 3) * 2 + S 1 ((N - t) / H) * (1 / H) := by
    intro t
    simp only [W1]
    have h1 := S1_nonneg (2 * t - 3)
    have h2 := S1_nonneg ((N - t) / H)
    have h3 := S0_nonneg (2 * t - 3)
    have h4 := S0_le_one (2 * t - 3)
    have h5 := S0_nonneg ((N - t) / H)
    have h6 := S0_le_one ((N - t) / H)
    have hH' : 0 < 1 / H := by positivity
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg h1 h5, mul_nonneg h3 h2, mul_le_mul_of_nonneg_left h6 h1,
      mul_le_mul_of_nonneg_right h4 h2, mul_nonneg hH'.le (mul_nonneg h3 h2)]
  have hc1 : Continuous fun t => S 1 (2 * t - 3) * 2 :=
    ((continuous_S 1).comp (by fun_prop : Continuous fun t : ℝ => 2 * t - 3)).mul continuous_const
  have hc2 : Continuous fun t => S 1 ((N - t) / H) * (1 / H) :=
    ((continuous_S 1).comp (by fun_prop : Continuous fun t : ℝ => (N - t) / H)).mul continuous_const
  have hF1 : ∫ t in c..d, S 1 (2 * t - 3) * 2 = S 0 (2 * d - 3) - S 0 (2 * c - 3) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_Su 0 t)
      (hc1.intervalIntegrable c d)
  have hF2 : ∫ t in c..d, S 1 ((N - t) / H) * (1 / H) = S 0 ((N - c) / H) - S 0 ((N - d) / H) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -S 0 ((N - t) / H)) (f' := fun t => S 1 ((N - t) / H) * (1 / H))
      (fun t _ => by
        have h := (hasDerivAt_Sv 0 N H t).neg
        convert h using 1; ring) (hc2.intervalIntegrable c d)
    rw [this]; ring
  calc ∫ t in c..d, |W1 N H t| ≤ ∫ t in c..d, (S 1 (2 * t - 3) * 2 + S 1 ((N - t) / H) * (1 / H)) :=
        intervalIntegral.integral_mono_on hcd ((continuous_W1 N H).abs.intervalIntegrable c d)
          ((hc1.add hc2).intervalIntegrable c d) (fun t _ => hpt t)
    _ = (S 0 (2 * d - 3) - S 0 (2 * c - 3)) + (S 0 ((N - c) / H) - S 0 ((N - d) / H)) := by
        rw [intervalIntegral.integral_add (hc1.intervalIntegrable c d) (hc2.intervalIntegrable c d),
          hF1, hF2]
    _ ≤ 2 := by
        have := S0_le_one (2 * d - 3); have := S0_nonneg (2 * c - 3)
        have := S0_le_one ((N - c) / H); have := S0_nonneg ((N - d) / H)
        linarith

/-- The amplitude `A(s) = w(e^s) e^{s/2}` and its derivative. -/
noncomputable def Amp (N H s : ℝ) : ℝ := wt N H (Real.exp s) * Real.exp (s / 2)
noncomputable def Amp' (N H s : ℝ) : ℝ :=
  W1 N H (Real.exp s) * Real.exp s * Real.exp (s / 2) + wt N H (Real.exp s) * (Real.exp (s / 2) / 2)

lemma hasDerivAt_Amp (N H s : ℝ) : HasDerivAt (Amp N H) (Amp' N H s) s := by
  have h1 : HasDerivAt (fun s => wt N H (Real.exp s)) (W1 N H (Real.exp s) * Real.exp s) s := by
    have h := HasDerivAt.comp (h₂ := wt N H) (h := Real.exp) s (hasDerivAt_wt N H (Real.exp s))
      (Real.hasDerivAt_exp s)
    exact h
  have h2 : HasDerivAt (fun s => Real.exp (s / 2)) (Real.exp (s / 2) / 2) s := by
    have h := HasDerivAt.comp (h₂ := Real.exp) (h := fun s : ℝ => s / 2) s
      (Real.hasDerivAt_exp (s / 2)) ((hasDerivAt_id' s).div_const 2)
    have h' : HasDerivAt (fun s => Real.exp (s / 2)) (Real.exp (s / 2) * (1 / 2)) s := h
    exact h'.congr_deriv (by ring)
  exact h1.mul h2

lemma continuous_Amp' (N H : ℝ) : Continuous (Amp' N H) := by
  have h1 : Continuous fun s => W1 N H (Real.exp s) := (continuous_W1 N H).comp Real.continuous_exp
  have h2 : Continuous fun s => wt N H (Real.exp s) := (continuous_wt N H).comp Real.continuous_exp
  have h3 : Continuous fun s : ℝ => Real.exp (s / 2) :=
    Real.continuous_exp.comp (continuous_id.div_const 2)
  exact ((h1.mul Real.continuous_exp).mul h3).add (h2.mul (h3.div_const 2))

lemma abs_Amp_le (N H s : ℝ) : |Amp N H s| ≤ Real.exp (s / 2) := by
  simp only [Amp]
  rw [abs_mul, abs_of_nonneg (wt_nonneg _ _ _), abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (wt_le_one _ _ _)

/-- `∫_u^v |A'| ≤ 3 e^{v/2}`. -/
lemma integral_abs_Amp'_le {N H u v : ℝ} (hH : 0 < H) (huv : u ≤ v) :
    ∫ s in u..v, |Amp' N H s| ≤ 3 * Real.exp (v / 2) := by
  have hev : ∀ s ∈ Icc u v, Real.exp (s / 2) ≤ Real.exp (v / 2) := fun s hs =>
    Real.exp_le_exp.mpr (by linarith [hs.2])
  have hc1 : Continuous fun s => |W1 N H (Real.exp s)| * Real.exp s :=
    ((continuous_W1 N H).comp Real.continuous_exp).abs.mul Real.continuous_exp
  have hc2 : Continuous fun s : ℝ => Real.exp (s / 2) / 2 :=
    (Real.continuous_exp.comp (continuous_id.div_const 2)).div_const 2
  have hpt : ∀ s ∈ Icc u v, |Amp' N H s| ≤
      Real.exp (v / 2) * (|W1 N H (Real.exp s)| * Real.exp s) + Real.exp (s / 2) / 2 := by
    intro s hs
    simp only [Amp']
    refine (abs_add_le _ _).trans ?_
    have hw := wt_nonneg N H (Real.exp s)
    have hw1 := wt_le_one N H (Real.exp s)
    have he := Real.exp_pos s
    have he2 := Real.exp_pos (s / 2)
    gcongr
    · rw [abs_mul, abs_mul, abs_of_pos he, abs_of_pos he2]
      have := hev s hs
      nlinarith [abs_nonneg (W1 N H (Real.exp s)), mul_nonneg (abs_nonneg (W1 N H (Real.exp s))) he.le]
    · rw [abs_mul, abs_of_nonneg hw, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_left (by positivity) hw1
  have hcov : ∫ s in u..v, |W1 N H (Real.exp s)| * Real.exp s =
      ∫ t in Real.exp u..Real.exp v, |W1 N H t| := by
    have := intervalIntegral.integral_comp_mul_deriv (a := u) (b := v) (f := Real.exp)
      (f' := Real.exp) (g := fun t => |W1 N H t|) (fun s _ => Real.hasDerivAt_exp s)
      Real.continuous_exp.continuousOn (continuous_W1 N H).abs
    simpa only [Function.comp] using this
  have htv := integral_abs_W1_le (N := N) hH (Real.exp_le_exp.mpr huv)
  have hexp : ∫ s in u..v, Real.exp (s / 2) / 2 = Real.exp (v / 2) - Real.exp (u / 2) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v)
      (f := fun s => Real.exp (s / 2)) (f' := fun s => Real.exp (s / 2) / 2)
      (fun s _ => by
        have h := HasDerivAt.comp (h₂ := Real.exp) (h := fun s : ℝ => s / 2) s
          (Real.hasDerivAt_exp (s / 2)) ((hasDerivAt_id' s).div_const 2)
        have h' : HasDerivAt (fun s => Real.exp (s / 2)) (Real.exp (s / 2) * (1 / 2)) s := h
        exact h'.congr_deriv (by ring)) (hc2.intervalIntegrable u v)
    exact this
  calc ∫ s in u..v, |Amp' N H s|
      ≤ ∫ s in u..v, (Real.exp (v / 2) * (|W1 N H (Real.exp s)| * Real.exp s) + Real.exp (s / 2) / 2) :=
        intervalIntegral.integral_mono_on huv ((continuous_Amp' N H).abs.intervalIntegrable u v)
          ((continuous_const.mul hc1).add hc2 |>.intervalIntegrable u v) hpt
    _ = Real.exp (v / 2) * (∫ t in Real.exp u..Real.exp v, |W1 N H t|) +
          (Real.exp (v / 2) - Real.exp (u / 2)) := by
        have hi1 : IntervalIntegrable
            (fun s => Real.exp (v / 2) * (|W1 N H (Real.exp s)| * Real.exp s)) MeasureTheory.volume u v :=
          (continuous_const.mul hc1).intervalIntegrable u v
        rw [intervalIntegral.integral_add hi1 (hc2.intervalIntegrable u v),
          intervalIntegral.integral_const_mul, hcov, hexp]
    _ ≤ Real.exp (v / 2) * 2 + Real.exp (v / 2) := by
        have := Real.exp_pos (u / 2)
        gcongr
        linarith
    _ = 3 * Real.exp (v / 2) := by ring




/-- Second-derivative test with `φ'' ≤ -μ`, by conjugation. -/
theorem vdc_second_neg {A φ g A' g' : ℝ → ℝ} {a b mu MA VA : ℝ} (hab : a ≤ b)
    (hA : ∀ s, HasDerivAt A (A' s) s) (hφ : ∀ s, HasDerivAt φ (g s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s) (hA'c : Continuous A') (hg'c : Continuous g')
    (hmu : 0 < mu) (hg2 : ∀ s ∈ Icc a b, g' s ≤ -mu)
    (hMA : ∀ s ∈ Icc a b, |A s| ≤ MA)
    (hVA : ∫ s in a..b, |A' s| ≤ VA) :
    ‖∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I)‖ ≤
      (10 * MA + 2 * VA) / Real.sqrt mu := by
  have h := vdc_second (φ := fun s => -φ s) (g := fun s => -g s) (g' := fun s => -g' s) hab hA
    (fun s => (hφ s).neg) (fun s => (hg s).neg) hA'c hg'c.neg hmu
    (fun s hs => by have := hg2 s hs; linarith) hMA hVA
  have heq : ∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I) =
      (starRingEnd ℂ) (∫ s in a..b, (A s : ℂ) * Complex.exp (((-φ s : ℝ) : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, ← integral_conj]
    congr 1
    funext s
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast
    ring_nf
  rw [heq, Complex.norm_conj]
  exact h

/-- The oscillatory integral attached to a zero `1/2 + iγ`. -/
noncomputable def Iosc (N H γ c : ℝ) : ℂ :=
  ∫ s in Real.log (3 / 2)..Real.log N, (Amp N H s : ℂ) *
    Complex.exp (((γ * s + c * Real.exp s : ℝ) : ℂ) * Complex.I)

lemma hasDerivAt_phase (γ c s : ℝ) :
    HasDerivAt (fun s => γ * s + c * Real.exp s) (γ + c * Real.exp s) s := by
  have h := ((hasDerivAt_id' s).const_mul γ).add ((Real.hasDerivAt_exp s).const_mul c)
  exact h.congr_deriv (by ring)

lemma hasDerivAt_phase' (γ c s : ℝ) :
    HasDerivAt (fun s => γ + c * Real.exp s) (c * Real.exp s) s := by
  have h := ((Real.hasDerivAt_exp s).const_mul c).const_add γ
  exact h

/-- The per-zero estimate. -/
theorem Iosc_bound {N H γ c : ℝ} (hH : 1 ≤ H) (hN : 2 + H ≤ N) (hγ : γ ≠ 0) :
    ‖Iosc N H γ c‖ ≤ 21 * Real.sqrt N / |γ| +
      (if |γ| < 2 * |c| * N then 32 / Real.sqrt |c| else 0) := by
  have hH0 : 0 < H := by linarith
  have hN0 : 0 < N := by linarith
  set a0 := Real.log (3 / 2) with ha0
  set b0 := Real.log N with hb0
  have hab : a0 ≤ b0 := Real.log_le_log (by norm_num) (by linarith)
  have hγ0 : 0 < |γ| := abs_pos.mpr hγ
  have hsqN : Real.exp (b0 / 2) = Real.sqrt N := by
    rw [hb0, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN0]; ring_nf
  have hMAg : ∀ s ∈ Icc a0 b0, |Amp N H s| ≤ Real.sqrt N := fun s hs =>
    (abs_Amp_le N H s).trans (hsqN ▸ Real.exp_le_exp.mpr (by linarith [hs.2]))
  have hVAg : ∫ s in a0..b0, |Amp' N H s| ≤ 3 * Real.sqrt N := hsqN ▸ integral_abs_Amp'_le hH0 hab
  have hsub : ∀ x y, a0 ≤ x → x ≤ y → y ≤ b0 →
      (∀ s ∈ Icc x y, |Amp N H s| ≤ Real.exp (y / 2)) ∧
      ∫ s in x..y, |Amp' N H s| ≤ 3 * Real.exp (y / 2) := fun x y _ hxy _ =>
    ⟨fun s hs => (abs_Amp_le N H s).trans (Real.exp_le_exp.mpr (by linarith [hs.2])),
      integral_abs_Amp'_le hH0 hxy⟩
  have hglob : ∀ x y, a0 ≤ x → x ≤ y → y ≤ b0 →
      (∀ s ∈ Icc x y, |Amp N H s| ≤ Real.sqrt N) ∧ ∫ s in x..y, |Amp' N H s| ≤ 3 * Real.sqrt N := by
    intro x y hx hxy hy
    refine ⟨fun s hs => hMAg s ⟨hx.trans hs.1, hs.2.trans hy⟩, ?_⟩
    refine le_trans ?_ hVAg
    exact intervalIntegral.integral_mono_interval hx hxy hy
      (Filter.Eventually.of_forall fun s => abs_nonneg _)
      ((continuous_Amp' N H).abs.intervalIntegrable a0 b0)
  have hcg' : Continuous fun s => c * Real.exp s := continuous_const.mul Real.continuous_exp
  -- the integrand as a function of the phase
  set F : ℝ → ℂ := fun s => (Amp N H s : ℂ) *
    Complex.exp (((γ * s + c * Real.exp s : ℝ) : ℂ) * Complex.I) with hF
  have hFc : Continuous F := by
    have hA : Continuous (Amp N H) :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_Amp N H s).continuousAt
    have hφ : Continuous fun s => γ * s + c * Real.exp s := by fun_prop
    exact (continuous_ofReal.comp hA).mul
      (Complex.continuous_exp.comp ((continuous_ofReal.comp hφ).mul continuous_const))
  -- first-derivative test on a subinterval with |g| ≥ λ
  have hfirst : ∀ x y lam, a0 ≤ x → x ≤ y → y ≤ b0 → 0 < lam →
      (∀ s ∈ Icc x y, lam ≤ |γ + c * Real.exp s|) →
      ‖∫ s in x..y, F s‖ ≤ (4 * Real.sqrt N + 3 * Real.sqrt N) / lam := by
    intro x y lam hx hxy hy hlam hgl
    obtain ⟨h1, h2⟩ := hglob x y hx hxy hy
    have hsign : (∀ s ∈ Icc x y, 0 ≤ c * Real.exp s) ∨ (∀ s ∈ Icc x y, c * Real.exp s ≤ 0) := by
      rcases le_total 0 c with hc | hc
      · exact Or.inl fun s _ => mul_nonneg hc (Real.exp_pos s).le
      · exact Or.inr fun s _ => mul_nonpos_of_nonpos_of_nonneg hc (Real.exp_pos s).le
    exact vdc_first hxy (hasDerivAt_Amp N H) (hasDerivAt_phase γ c) (hasDerivAt_phase' γ c)
      (continuous_Amp' N H) hcg' hlam hsign hgl h1 h2
  have hFi : ∀ x y, IntervalIntegrable F volume x y := fun x y => hFc.intervalIntegrable x y
  change ‖∫ s in a0..b0, F s‖ ≤ _
  have hpos_if : 0 ≤ (if |γ| < 2 * |c| * N then 32 / Real.sqrt |c| else 0) := by
    split_ifs <;> positivity
  by_cases hsame : 0 ≤ γ * c
  · -- no stationary point
    have hgl : ∀ s ∈ Icc a0 b0, |γ| ≤ |γ + c * Real.exp s| := by
      intro s _
      have he := Real.exp_pos s
      rcases le_total 0 γ with hγ1 | hγ1
      · have hc : 0 ≤ c := by
          rcases eq_or_lt_of_le hγ1 with h | h
          · exact absurd h.symm hγ
          · exact nonneg_of_mul_nonneg_right (by linarith [hsame]) h
        rw [abs_of_nonneg hγ1, abs_of_nonneg (by positivity)]; nlinarith
      · have hc : c ≤ 0 := by
          rcases eq_or_lt_of_le hγ1 with h | h
          · exact absurd h hγ
          · nlinarith
        rw [abs_of_nonpos hγ1, abs_of_nonpos (by nlinarith)]; nlinarith
    have := hfirst a0 b0 |γ| le_rfl hab le_rfl hγ0 hgl
    calc _ ≤ (4 * Real.sqrt N + 3 * Real.sqrt N) / |γ| := this
      _ ≤ 21 * Real.sqrt N / |γ| := by
          gcongr; nlinarith [Real.sqrt_nonneg N]
      _ ≤ _ := le_add_of_nonneg_right hpos_if
  · -- a possible stationary point
    push_neg at hsame
    have hc0 : c ≠ 0 := by rintro rfl; simp at hsame
    have hc : 0 < |c| := abs_pos.mpr hc0
    set s0 := Real.log (|γ| / |c|) with hs0
    have hes0 : Real.exp s0 = |γ| / |c| := Real.exp_log (by positivity)
    set u1 := s0 - Real.log 2 with hu1
    set u2 := s0 + Real.log 2 with hu2
    have heu1 : Real.exp u1 = |γ| / |c| / 2 := by
      rw [hu1, Real.exp_sub, hes0, Real.exp_log (by norm_num)]
    have heu2 : Real.exp u2 = 2 * (|γ| / |c|) := by
      rw [hu2, Real.exp_add, hes0, Real.exp_log (by norm_num)]; ring
    have hopp : ∀ s, |γ + c * Real.exp s| ≥ |(|γ| - |c| * Real.exp s)| := by
      intro s
      have he := Real.exp_pos s
      rcases lt_or_gt_of_ne hγ with hγn | hγp
      · have hcp : 0 < c := by nlinarith
        rw [abs_of_neg hγn, abs_of_pos hcp]
        have : γ + c * Real.exp s = -(-γ - c * Real.exp s) := by ring
        rw [this, abs_neg]
      · have hcn : c < 0 := by nlinarith
        rw [abs_of_pos hγp, abs_of_neg hcn]
        have : γ + c * Real.exp s = γ - -c * Real.exp s := by ring
        rw [this]
    set p := max a0 (min u1 b0) with hp
    set r := max p (min u2 b0) with hr
    have hap : a0 ≤ p := le_max_left _ _
    have hpb : p ≤ b0 := max_le hab (min_le_right _ _)
    have hpr : p ≤ r := le_max_left _ _
    have hrb : r ≤ b0 := max_le hpb (min_le_right _ _)
    have hsplit : ∫ s in a0..b0, F s = (∫ s in a0..p, F s) + (∫ s in p..r, F s) + ∫ s in r..b0, F s := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hFi a0 p) (hFi p r),
        intervalIntegral.integral_add_adjacent_intervals (hFi a0 r) (hFi r b0)]
    -- left piece: |g| ≥ |γ|/2
    have hleft : ‖∫ s in a0..p, F s‖ ≤ 14 * Real.sqrt N / |γ| := by
      by_cases hpe : p = a0
      · rw [hpe, intervalIntegral.integral_same, norm_zero]; positivity
      · have hp1 : p ≤ u1 := by
          rcases le_total (min u1 b0) a0 with h | h
          · exfalso; exact hpe (max_eq_left h)
          · rw [hp, max_eq_right h]; exact min_le_left _ _
        have hgl : ∀ s ∈ Icc a0 p, |γ| / 2 ≤ |γ + c * Real.exp s| := by
          intro s hs
          have he : Real.exp s ≤ Real.exp u1 := Real.exp_le_exp.mpr (hs.2.trans hp1)
          have h1 : |c| * Real.exp s ≤ |γ| / 2 := by
            calc |c| * Real.exp s ≤ |c| * Real.exp u1 := mul_le_mul_of_nonneg_left he hc.le
              _ = |γ| / 2 := by rw [heu1]; field_simp
          refine le_trans ?_ (hopp s)
          rw [abs_of_nonneg (show (0 : ℝ) ≤ |γ| - |c| * Real.exp s by linarith)]; linarith
        have := hfirst a0 p (|γ| / 2) le_rfl hap hpb (by positivity) hgl
        calc _ ≤ _ := this
          _ = 14 * Real.sqrt N / |γ| := by field_simp; ring
    -- right piece: |g| ≥ |γ|
    have hright : ‖∫ s in r..b0, F s‖ ≤ 7 * Real.sqrt N / |γ| := by
      by_cases hre : r = b0
      · rw [hre, intervalIntegral.integral_same, norm_zero]; positivity
      · have hr1 : u2 ≤ r := by
          have hlt : r < b0 := lt_of_le_of_ne hrb hre
          have : min u2 b0 ≤ r := le_max_right _ _
          rcases le_total u2 b0 with h | h
          · rwa [min_eq_left h] at this
          · rw [min_eq_right h] at this; linarith
        have hgl : ∀ s ∈ Icc r b0, |γ| ≤ |γ + c * Real.exp s| := by
          intro s hs
          have he : Real.exp u2 ≤ Real.exp s := Real.exp_le_exp.mpr (hr1.trans hs.1)
          have h1 : 2 * |γ| ≤ |c| * Real.exp s := by
            calc 2 * |γ| = |c| * Real.exp u2 := by rw [heu2]; field_simp
              _ ≤ |c| * Real.exp s := mul_le_mul_of_nonneg_left he hc.le
          refine le_trans ?_ (hopp s)
          rw [abs_of_nonpos (show |γ| - |c| * Real.exp s ≤ 0 by linarith)]; linarith
        have := hfirst r b0 |γ| (hap.trans hpr) hrb le_rfl hγ0 hgl
        calc _ ≤ _ := this
          _ = 7 * Real.sqrt N / |γ| := by ring
    -- middle piece: second-derivative test
    have hmid : ‖∫ s in p..r, F s‖ ≤ (if |γ| < 2 * |c| * N then 32 / Real.sqrt |c| else 0) := by
      by_cases hpre : p = r
      · rw [hpre, intervalIntegral.integral_same, norm_zero]; exact hpos_if
      · have hlt : p < r := lt_of_le_of_ne hpr hpre
        have hr2 : r ≤ u2 := by
          have hrr : r = min u2 b0 := by
            rcases le_total p (min u2 b0) with h | h
            · rw [hr, max_eq_right h]
            · exfalso; rw [hr, max_eq_left h] at hlt; exact lt_irrefl _ hlt
          rw [hrr]; exact min_le_left _ _
        have hp1 : u1 ≤ p := by
          rcases le_total u1 b0 with h | h
          · exact (min_eq_left h ▸ le_max_right a0 (min u1 b0) : u1 ≤ p)
          · exfalso
            have : b0 ≤ p := by rw [hp, min_eq_right h]; exact le_max_right _ _
            linarith
        have hcond : |γ| < 2 * |c| * N := by
          have h1 : Real.exp u1 < Real.exp b0 := Real.exp_lt_exp.mpr (by linarith)
          rw [heu1, hb0, Real.exp_log hN0] at h1
          rw [div_div, div_lt_iff₀ (by positivity)] at h1
          linarith
        rw [if_pos hcond]
        obtain ⟨h1, h2⟩ := hsub p r hap hpr hrb
        have hEr : Real.exp (r / 2) ≤ Real.sqrt (2 * (|γ| / |c|)) := by
          rw [Real.exp_half, ← heu2]
          exact Real.sqrt_le_sqrt (Real.exp_le_exp.mpr hr2)
        have hmu : 0 < |γ| / 2 := by positivity
        have hbound : ‖∫ s in p..r, F s‖ ≤
            (10 * Real.exp (r / 2) + 2 * (3 * Real.exp (r / 2))) / Real.sqrt (|γ| / 2) := by
          rcases lt_or_gt_of_ne hc0 with hcn | hcp
          · refine vdc_second_neg hpr (hasDerivAt_Amp N H) (hasDerivAt_phase γ c)
              (hasDerivAt_phase' γ c) (continuous_Amp' N H) hcg' hmu (fun s hs => ?_) h1 h2
            have he : Real.exp u1 ≤ Real.exp s := Real.exp_le_exp.mpr (hp1.trans hs.1)
            have : |γ| / 2 ≤ |c| * Real.exp s := by
              calc |γ| / 2 = |c| * Real.exp u1 := by rw [heu1]; field_simp
                _ ≤ _ := mul_le_mul_of_nonneg_left he hc.le
            rw [abs_of_neg hcn] at this; linarith
          · refine vdc_second hpr (hasDerivAt_Amp N H) (hasDerivAt_phase γ c)
              (hasDerivAt_phase' γ c) (continuous_Amp' N H) hcg' hmu (fun s hs => ?_) h1 h2
            have he : Real.exp u1 ≤ Real.exp s := Real.exp_le_exp.mpr (hp1.trans hs.1)
            have : |γ| / 2 ≤ |c| * Real.exp s := by
              calc |γ| / 2 = |c| * Real.exp u1 := by rw [heu1]; field_simp
                _ ≤ _ := mul_le_mul_of_nonneg_left he hc.le
            rw [abs_of_pos hcp] at this; exact this
        refine hbound.trans ?_
        have hsq1 : Real.sqrt (2 * (|γ| / |c|)) / Real.sqrt (|γ| / 2) = 2 / Real.sqrt |c| := by
          rw [← Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ |γ| / 2)]
          rw [show 2 * (|γ| / |c|) / (|γ| / 2) = 4 / |c| by field_simp; ring]
          rw [Real.sqrt_div' _ hc.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc (10 * Real.exp (r / 2) + 2 * (3 * Real.exp (r / 2))) / Real.sqrt (|γ| / 2)
            = 16 * (Real.exp (r / 2) / Real.sqrt (|γ| / 2)) := by ring
          _ ≤ 16 * (Real.sqrt (2 * (|γ| / |c|)) / Real.sqrt (|γ| / 2)) := by
              gcongr
          _ = 32 / Real.sqrt |c| := by rw [hsq1]; ring
    calc ‖∫ s in a0..b0, F s‖ ≤ ‖∫ s in a0..p, F s‖ + ‖∫ s in p..r, F s‖ + ‖∫ s in r..b0, F s‖ := by
          rw [hsplit]; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 14 * Real.sqrt N / |γ| + (if |γ| < 2 * |c| * N then 32 / Real.sqrt |c| else 0) +
            7 * Real.sqrt N / |γ| := by gcongr
      _ = 21 * Real.sqrt N / |γ| + (if |γ| < 2 * |c| * N then 32 / Real.sqrt |c| else 0) := by ring




/-- The real test functions `h_θ(s) = w(e^s) cos(c e^s - θ)`. -/
noncomputable def hth (N H c θ : ℝ) (s : ℝ) : ℝ :=
  wt N H (Real.exp s) * Real.cos (c * Real.exp s - θ)

lemma hth_eq_zero {N H c θ s : ℝ} (hH : 0 < H) (hN : 0 < N)
    (hs : s ∉ Ioc (Real.log (3 / 2)) (Real.log N)) : hth N H c θ s = 0 := by
  unfold hth
  rw [mem_Ioc, not_and_or, not_lt, not_le] at hs
  rcases hs with h | h
  · rw [wt_eq_zero_of_le (by
      have := Real.exp_le_exp.mpr h; rwa [Real.exp_log (by norm_num)] at this), zero_mul]
  · rw [wt_eq_zero_of_ge hH (by
      have := Real.exp_lt_exp.mpr h; rw [Real.exp_log hN] at this; exact this.le), zero_mul]

lemma tsupport_hth {N H c θ : ℝ} (hH : 0 < H) (hN : 0 < N) :
    tsupport (hth N H c θ) ⊆ Icc (Real.log (3 / 2)) (Real.log N) := by
  apply closure_minimal _ isClosed_Icc
  intro s hs
  by_contra h
  exact hs (hth_eq_zero hH hN (fun h' => h (Ioc_subset_Icc_self h')))

/-- On the critical line the Laplace transform is an average of two oscillatory integrals. -/
theorem laplace_hth {N H c θ : ℝ} (hH : 0 < H) (hN : 3 / 2 ≤ N) (z : ℂ) (hz : z.re = 1 / 2) :
    GoldbachR581.laplaceTransform (hth N H c θ) z =
      (1 / 2 : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) * Iosc N H z.im c +
        Complex.exp ((θ : ℂ) * Complex.I) * Iosc N H z.im (-c)) := by
  have hN0 : 0 < N := by linarith
  have hab : Real.log (3 / 2) ≤ Real.log N := Real.log_le_log (by norm_num) hN
  unfold GoldbachR581.laplaceTransform Iosc
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioc (Real.log (3 / 2)) (Real.log N)) (fun s hs => by
      rw [hth_eq_zero hH hN0 hs, Complex.ofReal_zero, zero_mul]),
    ← intervalIntegral.integral_of_le hab]
  have hc1 : Continuous fun s => (Amp N H s : ℂ) *
      Complex.exp (((z.im * s + c * Real.exp s : ℝ) : ℂ) * Complex.I) := by
    have hA : Continuous (Amp N H) :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_Amp N H s).continuousAt
    have hφ : Continuous fun s => z.im * s + c * Real.exp s := by fun_prop
    exact (continuous_ofReal.comp hA).mul
      (Complex.continuous_exp.comp ((continuous_ofReal.comp hφ).mul continuous_const))
  have hc2 : Continuous fun s => (Amp N H s : ℂ) *
      Complex.exp (((z.im * s + -c * Real.exp s : ℝ) : ℂ) * Complex.I) := by
    have hA : Continuous (Amp N H) :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_Amp N H s).continuousAt
    have hφ : Continuous fun s => z.im * s + -c * Real.exp s := by fun_prop
    exact (continuous_ofReal.comp hA).mul
      (Complex.continuous_exp.comp ((continuous_ofReal.comp hφ).mul continuous_const))
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hc1.intervalIntegrable _ _).const_mul _)
      ((hc2.intervalIntegrable _ _).const_mul _),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hzs : z * (s : ℂ) = ((s / 2 : ℝ) : ℂ) + ((z.im * s : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z, hz]
    push_cast; ring
  set w : ℝ := c * Real.exp s - θ with hw
  have e1 : Complex.exp (-(θ : ℂ) * Complex.I) *
      Complex.exp (((z.im * s + c * Real.exp s : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((w : ℂ) * Complex.I) * Complex.exp (((z.im * s : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hw]; push_cast; ring
  have e2 : Complex.exp ((θ : ℂ) * Complex.I) *
      Complex.exp (((z.im * s + -c * Real.exp s : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(w : ℂ) * Complex.I) * Complex.exp (((z.im * s : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hw]; push_cast; ring
  have hcos : ((Real.cos w : ℝ) : ℂ) =
      (Complex.exp ((w : ℂ) * Complex.I) + Complex.exp (-(w : ℂ) * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
  have hAmp : ((Amp N H s : ℝ) : ℂ) = (wt N H (Real.exp s) : ℂ) * Complex.exp ((s / 2 : ℝ) : ℂ) := by
    simp only [Amp]; push_cast; rfl
  rw [hzs, Complex.exp_add, hAmp]
  have hh : ((hth N H c θ s : ℝ) : ℂ) = (wt N H (Real.exp s) : ℂ) * ((Real.cos w : ℝ) : ℂ) := by
    rw [hw]; simp only [hth]; rw [Complex.ofReal_mul]
  rw [hh, hcos]
  linear_combination (-1 / 2 * ((wt N H (Real.exp s) : ℂ) * Complex.exp ((s / 2 : ℝ) : ℂ))) * e1 +
    (-1 / 2 * ((wt N H (Real.exp s) : ℂ) * Complex.exp ((s / 2 : ℝ) : ℂ))) * e2




/-- Trivial bound for the oscillatory integral. -/
lemma norm_Iosc_le_triv {N H γ c : ℝ} (hN : 3 / 2 ≤ N) : ‖Iosc N H γ c‖ ≤ 2 * Real.sqrt N := by
  have hN0 : 0 < N := by linarith
  have hab : Real.log (3 / 2) ≤ Real.log N := Real.log_le_log (by norm_num) hN
  unfold Iosc
  have hc : Continuous fun s : ℝ => Real.exp (s / 2) :=
    Real.continuous_exp.comp (continuous_id.div_const 2)
  calc _ ≤ ∫ s in Real.log (3 / 2)..Real.log N, Real.exp (s / 2) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hab
          (Filter.Eventually.of_forall fun s _ => ?_) (hc.intervalIntegrable _ _)
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact abs_Amp_le N H s
    _ = 2 * Real.exp (Real.log N / 2) - 2 * Real.exp (Real.log (3 / 2) / 2) := by
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := Real.log (3 / 2))
          (b := Real.log N) (f := fun s => 2 * Real.exp (s / 2)) (f' := fun s => Real.exp (s / 2))
          (fun s _ => by
            have h := HasDerivAt.comp (h₂ := Real.exp) (h := fun s : ℝ => s / 2) s
              (Real.hasDerivAt_exp (s / 2)) ((hasDerivAt_id' s).div_const 2)
            have h' : HasDerivAt (fun s => Real.exp (s / 2)) (Real.exp (s / 2) * (1 / 2)) s := h
            exact (h'.const_mul 2).congr_deriv (by ring)) (hc.intervalIntegrable _ _)
        exact this
    _ ≤ 2 * Real.sqrt N := by
        rw [Real.exp_half, Real.exp_log hN0]
        have := Real.exp_pos (Real.log (3 / 2) / 2)
        linarith

/-- Averaging the two oscillatory integrals. -/
lemma norm_laplace_hth_le {N H c θ : ℝ} (hH : 0 < H) (hN : 3 / 2 ≤ N) (z : ℂ) (hz : z.re = 1 / 2) :
    ‖GoldbachR581.laplaceTransform (hth N H c θ) z‖ ≤
      (‖Iosc N H z.im c‖ + ‖Iosc N H z.im (-c)‖) / 2 := by
  rw [laplace_hth hH hN z hz, norm_mul]
  have h1 : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h2 : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  calc ‖(1 / 2 : ℂ)‖ * ‖Complex.exp (-(θ : ℂ) * Complex.I) * Iosc N H z.im c +
        Complex.exp ((θ : ℂ) * Complex.I) * Iosc N H z.im (-c)‖
      ≤ (1 / 2) * (‖Iosc N H z.im c‖ + ‖Iosc N H z.im (-c)‖) := by
        rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, h1, h2, one_mul, one_mul]
    _ = _ := by ring

/-- The per-zero estimate for the Laplace transform on the critical line. -/
theorem norm_laplace_hth_crit {N H c θ : ℝ} (hH : 1 ≤ H) (hN : 2 + H ≤ N) (z : ℂ)
    (hz : z.re = 1 / 2) :
    ‖GoldbachR581.laplaceTransform (hth N H c θ) z‖ ≤ 2 * Real.sqrt N ∧
    (z.im ≠ 0 → ‖GoldbachR581.laplaceTransform (hth N H c θ) z‖ ≤
      21 * Real.sqrt N / |z.im| + (if |z.im| < 2 * |c| * N then 32 / Real.sqrt |c| else 0)) := by
  have hN' : 3 / 2 ≤ N := by linarith
  have hH0 : 0 < H := by linarith
  have hl := norm_laplace_hth_le (c := c) (θ := θ) hH0 hN' z hz
  refine ⟨?_, fun hγ => ?_⟩
  · have a := norm_Iosc_le_triv (H := H) (γ := z.im) (c := c) hN'
    have b := norm_Iosc_le_triv (H := H) (γ := z.im) (c := -c) hN'
    linarith
  · have a := Iosc_bound (c := c) hH hN hγ
    have b := Iosc_bound (c := -c) hH hN hγ
    rw [abs_neg] at b
    linarith




noncomputable def co (c θ t : ℝ) : ℝ := Real.cos (c * t - θ)
noncomputable def si (c θ t : ℝ) : ℝ := Real.sin (c * t - θ)

lemma hasDerivAt_co (c θ t : ℝ) : HasDerivAt (co c θ) (-c * si c θ t) t := by
  have hl : HasDerivAt (fun t : ℝ => c * t - θ) c t :=
    (((hasDerivAt_id' t).const_mul c).sub_const θ).congr_deriv (mul_one c)
  have h := HasDerivAt.comp (h₂ := Real.cos) (h := fun t : ℝ => c * t - θ) t
    (Real.hasDerivAt_cos (c * t - θ)) hl
  have h' : HasDerivAt (co c θ) (-Real.sin (c * t - θ) * c) t := h
  exact h'.congr_deriv (by simp only [si]; ring)

lemma hasDerivAt_si (c θ t : ℝ) : HasDerivAt (si c θ) (c * co c θ t) t := by
  have hl : HasDerivAt (fun t : ℝ => c * t - θ) c t :=
    (((hasDerivAt_id' t).const_mul c).sub_const θ).congr_deriv (mul_one c)
  have h := HasDerivAt.comp (h₂ := Real.sin) (h := fun t : ℝ => c * t - θ) t
    (Real.hasDerivAt_sin (c * t - θ)) hl
  have h' : HasDerivAt (si c θ) (Real.cos (c * t - θ) * c) t := h
  exact h'.congr_deriv (by simp only [co]; ring)

noncomputable def P1 (N H c θ t : ℝ) : ℝ := W1 N H t * co c θ t - c * (wt N H t * si c θ t)
noncomputable def P2 (N H c θ t : ℝ) : ℝ :=
  W2 N H t * co c θ t - 2 * c * (W1 N H t * si c θ t) - c ^ 2 * (wt N H t * co c θ t)
noncomputable def P3 (N H c θ t : ℝ) : ℝ :=
  W3 N H t * co c θ t - 3 * c * (W2 N H t * si c θ t) - 3 * c ^ 2 * (W1 N H t * co c θ t) +
    c ^ 3 * (wt N H t * si c θ t)

lemma hasDerivAt_P0 (N H c θ t : ℝ) :
    HasDerivAt (fun t => wt N H t * co c θ t) (P1 N H c θ t) t := by
  have h := (hasDerivAt_wt N H t).mul (hasDerivAt_co c θ t)
  exact h.congr_deriv (by simp only [P1]; ring)

lemma hasDerivAt_P1 (N H c θ t : ℝ) : HasDerivAt (P1 N H c θ) (P2 N H c θ t) t := by
  have h := ((hasDerivAt_W1 N H t).mul (hasDerivAt_co c θ t)).sub
    (((hasDerivAt_wt N H t).mul (hasDerivAt_si c θ t)).const_mul c)
  have h' : HasDerivAt (P1 N H c θ) _ t := h
  exact h'.congr_deriv (by simp only [P2]; ring)

lemma hasDerivAt_P2 (N H c θ t : ℝ) : HasDerivAt (P2 N H c θ) (P3 N H c θ t) t := by
  have h := (((hasDerivAt_W2 N H t).mul (hasDerivAt_co c θ t)).sub
    (((hasDerivAt_W1 N H t).mul (hasDerivAt_si c θ t)).const_mul (2 * c))).sub
    (((hasDerivAt_wt N H t).mul (hasDerivAt_co c θ t)).const_mul (c ^ 2))
  have h' : HasDerivAt (P2 N H c θ) _ t := h
  exact h'.congr_deriv (by simp only [P3]; ring)

/-- The derivatives of `h_θ = P0 ∘ exp`. -/
noncomputable def hd1 (N H c θ s : ℝ) : ℝ := P1 N H c θ (Real.exp s) * Real.exp s
noncomputable def hd2 (N H c θ s : ℝ) : ℝ :=
  P2 N H c θ (Real.exp s) * Real.exp s ^ 2 + P1 N H c θ (Real.exp s) * Real.exp s
noncomputable def hd3 (N H c θ s : ℝ) : ℝ :=
  P3 N H c θ (Real.exp s) * Real.exp s ^ 3 + 3 * (P2 N H c θ (Real.exp s) * Real.exp s ^ 2) +
    P1 N H c θ (Real.exp s) * Real.exp s

lemma compExp {f : ℝ → ℝ} {f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (s : ℝ) :
    HasDerivAt (fun s => f (Real.exp s)) (f' (Real.exp s) * Real.exp s) s := by
  have h := HasDerivAt.comp (h₂ := f) (h := Real.exp) s (hf (Real.exp s)) (Real.hasDerivAt_exp s)
  exact h

lemma hasDerivAt_expPow (k : ℕ) (s : ℝ) :
    HasDerivAt (fun s => Real.exp s ^ k) (k * Real.exp s ^ (k - 1) * Real.exp s) s :=
  (Real.hasDerivAt_exp s).pow k

lemma hasDerivAt_hth (N H c θ s : ℝ) : HasDerivAt (hth N H c θ) (hd1 N H c θ s) s := by
  have h := compExp (hasDerivAt_P0 N H c θ) s
  exact h

lemma hasDerivAt_hd1 (N H c θ s : ℝ) : HasDerivAt (hd1 N H c θ) (hd2 N H c θ s) s := by
  have h := (compExp (hasDerivAt_P1 N H c θ) s).mul (Real.hasDerivAt_exp s)
  have h' : HasDerivAt (hd1 N H c θ) _ s := h
  exact h'.congr_deriv (by simp only [hd2]; ring)

lemma hasDerivAt_hd2 (N H c θ s : ℝ) : HasDerivAt (hd2 N H c θ) (hd3 N H c θ s) s := by
  have h := ((compExp (hasDerivAt_P2 N H c θ) s).mul (hasDerivAt_expPow 2 s)).add
    ((compExp (hasDerivAt_P1 N H c θ) s).mul (Real.hasDerivAt_exp s))
  have h' : HasDerivAt (hd2 N H c θ) _ s := h
  exact h'.congr_deriv (by simp only [hd3]; push_cast; ring)

lemma iteratedDeriv_three_hth (N H c θ : ℝ) : iteratedDeriv 3 (hth N H c θ) = hd3 N H c θ := by
  have d1 : deriv (hth N H c θ) = hd1 N H c θ := funext fun s => (hasDerivAt_hth N H c θ s).deriv
  have d2 : deriv (hd1 N H c θ) = hd2 N H c θ := funext fun s => (hasDerivAt_hd1 N H c θ s).deriv
  have d3 : deriv (hd2 N H c θ) = hd3 N H c θ := funext fun s => (hasDerivAt_hd2 N H c θ s).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, d1, d2, d3]

lemma continuous_W2 (N H : ℝ) : Continuous (W2 N H) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_W2 N H t).continuousAt

lemma continuous_W3 (N H : ℝ) : Continuous (W3 N H) := by
  have hS : ∀ k, Continuous (S k) := continuous_S
  have h1 : Continuous fun t : ℝ => 2 * t - 3 := (continuous_const.mul continuous_id).sub continuous_const
  have h2 : Continuous fun t : ℝ => (N - t) / H := (continuous_const.sub continuous_id).div_const H
  have c : ∀ k j : ℕ, Continuous fun t => S k (2 * t - 3) * S j ((N - t) / H) :=
    fun k j => ((hS k).comp h1).mul ((hS j).comp h2)
  have e : W3 N H = fun t => 8 * (S 3 (2 * t - 3) * S 0 ((N - t) / H)) -
      12 / H * (S 2 (2 * t - 3) * S 1 ((N - t) / H)) +
      6 / H ^ 2 * (S 1 (2 * t - 3) * S 2 ((N - t) / H)) -
      1 / H ^ 3 * (S 0 (2 * t - 3) * S 3 ((N - t) / H)) := by
    funext t; simp only [W3]; ring
  rw [e]
  exact ((((c 3 0).const_mul _).sub ((c 2 1).const_mul _)).add ((c 1 2).const_mul _)).sub
    ((c 0 3).const_mul _)

lemma continuous_co (c θ : ℝ) : Continuous (co c θ) :=
  Real.continuous_cos.comp ((continuous_const.mul continuous_id).sub continuous_const)
lemma continuous_si (c θ : ℝ) : Continuous (si c θ) :=
  Real.continuous_sin.comp ((continuous_const.mul continuous_id).sub continuous_const)

lemma continuous_hd3 (N H c θ : ℝ) : Continuous (hd3 N H c θ) := by
  have w0 := continuous_wt N H
  have w1 := continuous_W1 N H
  have w2 := continuous_W2 N H
  have w3 := continuous_W3 N H
  have cc := continuous_co c θ
  have ss := continuous_si c θ
  have p1 : Continuous (P1 N H c θ) := (w1.mul cc).sub ((w0.mul ss).const_mul c)
  have p2 : Continuous (P2 N H c θ) :=
    ((w2.mul cc).sub ((w1.mul ss).const_mul (2 * c))).sub ((w0.mul cc).const_mul (c ^ 2))
  have p3 : Continuous (P3 N H c θ) :=
    (((w3.mul cc).sub ((w2.mul ss).const_mul (3 * c))).sub ((w1.mul cc).const_mul (3 * c ^ 2))).add
      ((w0.mul ss).const_mul (c ^ 3))
  have ex := Real.continuous_exp
  have e : hd3 N H c θ = fun s => P3 N H c θ (Real.exp s) * Real.exp s ^ 3 +
      3 * (P2 N H c θ (Real.exp s) * Real.exp s ^ 2) + P1 N H c θ (Real.exp s) * Real.exp s := rfl
  rw [e]
  exact (((p3.comp ex).mul (ex.pow 3)).add (((p2.comp ex).mul (ex.pow 2)).const_mul 3)).add
    ((p1.comp ex).mul ex)

lemma abs_co_le (c θ t : ℝ) : |co c θ t| ≤ 1 := Real.abs_cos_le_one _
lemma abs_si_le (c θ t : ℝ) : |si c θ t| ≤ 1 := Real.abs_sin_le_one _

lemma P_bounds {C : ℝ} (hC1 : 1 ≤ C) (hC : ∀ k ≤ 3, ∀ x, |S k x| ≤ C) {N H c θ : ℝ}
    (hH : 1 ≤ H) (t : ℝ) :
    |P1 N H c θ t| ≤ 3 * C ^ 2 * (1 + |c|) ∧ |P2 N H c θ t| ≤ 9 * C ^ 2 * (1 + |c|) ^ 2 ∧
    |P3 N H c θ t| ≤ 27 * C ^ 2 * (1 + |c|) ^ 3 := by
  obtain ⟨b1, b2, b3⟩ := W_bounds hC1 hC (N := N) hH t
  have b0 : |wt N H t| ≤ 1 := by rw [abs_of_nonneg (wt_nonneg _ _ _)]; exact wt_le_one _ _ _
  have hco := abs_co_le c θ t
  have hsi := abs_si_le c θ t
  have hC2 : 1 ≤ C ^ 2 := by nlinarith
  have hc0 := abs_nonneg c
  have m : ∀ x y : ℝ, ∀ X Y : ℝ, |x| ≤ X → |y| ≤ 1 → 0 ≤ X → |x * y| ≤ X := by
    intro x y X Y hx hy hX
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have q1 := m (W1 N H t) (co c θ t) (3 * C ^ 2) 0 b1 hco (by positivity)
  have q2 := m (wt N H t) (si c θ t) 1 0 b0 hsi zero_le_one
  have q3 := m (W2 N H t) (co c θ t) (9 * C ^ 2) 0 b2 hco (by positivity)
  have q4 := m (W1 N H t) (si c θ t) (3 * C ^ 2) 0 b1 hsi (by positivity)
  have q5 := m (wt N H t) (co c θ t) 1 0 b0 hco zero_le_one
  have q6 := m (W3 N H t) (co c θ t) (27 * C ^ 2) 0 b3 hco (by positivity)
  have q7 := m (W2 N H t) (si c θ t) (9 * C ^ 2) 0 b2 hsi (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · simp only [P1]
    calc _ ≤ |W1 N H t * co c θ t| + |c * (wt N H t * si c θ t)| := abs_sub _ _
      _ ≤ 3 * C ^ 2 + |c| * 1 := by rw [abs_mul c]; gcongr
      _ ≤ 3 * C ^ 2 * (1 + |c|) := by nlinarith
  · simp only [P2]
    have hc2 : |c ^ 2| = |c| ^ 2 := by rw [abs_pow]
    calc _ ≤ |W2 N H t * co c θ t| + |2 * c * (W1 N H t * si c θ t)| +
          |c ^ 2 * (wt N H t * co c θ t)| := (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
      _ ≤ 9 * C ^ 2 + 2 * |c| * (3 * C ^ 2) + |c| ^ 2 * 1 := by
          rw [abs_mul (2 * c), abs_mul (c ^ 2), abs_mul 2, abs_two, hc2]; gcongr
      _ ≤ 9 * C ^ 2 * (1 + |c|) ^ 2 := by nlinarith [sq_nonneg (|c|)]
  · simp only [P3]
    have hc2 : |c ^ 2| = |c| ^ 2 := by rw [abs_pow]
    have hc3 : |c ^ 3| = |c| ^ 3 := by rw [abs_pow]
    have h3 : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
    calc _ ≤ |W3 N H t * co c θ t| + |3 * c * (W2 N H t * si c θ t)| +
          |3 * c ^ 2 * (W1 N H t * co c θ t)| + |c ^ 3 * (wt N H t * si c θ t)| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ 27 * C ^ 2 + 3 * |c| * (9 * C ^ 2) + 3 * |c| ^ 2 * (3 * C ^ 2) + |c| ^ 3 * 1 := by
          rw [abs_mul (3 * c), abs_mul (3 * c ^ 2), abs_mul (c ^ 3), abs_mul 3, abs_mul 3, h3, hc2,
            hc3]
          have q8 := m (W1 N H t) (co c θ t) (3 * C ^ 2) 0 b1 hco (by positivity)
          gcongr
      _ ≤ 27 * C ^ 2 * (1 + |c|) ^ 3 := by
          nlinarith [sq_nonneg (|c|), pow_nonneg hc0 3, mul_nonneg hc0 (sq_nonneg (|c|))]

lemma hd3_bound {C : ℝ} (hC1 : 1 ≤ C) (hC : ∀ k ≤ 3, ∀ x, |S k x| ≤ C) {N H c θ : ℝ}
    (hH : 1 ≤ H) {s : ℝ} (hs : 0 ≤ s) :
    |hd3 N H c θ s| ≤ 57 * C ^ 2 * (1 + |c|) ^ 3 * Real.exp s ^ 3 := by
  obtain ⟨b1, b2, b3⟩ := P_bounds hC1 hC (N := N) (c := c) (θ := θ) hH (Real.exp s)
  have hE : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hK : 1 ≤ 1 + |c| := by linarith [abs_nonneg c]
  have hC2 : 1 ≤ C ^ 2 := by nlinarith
  set E := Real.exp s
  set K := 1 + |c|
  simp only [hd3]
  have t1 : |P3 N H c θ E * E ^ 3| ≤ 27 * C ^ 2 * K ^ 3 * E ^ 3 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < E ^ 3)]; gcongr
  have t2 : |3 * (P2 N H c θ E * E ^ 2)| ≤ 27 * C ^ 2 * K ^ 3 * E ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < E ^ 2), abs_of_pos (by norm_num : (0:ℝ) < 3)]
    have : K ^ 2 * E ^ 2 ≤ K ^ 3 * E ^ 3 := by
      have h1 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num)
      have h2 : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ hE (by norm_num)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    calc 3 * (|P2 N H c θ E| * E ^ 2) ≤ 3 * (9 * C ^ 2 * K ^ 2 * E ^ 2) := by gcongr
      _ = 27 * C ^ 2 * (K ^ 2 * E ^ 2) := by ring
      _ ≤ 27 * C ^ 2 * (K ^ 3 * E ^ 3) := by gcongr
      _ = _ := by ring
  have t3 : |P1 N H c θ E * E| ≤ 3 * C ^ 2 * K ^ 3 * E ^ 3 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < E)]
    have : K * E ≤ K ^ 3 * E ^ 3 := by
      have h1 : K ≤ K ^ 3 := by nlinarith
      have h2 : E ≤ E ^ 3 := by nlinarith
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    calc |P1 N H c θ E| * E ≤ 3 * C ^ 2 * K * E := by gcongr
      _ = 3 * C ^ 2 * (K * E) := by ring
      _ ≤ 3 * C ^ 2 * (K ^ 3 * E ^ 3) := by gcongr
      _ = _ := by ring
  calc _ ≤ |P3 N H c θ E * E ^ 3| + |3 * (P2 N H c θ E * E ^ 2)| + |P1 N H c θ E * E| :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ 27 * C ^ 2 * K ^ 3 * E ^ 3 + 27 * C ^ 2 * K ^ 3 * E ^ 3 + 3 * C ^ 2 * K ^ 3 * E ^ 3 := by
        gcongr
    _ = 57 * C ^ 2 * K ^ 3 * E ^ 3 := by ring

lemma hd3_eq_zero {N H c θ s : ℝ} (hH : 0 < H) (hN : 0 < N)
    (hs : s ∉ Icc (Real.log (3 / 2)) (Real.log N)) : hd3 N H c θ s = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hs
  have ht : Real.exp s < 3 / 2 ∨ N < Real.exp s := by
    rcases hs with h | h
    · left; have := Real.exp_lt_exp.mpr h; rwa [Real.exp_log (by norm_num)] at this
    · right; have := Real.exp_lt_exp.mpr h; rwa [Real.exp_log hN] at this
  obtain ⟨z1, z2, z3⟩ := W_eq_zero_outside (N := N) hH ht
  have z0 : wt N H (Real.exp s) = 0 := by
    rcases ht with h | h
    · exact wt_eq_zero_of_le h.le
    · exact wt_eq_zero_of_ge hH h.le
  simp only [hd3, P1, P2, P3, z0, z1, z2, z3]
  ring


/-- Integration by parts for the Laplace transform, for a `C¹` function with compact support. -/
lemma laplace_deriv_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hfc : Continuous f) (hf'c : Continuous f') (hcf : HasCompactSupport f)
    (hcf' : HasCompactSupport f') (z : ℂ) :
    GoldbachR581.laplaceTransform f' z = -z * GoldbachR581.laplaceTransform f z := by
  let u (x : ℝ) : ℂ := Complex.exp (z * (x : ℂ))
  let u' (x : ℝ) : ℂ := z * u x
  have hu (x : ℝ) : HasDerivAt u (u' x) x := by
    have hd : HasDerivAt (fun t : ℂ => z * t) z (x : ℂ) := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id (x : ℂ)).const_mul z
    simpa only [u, u', mul_comm] using hd.cexp.comp_ofReal
  have hv (x : ℝ) : HasDerivAt (fun x => ((f x : ℝ) : ℂ)) ((f' x : ℝ) : ℂ) x := (hf x).ofReal_comp
  have huc : Continuous u := by unfold u; fun_prop
  have huc' : Continuous u' := continuous_const.mul huc
  have hint {v : ℝ → ℝ} (hv : Continuous v) (hcv : HasCompactSupport v) {w : ℝ → ℂ}
      (hw : Continuous w) : MeasureTheory.Integrable (fun x => w x * ((v x : ℝ) : ℂ)) := by
    apply Continuous.integrable_of_hasCompactSupport (hw.mul (Complex.continuous_ofReal.comp hv))
    exact (hcv.comp_left Complex.ofReal_zero).mul_left
  calc GoldbachR581.laplaceTransform f' z = ∫ x : ℝ, u x * ((f' x : ℝ) : ℂ) := by
        simp only [GoldbachR581.laplaceTransform, u, mul_comm]
    _ = -(∫ x : ℝ, u' x * ((f x : ℝ) : ℂ)) :=
        MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hu x)
          (fun x _ => hv x) (hint hf'c hcf' huc) (hint hfc hcf huc') (hint hfc hcf huc)
    _ = _ := by
        rw [neg_mul, GoldbachR581.laplaceTransform, ← MeasureTheory.integral_const_mul]
        simp only [u', u, mul_left_comm, mul_comm]

lemma continuous_hth_d (N H c θ : ℝ) : Continuous (hth N H c θ) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_hth N H c θ s).continuousAt

/-- Three integrations by parts: the transform of the third derivative is `(-z)³ L(h)`. -/
lemma laplace_hd3_eq {N H c θ : ℝ} (hH : 0 < H) (hN : 0 < N) (z : ℂ) :
    GoldbachR581.laplaceTransform (hd3 N H c θ) z =
      (-z) ^ 3 * GoldbachR581.laplaceTransform (hth N H c θ) z := by
  have hc0 : HasCompactSupport (hth N H c θ) :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) (tsupport_hth hH hN)
  have d1 : deriv (hth N H c θ) = hd1 N H c θ := funext fun s => (hasDerivAt_hth N H c θ s).deriv
  have d2 : deriv (hd1 N H c θ) = hd2 N H c θ := funext fun s => (hasDerivAt_hd1 N H c θ s).deriv
  have d3 : deriv (hd2 N H c θ) = hd3 N H c θ := funext fun s => (hasDerivAt_hd2 N H c θ s).deriv
  have hc1 : HasCompactSupport (hd1 N H c θ) := by rw [← d1]; exact hc0.deriv
  have hc2 : HasCompactSupport (hd2 N H c θ) := by rw [← d2]; exact hc1.deriv
  have hc3 : HasCompactSupport (hd3 N H c θ) := by rw [← d3]; exact hc2.deriv
  have ct1 : Continuous (hd1 N H c θ) :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_hd1 N H c θ s).continuousAt
  have ct2 : Continuous (hd2 N H c θ) :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_hd2 N H c θ s).continuousAt
  rw [laplace_deriv_of_hasDerivAt (hasDerivAt_hd2 N H c θ) ct2 (continuous_hd3 N H c θ) hc2 hc3,
    laplace_deriv_of_hasDerivAt (hasDerivAt_hd1 N H c θ) ct1 ct2 hc1 hc2,
    laplace_deriv_of_hasDerivAt (hasDerivAt_hth N H c θ) (continuous_hth_d N H c θ) ct1 hc0 hc1]
  ring

lemma norm_laplace_le_interval {h : ℝ → ℝ} (hh : MeasureTheory.Integrable h)
    {a b : ℝ} (hab : Function.support h ⊆ Icc a b) (z : ℂ) :
    ‖GoldbachR581.laplaceTransform h z‖ ≤
      (∫ x : ℝ, ‖h x‖) * Real.exp (max (z.re * a) (z.re * b)) := by
  unfold GoldbachR581.laplaceTransform
  apply (MeasureTheory.norm_integral_le_integral_norm _).trans
  rw [← MeasureTheory.integral_mul_const]
  apply MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hh.norm.mul_const _)
  filter_upwards with x
  by_cases hx : h x = 0
  · simp [hx]
  obtain ⟨hla, hhb⟩ := hab (Function.mem_support.mpr hx)
  have hprod : z.re * x ≤ max (z.re * a) (z.re * b) := by
    by_cases hz : 0 ≤ z.re
    · exact (mul_le_mul_of_nonneg_left hhb hz).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hla (le_of_not_ge hz)).trans (le_max_left _ _)
  simp only [norm_mul, Complex.norm_real, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hprod) (norm_nonneg _)

/-- The cubic decay hypothesis of the explicit formula, for the test functions `hth`. -/
lemma hth_cubic_decay {N H c θ : ℝ} (hH : 0 < H) (hN : 0 < N) :
    GoldbachR581.HasLaplaceCubicDecay (hth N H c θ) (Real.log (3 / 2)) (Real.log N) := by
  have hc0 : HasCompactSupport (hth N H c θ) :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) (tsupport_hth hH hN)
  have hsupp0 : Function.support (hth N H c θ) ⊆ Icc (Real.log (3 / 2)) (Real.log N) :=
    (subset_tsupport _).trans (tsupport_hth hH hN)
  have hsupp3 : Function.support (hd3 N H c θ) ⊆ Icc (Real.log (3 / 2)) (Real.log N) := by
    intro s hs
    by_contra h
    exact hs (hd3_eq_zero hH hN h)
  have hc3 : HasCompactSupport (hd3 N H c θ) :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
      (closure_minimal hsupp3 isClosed_Icc)
  have hi0 : MeasureTheory.Integrable (hth N H c θ) :=
    (continuous_hth_d N H c θ).integrable_of_hasCompactSupport (μ := MeasureTheory.volume) hc0
  have hi3 : MeasureTheory.Integrable (hd3 N H c θ) :=
    (continuous_hd3 N H c θ).integrable_of_hasCompactSupport (μ := MeasureTheory.volume) hc3
  have hI0 : 0 ≤ ∫ x : ℝ, ‖hth N H c θ x‖ :=
    MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  have hI3 : 0 ≤ ∫ x : ℝ, ‖hd3 N H c θ x‖ :=
    MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  refine ⟨(∫ x : ℝ, ‖hth N H c θ x‖) + ∫ x : ℝ, ‖hd3 N H c θ x‖, by positivity, fun z => ?_⟩
  set E := Real.exp (max (z.re * Real.log (3 / 2)) (z.re * Real.log N)) with hE
  have h0 := norm_laplace_le_interval hi0 hsupp0 z
  have h3 := norm_laplace_le_interval hi3 hsupp3 z
  rw [laplace_hd3_eq hH hN z, norm_mul, norm_pow, norm_neg] at h3
  rw [le_div_iff₀ (by positivity)]
  have him : |z.im| ^ 3 ≤ ‖z‖ ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm z) 3
  have hL0 : 0 ≤ ‖GoldbachR581.laplaceTransform (hth N H c θ) z‖ := norm_nonneg _
  have hm : ‖GoldbachR581.laplaceTransform (hth N H c θ) z‖ * |z.im| ^ 3 ≤
      ‖z‖ ^ 3 * ‖GoldbachR581.laplaceTransform (hth N H c θ) z‖ := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right him hL0
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  nlinarith

/-- Cubic decay of the Laplace transform on the critical line. -/
theorem norm_laplace_hth_cubic {C : ℝ} (hC1 : 1 ≤ C) (hC : ∀ k ≤ 3, ∀ x, |S k x| ≤ C)
    {N H c θ : ℝ} (hH : 1 ≤ H) (hN : 2 + H ≤ N) (z : ℂ) (hz : z.re = 1 / 2) :
    ‖GoldbachR581.laplaceTransform (hth N H c θ) z‖ * ‖z‖ ^ 3 ≤
      114 * C ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N := by
  have hH0 : 0 < H := by linarith
  have hN0 : 0 < N := by linarith
  have hab : Real.log (3 / 2) ≤ Real.log N := Real.log_le_log (by norm_num) (by linarith)
  have ha0 : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
  have hcs : HasCompactSupport (hth N H c θ) :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) (tsupport_hth hH0 hN0)
  have key := laplace_hd3_eq (c := c) (θ := θ) hH0 hN0 z
  have hnorm : ‖GoldbachR581.laplaceTransform (hth N H c θ) z‖ * ‖z‖ ^ 3 =
      ‖GoldbachR581.laplaceTransform (hd3 N H c θ) z‖ := by
    rw [key, norm_mul, norm_pow, norm_neg]; ring
  rw [hnorm]
  set B := 57 * C ^ 2 * (1 + |c|) ^ 3 * N ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  unfold GoldbachR581.laplaceTransform
  have hint : ∀ s, ‖((hd3 N H c θ s : ℝ) : ℂ) * Complex.exp (z * (s : ℂ))‖ =
      |hd3 N H c θ s| * Real.exp (s / 2) := by
    intro s
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re, hz]; ring
  have hcont : Continuous fun s => |hd3 N H c θ s| * Real.exp (s / 2) :=
    (continuous_hd3 N H c θ).abs.mul (Real.continuous_exp.comp (continuous_id.div_const 2))
  have hzero : ∀ s, s ∉ Icc (Real.log (3 / 2)) (Real.log N) →
      |hd3 N H c θ s| * Real.exp (s / 2) = 0 := by
    intro s hs; rw [hd3_eq_zero hH0 hN0 hs, abs_zero, zero_mul]
  calc ‖∫ s : ℝ, ((hd3 N H c θ s : ℝ) : ℂ) * Complex.exp (z * (s : ℂ))‖
      ≤ ∫ s : ℝ, ‖((hd3 N H c θ s : ℝ) : ℂ) * Complex.exp (z * (s : ℂ))‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ s : ℝ, |hd3 N H c θ s| * Real.exp (s / 2) := by simp_rw [hint]
    _ = ∫ s in Real.log (3 / 2)..Real.log N, |hd3 N H c θ s| * Real.exp (s / 2) := by
        rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    _ ≤ ∫ s in Real.log (3 / 2)..Real.log N, B * Real.exp (s / 2) := by
        refine intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable _ _)
          ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const 2))).intervalIntegrable _ _)
          (fun s hs => ?_)
        have h3 := hd3_bound hC1 hC (N := N) (c := c) (θ := θ) hH (ha0.trans hs.1)
        have hE : Real.exp s ^ 3 ≤ N ^ 3 := by
          have : Real.exp s ≤ N := by
            have := Real.exp_le_exp.mpr hs.2; rwa [Real.exp_log hN0] at this
          exact pow_le_pow_left₀ (Real.exp_pos s).le this 3
        have := Real.exp_pos (s / 2)
        calc |hd3 N H c θ s| * Real.exp (s / 2)
            ≤ (57 * C ^ 2 * (1 + |c|) ^ 3 * Real.exp s ^ 3) * Real.exp (s / 2) := by gcongr
          _ ≤ B * Real.exp (s / 2) := by rw [hB]; gcongr
    _ = B * (∫ s in Real.log (3 / 2)..Real.log N, Real.exp (s / 2)) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ B * (2 * Real.sqrt N) := by
        gcongr
        have hc : Continuous fun s : ℝ => Real.exp (s / 2) :=
          Real.continuous_exp.comp (continuous_id.div_const 2)
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := Real.log (3 / 2))
          (b := Real.log N) (f := fun s => 2 * Real.exp (s / 2)) (f' := fun s => Real.exp (s / 2))
          (fun s _ => by
            have h := HasDerivAt.comp (h₂ := Real.exp) (h := fun s : ℝ => s / 2) s
              (Real.hasDerivAt_exp (s / 2)) ((hasDerivAt_id' s).div_const 2)
            have h' : HasDerivAt (fun s => Real.exp (s / 2)) (Real.exp (s / 2) * (1 / 2)) s := h
            exact (h'.const_mul 2).congr_deriv (by ring)) (hc.intervalIntegrable _ _)
        rw [this, Real.exp_half, Real.exp_log hN0]
        have := Real.exp_pos (Real.log (3 / 2) / 2)
        linarith
    _ = 114 * C ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N := by rw [hB]; ring




/-- Order of a Dirichlet `L`-function in the strip, as a natural number. -/
lemma dOrder_eq_natOrder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : z.re < 1) :
    GoldbachR581.dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
  have ha : AnalyticAt ℂ χ.LFunction z :=
    GoldbachR581.analyticAt_dirichletL_of_regular_parameter (.inl (by
      intro he
      norm_num [he] at hz))
  have hm := GoldbachR581.meromorphicOrderAt_dirichletL_ne_top χ z
  rw [ha.meromorphicOrderAt_eq] at hm
  have hn : analyticOrderAt χ.LFunction z ≠ ⊤ := by
    intro ht
    simp [ht] at hm
  apply WithTop.coe_injective
  rw [GoldbachR581.dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn]
  simp

/-- A nonzero critical term sits at a zero of the `L`-function. -/
lemma critTerm_ne_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {W : ℂ → ℂ} {z : ℂ}
    (h : GoldbachR581.dirichletCriticalZeroTerm χ W z ≠ 0) :
    z.re ∈ Ioo (0 : ℝ) 1 ∧ χ.LFunction z = 0 ∧
      ‖GoldbachR581.dirichletCriticalZeroTerm χ W z‖ =
        (analyticOrderNatAt χ.LFunction z : ℝ) * ‖W z‖ := by
  unfold GoldbachR581.dirichletCriticalZeroTerm at h ⊢
  by_cases hz : z.re ∈ Ioo (0 : ℝ) 1
  · rw [if_pos hz] at h ⊢
    have ho := dOrder_eq_natOrder χ hz.2
    rw [ho] at h ⊢
    refine ⟨hz, ?_, ?_⟩
    · by_contra hL
      have ha : AnalyticAt ℂ χ.LFunction z :=
        GoldbachR581.analyticAt_dirichletL_of_regular_parameter (.inl (by
          intro he; have := hz.2; norm_num [he] at this))
      have horder := (ha.analyticOrderAt_eq_zero).2 hL
      apply h
      simp [analyticOrderNatAt, horder]
    · rw [norm_mul]; push_cast; rw [Complex.norm_natCast]
  · rw [if_neg hz] at h; exact absurd rfl h

/-- Sum over the zeros of a primitive `L`-function, under GRH, given window counts,
window bounds for `W`, and a cubic bound for `W` on the critical line. -/
theorem crit_sum_le
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {W : ℂ → ℂ}
    (hsum : Summable fun z => ‖GoldbachR581.dirichletCriticalZeroTerm χ W z‖)
    {T A : ℝ} (hT : 2 ≤ T) (hA : 0 ≤ A)
    (hcubic : ∀ z : ℂ, z.re = 1 / 2 → ‖W z‖ * ‖z‖ ^ 3 ≤ A)
    (cnt : ℕ → ℝ)
    (hcnt : ∀ (k : ℕ) (U : Finset ℂ), (∀ z ∈ U, z.re = 1 / 2 ∧ (k : ℝ) ≤ |z.im| ∧
      |z.im| < k + 1 ∧ χ.LFunction z = 0) →
      (∑ z ∈ U, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤ cnt k)
    (G : ℕ → ℝ) (hG0 : ∀ k, 0 ≤ G k)
    (hG : ∀ z : ℂ, z.re = 1 / 2 → ∀ k : ℕ, (k : ℝ) ≤ |z.im| → |z.im| < k + 1 → ‖W z‖ ≤ G k) :
    ‖∑' z, GoldbachR581.dirichletCriticalZeroTerm χ W z‖ ≤
      (∑ k ∈ Finset.range (⌊T⌋₊ + 1), cnt k * G k) +
        A * (8 * (Real.log ((q : ℝ) * T) + 6) / T ^ 2) := by
  classical
  set F : ℂ → ℝ := fun z => ‖GoldbachR581.dirichletCriticalZeroTerm χ W z‖ with hF
  set Flo : ℂ → ℝ := fun z => if |z.im| ≤ T then F z else 0 with hFlo
  set Fhi : ℂ → ℝ := fun z => if T < |z.im| then F z else 0 with hFhi
  have hsplit : ∀ z, F z = Flo z + Fhi z := by
    intro z; simp only [hFlo, hFhi]
    by_cases h : |z.im| ≤ T
    · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
    · rw [if_neg h, if_pos (not_le.mp h), zero_add]
  have hF0 : ∀ z, 0 ≤ F z := fun z => norm_nonneg _
  have hlo_le : ∀ z, Flo z ≤ F z := fun z => by simp only [hFlo]; split_ifs <;> simp [hF0 z]
  have hhi_le : ∀ z, Fhi z ≤ F z := fun z => by simp only [hFhi]; split_ifs <;> simp [hF0 z]
  have hlo0 : ∀ z, 0 ≤ Flo z := fun z => by simp only [hFlo]; split_ifs <;> simp [hF0 z]
  have hhi0 : ∀ z, 0 ≤ Fhi z := fun z => by simp only [hFhi]; split_ifs <;> simp [hF0 z]
  have hslo : Summable Flo := Summable.of_nonneg_of_le hlo0 hlo_le hsum
  have hshi : Summable Fhi := Summable.of_nonneg_of_le hhi0 hhi_le hsum
  -- the high part
  have hhigh := GoldbachZeroCount.primitive_tsum_tail_norm_bound χ hχ hT hA Fhi hhi0 (by
    intro z hz
    simp only [hFhi] at hz ⊢
    by_cases hT' : T < |z.im|
    · rw [if_pos hT'] at hz ⊢
      have hne : GoldbachR581.dirichletCriticalZeroTerm χ W z ≠ 0 := fun h => hz (by simp [hF, h])
      obtain ⟨hstrip, hL, hnorm⟩ := critTerm_ne_zero hne
      have hre := GoldbachR581.Triangular.re_eq_half_of_grh hGRH hχ hstrip.1 hstrip.2 hL
      refine ⟨hre, hT'.le, ?_⟩
      simp only [hF]
      rw [hnorm]
      have him : 0 < |z.im| := lt_of_lt_of_le (by linarith) hT'.le
      have hzn : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have hW := hcubic z hre
      have hz3 : |z.im| ^ 3 ≤ ‖z‖ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hzn 3
      have hWz : ‖W z‖ ≤ A / |z.im| ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        calc ‖W z‖ * |z.im| ^ 3 ≤ ‖W z‖ * ‖z‖ ^ 3 := mul_le_mul_of_nonneg_left hz3 (norm_nonneg _)
          _ ≤ A := hW
      calc (analyticOrderNatAt χ.LFunction z : ℝ) * ‖W z‖
          ≤ (analyticOrderNatAt χ.LFunction z : ℝ) * (A / |z.im| ^ 3) :=
            mul_le_mul_of_nonneg_left hWz (Nat.cast_nonneg _)
        _ = A * ((analyticOrderNatAt χ.LFunction z : ℝ) / |z.im| ^ 3) := by ring
    · rw [if_neg hT'] at hz; exact absurd rfl hz)
  -- the low part: a finite sum over the zeros with |Im| ≤ T
  obtain ⟨Z, hZ⟩ := GoldbachZeroCount.exists_nontrivial_character_zero_finset χ T
  have hlo_eq : ∑' z, Flo z = ∑ z ∈ Z, Flo z := by
    refine tsum_eq_sum fun z hz => ?_
    simp only [hFlo]
    by_cases hT' : |z.im| ≤ T
    · rw [if_pos hT']
      by_contra hne
      have hne' : GoldbachR581.dirichletCriticalZeroTerm χ W z ≠ 0 := fun h => hne (by simp [hF, h])
      obtain ⟨hstrip, hL, _⟩ := critTerm_ne_zero hne'
      exact hz ((hZ z).mpr ⟨hstrip.1, hstrip.2, hT', hL⟩)
    · rw [if_neg hT']
  have hZre : ∀ z ∈ Z, z.re = 1 / 2 := fun z hz => by
    obtain ⟨h0, h1, _, hL⟩ := (hZ z).mp hz
    exact GoldbachR581.Triangular.re_eq_half_of_grh hGRH hχ h0 h1 hL
  have hpt : ∀ z ∈ Z, Flo z ≤ (analyticOrderNatAt χ.LFunction z : ℝ) * G ⌊|z.im|⌋₊ := by
    intro z hz
    obtain ⟨h0, h1, hTz, hL⟩ := (hZ z).mp hz
    simp only [hFlo, if_pos hTz, hF]
    by_cases hne : GoldbachR581.dirichletCriticalZeroTerm χ W z = 0
    · rw [hne, norm_zero]; exact mul_nonneg (Nat.cast_nonneg _) (hG0 _)
    · obtain ⟨_, _, hnorm⟩ := critTerm_ne_zero hne
      rw [hnorm]
      refine mul_le_mul_of_nonneg_left (hG z (hZre z hz) _ (Nat.floor_le (abs_nonneg _))
        (Nat.lt_floor_add_one _)) (Nat.cast_nonneg _)
  have hbin : ∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) * G ⌊|z.im|⌋₊ ≤
      ∑ k ∈ Finset.range (⌊T⌋₊ + 1), cnt k * G k := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Z) (t := Finset.range (⌊T⌋₊ + 1))
      (g := fun z => ⌊|z.im|⌋₊) (fun z hz => by
        obtain ⟨_, _, hTz, _⟩ := (hZ z).mp hz
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor hTz)))]
    refine Finset.sum_le_sum fun k _ => ?_
    have heq : ∑ z ∈ Z.filter (fun z => ⌊|z.im|⌋₊ = k),
        (analyticOrderNatAt χ.LFunction z : ℝ) * G ⌊|z.im|⌋₊ =
        (∑ z ∈ Z.filter (fun z => ⌊|z.im|⌋₊ = k), (analyticOrderNatAt χ.LFunction z : ℝ)) * G k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [(Finset.mem_filter.mp hz).2]
    rw [heq]
    refine mul_le_mul_of_nonneg_right (hcnt k _ fun z hz => ?_) (hG0 k)
    obtain ⟨hzZ, hk⟩ := Finset.mem_filter.mp hz
    obtain ⟨_, _, _, hL⟩ := (hZ z).mp hzZ
    refine ⟨hZre z hzZ, ?_, ?_, hL⟩
    · rw [← hk]; exact Nat.floor_le (abs_nonneg _)
    · rw [← hk]; exact Nat.lt_floor_add_one _
  calc ‖∑' z, GoldbachR581.dirichletCriticalZeroTerm χ W z‖ ≤ ∑' z, F z :=
        norm_tsum_le_tsum_norm hsum
    _ = ∑' z, Flo z + ∑' z, Fhi z := by
        rw [← hslo.tsum_add hshi]; exact tsum_congr hsplit
    _ ≤ (∑ k ∈ Finset.range (⌊T⌋₊ + 1), cnt k * G k) +
          A * (8 * (Real.log ((q : ℝ) * T) + 6) / T ^ 2) := by
        gcongr
        · rw [hlo_eq]
          exact (Finset.sum_le_sum hpt).trans hbin
        · exact hhigh.2




lemma window_part_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1) (t : ℝ)
    (U : Finset ℂ) (hU : ∀ z ∈ U, z.re = 1 / 2 ∧ |z.im - t| ≤ 1 / 2) {k : ℕ} (ht : |t| ≤ k + 1) :
    (∑ z ∈ U, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤ 41 / 10 * Real.log (96 * q * (k + 4)) := by
  have h := GoldbachZeroCount.nonprincipal_window_order_le χ hχ1 t U hU
  push_cast at h
  refine h.trans ?_
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hle : 96 * (q : ℝ) * (|t| + 3) ≤ 96 * q * (k + 4) := by
    have : |t| + 3 ≤ (k : ℝ) + 4 := by linarith
    nlinarith
  have hpos : 0 < 96 * (q : ℝ) * (|t| + 3) := by positivity
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) (by norm_num)

/-- `‖ζ₁(z)‖ ≤ ‖z‖ + 16 ‖z - 1‖ ‖z‖` for `Re z ≥ 1/16`, where `ζ₁(z) = (z - 1) ζ(z)`. -/
lemma zeta1_norm_bound (z : ℂ) (hz : 1 / 16 ≤ z.re) :
    ‖riemannZeta₁ z‖ ≤ ‖z‖ + ‖z - 1‖ * ‖z‖ * 16 := by
  have hz' : 0 < z.re := by linarith
  have he : -(z.re + 1) < -1 := by linarith
  have hI : ‖∫ t in Set.Ioi (1 : ℝ),
      (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))‖ ≤ 16 := by
    calc _ ≤ ∫ t in Set.Ioi (1 : ℝ), t ^ (-(z.re + 1)) := by
          apply MeasureTheory.norm_integral_le_of_norm_le
            (integrableOn_Ioi_rpow_of_lt he zero_lt_one)
          filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume)
            measurableSet_Ioi] with t ht
          have ht' : (0 : ℝ) < t := zero_lt_one.trans ht
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht', Complex.neg_re, Complex.add_re,
            Complex.one_re, Complex.norm_real, Real.norm_eq_abs]
          apply mul_le_of_le_one_left (Real.rpow_nonneg ht'.le _)
          rw [abs_le]
          constructor
          · have := Nat.floor_le ht'.le; linarith
          · have := Nat.lt_floor_add_one t; linarith
      _ ≤ 16 := by
          rw [integral_Ioi_rpow_of_lt he zero_lt_one, Real.one_rpow,
            show -(z.re + 1) + 1 = -z.re by ring, neg_div_neg_eq, div_le_iff₀ hz']
          linarith
  rw [GoldbachZeroCount.zeta_pole_removed_eq_floor_integral z hz']
  set I := ∫ t in Set.Ioi (1 : ℝ), (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))
  calc ‖z - (z - 1) * z * I‖ ≤ ‖z‖ + ‖(z - 1) * z * I‖ := norm_sub_le _ _
    _ = ‖z‖ + ‖z - 1‖ * ‖z‖ * ‖I‖ := by rw [norm_mul, norm_mul]
    _ ≤ ‖z‖ + ‖z - 1‖ * ‖z‖ * 16 := by
        have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ ‖z - 1‖ * ‖z‖ by positivity)
        linarith

lemma zeta1_order {z : ℂ} (hz : z ≠ 1) :
    analyticOrderNatAt riemannZeta₁ z = analyticOrderNatAt riemannZeta z := by
  have he : riemannZeta₁ =ᶠ[nhds z] fun w => (w - 1) * riemannZeta w := by
    filter_upwards [compl_singleton_mem_nhds hz] with w hw
    rw [riemannZeta_eq_inv_sub_mul hw, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hw), one_mul]
  have hfactor : AnalyticAt ℂ (fun w : ℂ => w - 1) z := by fun_prop
  have hζ : AnalyticAt ℂ riemannZeta z :=
    DifferentiableOn.analyticAt (s := {1}ᶜ)
      (fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt)
      (isOpen_compl_singleton.mem_nhds hz)
  rw [analyticOrderNatAt, analyticOrderAt_congr he, analyticOrderAt_fun_mul hfactor hζ,
    hfactor.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hz), zero_add]
  rfl

/-- Explicit zero count for `ζ` in the two lowest unit windows (centres `|t| ≤ 3/2`). -/
lemma zeta_small_window_order_le (t : ℝ) (ht : |t| ≤ 3 / 2) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, z.re = 1 / 2 ∧ |z.im - t| ≤ 1 / 2) :
    ((∑ z ∈ Z, analyticOrderNatAt riemannZeta z) : ℝ) ≤ 23 / 5 * Real.log 1600 := by
  set c : ℂ := ⟨3 / 2, t⟩ with hc
  have hcre : c.re = 3 / 2 := rfl
  have hcim : c.im = t := rfl
  have hc1lo : (1 / 2 : ℝ) ≤ ‖c - 1‖ := by
    have h := Complex.abs_re_le_norm (c - 1)
    rw [Complex.sub_re, hcre, Complex.one_re] at h
    norm_num at h
    linarith
  have hc1hi : ‖c - 1‖ ≤ 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im (c - 1)
    rw [Complex.sub_re, hcre, Complex.one_re, Complex.sub_im, hcim, Complex.one_im] at h
    norm_num at h
    linarith
  have hchi : ‖c‖ ≤ 3 := by
    have h := Complex.norm_le_abs_re_add_abs_im c
    rw [hcre, hcim] at h
    norm_num at h
    linarith
  have hζ : (1 / 3 : ℝ) ≤ ‖riemannZeta c‖ := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      GoldbachZeroCount.third_le_norm_dirichletL_at_three_halves (1 : DirichletCharacter ℂ 1)
        (s := c) hcre
  have hcne : c ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hcre, Complex.one_re] at this
    norm_num at this
  have hcen : (1 / 6 : ℝ) ≤ ‖riemannZeta₁ c‖ := by
    have e : riemannZeta₁ c = (c - 1) * riemannZeta c := by
      rw [riemannZeta_eq_inv_sub_mul hcne, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hcne),
        one_mul]
    rw [e, norm_mul]
    nlinarith
  have hcpos : 0 < ‖riemannZeta₁ c‖ := by linarith
  have hbound : ∀ z ∈ Metric.sphere c (23 / 16), ‖riemannZeta₁ z‖ ≤ 257 := by
    intro z hz
    have hd : ‖z - c‖ = 23 / 16 := by simpa only [Metric.mem_sphere, dist_eq_norm] using hz
    have hre : (1 / 16 : ℝ) ≤ z.re := by
      have h := Complex.abs_re_le_norm (z - c)
      rw [hd, Complex.sub_re, hcre] at h
      have := (abs_le.mp h).1
      linarith
    have hz1 : ‖z‖ ≤ 9 / 2 := by
      have := norm_le_norm_sub_add z c
      linarith
    have hz2 : ‖z - 1‖ ≤ 7 / 2 := by
      have := norm_le_norm_sub_add (z - 1) (c - 1)
      rw [show (z - 1) - (c - 1) = z - c by ring, hd] at this
      linarith
    have h := zeta1_norm_bound z hre
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg _
    have hz20 : 0 ≤ ‖z - 1‖ := norm_nonneg _
    have : ‖z - 1‖ * ‖z‖ ≤ 7 / 2 * (9 / 2) := mul_le_mul hz2 hz1 hz0 (by norm_num)
    nlinarith
  have hcount := GoldbachZeroCount.criticalLine_window_order_le
    (fun z => differentiable_riemannZeta₁.analyticAt z) t 257 (by norm_num) Z hZ
    (norm_pos_iff.mp hcpos) hbound
  have heqN : ∑ z ∈ Z, analyticOrderNatAt riemannZeta₁ z =
      ∑ z ∈ Z, analyticOrderNatAt riemannZeta z := by
    apply Finset.sum_congr rfl
    intro z hz
    have hz' : z ≠ 1 := by
      intro he
      have := (hZ z hz).1
      rw [he, Complex.one_re] at this
      norm_num at this
    exact zeta1_order hz'
  have heq : ((∑ z ∈ Z, analyticOrderNatAt riemannZeta₁ z) : ℝ) =
      ((∑ z ∈ Z, analyticOrderNatAt riemannZeta z) : ℝ) := by
    exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) heqN
  rw [← heq]
  refine hcount.trans ?_
  have hratio : (5 / 23 : ℝ) ≤ Real.log (23 / 18) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 23 / 18)
    norm_num at h ⊢
    linarith
  have hrpos : 0 < Real.log (23 / 18) := by linarith
  have hq : 257 / ‖riemannZeta₁ c‖ ≤ 1600 := by
    rw [div_le_iff₀ hcpos]; linarith
  have hlog : Real.log (257 / ‖riemannZeta₁ c‖) ≤ Real.log 1600 :=
    Real.log_le_log (by positivity) hq
  have hl1600 : 0 ≤ Real.log 1600 := Real.log_nonneg (by norm_num)
  rw [div_le_iff₀ hrpos]
  have hlog0 : 0 ≤ Real.log (257 / ‖riemannZeta₁ c‖) ∨ Real.log (257 / ‖riemannZeta₁ c‖) < 0 :=
    le_or_gt 0 _
  nlinarith

/-- The explicit constant for the two lowest windows of `ζ`. -/
noncomputable def Czeta : ℝ := 2 * (23 / 5 * Real.log 1600)

lemma Czeta_nonneg : 0 ≤ Czeta := by
  unfold Czeta
  have : 0 ≤ Real.log 1600 := Real.log_nonneg (by norm_num)
  positivity

/-- Window counts for primitive characters, uniformly in the modulus, with an explicit constant. -/
theorem window_count : ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ (k : ℕ) (U : Finset ℂ),
    (∀ z ∈ U, z.re = 1 / 2 ∧ (k : ℝ) ≤ |z.im| ∧ |z.im| < k + 1 ∧ χ.LFunction z = 0) →
    (∑ z ∈ U, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤
      2 * (41 / 10 * Real.log (96 * q * (k + 4))) + Czeta := by
  classical
  intro q _ χ hχ k U hU
  have hlog0 : 0 ≤ Real.log (96 * q * (k + 4)) := by
    apply Real.log_nonneg
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hCz0 := Czeta_nonneg
  rw [← Finset.sum_filter_add_sum_filter_not U (fun z => 0 ≤ z.im)]
  have hpos : ∀ z ∈ U.filter (fun z => 0 ≤ z.im), z.re = 1 / 2 ∧ |z.im - (k + 1 / 2)| ≤ 1 / 2 := by
    intro z hz
    obtain ⟨hzU, him⟩ := Finset.mem_filter.mp hz
    obtain ⟨hre, hk1, hk2, _⟩ := hU z hzU
    rw [abs_of_nonneg him] at hk1 hk2
    exact ⟨hre, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hneg : ∀ z ∈ U.filter (fun z => ¬ 0 ≤ z.im), z.re = 1 / 2 ∧ |z.im - (-(k + 1 / 2))| ≤ 1 / 2 := by
    intro z hz
    obtain ⟨hzU, him⟩ := Finset.mem_filter.mp hz
    obtain ⟨hre, hk1, hk2, _⟩ := hU z hzU
    rw [abs_of_neg (not_le.mp him)] at hk1 hk2
    exact ⟨hre, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have ht1 : |(k : ℝ) + 1 / 2| ≤ k + 1 := by rw [abs_of_pos (by positivity)]; linarith
  have ht2 : |-((k : ℝ) + 1 / 2)| ≤ k + 1 := by rw [abs_neg]; exact ht1
  by_cases hχ1 : χ ≠ 1
  · have a := window_part_le χ hχ1 _ _ hpos ht1
    have b := window_part_le χ hχ1 _ _ hneg ht2
    linarith
  · push_neg at hχ1
    have hq1 : q = 1 := by
      have h1 : χ.conductor = q := hχ
      rw [hχ1, DirichletCharacter.conductor_one] at h1
      exact h1.symm
    subst hq1
    subst hχ1
    by_cases hk : 2 ≤ k
    · have hzeta : ∀ (t : ℝ), 5 / 2 ≤ |t| → |t| ≤ k + 1 → ∀ V : Finset ℂ,
          (∀ z ∈ V, z.re = 1 / 2 ∧ |z.im - t| ≤ 1 / 2) →
          (∑ z ∈ V, (analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction z : ℝ)) ≤
            41 / 10 * Real.log (96 * ((1 : ℕ) : ℝ) * (k + 4)) := by
        intro t ht ht' V hV
        have h := GoldbachZeroCount.zeta_window_order_le t ht V hV
        rw [DirichletCharacter.LFunction_modOne_eq]
        push_cast at h ⊢
        refine h.trans ?_
        have hle : 96 * (|t| + 3) ≤ 96 * (1 : ℝ) * (k + 4) := by linarith
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hle) (by norm_num)
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have a := hzeta _ (by rw [abs_of_pos (by positivity)]; linarith) ht1 _ hpos
      have b := hzeta _ (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) ht2 _ hneg
      linarith
    · push_neg at hk
      have hkR : (k : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hk
      have hsmall : ∀ (t : ℝ), |t| ≤ 3 / 2 → ∀ V : Finset ℂ,
          (∀ z ∈ V, z.re = 1 / 2 ∧ |z.im - t| ≤ 1 / 2) →
          (∑ z ∈ V, (analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction z : ℝ)) ≤
            23 / 5 * Real.log 1600 := by
        intro t ht V hV
        have h := zeta_small_window_order_le t ht V hV
        rw [DirichletCharacter.LFunction_modOne_eq]
        push_cast at h ⊢
        exact h
      have a := hsmall _ (by rw [abs_of_pos (by positivity)]; linarith) _ hpos
      have b := hsmall _ (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) _ hneg
      have hmain : 0 ≤ 2 * (41 / 10 * Real.log (96 * ((1 : ℕ) : ℝ) * (k + 4))) := by
        have : 0 ≤ Real.log (96 * ((1 : ℕ) : ℝ) * (k + 4)) := by simpa using hlog0
        positivity
      unfold Czeta
      linarith

theorem exists_window_count : ∃ Cz : ℝ, 0 ≤ Cz ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ (k : ℕ) (U : Finset ℂ),
    (∀ z ∈ U, z.re = 1 / 2 ∧ (k : ℝ) ≤ |z.im| ∧ |z.im| < k + 1 ∧ χ.LFunction z = 0) →
    (∑ z ∈ U, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤
      2 * (41 / 10 * Real.log (96 * q * (k + 4))) + Cz :=
  ⟨Czeta, Czeta_nonneg, window_count⟩

/-- The per-window weights. -/
noncomputable def Gw (N c : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 2 * Real.sqrt N else
    21 * Real.sqrt N / k + (if (k : ℝ) < 2 * |c| * N then 32 / Real.sqrt |c| else 0)

lemma Gw_nonneg (N c : ℝ) (k : ℕ) : 0 ≤ Gw N c k := by
  unfold Gw; split_ifs <;> positivity

lemma sum_Gw_le {N c : ℝ} (hN : 0 ≤ N) (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range (K + 1), Gw N c k ≤
      2 * Real.sqrt N + 21 * Real.sqrt N * (1 + Real.log K) + 64 * Real.sqrt |c| * N := by
  rw [Finset.sum_range_succ', Gw, if_pos rfl]
  have hsplit : ∀ k ∈ Finset.range K, Gw N c (k + 1) =
      21 * Real.sqrt N * (1 / ((k : ℝ) + 1)) +
        (if ((k : ℝ) + 1) < 2 * |c| * N then 32 / Real.sqrt |c| else 0) := by
    intro k _
    simp only [Gw, if_neg (Nat.succ_ne_zero k)]
    push_cast; ring_nf
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hharm : ∑ k ∈ Finset.range K, (1 / ((k : ℝ) + 1)) ≤ 1 + Real.log K := by
    have h := harmonic_le_one_add_log K
    have : (harmonic K : ℝ) = ∑ k ∈ Finset.range K, (1 / ((k : ℝ) + 1)) := by
      simp [harmonic, one_div]
    rw [← this]; exact h
  have hcnt : ∑ k ∈ Finset.range K,
      (if ((k : ℝ) + 1) < 2 * |c| * N then 32 / Real.sqrt |c| else 0) ≤ 64 * Real.sqrt |c| * N := by
    rcases eq_or_lt_of_le (abs_nonneg c) with hc | hc
    · rw [← hc]
      have : ∀ k ∈ Finset.range K, (if ((k : ℝ) + 1) < 2 * 0 * N then 32 / Real.sqrt 0 else 0) = 0 := by
        intro k _; rw [if_neg (by simp; positivity)]
      rw [Finset.sum_congr rfl this]; simp
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      set X := 2 * |c| * N with hX
      have hX0 : 0 ≤ X := by positivity
      have hcard : (((Finset.range K).filter (fun k : ℕ => ((k : ℝ) + 1) < X)).card : ℝ) ≤ X := by
        have hsub : (Finset.range K).filter (fun k : ℕ => ((k : ℝ) + 1) < X) ⊆
            Finset.range ⌊X⌋₊ := by
          intro k hk
          obtain ⟨_, hkX⟩ := Finset.mem_filter.mp hk
          rw [Finset.mem_range]
          have : (k : ℝ) + 1 ≤ ⌊X⌋₊ := by
            have h1 : ((k + 1 : ℕ) : ℝ) ≤ X := by push_cast; exact hkX.le
            exact_mod_cast Nat.le_floor h1
          exact_mod_cast (show (k : ℝ) < ⌊X⌋₊ by linarith)
        calc (((Finset.range K).filter (fun k : ℕ => ((k : ℝ) + 1) < X)).card : ℝ)
            ≤ (Finset.range ⌊X⌋₊).card := by exact_mod_cast Finset.card_le_card hsub
          _ = ⌊X⌋₊ := by simp
          _ ≤ X := Nat.floor_le hX0
      have hsq : 0 < Real.sqrt |c| := Real.sqrt_pos.mpr hc
      calc (((Finset.range K).filter (fun k : ℕ => ((k : ℝ) + 1) < X)).card : ℝ) *
            (32 / Real.sqrt |c|) ≤ X * (32 / Real.sqrt |c|) := by gcongr
        _ = 64 * (|c| / Real.sqrt |c|) * N := by rw [hX]; ring
        _ = 64 * Real.sqrt |c| * N := by rw [Real.div_sqrt]
  have := mul_le_mul_of_nonneg_left hharm (by positivity : (0 : ℝ) ≤ 21 * Real.sqrt N)
  linarith




lemma one_eighth_le_log : (1 / 8 : ℝ) ≤ Real.log (3 / 2) := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  norm_num at h ⊢
  linarith

lemma abs_hth_le (N H c θ t : ℝ) : ‖hth N H c θ t‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  simp only [hth]
  rw [abs_mul, abs_of_nonneg (wt_nonneg _ _ _)]
  exact mul_le_one₀ (wt_le_one _ _ _) (abs_nonneg _) (Real.abs_cos_le_one _)

lemma continuous_hth (N H c θ : ℝ) : Continuous (hth N H c θ) := continuous_hth_d N H c θ

/-- The trivial zeros contribute at most `5 log N`. -/
lemma trivial_zero_sum_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {N H c θ : ℝ}
    (hH : 0 < H) (hN : 3 / 2 ≤ N) :
    ‖∑' n, GoldbachR581.laplaceTransform (hth N H c θ) (GoldbachR581.dirichletTrivialZero χ n)‖ ≤
      5 * Real.log N := by
  have hN0 : 0 < N := by linarith
  have hb : (1 / 8 : ℝ) ≤ Real.log N :=
    one_eighth_le_log.trans (Real.log_le_log (by norm_num) hN)
  change ‖∑' n, GoldbachR581.Triangular.laplace (hth N H c θ)
    (GoldbachR581.dirichletTrivialZero χ n)‖ ≤ _
  have h := GoldbachR581.Triangular.norm_laplace_tsum_of_negative_real_parts hb
    (continuous_hth N H c θ)
    ((tsupport_hth hH hN0).trans (Icc_subset_Icc one_eighth_le_log le_rfl))
    (abs_hth_le N H c θ) (GoldbachR581.dirichletTrivialZero χ) (by
      intro n
      classical
      rw [GoldbachR581.dirichletTrivialZero]
      split_ifs <;> simp [Complex.mul_re] <;> linarith)
  linarith

/-- The bound for one primitive character and one phase `θ`. -/
theorem char_twist_bound_of
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0) {C0 Cz : ℝ} (hC1 : 1 ≤ C0)
    (hC : ∀ k ≤ 3, ∀ x, |S k x| ≤ C0) (hCz0 : 0 ≤ Cz)
    (hcount : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (k : ℕ) (U : Finset ℂ),
      (∀ z ∈ U, z.re = 1 / 2 ∧ (k : ℝ) ≤ |z.im| ∧ |z.im| < k + 1 ∧ χ.LFunction z = 0) →
      (∑ z ∈ U, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤
        2 * (41 / 10 * Real.log (96 * q * (k + 4))) + Cz) :
    ∀ (N H c θ : ℝ), 1 ≤ H → 2 + H ≤ N →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ‖GoldbachR581.mangoldtSum χ (hth N H c θ) -
          (if q = 1 then GoldbachR581.laplaceTransform (hth N H c θ) 1 else 0)‖ ≤
        5 * Real.log N +
          (2 * (41 / 10 * Real.log (96 * q * ((114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 *
            Real.sqrt N + 2) + 4))) + Cz) *
          (2 * Real.sqrt N + 21 * Real.sqrt N * (1 + Real.log (114 * C0 ^ 2 * (1 + |c|) ^ 3 *
            N ^ 3 * Real.sqrt N + 2)) + 64 * Real.sqrt |c| * N) +
          8 * (Real.log ((q : ℝ) * (114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N + 2)) + 6) := by
  intro N H c θ hH hN q _ χ hχ
  have hH0 : 0 < H := by linarith
  have hN0 : 0 < N := by linarith
  have hN32 : 3 / 2 ≤ N := by linarith
  set A := 114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N with hA
  set T := A + 2 with hT
  have hA0 : 0 ≤ A := by positivity
  have hT2 : 2 ≤ T := by linarith
  have hab0 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hab0' : Real.log (3 / 2) ≤ Real.log N := Real.log_le_log (by norm_num) hN32
  have hexp := GoldbachR581.mangoldtSum_eq_full_zero_sums_of_cubic hχ (continuous_hth N H c θ)
    (tsupport_hth hH0 hN0) hab0' (hth_cubic_decay hH0 hN0) hab0
  have hsum := GoldbachR581.summable_norm_laplace_dirichletCriticalZero_of_cubic χ
    (hth_cubic_decay (c := c) (θ := θ) hH0 hN0)
  -- the critical zeros
  have hcrit := crit_sum_le hGRH hχ hsum hT2 hA0
    (fun z hz => norm_laplace_hth_cubic hC1 hC hH hN z hz)
    (fun k => 2 * (41 / 10 * Real.log (96 * q * (k + 4))) + Cz) (fun k U hU => hcount q χ hχ k U hU)
    (Gw N c) (Gw_nonneg N c) (by
      intro z hz k hk1 hk2
      obtain ⟨htriv, hosc⟩ := norm_laplace_hth_crit (c := c) (θ := θ) hH hN z hz
      unfold Gw
      split_ifs with hk0 hlt
      · exact htriv
      · have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have him : z.im ≠ 0 := fun h => by rw [h, abs_zero] at hk1; linarith
        refine (hosc him).trans (add_le_add ?_ ?_)
        · exact div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 21 * Real.sqrt N) hkpos hk1
        · split_ifs <;> first | exact le_rfl | positivity
      · have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have him : z.im ≠ 0 := fun h => by rw [h, abs_zero] at hk1; linarith
        refine (hosc him).trans ?_
        rw [if_neg (fun h' => hlt (lt_of_le_of_lt hk1 h'))]
        simp only [add_zero]
        exact div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 21 * Real.sqrt N) hkpos hk1)
  have htriv := trivial_zero_sum_le χ (c := c) (θ := θ) hH0 hN32
  -- numerics
  have hK1 : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hsumG := sum_Gw_le (c := c) hN0.le ⌊T⌋₊ hK1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hcnt_le : ∀ k ∈ Finset.range (⌊T⌋₊ + 1),
      2 * (41 / 10 * Real.log (96 * q * (k + 4))) + Cz ≤
        2 * (41 / 10 * Real.log (96 * q * (T + 4))) + Cz := by
    intro k hk
    have hkT : (k : ℝ) ≤ T := by
      have : k ≤ ⌊T⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by linarith))
    have : 96 * (q : ℝ) * (k + 4) ≤ 96 * q * (T + 4) := by nlinarith
    have hpos : 0 < 96 * (q : ℝ) * (k + 4) := by positivity
    have := Real.log_le_log hpos this
    linarith
  have hlogT : Real.log ⌊T⌋₊ ≤ Real.log T :=
    Real.log_le_log (by exact_mod_cast hK1) (Nat.floor_le (by linarith))
  have hCnt0 : 0 ≤ 2 * (41 / 10 * Real.log (96 * q * (T + 4))) + Cz := by
    have : 0 ≤ Real.log (96 * q * (T + 4)) := Real.log_nonneg (by nlinarith)
    positivity
  have hbin : (∑ k ∈ Finset.range (⌊T⌋₊ + 1),
      (2 * (41 / 10 * Real.log (96 * q * (k + 4))) + Cz) * Gw N c k) ≤
      (2 * (41 / 10 * Real.log (96 * q * (T + 4))) + Cz) *
        (2 * Real.sqrt N + 21 * Real.sqrt N * (1 + Real.log T) + 64 * Real.sqrt |c| * N) := by
    calc _ ≤ ∑ k ∈ Finset.range (⌊T⌋₊ + 1),
          (2 * (41 / 10 * Real.log (96 * q * (T + 4))) + Cz) * Gw N c k :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hcnt_le k hk) (Gw_nonneg N c k)
      _ = (2 * (41 / 10 * Real.log (96 * q * (T + 4))) + Cz) *
            ∑ k ∈ Finset.range (⌊T⌋₊ + 1), Gw N c k := by rw [Finset.mul_sum]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hCnt0
          have := mul_le_mul_of_nonneg_left hlogT (by positivity : (0 : ℝ) ≤ 21 * Real.sqrt N)
          linarith
  have htail : A * (8 * (Real.log ((q : ℝ) * T) + 6) / T ^ 2) ≤ 8 * (Real.log ((q : ℝ) * T) + 6) := by
    have hl : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg (by nlinarith)
    have hAT : A ≤ T ^ 2 := by nlinarith
    rw [mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [hexp]
  have heq : (if q = 1 then GoldbachR581.laplaceTransform (hth N H c θ) 1 else 0) -
      (∑' n, GoldbachR581.laplaceTransform (hth N H c θ) (GoldbachR581.dirichletTrivialZero χ n)) -
      (∑' z, GoldbachR581.dirichletCriticalZeroTerm χ
        (GoldbachR581.laplaceTransform (hth N H c θ)) z) -
      (if q = 1 then GoldbachR581.laplaceTransform (hth N H c θ) 1 else 0) =
      -((∑' n, GoldbachR581.laplaceTransform (hth N H c θ) (GoldbachR581.dirichletTrivialZero χ n)) +
        ∑' z, GoldbachR581.dirichletCriticalZeroTerm χ
          (GoldbachR581.laplaceTransform (hth N H c θ)) z) := by ring
  rw [heq, norm_neg]
  refine (norm_add_le _ _).trans ?_
  linarith


/-- The bound for one primitive character and one phase `θ`, with explicit constants. -/
theorem char_twist_bound
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0) :
    ∃ C0 Cz : ℝ, 1 ≤ C0 ∧ 0 ≤ Cz ∧ ∀ (N H c θ : ℝ), 1 ≤ H → 2 + H ≤ N →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ‖GoldbachR581.mangoldtSum χ (hth N H c θ) -
          (if q = 1 then GoldbachR581.laplaceTransform (hth N H c θ) 1 else 0)‖ ≤
        5 * Real.log N +
          (2 * (41 / 10 * Real.log (96 * q * ((114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 *
            Real.sqrt N + 2) + 4))) + Cz) *
          (2 * Real.sqrt N + 21 * Real.sqrt N * (1 + Real.log (114 * C0 ^ 2 * (1 + |c|) ^ 3 *
            N ^ 3 * Real.sqrt N + 2)) + 64 * Real.sqrt |c| * N) +
          8 * (Real.log ((q : ℝ) * (114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N + 2)) + 6) :=
  ⟨50000, Czeta, by norm_num, Czeta_nonneg,
    char_twist_bound_of hGRH (by norm_num) S_bound Czeta_nonneg window_count⟩




/-- The additive character (same definition as in the rational-point part). -/
noncomputable def exo (t : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * t) * Complex.I)

lemma hth_log_nat {N H c θ : ℝ} (n : ℕ) :
    hth N H c θ (Real.log n) = wt N H n * Real.cos (c * n - θ) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, Real.log_zero, Real.exp_zero, hth, mul_zero, zero_sub]
    rw [wt_eq_zero_of_le (by norm_num), wt_eq_zero_of_le (by norm_num)]
    ring
  · simp only [hth]
    rw [Real.exp_log (by exact_mod_cast hpos)]

/-- The explicit-formula sum is a finite sum. -/
lemma mangoldtSum_hth_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {N H c θ : ℝ}
    (hH : 0 < H) (M : ℕ) (hM : N ≤ M) :
    GoldbachR581.mangoldtSum χ (hth N H c θ) =
      ∑ n ∈ Finset.range M, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
        ((wt N H n * Real.cos (c * n - θ) : ℝ) : ℂ) := by
  unfold GoldbachR581.mangoldtSum
  rw [tsum_eq_sum (s := Finset.range M) (fun n hn => ?_)]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [hth_log_nat]
  · have hnM : M ≤ n := not_lt.mp (fun h => hn (Finset.mem_range.mpr h))
    have hNn : N ≤ (n : ℝ) := hM.trans (by exact_mod_cast hnM)
    rw [hth_log_nat, wt_eq_zero_of_ge hH hNn]
    simp

/-- Combining the two phases into the additive character. -/
lemma sum_exo_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {N H η : ℝ}
    (hH : 0 < H) (M : ℕ) (hM : N ≤ M) :
    ∑ n ∈ Finset.range M, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
        ((wt N H n : ℝ) : ℂ) * exo (n * η) =
      GoldbachR581.mangoldtSum χ (hth N H (2 * Real.pi * η) 0) +
        Complex.I * GoldbachR581.mangoldtSum χ (hth N H (2 * Real.pi * η) (Real.pi / 2)) := by
  rw [mangoldtSum_hth_eq χ hH M hM, mangoldtSum_hth_eq χ hH M hM, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hsin : Real.cos (2 * Real.pi * η * n - Real.pi / 2) = Real.sin (2 * Real.pi * η * n) :=
    Real.cos_sub_pi_div_two _
  rw [hsin, sub_zero]
  have he : exo (n * η) = ((Real.cos (2 * Real.pi * η * n) : ℝ) : ℂ) +
      Complex.I * ((Real.sin (2 * Real.pi * η * n) : ℝ) : ℂ) := by
    unfold exo
    rw [show (↑(2 * Real.pi * ((n : ℝ) * η)) : ℂ) = ((2 * Real.pi * η * n : ℝ) : ℂ) by
      push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [he]
  push_cast
  ring

/-- The main term at `s = 1`: trivial bound. -/
lemma norm_laplace_one_le_N {N H c θ : ℝ} (hH : 0 < H) (hN : 3 / 2 ≤ N) :
    ‖GoldbachR581.laplaceTransform (hth N H c θ) 1‖ ≤ N := by
  have hN0 : 0 < N := by linarith
  have hab : Real.log (3 / 2) ≤ Real.log N := Real.log_le_log (by norm_num) hN
  unfold GoldbachR581.laplaceTransform
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioc (Real.log (3 / 2)) (Real.log N)) (fun s hs => by
      rw [hth_eq_zero hH hN0 hs, Complex.ofReal_zero, zero_mul]),
    ← intervalIntegral.integral_of_le hab]
  calc _ ≤ ∫ s in Real.log (3 / 2)..Real.log N, Real.exp s := by
        refine intervalIntegral.norm_integral_le_of_norm_le hab
          (Filter.Eventually.of_forall fun s _ => ?_) (Real.continuous_exp.intervalIntegrable _ _)
        rw [norm_mul, one_mul, ← Complex.ofReal_exp, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
        exact mul_le_of_le_one_left (Real.exp_pos s).le (abs_hth_le N H c θ s)
    _ = N - 3 / 2 := by
        rw [integral_exp, Real.exp_log hN0, Real.exp_log (by norm_num)]
    _ ≤ N := by linarith

/-- The main term at `s = 1`: one integration by parts. -/
lemma norm_laplace_one_le_inv {N H c θ : ℝ} (hH : 0 < H) (hN : 3 / 2 ≤ N) (hc : c ≠ 0) :
    ‖GoldbachR581.laplaceTransform (hth N H c θ) 1‖ ≤ 2 / |c| := by
  have hN0 : 0 < N := by linarith
  set a0 := Real.log (3 / 2)
  set b0 := Real.log N
  have hab : a0 ≤ b0 := Real.log_le_log (by norm_num) hN
  unfold GoldbachR581.laplaceTransform
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioc a0 b0) (fun s hs => by
      rw [hth_eq_zero hH hN0 hs, Complex.ofReal_zero, zero_mul]),
    ← intervalIntegral.integral_of_le hab]
  have hreal : ∀ s, ((hth N H c θ s : ℝ) : ℂ) * Complex.exp (1 * (s : ℂ)) =
      ((hth N H c θ s * Real.exp s : ℝ) : ℂ) := by
    intro s; rw [one_mul, ← Complex.ofReal_exp]; push_cast; ring
  simp_rw [hreal]
  rw [intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs]
  -- integrate by parts against `F(s) = sin(c e^s - θ)/c`
  have hF : ∀ s, HasDerivAt (fun s => Real.sin (c * Real.exp s - θ) / c)
      (Real.cos (c * Real.exp s - θ) * Real.exp s) s := by
    intro s
    have hin : HasDerivAt (fun s => c * Real.exp s - θ) (c * Real.exp s) s :=
      ((Real.hasDerivAt_exp s).const_mul c).sub_const θ
    have h := HasDerivAt.comp (h₂ := Real.sin) (h := fun s => c * Real.exp s - θ) s
      (Real.hasDerivAt_sin (c * Real.exp s - θ)) hin
    have h' : HasDerivAt (fun s => Real.sin (c * Real.exp s - θ))
        (Real.cos (c * Real.exp s - θ) * (c * Real.exp s)) s := h
    exact (h'.div_const c).congr_deriv (by field_simp)
  have hw : ∀ s, HasDerivAt (fun s => wt N H (Real.exp s)) (W1 N H (Real.exp s) * Real.exp s) s := by
    intro s
    have h := HasDerivAt.comp (h₂ := wt N H) (h := Real.exp) s (hasDerivAt_wt N H (Real.exp s))
      (Real.hasDerivAt_exp s)
    exact h
  have hc1 : Continuous fun s => W1 N H (Real.exp s) * Real.exp s :=
    ((continuous_W1 N H).comp Real.continuous_exp).mul Real.continuous_exp
  have hc2 : Continuous fun s => Real.cos (c * Real.exp s - θ) * Real.exp s :=
    (Real.continuous_cos.comp ((continuous_const.mul Real.continuous_exp).sub continuous_const)).mul
      Real.continuous_exp
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a0) (b := b0)
    (fun s _ => hw s) (fun s _ => hF s) (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
  have heq : ∫ s in a0..b0, hth N H c θ s * Real.exp s =
      ∫ s in a0..b0, wt N H (Real.exp s) * (Real.cos (c * Real.exp s - θ) * Real.exp s) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hth]; ring
  rw [heq, hparts]
  have hwa : wt N H (Real.exp a0) = 0 := by
    rw [Real.exp_log (by norm_num)]; exact wt_eq_zero_of_le le_rfl
  have hwb : wt N H (Real.exp b0) = 0 := by
    rw [Real.exp_log hN0]; exact wt_eq_zero_of_ge hH le_rfl
  rw [hwa, hwb, zero_mul, zero_mul, sub_zero, zero_sub, abs_neg]
  have hcp : 0 < |c| := abs_pos.mpr hc
  calc |∫ s in a0..b0, W1 N H (Real.exp s) * Real.exp s * (Real.sin (c * Real.exp s - θ) / c)|
      ≤ ∫ s in a0..b0, |W1 N H (Real.exp s) * Real.exp s * (Real.sin (c * Real.exp s - θ) / c)| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ s in a0..b0, |W1 N H (Real.exp s)| * Real.exp s / |c| := by
        refine intervalIntegral.integral_mono_on hab ?_ ?_ (fun s _ => ?_)
        · refine Continuous.intervalIntegrable ?_ _ _
          exact (hc1.mul ((Real.continuous_sin.comp ((continuous_const.mul Real.continuous_exp).sub
            continuous_const)).div_const c)).abs
        · exact ((((continuous_W1 N H).comp Real.continuous_exp).abs.mul Real.continuous_exp).div_const
            _).intervalIntegrable _ _
        · rw [abs_mul, abs_mul, abs_div, abs_of_pos (Real.exp_pos s)]
          have := Real.abs_sin_le_one (c * Real.exp s - θ)
          calc |W1 N H (Real.exp s)| * Real.exp s * (|Real.sin (c * Real.exp s - θ)| / |c|)
              ≤ |W1 N H (Real.exp s)| * Real.exp s * (1 / |c|) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this (abs_nonneg c))
                  (by positivity)
            _ = |W1 N H (Real.exp s)| * Real.exp s / |c| := by ring
    _ = (∫ s in a0..b0, |W1 N H (Real.exp s)| * Real.exp s) / |c| := intervalIntegral.integral_div _ _
    _ ≤ 2 / |c| := by
        gcongr
        have hcov := intervalIntegral.integral_comp_mul_deriv (a := a0) (b := b0) (f := Real.exp)
          (f' := Real.exp) (g := fun t => |W1 N H t|) (fun s _ => Real.hasDerivAt_exp s)
          Real.continuous_exp.continuousOn (continuous_W1 N H).abs
        simp only [Function.comp] at hcov
        rw [hcov]
        exact integral_abs_W1_le hH (Real.exp_le_exp.mpr hab)




/-- The main term (the pole contribution for the trivial character). -/
noncomputable def Wm (N H η : ℝ) : ℂ :=
  GoldbachR581.laplaceTransform (hth N H (2 * Real.pi * η) 0) 1 +
    Complex.I * GoldbachR581.laplaceTransform (hth N H (2 * Real.pi * η) (Real.pi / 2)) 1

lemma norm_Wm_le {N H η : ℝ} (hH : 0 < H) (hN : 3 / 2 ≤ N) : ‖Wm N H η‖ ≤ 2 * N := by
  unfold Wm
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  have := norm_laplace_one_le_N (c := 2 * Real.pi * η) (θ := 0) hH hN
  have := norm_laplace_one_le_N (c := 2 * Real.pi * η) (θ := Real.pi / 2) hH hN
  linarith

lemma norm_Wm_le_inv {N H η : ℝ} (hH : 0 < H) (hN : 3 / 2 ≤ N) (hη : η ≠ 0) :
    ‖Wm N H η‖ ≤ 1 / |η| := by
  have hc : 2 * Real.pi * η ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hη
  unfold Wm
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  have h1 := norm_laplace_one_le_inv (θ := 0) hH hN hc
  have h2 := norm_laplace_one_le_inv (θ := Real.pi / 2) hH hN hc
  have habs : |2 * Real.pi * η| = 2 * Real.pi * |η| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [habs] at h1 h2
  have hηp : 0 < |η| := abs_pos.mpr hη
  have : 2 / (2 * Real.pi * |η|) + 2 / (2 * Real.pi * |η|) ≤ 1 / |η| := by
    rw [← add_div, div_le_div_iff₀ (by positivity) hηp]
    nlinarith [Real.pi_gt_three]
  linarith

noncomputable def Kc (C0 Cz : ℝ) : ℝ :=
  5 + (8.2 * (Real.log (96 * (58368 * C0 ^ 2 + 2 + 4)) + 5) + Cz) *
    (2 + 21 * (Real.log (58368 * C0 ^ 2 + 2) + 5) + 167) + 8 * (Real.log (58368 * C0 ^ 2 + 2) + 11)

lemma Kc_pos {C0 Cz : ℝ} (hC1 : 1 ≤ C0) (hCz : 0 ≤ Cz) : 0 < Kc C0 Cz := by
  unfold Kc
  have h1 : 0 ≤ Real.log (96 * (58368 * C0 ^ 2 + 2 + 4)) := Real.log_nonneg (by nlinarith)
  have h2 : 0 ≤ Real.log (58368 * C0 ^ 2 + 2) := Real.log_nonneg (by nlinarith)
  positivity

set_option maxHeartbeats 2000000 in
/-- Pure numerics: the explicit bound is `O(log² N (√N + √|η| N))`. -/
lemma bound_simplify {C0 Cz N c η q : ℝ} (hC1 : 1 ≤ C0) (hCz : 0 ≤ Cz) (hN : 16 ≤ N)
    (hc7 : |c| ≤ 7) (hsqc : Real.sqrt |c| ≤ 2.6 * Real.sqrt |η|) (hq1 : 1 ≤ q) (hqN : q ≤ N) :
    5 * Real.log N +
      (2 * (41 / 10 * Real.log (96 * q * ((114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 *
        Real.sqrt N + 2) + 4))) + Cz) *
      (2 * Real.sqrt N + 21 * Real.sqrt N * (1 + Real.log (114 * C0 ^ 2 * (1 + |c|) ^ 3 *
        N ^ 3 * Real.sqrt N + 2)) + 64 * Real.sqrt |c| * N) +
      8 * (Real.log (q * (114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N + 2)) + 6) ≤
    Kc C0 Cz * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) := by
  set K2 : ℝ := 58368 * C0 ^ 2 + 2 with hK2
  set a1 : ℝ := Real.log (96 * (K2 + 4)) with ha1
  set a2 : ℝ := Real.log K2 with ha2
  have hK2_1 : 1 ≤ K2 := by nlinarith
  have ha2_0 : 0 ≤ a2 := Real.log_nonneg hK2_1
  have ha1_0 : 0 ≤ a1 := Real.log_nonneg (by nlinarith)
  set P : ℝ := 8.2 * (a1 + 5) + Cz with hP
  have hP0 : 0 ≤ P := by positivity
  have hKc : Kc C0 Cz = 5 + P * (2 + 21 * (a2 + 5) + 167) + 8 * (a2 + 11) := by
    simp only [Kc, hP, ha1, ha2, hK2]
  rw [hKc]
  have hN0 : 0 < N := by linarith
  set L := Real.log N with hL
  have hL1 : 1 ≤ L := by
    have : Real.exp 1 ≤ N := by have := Real.exp_one_lt_d9; linarith
    rw [hL, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  have hsN : 1 ≤ Real.sqrt N := by rw [Real.le_sqrt (by norm_num) hN0.le]; linarith
  have hsηN : 0 ≤ Real.sqrt |η| * N := mul_nonneg (Real.sqrt_nonneg _) hN0.le
  set X := Real.sqrt N + Real.sqrt |η| * N with hX
  have hX1 : 1 ≤ X := by linarith
  set T := 114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N + 2 with hT
  have hN4one : 1 ≤ N ^ 4 := one_le_pow₀ (by linarith)
  have hN4 : N ^ 3 * Real.sqrt N ≤ N ^ 4 := by
    have : Real.sqrt N ≤ N := by
      rw [Real.sqrt_le_left hN0.le]; nlinarith
    calc N ^ 3 * Real.sqrt N ≤ N ^ 3 * N := by gcongr
      _ = N ^ 4 := by ring
  have hc3 : (1 + |c|) ^ 3 ≤ 512 := by
    have h8 : 1 + |c| ≤ 8 := by linarith
    calc (1 + |c|) ^ 3 ≤ 8 ^ 3 := pow_le_pow_left₀ (by positivity) h8 3
      _ = 512 := by norm_num
  have hA0 : 0 ≤ 114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N := by positivity
  have hTle : T ≤ K2 * N ^ 4 := by
    have h1 : 114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N ≤ 114 * C0 ^ 2 * 512 * N ^ 4 := by
      have hm := mul_le_mul hc3 hN4 (by positivity) (by norm_num)
      have hC : 0 ≤ 114 * C0 ^ 2 := by positivity
      calc 114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N
          = 114 * C0 ^ 2 * ((1 + |c|) ^ 3 * (N ^ 3 * Real.sqrt N)) := by ring
        _ ≤ 114 * C0 ^ 2 * (512 * N ^ 4) := mul_le_mul_of_nonneg_left hm hC
        _ = 114 * C0 ^ 2 * 512 * N ^ 4 := by ring
    rw [hT, hK2]; nlinarith
  have hT2 : 2 ≤ T := by rw [hT]; linarith
  have hlogT : Real.log T ≤ a2 + 4 * L := by
    have := Real.log_le_log (by linarith) hTle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    push_cast at this; linarith
  have hlog96 : Real.log (96 * q * (T + 4)) ≤ (a1 + 5) * L := by
    have hle : 96 * q * (T + 4) ≤ 96 * (K2 + 4) * N ^ 5 := by
      have h1 : T + 4 ≤ (K2 + 4) * N ^ 4 := by nlinarith
      have h2 : 96 * q * (T + 4) ≤ 96 * N * ((K2 + 4) * N ^ 4) :=
        mul_le_mul (by linarith) h1 (by linarith) (by positivity)
      calc 96 * q * (T + 4) ≤ 96 * N * ((K2 + 4) * N ^ 4) := h2
        _ = 96 * (K2 + 4) * N ^ 5 := by ring
    have hr : Real.log (96 * (K2 + 4) * N ^ 5) = a1 + 5 * L := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    have := Real.log_le_log (by positivity) hle
    rw [hr] at this
    have : a1 + 5 * L ≤ (a1 + 5) * L := by nlinarith
    linarith
  have hlogqT : Real.log (q * T) + 6 ≤ (a2 + 11) * L := by
    have hle : q * T ≤ K2 * N ^ 5 := by
      have := mul_le_mul hqN hTle (by linarith) hN0.le
      calc q * T ≤ N * (K2 * N ^ 4) := this
        _ = K2 * N ^ 5 := by ring
    have hr : Real.log (K2 * N ^ 5) = a2 + 5 * L := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    have := Real.log_le_log (by positivity) hle
    rw [hr] at this
    have : a2 + 5 * L + 6 ≤ (a2 + 11) * L := by nlinarith
    linarith
  have hcnt : 2 * (41 / 10 * Real.log (96 * q * (T + 4))) + Cz ≤ P * L := by
    rw [hP]; nlinarith
  have hsum2 : 2 * Real.sqrt N + 21 * Real.sqrt N * (1 + Real.log T) + 64 * Real.sqrt |c| * N ≤
      (2 + 21 * (a2 + 5) + 167) * L * X := by
    have h1 : 1 + Real.log T ≤ (a2 + 5) * L := by nlinarith
    have e1 : 2 * Real.sqrt N ≤ 2 * L * Real.sqrt N := by nlinarith
    have e2 : 21 * Real.sqrt N * (1 + Real.log T) ≤ 21 * (a2 + 5) * L * Real.sqrt N := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 21 * Real.sqrt N)
      linarith
    have e3 : 64 * Real.sqrt |c| * N ≤ 167 * L * (Real.sqrt |η| * N) := by
      have h1 : 64 * Real.sqrt |c| * N ≤ 64 * (2.6 * Real.sqrt |η|) * N := by
        have := mul_le_mul_of_nonneg_left hsqc (by norm_num : (0 : ℝ) ≤ 64)
        exact mul_le_mul_of_nonneg_right this hN0.le
      have h2 : Real.sqrt |η| * N * 1 ≤ Real.sqrt |η| * N * L := mul_le_mul_of_nonneg_left hL1 hsηN
      linarith
    have : (2 + 21 * (a2 + 5) + 167) * L * X = (2 * L * Real.sqrt N + 21 * (a2 + 5) * L * Real.sqrt N) +
        167 * L * (Real.sqrt |η| * N) + (2 * L + 21 * (a2 + 5) * L) * (Real.sqrt |η| * N) +
        167 * L * Real.sqrt N := by rw [hX]; ring
    rw [this]
    have : 0 ≤ (2 * L + 21 * (a2 + 5) * L) * (Real.sqrt |η| * N) := by positivity
    have : 0 ≤ 167 * L * Real.sqrt N := by positivity
    linarith
  have e1 : 5 * L ≤ 5 * L ^ 2 * X := by nlinarith
  have e2 : (2 * (41 / 10 * Real.log (96 * q * (T + 4))) + Cz) *
      (2 * Real.sqrt N + 21 * Real.sqrt N * (1 + Real.log T) + 64 * Real.sqrt |c| * N) ≤
      P * L * ((2 + 21 * (a2 + 5) + 167) * L * X) := by
    have h0 : 0 ≤ 2 * (41 / 10 * Real.log (96 * q * (T + 4))) + Cz := by
      have : 0 ≤ Real.log (96 * q * (T + 4)) := Real.log_nonneg (by nlinarith)
      positivity
    have hlT0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have hnn : 0 ≤ 2 * Real.sqrt N + 21 * Real.sqrt N * (1 + Real.log T) + 64 * Real.sqrt |c| * N := by
      exact add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith)))
        (by positivity)
    exact mul_le_mul hcnt hsum2 hnn (by positivity)
  have e3 : 8 * (Real.log (q * T) + 6) ≤ 8 * (a2 + 11) * L ^ 2 * X := by
    have : 8 * (Real.log (q * T) + 6) ≤ 8 * ((a2 + 11) * L) := by linarith
    have h2 : (a2 + 11) * L ≤ (a2 + 11) * L ^ 2 * X := by
      have : L ≤ L ^ 2 * X := by nlinarith
      exact (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq (by ring))
    linarith
  have : P * L * ((2 + 21 * (a2 + 5) + 167) * L * X) = P * (2 + 21 * (a2 + 5) + 167) * L ^ 2 * X := by ring
  rw [this] at e2
  have : (5 + P * (2 + 21 * (a2 + 5) + 167) + 8 * (a2 + 11)) * L ^ 2 * X =
      5 * L ^ 2 * X + P * (2 + 21 * (a2 + 5) + 167) * L ^ 2 * X + 8 * (a2 + 11) * L ^ 2 * X := by ring
  rw [this]
  linarith

/-- The per-character bound in a usable shape. -/
theorem twisted_prim_of {C0 Cz : ℝ} (hC1 : 1 ≤ C0) (hCz : 0 ≤ Cz)
    (hB : ∀ (N H c θ : ℝ), 1 ≤ H → 2 + H ≤ N →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ‖GoldbachR581.mangoldtSum χ (hth N H c θ) -
          (if q = 1 then GoldbachR581.laplaceTransform (hth N H c θ) 1 else 0)‖ ≤
        5 * Real.log N +
          (2 * (41 / 10 * Real.log (96 * q * ((114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 *
            Real.sqrt N + 2) + 4))) + Cz) *
          (2 * Real.sqrt N + 21 * Real.sqrt N * (1 + Real.log (114 * C0 ^ 2 * (1 + |c|) ^ 3 *
            N ^ 3 * Real.sqrt N + 2)) + 64 * Real.sqrt |c| * N) +
          8 * (Real.log ((q : ℝ) * (114 * C0 ^ 2 * (1 + |c|) ^ 3 * N ^ 3 * Real.sqrt N + 2)) + 6)) :
    ∀ (N H η : ℝ), 1 ≤ H → 2 + H ≤ N → 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → (q : ℝ) ≤ N →
      ∀ M : ℕ, N ≤ M →
      ‖(∑ n ∈ Finset.range M, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
          ((wt N H n : ℝ) : ℂ) * exo (n * η)) - (if q = 1 then Wm N H η else 0)‖ ≤
        (2 * Kc C0 Cz) * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) := by
  intro N H η hH hN hN16 hη q _ χ hχ hqN M hM
  have hH0 : 0 < H := by linarith
  have hc7 : |2 * Real.pi * η| ≤ 7 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have := Real.pi_lt_d2
    have := abs_nonneg η
    nlinarith
  have hsqc : Real.sqrt |2 * Real.pi * η| ≤ 2.6 * Real.sqrt |η| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), Real.sqrt_mul (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.pi_lt_d2
    nlinarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hone : ∀ θ : ℝ, ‖GoldbachR581.mangoldtSum χ (hth N H (2 * Real.pi * η) θ) -
      (if q = 1 then GoldbachR581.laplaceTransform (hth N H (2 * Real.pi * η) θ) 1 else 0)‖ ≤
      Kc C0 Cz * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) := fun θ =>
    (hB N H (2 * Real.pi * η) θ hH hN q χ hχ).trans (bound_simplify hC1 hCz hN16 hc7 hsqc hq1 hqN)
  have hcomb : (∑ n ∈ Finset.range M, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
        ((wt N H n : ℝ) : ℂ) * exo (n * η)) - (if q = 1 then Wm N H η else 0) =
      (GoldbachR581.mangoldtSum χ (hth N H (2 * Real.pi * η) 0) -
        (if q = 1 then GoldbachR581.laplaceTransform (hth N H (2 * Real.pi * η) 0) 1 else 0)) +
      Complex.I * (GoldbachR581.mangoldtSum χ (hth N H (2 * Real.pi * η) (Real.pi / 2)) -
        (if q = 1 then GoldbachR581.laplaceTransform (hth N H (2 * Real.pi * η) (Real.pi / 2)) 1
          else 0)) := by
    rw [sum_exo_eq χ hH0 M hM]; unfold Wm; split_ifs <;> ring
  rw [hcomb]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  have a := hone 0
  have b := hone (Real.pi / 2)
  linarith


theorem twisted_prim
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N H η : ℝ), 1 ≤ H → 2 + H ≤ N → 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → (q : ℝ) ≤ N →
      ∀ M : ℕ, N ≤ M →
      ‖(∑ n ∈ Finset.range M, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
          ((wt N H n : ℝ) : ℂ) * exo (n * η)) - (if q = 1 then Wm N H η else 0)‖ ≤
        K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) := by
  obtain ⟨C0, Cz, hC1, hCz, hB⟩ := char_twist_bound hGRH
  exact ⟨2 * Kc C0 Cz, by have := Kc_pos hC1 hCz; positivity, twisted_prim_of hC1 hCz hB⟩




lemma exo_eq_ex (t : ℝ) : exo t = TwistedGRHResidue.ex t := rfl

lemma norm_vM (n : ℕ) : ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ = ArithmeticFunction.vonMangoldt n := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

lemma vM_le_log {n N : ℕ} (hn : n < N) : ArithmeticFunction.vonMangoldt n ≤ Real.log N := by
  refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp [Real.log_natCast_nonneg]
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn.le)

/-- Replacing the sharp cutoff by the smooth weight costs `(H + 1) log N`. -/
lemma sharp_smooth {N : ℕ} {Hw : ℝ} (hH : 1 ≤ Hw) (hN : 2 + Hw ≤ N) (g : ℕ → ℂ)
    (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖(∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n) -
      ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ((wt N Hw n : ℝ) : ℂ) * g n‖ ≤
      (Hw + 1) * Real.log N := by
  have hH0 : 0 < Hw := by linarith
  rw [← Finset.sum_sub_distrib]
  have hpt : ∀ n ∈ Finset.range N, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n -
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ((wt N Hw n : ℝ) : ℂ) * g n‖ ≤
      if (N : ℝ) - Hw < n then Real.log N else 0 := by
    intro n hn
    have hnN := Finset.mem_range.mp hn
    have heq : ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n -
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ((wt N Hw n : ℝ) : ℂ) * g n =
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (((1 - wt N Hw n : ℝ) : ℂ) * g n) := by
      push_cast; ring
    rw [heq, norm_mul, norm_vM, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |1 - wt N Hw n| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [wt_nonneg N Hw n, wt_le_one N Hw n]
    split_ifs with h
    · calc ArithmeticFunction.vonMangoldt n * (|1 - wt N Hw n| * ‖g n‖)
          ≤ ArithmeticFunction.vonMangoldt n * (1 * 1) := by
            apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
            exact mul_le_mul h1 (hg n) (norm_nonneg _) zero_le_one
        _ ≤ Real.log N := by rw [mul_one, mul_one]; exact vM_le_log hnN
    · push_neg at h
      rcases lt_or_ge n 2 with h2 | h2
      · interval_cases n <;> simp
      · rw [wt_eq_one hH0 (by exact_mod_cast h2) h]; simp
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  apply mul_le_mul_of_nonneg_right _ hlog
  -- at most `Hw + 1` integers in `(N - Hw, N)`
  have hsub : (Finset.range N).filter (fun n : ℕ => (N : ℝ) - Hw < n) ⊆
      Finset.Ico (N - ⌈Hw⌉₊) N := by
    intro n hn
    obtain ⟨hnN, hlt⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_Ico]
    refine ⟨?_, Finset.mem_range.mp hnN⟩
    have : (N : ℝ) - ⌈Hw⌉₊ < n := lt_of_le_of_lt (by linarith [Nat.le_ceil Hw]) hlt
    have : N < n + ⌈Hw⌉₊ := by exact_mod_cast (show (N : ℝ) < n + ⌈Hw⌉₊ by linarith)
    omega
  calc (((Finset.range N).filter (fun n : ℕ => (N : ℝ) - Hw < n)).card : ℝ)
      ≤ (Finset.Ico (N - ⌈Hw⌉₊) N).card := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ⌈Hw⌉₊ := by rw [Nat.card_Ico]; exact_mod_cast (by omega : N - (N - ⌈Hw⌉₊) ≤ ⌈Hw⌉₊)
    _ ≤ Hw + 1 := (Nat.ceil_lt_add_one hH0.le).le


/-- Twisted residue decomposition with complex weights `g`. -/
lemma decomp {q : ℕ} [NeZero q] (a : ℤ) (ha : a.natAbs.Coprime q) (M : ℕ) (g : ℕ → ℂ)
    (hg : ∀ n, ‖g n‖ ≤ 1) (B Bm : ℝ) (hB0 : 0 ≤ B)
    (hchar : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ n ∈ Finset.range M, (χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * g n‖ ≤ B)
    (hmean : ‖∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n‖ ≤ Bm) :
    ‖∑ n ∈ Finset.range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n *
        TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ≤
      (Real.sqrt q.totient * B + Bm / q.totient) + (Real.log q / Real.log 2) * Real.log M := by
  classical
  set α : ℝ := (a : ℝ) / (q : ℝ) with hα
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hunitn : ∀ n : ℕ, n.Coprime q → IsUnit ((n : ZMod q)) := fun n h =>
    (ZMod.isUnit_iff_coprime n q).mpr h
  have hnotunit : ∀ n : ℕ, ¬ n.Coprime q → ¬ IsUnit ((n : ZMod q)) := fun n h hu =>
    h ((ZMod.isUnit_iff_coprime n q).mp hu)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun n => n.Coprime q)]
  have hNC : ‖∑ n ∈ (Finset.range M).filter (fun n => ¬ n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * TwistedGRHResidue.ex ((n : ℝ) * α)‖ ≤
        (Real.log q / Real.log 2) * Real.log M := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) (TwistedGRHResidue.nonunit_part_le hq1 M)
    rw [norm_mul, norm_mul, TwistedGRHResidue.norm_ex, mul_one, norm_vM]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hg n)
  set A : ZMod q → ℂ := fun r => ∑ n ∈ ((Finset.range M).filter (fun n => n.Coprime q)).filter
      (fun n : ℕ => ((n : ZMod q)) = r), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n with hA
  set e : ZMod q → ℂ := fun r => TwistedGRHResidue.ex (((r.val : ℕ) : ℝ) * α) with he
  have hunit : ∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * TwistedGRHResidue.ex ((n : ℝ) * α) =
        ∑ r ∈ Finset.univ.filter IsUnit, A r * e r := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.range M).filter (fun n => n.Coprime q))
      (t := Finset.univ.filter IsUnit) (g := fun n : ℕ => ((n : ZMod q)))]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [hA, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnr : ((n : ZMod q)) = r := (Finset.mem_filter.mp hn).2
      congr 1
      rw [he]
      have hval : r.val = n % q := by rw [← hnr, ZMod.val_natCast]
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
      have hdecomp : (n : ℝ) * α = ((r.val : ℕ) : ℝ) * α + ((((n / q : ℕ) : ℤ) * a : ℤ) : ℝ) := by
        rw [hval, hα]
        have hn' : (n : ℝ) = ((n % q : ℕ) : ℝ) + (q : ℝ) * ((n / q : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mod_add_div n q).symm
        rw [Int.cast_mul, Int.cast_natCast]
        conv_lhs => rw [hn']
        field_simp
      rw [hdecomp, TwistedGRHResidue.ex_add_int]
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hunitn n (Finset.mem_filter.mp hn).2
  have hchar' : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ r, A r * χ r‖ ≤ B := by
    intro χ hχ
    have h1 : ∑ r, A r * χ r = ∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * χ n := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.range M).filter (fun n => n.Coprime q))
        (t := Finset.univ) (g := fun n : ℕ => ((n : ZMod q))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hA, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(Finset.mem_filter.mp hn).2]
    have h2 : ∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * χ n =
          ∑ n ∈ Finset.range M, (χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * g n := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hc : n.Coprime q
      · rw [if_pos hc]; ring
      · rw [if_neg hc, MulChar.map_nonunit χ (hnotunit n hc)]; ring
    rw [h1, h2]
    exact hchar χ hχ
  have hU := TwistedGRHResidue.mean_bound A e (fun r _ => TwistedGRHResidue.norm_ex _) B hB0 hchar'
  have hram : ‖∑ r ∈ Finset.univ.filter IsUnit, e r‖ ≤ 1 := by
    rw [he]; exact TwistedGRHResidue.ramanujan_units_norm_le_one a ha
  have hφpos : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hmeanA : ‖(∑ r ∈ Finset.univ.filter IsUnit, A r) / (q.totient : ℂ)‖ ≤ Bm / q.totient := by
    have h1 : ∑ r ∈ Finset.univ.filter IsUnit, A r =
        ∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n := by
      rw [hA]
      refine Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ => ((n : ZMod q))) ?_ _
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hunitn n (Finset.mem_filter.mp hn).2
    rw [h1, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hmean hφpos.le
  have hcop : ‖∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * TwistedGRHResidue.ex ((n : ℝ) * α)‖ ≤
        Real.sqrt q.totient * B + Bm / q.totient := by
    rw [hunit]
    refine hU.trans (add_le_add le_rfl ?_)
    have hBm0 : 0 ≤ Bm / q.totient := (norm_nonneg _).trans hmeanA
    calc _ ≤ (Bm / q.totient) * 1 := mul_le_mul hmeanA hram (norm_nonneg _) hBm0
      _ = _ := mul_one _
  exact (norm_add_le _ _).trans (add_le_add hcop hNC)

/-- Passing from a character to the primitive character inducing it. -/
lemma prim_diff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (M : ℕ) (g : ℕ → ℂ)
    (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖(∑ n ∈ Finset.range M, (χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * g n) -
      ∑ n ∈ Finset.range M, (χ.primitiveCharacter (n : ZMod χ.conductor) *
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * g n‖ ≤
      (Real.log q / Real.log 2) * Real.log M := by
  classical
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  rw [← Finset.sum_sub_distrib]
  have hpt : ∀ n ∈ Finset.range M,
      (χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * g n -
      (χ.primitiveCharacter (n : ZMod χ.conductor) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * g n =
      if n.Coprime q then 0 else
        -((χ.primitiveCharacter (n : ZMod χ.conductor) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * g n) := by
    intro n _
    by_cases hc : n.Coprime q
    · rw [if_pos hc]
      have hco : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
      have h := χ.primitiveCharacter_apply_of_isCoprime hco
      simp only [Int.cast_natCast] at h
      rw [h]; ring
    · rw [if_neg hc, MulChar.map_nonunit χ (fun hu => hc ((ZMod.isUnit_iff_coprime n q).mp hu))]
      ring
  rw [Finset.sum_congr rfl hpt]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (TwistedGRHResidue.nonunit_part_le hq1 M)
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun n _ => ?_
  by_cases hc : n.Coprime q
  · rw [if_pos hc, if_neg (not_not.mpr hc), norm_zero]
  · rw [if_neg hc, if_pos hc, norm_neg, norm_mul, norm_mul, norm_vM]
    calc ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ * ArithmeticFunction.vonMangoldt n * ‖g n‖
        ≤ 1 * ArithmeticFunction.vonMangoldt n * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _)
            ArithmeticFunction.vonMangoldt_nonneg) (hg n) (norm_nonneg _)
            (mul_nonneg zero_le_one ArithmeticFunction.vonMangoldt_nonneg)
      _ = _ := by ring

/-- The twisted bound for primitive characters, as a predicate on the constant. -/
def TP (K : ℝ) : Prop := ∀ (N H η : ℝ), 1 ≤ H → 2 + H ≤ N → 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → (q : ℝ) ≤ N →
      ∀ M : ℕ, N ≤ M →
      ‖(∑ n ∈ Finset.range M, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
          ((wt N H n : ℝ) : ℂ) * exo (n * η)) - (if q = 1 then Wm N H η else 0)‖ ≤
        K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N)

lemma norm_wexo_le (N Hw η : ℝ) (n : ℕ) : ‖((wt N Hw n : ℝ) : ℂ) * exo (n * η)‖ ≤ 1 := by
  rw [norm_mul, exo_eq_ex, TwistedGRHResidue.norm_ex, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (wt_nonneg _ _ _)]
  exact wt_le_one _ _ _

/-- Nonprincipal characters of any modulus `q ≤ N`. -/
lemma char_bound_all {K : ℝ} (hb : TP K) {N : ℕ} {Hw η : ℝ} (hH : 1 ≤ Hw) (hN : 2 + Hw ≤ N)
    (h16 : 16 ≤ N) (hη : |η| ≤ 1) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hqN : q ≤ N) :
    ‖∑ n ∈ Finset.range N, (χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) *
      (((wt N Hw n : ℝ) : ℂ) * exo (n * η))‖ ≤
      K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) +
        (Real.log q / Real.log 2) * Real.log N := by
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc1 : χ.conductor ≠ 1 := fun h => hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
  have hdq : χ.conductor ≤ q :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) χ.conductor_dvd_level
  have h16' : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h16
  have h1 := hb N Hw η hH hN h16' hη χ.conductor χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive (by exact_mod_cast hdq.trans hqN) N le_rfl
  rw [if_neg hc1, sub_zero] at h1
  have e1 : ∑ n ∈ Finset.range N, (χ.primitiveCharacter (n : ZMod χ.conductor) *
      (ArithmeticFunction.vonMangoldt n : ℂ)) * ((wt N Hw n : ℝ) : ℂ) * exo (n * η) =
      ∑ n ∈ Finset.range N, (χ.primitiveCharacter (n : ZMod χ.conductor) *
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * (((wt N Hw n : ℝ) : ℂ) * exo (n * η)) :=
    Finset.sum_congr rfl fun n _ => mul_assoc _ _ _
  rw [e1] at h1
  have h2 := prim_diff χ N (fun n => ((wt N Hw n : ℝ) : ℂ) * exo (n * η))
    (fun n => norm_wexo_le N Hw η n)
  set X := ∑ n ∈ Finset.range N, (χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) *
      (((wt N Hw n : ℝ) : ℂ) * exo (n * η))
  set Y := ∑ n ∈ Finset.range N, (χ.primitiveCharacter (n : ZMod χ.conductor) *
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * (((wt N Hw n : ℝ) : ℂ) * exo (n * η))
  calc ‖X‖ = ‖(X - Y) + Y‖ := by rw [sub_add_cancel]
    _ ≤ ‖X - Y‖ + ‖Y‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- The mean over reduced residues, via the trivial character mod 1. -/
lemma mean_part {K : ℝ} (hb : TP K) {N : ℕ} {Hw η : ℝ} (hH : 1 ≤ Hw) (hN : 2 + Hw ≤ N)
    (h16 : 16 ≤ N) (hη : |η| ≤ 1) {q : ℕ} (hq1 : 1 ≤ q) :
    ‖∑ n ∈ (Finset.range N).filter (fun n => n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (((wt N Hw n : ℝ) : ℂ) * exo (n * η))‖ ≤
      ‖Wm N Hw η‖ + K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) +
        (Real.log q / Real.log 2) * Real.log N := by
  classical
  have h16' : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h16
  have h1 := hb N Hw η hH hN h16' hη 1 (1 : DirichletCharacter ℂ 1)
    (DirichletCharacter.isPrimitive_one_level_one) (by exact_mod_cast (show 1 ≤ N by omega)) N le_rfl
  rw [if_pos rfl] at h1
  have e1 : ∑ n ∈ Finset.range N, ((1 : DirichletCharacter ℂ 1) (n : ZMod 1) *
      (ArithmeticFunction.vonMangoldt n : ℂ)) * ((wt N Hw n : ℝ) : ℂ) * exo (n * η) =
      ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (((wt N Hw n : ℝ) : ℂ) * exo (n * η)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, mul_assoc]
  rw [e1] at h1
  set f : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (((wt N Hw n : ℝ) : ℂ) * exo (n * η)) with hf
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n => n.Coprime q) f
  have hNC : ‖∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Coprime q), f n‖ ≤
      (Real.log q / Real.log 2) * Real.log N := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) (TwistedGRHResidue.nonunit_part_le hq1 N)
    rw [hf]; dsimp only
    rw [norm_mul, norm_vM]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (norm_wexo_le N Hw η n)
  set Sc := ∑ n ∈ (Finset.range N).filter (fun n => n.Coprime q), f n
  set Sn := ∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Coprime q), f n
  set Sa := ∑ n ∈ Finset.range N, f n
  have hSc : Sc = (Sa - Wm N Hw η) + Wm N Hw η - Sn := by rw [← hsplit]; ring
  rw [hSc]
  calc ‖(Sa - Wm N Hw η) + Wm N Hw η - Sn‖ ≤ ‖Sa - Wm N Hw η‖ + ‖Wm N Hw η‖ + ‖Sn‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by linarith




lemma final_numeric {K L φ rφ sq c W E0 T Hw : ℝ} (hK : 0 ≤ K) (hL : 1 ≤ L) (hφ : 1 ≤ φ)
    (hrφ0 : 0 ≤ rφ) (hrφ : rφ ≤ sq) (hsqφ : sq ≤ 3 / 2 * φ) (hc0 : 0 ≤ c) (hc : c ≤ 2 * L)
    (hW0 : 0 ≤ W) (hW : W ≤ 2 * T * sq) (hE0 : 0 ≤ E0) (hE : sq * E0 ≤ 2 * T) (hsqT : sq ≤ T)
    (hT1 : 1 ≤ T) (hHw : Hw + 1 ≤ T) (hsq1 : 1 ≤ sq) :
    (Hw + 1) * L + ((rφ * (K * L ^ 2 * E0 + c * L) + (W + K * L ^ 2 * E0 + c * L) / φ) + c * L) ≤
      (4 * K + 10) * L ^ 2 * T := by
  have hL0 : 0 ≤ L := by linarith
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hL21 : 1 ≤ L ^ 2 := by nlinarith
  have hT0 : 0 ≤ T := by linarith
  have hφ0 : 0 < φ := by linarith
  have hKL : 0 ≤ K * L ^ 2 := by positivity
  have hcL : c * L ≤ 2 * L ^ 2 := by nlinarith
  have hcL0 : 0 ≤ c * L := mul_nonneg hc0 hL0
  have t1 : (Hw + 1) * L ≤ L ^ 2 * T := by
    calc (Hw + 1) * L ≤ T * L := mul_le_mul_of_nonneg_right hHw hL0
      _ ≤ T * L ^ 2 := mul_le_mul_of_nonneg_left hL2 hT0
      _ = _ := by ring
  have hrE : rφ * E0 ≤ 2 * T := (mul_le_mul_of_nonneg_right hrφ hE0).trans hE
  have t2 : rφ * (K * L ^ 2 * E0) ≤ 2 * K * L ^ 2 * T := by
    calc rφ * (K * L ^ 2 * E0) = K * L ^ 2 * (rφ * E0) := by ring
      _ ≤ K * L ^ 2 * (2 * T) := mul_le_mul_of_nonneg_left hrE hKL
      _ = _ := by ring
  have t3 : rφ * (c * L) ≤ 2 * L ^ 2 * T := by
    calc rφ * (c * L) ≤ T * (2 * L ^ 2) := mul_le_mul (hrφ.trans hsqT) hcL hcL0 hT0
      _ = _ := by ring
  have t4 : W / φ ≤ 3 * L ^ 2 * T := by
    rw [div_le_iff₀ hφ0]
    have h1 : W ≤ 3 * T * φ := by
      calc W ≤ 2 * T * sq := hW
        _ ≤ 2 * T * (3 / 2 * φ) := mul_le_mul_of_nonneg_left hsqφ (by linarith)
        _ = 3 * T * φ := by ring
    have h2 : 3 * T * φ ≤ 3 * L ^ 2 * T * φ := by
      have : 0 ≤ 3 * T * φ := by positivity
      nlinarith
    linarith
  have hE' : E0 ≤ 2 * T := (le_mul_of_one_le_left hE0 hsq1).trans hE
  have t5 : (K * L ^ 2 * E0) / φ ≤ 2 * K * L ^ 2 * T := by
    rw [div_le_iff₀ hφ0]
    have h1 : K * L ^ 2 * E0 ≤ K * L ^ 2 * (2 * T) := mul_le_mul_of_nonneg_left hE' hKL
    have h2 : K * L ^ 2 * (2 * T) ≤ K * L ^ 2 * (2 * T) * φ := le_mul_of_one_le_right (by positivity) hφ
    linarith
  have t6 : (c * L) / φ ≤ 2 * L ^ 2 * T := by
    rw [div_le_iff₀ hφ0]
    have h1 : c * L ≤ 2 * L ^ 2 * T := hcL.trans (le_mul_of_one_le_right (by positivity) hT1)
    have h2 : 2 * L ^ 2 * T ≤ 2 * L ^ 2 * T * φ := le_mul_of_one_le_right (by positivity) hφ
    linarith
  have t7 : c * L ≤ 2 * L ^ 2 * T := hcL.trans (le_mul_of_one_le_right (by positivity) hT1)
  have hsplit : (W + K * L ^ 2 * E0 + c * L) / φ = W / φ + (K * L ^ 2 * E0) / φ + (c * L) / φ := by
    ring
  rw [hsplit, mul_add]
  have t8 : L ^ 2 * T ≤ L ^ 2 * T := le_rfl
  nlinarith [t1, t2, t3, t4, t5, t6, t7]

lemma log_ge_one_of_16 {N : ℝ} (hN : 16 ≤ N) : 1 ≤ Real.log N := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

set_option maxHeartbeats 1000000 in
/-- The main GRH bound for `Λ`-sums near a rational with small denominator. -/
theorem main_bound {K : ℝ} (hK : 0 < K) (hb : TP K) {N q : ℕ} (a : ℤ) (β : ℝ) (h16 : 16 ≤ N)
    (hq : 0 < q) (hqN : q ^ 2 ≤ N) (ha : a.natAbs.Coprime q)
    (hβ : |β - a / q| ≤ 1 / (q * Real.sqrt N)) :
    ‖∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * TwistedGRHResidue.ex (n * β)‖ ≤
      (4 * K + 10) * Real.log N ^ 2 *
        ((N : ℝ) / Real.sqrt (max (q : ℝ) (q * N * |β - a / q|))) := by
  haveI : NeZero q := ⟨hq.ne'⟩
  set η := β - a / q with hη
  set Mx := max (q : ℝ) (q * N * |η|) with hMx
  have hNR : (16 : ℝ) ≤ N := by exact_mod_cast h16
  have hN0 : (0 : ℝ) < N := by linarith
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0R : (0 : ℝ) < q := by linarith
  have hqNR : (q : ℝ) ^ 2 ≤ N := by exact_mod_cast hqN
  have hqleN : q ≤ N := le_trans (Nat.le_self_pow two_ne_zero q) hqN
  have hsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hsN0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsN4 : 4 ≤ Real.sqrt N := by
    have h := Real.sqrt_le_sqrt hNR
    rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hqs : (q : ℝ) ≤ Real.sqrt N := by
    have h := Real.sqrt_le_sqrt hqNR
    rwa [Real.sqrt_sq hq0R.le] at h
  have hη0 : 0 ≤ |η| := abs_nonneg _
  have hqη : (q : ℝ) * N * |η| ≤ Real.sqrt N := by
    have h1 := mul_le_mul_of_nonneg_left hβ (le_of_lt (show (0 : ℝ) < q * N by positivity))
    have h2 : (q : ℝ) * N * (1 / (q * Real.sqrt N)) = Real.sqrt N := by
      field_simp
      linarith [hsN]
    linarith
  have hqηs : (q : ℝ) * |η| * Real.sqrt N ≤ 1 := by
    have h : ((q : ℝ) * |η| * Real.sqrt N) * Real.sqrt N ≤ 1 * Real.sqrt N := by
      have : ((q : ℝ) * |η| * Real.sqrt N) * Real.sqrt N = q * N * |η| := by
        rw [mul_assoc, hsN]; ring
      linarith
    exact le_of_mul_le_mul_right h hsN0
  have hη1 : |η| ≤ 1 := by
    have : (q : ℝ) * |η| * Real.sqrt N ≥ 1 * |η| * 1 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hq1R hη0) (by linarith) zero_le_one
        (by positivity)
    linarith
  have hMx1 : 1 ≤ Mx := le_max_of_le_left hq1R
  have hMx0 : 0 < Mx := by linarith
  have hMxs : Mx ≤ Real.sqrt N := max_le hqs hqη
  have hqMx : (q : ℝ) * Mx ≤ N := by
    calc (q : ℝ) * Mx ≤ Real.sqrt N * Real.sqrt N :=
          mul_le_mul hqs hMxs hMx0.le hsN0.le
      _ = N := hsN
  have hηMx : (q : ℝ) * |η| * Mx ≤ 1 := by
    calc (q : ℝ) * |η| * Mx ≤ (q : ℝ) * |η| * Real.sqrt N :=
          mul_le_mul_of_nonneg_left hMxs (by positivity)
      _ ≤ 1 := hqηs
  set rM := Real.sqrt Mx with hrM
  have hrM0 : 0 < rM := Real.sqrt_pos.mpr hMx0
  have hrMM : rM * rM = Mx := Real.mul_self_sqrt hMx0.le
  have hrM1 : 1 ≤ rM := by rw [hrM, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hMx1
  have hrMle : rM ≤ Mx := by nlinarith
  set T := (N : ℝ) / rM with hT
  have hTs : Real.sqrt N ≤ T := by
    rw [hT, le_div_iff₀ hrM0]
    calc Real.sqrt N * rM ≤ Real.sqrt N * Real.sqrt N :=
          mul_le_mul_of_nonneg_left (hrMle.trans hMxs) hsN0.le
      _ = N := hsN
  have hTN : T ≤ N := by
    rw [hT, div_le_iff₀ hrM0]; nlinarith
  have hT4 : 4 ≤ T := hsN4.trans hTs
  set rq := Real.sqrt q with hsq
  have hsq0 : 0 ≤ rq := Real.sqrt_nonneg _
  have hrqrq : rq * rq = q := Real.mul_self_sqrt hq0R.le
  have hsq1 : 1 ≤ rq := by rw [hsq, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq1R
  -- √q ≤ T, i.e. √q · √Mx ≤ N
  have hsqrM : rq * rM ≤ Real.sqrt N := by
    rw [hsq, hrM, ← Real.sqrt_mul hq0R.le]
    exact Real.sqrt_le_sqrt (hqMx.trans (by nlinarith))
  have hsqT : rq ≤ T := by
    rw [hT, le_div_iff₀ hrM0]
    have : Real.sqrt N ≤ N := by nlinarith
    linarith
  set E0 := Real.sqrt N + Real.sqrt |η| * N with hE0
  have hE00 : 0 ≤ E0 := by positivity
  have hE : rq * E0 ≤ 2 * T := by
    have h1 : rq * Real.sqrt N ≤ T := by
      rw [hT, le_div_iff₀ hrM0]
      calc rq * Real.sqrt N * rM = (rq * rM) * Real.sqrt N := by ring
        _ ≤ Real.sqrt N * Real.sqrt N := mul_le_mul_of_nonneg_right hsqrM hsN0.le
        _ = N := hsN
    have h2 : rq * (Real.sqrt |η| * N) ≤ T := by
      rw [hT, le_div_iff₀ hrM0]
      have h3 : rq * Real.sqrt |η| * rM ≤ 1 := by
        rw [hsq, hrM, ← Real.sqrt_mul hq0R.le, ← Real.sqrt_mul (by positivity), ← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hηMx
      calc rq * (Real.sqrt |η| * N) * rM = (rq * Real.sqrt |η| * rM) * N := by ring
        _ ≤ 1 * N := mul_le_mul_of_nonneg_right h3 hN0.le
        _ = N := one_mul _
    rw [hE0, mul_add]; linarith
  -- the smoothing parameter
  set Hw := T / 2 with hHw
  have hHw1 : 1 ≤ Hw := by rw [hHw]; linarith
  have hHwN : 2 + Hw ≤ (N : ℝ) := by rw [hHw]; linarith
  have hHwT : Hw + 1 ≤ T := by rw [hHw]; linarith
  -- totient
  set φ : ℝ := (q.totient : ℝ) with hφ
  have hφ1 : 1 ≤ φ := by
    rw [hφ]; exact_mod_cast Nat.totient_pos.mpr hq
  have hφq : φ ≤ q := by rw [hφ]; exact_mod_cast Nat.totient_le q
  have hrφ : Real.sqrt φ ≤ rq := Real.sqrt_le_sqrt hφq
  have hsqφ : rq ≤ 3 / 2 * φ := by
    have h := TwistedGRHResidue.le_two_mul_totient_sq q
    rw [← hφ] at h
    have h2 : (q : ℝ) ≤ (3 / 2 * φ) ^ 2 := by nlinarith
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (by positivity)] at h3
  -- logs
  set L := Real.log N with hL
  have hL1 : 1 ≤ L := log_ge_one_of_16 hNR
  set c := Real.log q / Real.log 2 with hc
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hq1R
  have hc0 : 0 ≤ c := div_nonneg hlogq0 (by linarith)
  have hc2 : c ≤ 2 * L := by
    have h1 : Real.log q ≤ L := Real.log_le_log hq0R (by exact_mod_cast hqleN)
    rw [hc, div_le_iff₀ (by linarith)]
    calc Real.log q ≤ L := h1
      _ = L * 1 := (mul_one L).symm
      _ ≤ L * (2 * Real.log 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 2 * L * Real.log 2 := by ring
  -- main term
  set W := ‖Wm N Hw η‖ with hW
  have hW0 : 0 ≤ W := norm_nonneg _
  have hWb : W ≤ 2 * T * rq := by
    have hsq2 : W * W * Mx ≤ (2 * N) * (2 * N) * q := by
      rcases le_or_gt (N * |η|) 1 with hsmall | hbig
      · have hMq : Mx = q := by
          rw [hMx]; apply max_eq_left
          calc (q : ℝ) * N * |η| = q * (N * |η|) := by ring
            _ ≤ q * 1 := mul_le_mul_of_nonneg_left hsmall hq0R.le
            _ = q := mul_one _
        rw [hMq]
        have h1 : W ≤ 2 * N := norm_Wm_le (by linarith) (by linarith)
        have : W * W ≤ (2 * N) * (2 * N) := mul_le_mul h1 h1 hW0 (by linarith)
        exact mul_le_mul_of_nonneg_right this hq0R.le
      · have hηne : η ≠ 0 := by
          intro h; rw [h, abs_zero, mul_zero] at hbig; linarith
        have hηpos : 0 < |η| := abs_pos.mpr hηne
        have hMq : Mx = q * N * |η| := by
          rw [hMx]; apply max_eq_right
          calc (q : ℝ) = q * 1 := (mul_one _).symm
            _ ≤ q * (N * |η|) := mul_le_mul_of_nonneg_left hbig.le hq0R.le
            _ = q * N * |η| := by ring
        rw [hMq]
        have h1 : W ≤ 1 / |η| := norm_Wm_le_inv (by linarith) (by linarith) hηne
        have h1' : W * |η| ≤ 1 := by rwa [le_div_iff₀ hηpos] at h1
        have h2 : W ≤ N := by
          have : 1 / |η| < N := by rw [div_lt_iff₀ hηpos]; linarith
          linarith
        calc W * W * (q * N * |η|) = W * (W * |η|) * (q * N) := by ring
          _ ≤ N * 1 * (q * N) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul h2 h1' (by positivity) hN0.le
          _ ≤ 2 * N * (2 * N) * q := by nlinarith
    -- take square roots
    have hlhs : (W * rM) ^ 2 = W * W * Mx := by rw [mul_pow, pow_two, pow_two, hrMM]
    have hrhs : (2 * N * rq) ^ 2 = (2 * N) * (2 * N) * q := by
      rw [mul_pow, pow_two (2 * (N : ℝ)), pow_two rq, hrqrq]
    have h3 : W * rM ≤ 2 * N * rq := by
      have h4 : (W * rM) ^ 2 ≤ (2 * N * rq) ^ 2 := by rw [hlhs, hrhs]; exact hsq2
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h4
    rw [hT, show 2 * ((N : ℝ) / rM) * rq = (2 * N * rq) / rM by ring, le_div_iff₀ hrM0]
    linarith
  -- sharp to smooth
  have hsharp := sharp_smooth hHw1 hHwN (fun n => TwistedGRHResidue.ex (n * β)) (fun n => le_of_eq (TwistedGRHResidue.norm_ex _))
  have hSw : ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ((wt N Hw n : ℝ) : ℂ) * TwistedGRHResidue.ex (n * β) =
      ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (((wt N Hw n : ℝ) : ℂ) * exo (n * η)) * TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ))) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    have : (n : ℝ) * β = n * η + n * ((a : ℝ) / (q : ℝ)) := by rw [hη]; ring
    rw [this, TwistedGRHResidue.ex_add, exo_eq_ex]; ring
  rw [hSw] at hsharp
  have hdec := decomp a ha N (fun n => ((wt N Hw n : ℝ) : ℂ) * exo (n * η))
    (fun n => norm_wexo_le N Hw η n)
    (K * L ^ 2 * E0 + c * L) (W + K * L ^ 2 * E0 + c * L) (by positivity)
    (fun χ hχ => char_bound_all hb hHw1 hHwN h16 hη1 χ hχ hqleN)
    (mean_part hb hHw1 hHwN h16 hη1 hq)
  set S := ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * TwistedGRHResidue.ex (n * β)
  set Sw := ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (((wt N Hw n : ℝ) : ℂ) * exo (n * η)) * TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))
  have hnum := final_numeric (K := K) (L := L) (φ := φ) (rφ := Real.sqrt φ) (sq := rq) (c := c)
    (W := W) (E0 := E0) (T := T) (Hw := Hw) hK.le hL1 hφ1 (Real.sqrt_nonneg _) hrφ hsqφ hc0 hc2
    hW0 hWb hE00 hE hsqT (by linarith) hHwT hsq1
  calc ‖S‖ = ‖(S - Sw) + Sw‖ := by rw [sub_add_cancel]
    _ ≤ ‖S - Sw‖ + ‖Sw‖ := norm_add_le _ _
    _ ≤ (Hw + 1) * L + ((Real.sqrt φ * (K * L ^ 2 * E0 + c * L) +
          (W + K * L ^ 2 * E0 + c * L) / φ) + c * L) := add_le_add hsharp hdec
    _ ≤ (4 * K + 10) * L ^ 2 * T := hnum




/-- The GRH hypothesis, in the form of `DirichletLNonvanishingRightOfHalf`. -/
def GRHH : Prop := ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0

/-- The `N^ε` form of `main_bound`, for `Λ`-sums and for prime sums. -/
theorem eps_bound (hGRH : GRHH) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ (N q : ℕ), N0 ≤ N → ∀ (a : ℤ) (β : ℝ), 0 < q → q ^ 2 ≤ N →
      a.natAbs.Coprime q → |β - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Real.sqrt N) →
      ‖∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * TwistedGRHResidue.ex ((n : ℝ) * β)‖ ≤
        (N : ℝ) ^ ε * N / Real.sqrt (max (q : ℝ) (q * N * |β - (a : ℝ) / (q : ℝ)|)) ∧
      2 * ‖∑ n ∈ (Finset.range N).filter (fun n => Nat.Prime n),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * TwistedGRHResidue.ex ((n : ℝ) * β)‖ ≤
        (N : ℝ) ^ ε * N / Real.sqrt (max (q : ℝ) (q * N * |β - (a : ℝ) / (q : ℝ)|)) := by
  obtain ⟨K, hK, hb⟩ := twisted_prim hGRH
  obtain ⟨N1, hN1⟩ := TwistedGRHResidue.log_sq_absorb_gen (2 * (4 * K + 10) + 4) (by positivity) ε hε
  refine ⟨N1 + 16, fun N q hN a β hq hqN hcop hβ => ?_⟩
  have h16 : 16 ≤ N := le_trans (Nat.le_add_left _ _) hN
  have hN1R : (N1 : ℝ) ≤ N := by
    have : N1 ≤ N := le_trans (Nat.le_add_right _ _) hN
    exact_mod_cast this
  have habs := hN1 N hN1R
  have hmain := main_bound hK hb a β h16 hq hqN hcop hβ
  set Mx := max (q : ℝ) (q * N * |β - (a : ℝ) / (q : ℝ)|) with hMx
  have hNR : (16 : ℝ) ≤ N := by exact_mod_cast h16
  have hN0 : (0 : ℝ) < N := by linarith
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0R : (0 : ℝ) < q := by linarith
  have hqleN : q ≤ N := le_trans (Nat.le_self_pow two_ne_zero q) hqN
  have hsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hsN0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsN1 : 1 ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hsNN : Real.sqrt N ≤ N := by nlinarith
  have hqη : (q : ℝ) * N * |β - (a : ℝ) / (q : ℝ)| ≤ Real.sqrt N := by
    have h1 := mul_le_mul_of_nonneg_left hβ (le_of_lt (show (0 : ℝ) < q * N by positivity))
    have h2 : (q : ℝ) * N * (1 / (q * Real.sqrt N)) = Real.sqrt N := by
      field_simp
      linarith [hsN]
    linarith
  have hMx1 : 1 ≤ Mx := le_max_of_le_left hq1R
  have hMxN : Mx ≤ N := max_le (by exact_mod_cast hqleN) (hqη.trans hsNN)
  have hrM0 : 0 < Real.sqrt Mx := Real.sqrt_pos.mpr (by linarith)
  set P := (N : ℝ) / Real.sqrt Mx with hP
  have hP0 : 0 ≤ P := by positivity
  have hsP : Real.sqrt N ≤ P := by
    rw [hP, le_div_iff₀ hrM0]
    calc Real.sqrt N * Real.sqrt Mx ≤ Real.sqrt N * Real.sqrt N :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hMxN) hsN0.le
      _ = N := hsN
  have hL1 := log_ge_one_of_16 hNR
  set L := Real.log N with hL
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hC : (4 * K + 10) * L ^ 2 ≤ (2 * (4 * K + 10) + 4) * L ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _); linarith
  have hfin : (N : ℝ) ^ ε * N / Real.sqrt Mx = (N : ℝ) ^ ε * P := by rw [hP]; ring
  rw [hfin]
  constructor
  · calc _ ≤ (4 * K + 10) * L ^ 2 * P := hmain
      _ ≤ (2 * (4 * K + 10) + 4) * L ^ 2 * P := mul_le_mul_of_nonneg_right hC hP0
      _ ≤ (N : ℝ) ^ ε * P := mul_le_mul_of_nonneg_right habs hP0
  · have hpr := TwistedGRHResidue.prime_sum_norm_le N _ (fun n => TwistedGRHResidue.norm_term_le n β)
    have h3 : 2 * Real.sqrt N * L ≤ 2 * L ^ 2 * P := by
      have := mul_le_mul hL2 hsP hsN0.le (sq_nonneg L)
      nlinarith
    have hmain' : ‖∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        TwistedGRHResidue.ex ((n : ℝ) * β)‖ ≤ (4 * K + 10) * L ^ 2 * P := hmain
    calc _ ≤ 2 * ((4 * K + 10) * L ^ 2 * P + 2 * Real.sqrt N * L) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num); linarith
      _ ≤ (2 * (4 * K + 10) + 4) * L ^ 2 * P := by nlinarith
      _ ≤ (N : ℝ) ^ ε * P := mul_le_mul_of_nonneg_right habs hP0

/-- Front door: the GRH constant for primitive characters (see `TP`). -/
theorem exists_TP (hGRH : GRHH) : ∃ K : ℝ, 0 < K ∧ TP K := twisted_prim hGRH

lemma norm_chi_exo_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (η : ℝ) (n : ℕ) :
    ‖χ (n : ZMod q) * exo (n * η)‖ ≤ 1 := by
  rw [norm_mul, exo_eq_ex, TwistedGRHResidue.norm_ex, mul_one]
  exact DirichletCharacter.norm_le_one _ _

/-- Sharp cutoff, any nonprincipal character of modulus at most `N`:
`‖∑_{n<N} χ(n) Λ(n) e(nη)‖ ≤ K log² N (√N + √|η| N)`. -/
theorem sharp_twisted_bound_of {K : ℝ} (hK : 0 < K) (hb : TP K) :
    ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → q ≤ N →
      ‖∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          exo (n * η)‖ ≤ (K + 4) * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) := by
  intro N η h16 hη q _ χ hχ hqN
  have hNR : (16 : ℝ) ≤ N := by exact_mod_cast h16
  have hN0 : (0 : ℝ) < N := by linarith
  have hsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hs4 : 4 ≤ Real.sqrt N := by
    have h := Real.sqrt_le_sqrt hNR
    rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  set H := Real.sqrt (N : ℝ) with hHdef
  have hH1 : 1 ≤ H := by linarith
  have hHN : 2 + H ≤ (N : ℝ) := by nlinarith
  have h1 := char_bound_all hb hH1 hHN h16 hη χ hχ hqN
  have h2 := sharp_smooth hH1 hHN (fun n => χ (n : ZMod q) * exo (n * η))
    (fun n => norm_chi_exo_le χ η n)
  set A := ∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      exo (n * η) with hA
  set B := ∑ n ∈ Finset.range N, (χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) *
      (((wt N H n : ℝ) : ℂ) * exo (n * η)) with hB
  have eA : ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      (χ (n : ZMod q) * exo (n * η)) = A :=
    Finset.sum_congr rfl fun n _ => by ring
  have eB : ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ((wt N H n : ℝ) : ℂ) * (χ (n : ZMod q) * exo (n * η)) = B :=
    Finset.sum_congr rfl fun n _ => by ring
  rw [eA, eB] at h2
  set L := Real.log N with hL
  have hL1 : 1 ≤ L := log_ge_one_of_16 hNR
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hq1R
  have hc2 : Real.log q / Real.log 2 ≤ 2 * L := by
    have h1' : Real.log q ≤ L := Real.log_le_log (by linarith) (by exact_mod_cast hqN)
    rw [div_le_iff₀ (by linarith)]
    calc Real.log q ≤ L := h1'
      _ = L * 1 := (mul_one L).symm
      _ ≤ L * (2 * Real.log 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 2 * L * Real.log 2 := by ring
  set E0 := Real.sqrt N + Real.sqrt |η| * N with hE0
  have hE0s : H ≤ E0 := by
    have : 0 ≤ Real.sqrt |η| * N := by positivity
    rw [hE0, hHdef]; linarith
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hcL : Real.log q / Real.log 2 * L ≤ 2 * L ^ 2 * E0 := by
    have h3 : Real.log q / Real.log 2 * L ≤ 2 * L * L :=
      mul_le_mul_of_nonneg_right hc2 (by linarith)
    have h4 : 2 * L * L ≤ 2 * L ^ 2 * E0 := by
      have : 1 ≤ E0 := by linarith
      nlinarith
    linarith
  have hHL : (H + 1) * L ≤ 2 * L ^ 2 * E0 := by
    have h3 : (H + 1) * L ≤ (2 * H) * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : (2 * H) * L ≤ 2 * L ^ 2 * E0 := by
      have : 0 ≤ H := by linarith
      nlinarith
    linarith
  calc ‖A‖ = ‖(A - B) + B‖ := by rw [sub_add_cancel]
    _ ≤ ‖A - B‖ + ‖B‖ := norm_add_le _ _
    _ ≤ (H + 1) * L + (K * L ^ 2 * E0 + Real.log q / Real.log 2 * L) := add_le_add h2 h1
    _ ≤ (K + 4) * L ^ 2 * E0 := by nlinarith

theorem sharp_twisted_bound (hGRH : GRHH) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → q ≤ N →
      ‖∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          exo (n * η)‖ ≤ K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) := by
  obtain ⟨K, hK, hb⟩ := twisted_prim hGRH
  exact ⟨K + 4, by linarith, sharp_twisted_bound_of hK hb⟩

/-- Residue classes: for a unit `a` mod `q ≤ N`, the twisted sum over `n ≡ a (mod q)` differs from
`1/φ(q)` times the twisted sum over `n` coprime to `q` by at most `K log² N (√N + √|η| N)`. -/
theorem residue_twisted_bound_of {K : ℝ} (hK : 0 < K) (hb : ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → q ≤ N →
      ‖∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          exo (n * η)‖ ≤ K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N)) :
    ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → q ≤ N →
      ‖(∑ n ∈ (Finset.range N).filter (fun n : ℕ => ((n : ℕ) : ZMod q) = a),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η)) -
        (1 / (q.totient : ℂ)) * ∑ n ∈ (Finset.range N).filter (fun n : ℕ => IsUnit ((n : ℕ) : ZMod q)),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η)‖ ≤
        (K) * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) := by
  classical
  intro N η h16 hη q _ a ha hqN
  have hφpos : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  set B := K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) with hBdef
  have hort : ∀ n : ℕ, (if (n : ZMod q) = a then (1 : ℂ) else 0) =
      (1 / (q.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ q, χ (n : ZMod q) * (starRingEnd ℂ) (χ a) := by
    intro n
    have hφ0 : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hφpos.ne'
    rw [TwistedGRHResidue.sum_char_mul_conj _ ha]
    split_ifs
    · field_simp
    · simp
  have hS : ∑ n ∈ (Finset.range N).filter (fun n : ℕ => ((n : ℕ) : ZMod q) = a),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η) =
      ∑ χ : DirichletCharacter ℂ q, (1 / (q.totient : ℂ)) * ((starRingEnd ℂ) (χ a) *
        ∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          exo (n * η)) := by
    rw [Finset.sum_filter]
    have e1 : ∀ n ∈ Finset.range N, (if (n : ZMod q) = a then
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η) else 0) =
        ∑ χ : DirichletCharacter ℂ q, (1 / (q.totient : ℂ)) * ((starRingEnd ℂ) (χ a) *
          (χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η))) := by
      intro n _
      have h := hort n
      have e2 : (if (n : ZMod q) = a then
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η) else 0) =
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η) *
            (if (n : ZMod q) = a then (1 : ℂ) else 0) := by
        split_ifs <;> ring
      rw [e2, h, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hprin : (1 / (q.totient : ℂ)) * ((starRingEnd ℂ) ((1 : DirichletCharacter ℂ q) a) *
      ∑ n ∈ Finset.range N, (1 : DirichletCharacter ℂ q) (n : ZMod q) *
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η)) =
      (1 / (q.totient : ℂ)) * ∑ n ∈ (Finset.range N).filter (fun n : ℕ => IsUnit ((n : ℕ) : ZMod q)),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η) := by
    rw [MulChar.one_apply ha, map_one, one_mul, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hu : IsUnit (n : ZMod q)
    · rw [MulChar.one_apply hu, if_pos hu, one_mul]
    · rw [MulChar.map_nonunit _ hu, if_neg hu]; ring
  rw [hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)), hprin]
  rw [add_sub_cancel_left]
  have hterm : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
      ‖(1 / (q.totient : ℂ)) * ((starRingEnd ℂ) (χ a) *
        ∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          exo (n * η))‖ ≤ (1 / (q.totient : ℝ)) * B := by
    intro χ hχ
    have hχ1 : χ ≠ 1 := Finset.ne_of_mem_erase hχ
    have h1 := hb N η h16 hη q χ hχ1 hqN
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have hn1 : ‖χ a‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have hdiv : ‖(1 / (q.totient : ℂ))‖ = 1 / (q.totient : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [hdiv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ‖χ a‖ * _ ≤ 1 * B := mul_le_mul hn1 h1 (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  have hB0 : 0 ≤ B := by
    have : 0 ≤ Real.sqrt (N : ℝ) + Real.sqrt |η| * N := by positivity
    rw [hBdef]; positivity
  calc _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        (1 / (q.totient : ℝ)) * B := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = (((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ) *
        ((1 / (q.totient : ℝ)) * B) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q.totient : ℝ) * ((1 / (q.totient : ℝ)) * B) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have := Finset.card_erase_le (s := (Finset.univ : Finset (DirichletCharacter ℂ q))) (a := 1)
        rw [TwistedGRHResidue.card_chars] at this
        exact_mod_cast this
    _ = B := by field_simp

theorem residue_twisted_bound (hGRH : GRHH) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → q ≤ N →
      ‖(∑ n ∈ (Finset.range N).filter (fun n : ℕ => ((n : ℕ) : ZMod q) = a),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η)) -
        (1 / (q.totient : ℂ)) * ∑ n ∈ (Finset.range N).filter (fun n : ℕ => IsUnit ((n : ℕ) : ZMod q)),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η)‖ ≤
        K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) := by
  obtain ⟨K, hK, hb⟩ := sharp_twisted_bound hGRH
  exact ⟨K, hK, residue_twisted_bound_of hK hb⟩




/-- Deviation form of `mean_bound`: the twisted residue sum minus its mean term. -/
lemma mean_dev_bound {q : ℕ} [NeZero q] (A e : ZMod q → ℂ)
    (he1 : ∀ r, IsUnit r → ‖e r‖ = 1) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ r, A r * χ r‖ ≤ B) :
    ‖(∑ r ∈ Finset.univ.filter IsUnit, A r * e r) -
      (∑ r ∈ Finset.univ.filter IsUnit, A r) / (q.totient : ℂ) * ∑ r ∈ Finset.univ.filter IsUnit, e r‖ ≤
      Real.sqrt q.totient * B := by
  classical
  set U : Finset (ZMod q) := Finset.univ.filter IsUnit with hU
  have hUcard : U.card = q.totient := by rw [hU, TwistedGRHResidue.card_units_filter]
  have hm0 : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hm0' : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  set Abar : ℂ := (∑ r ∈ U, A r) / (q.totient : ℂ) with hAbar
  set A' : ZMod q → ℂ := fun r => if IsUnit r then A r - Abar else 0 with hA'
  have hS : ∑ r ∈ U, A r * e r = ∑ r ∈ U, A' r * e r + Abar * ∑ r ∈ U, e r := by
    have h : ∑ r ∈ U, A' r * e r = ∑ r ∈ U, A r * e r - Abar * ∑ r ∈ U, e r := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hu : IsUnit r := (Finset.mem_filter.mp hr).2
      simp only [hA', if_pos hu]; ring
    rw [h]; ring
  have hhat : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∑ r, A' r * χ r = ∑ r, A r * χ r := by
    intro χ hχ
    have h0 : ∑ r, χ r = 0 := MulChar.sum_eq_zero_of_ne_one hχ
    have h : ∀ r, A' r * χ r = A r * χ r - Abar * χ r := by
      intro r; by_cases hu : IsUnit r
      · simp only [hA', if_pos hu]; ring
      · simp only [hA', if_neg hu, MulChar.map_nonunit χ hu]; ring
    simp_rw [h]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h0, mul_zero, sub_zero]
  have hhat1 : ∑ r, A' r * (1 : DirichletCharacter ℂ q) r = 0 := by
    have h : ∀ r, A' r * (1 : DirichletCharacter ℂ q) r = if IsUnit r then A r - Abar else 0 := by
      intro r; by_cases hu : IsUnit r
      · simp only [hA', if_pos hu, MulChar.one_apply hu, mul_one]
      · simp only [hA', if_neg hu, zero_mul]
    simp_rw [h]
    rw [← Finset.sum_filter, ← hU, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hUcard,
      hAbar]
    field_simp
    ring
  have hsum : ∑ χ : DirichletCharacter ℂ q, ‖∑ r, A' r * χ r‖ ^ 2 ≤ q.totient * B ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)), hhat1,
      norm_zero, sq, mul_zero, zero_add]
    calc ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), ‖∑ r, A' r * χ r‖ ^ 2
        ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), B ^ 2 := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hχ1 : χ ≠ 1 := Finset.ne_of_mem_erase hχ
          rw [hhat χ hχ1]
          exact pow_le_pow_left₀ (norm_nonneg _) (hB χ hχ1) 2
      _ = ((Finset.univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) * B ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ q.totient * B ^ 2 := by
          gcongr
          have := Finset.card_erase_le (s := (Finset.univ : Finset (DirichletCharacter ℂ q))) (a := 1)
          rw [TwistedGRHResidue.card_chars] at this
          exact_mod_cast this
  have hvar : ∑ r ∈ U, ‖A' r‖ ^ 2 ≤ B ^ 2 := by
    have hP := TwistedGRHResidue.parseval A'
    rw [hP] at hsum
    exact le_of_mul_le_mul_left hsum hm0
  have hnn : 0 ≤ ∑ r ∈ U, ‖A' r‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hdev : ‖∑ r ∈ U, A' r * e r‖ ≤ Real.sqrt q.totient * B := by
    calc ‖∑ r ∈ U, A' r * e r‖ ≤ ∑ r ∈ U, ‖A' r‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun r hr => ?_))
          rw [norm_mul, he1 r (Finset.mem_filter.mp hr).2, mul_one]
      _ ≤ Real.sqrt q.totient * B := by
          have h1 : (∑ r ∈ U, ‖A' r‖) ^ 2 ≤ U.card * ∑ r ∈ U, ‖A' r‖ ^ 2 :=
            sq_sum_le_card_mul_sum_sq
          rw [hUcard] at h1
          have h2 : (∑ r ∈ U, ‖A' r‖) ^ 2 ≤ (Real.sqrt q.totient * B) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hm0.le]
            calc _ ≤ _ := h1
              _ ≤ (q.totient : ℝ) * B ^ 2 := by gcongr
          exact (pow_le_pow_iff_left₀ hnn (by positivity) (by norm_num)).mp h2
  rw [hS, add_sub_cancel_right]
  exact hdev

/-- Residue decomposition with the main term kept: the twisted sum at `a/q` minus
`μ(q)/φ(q)` times the coprime sum. -/
lemma decomp_main {q : ℕ} [NeZero q] (a : ℤ) (ha : a.natAbs.Coprime q) (M : ℕ) (g : ℕ → ℂ)
    (hg : ∀ n, ‖g n‖ ≤ 1) (B : ℝ) (hB0 : 0 ≤ B)
    (hchar : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ n ∈ Finset.range M, (χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * g n‖ ≤ B) :
    ‖(∑ n ∈ Finset.range M, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n *
        TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))) -
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) *
        ∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n‖ ≤
      Real.sqrt q.totient * B + (Real.log q / Real.log 2) * Real.log M := by
  classical
  set α : ℝ := (a : ℝ) / (q : ℝ) with hα
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hunitn : ∀ n : ℕ, n.Coprime q → IsUnit ((n : ZMod q)) := fun n h =>
    (ZMod.isUnit_iff_coprime n q).mpr h
  have hnotunit : ∀ n : ℕ, ¬ n.Coprime q → ¬ IsUnit ((n : ZMod q)) := fun n h hu =>
    h ((ZMod.isUnit_iff_coprime n q).mp hu)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun n => n.Coprime q)
    (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * TwistedGRHResidue.ex ((n : ℝ) * α))]
  have hNC : ‖∑ n ∈ (Finset.range M).filter (fun n => ¬ n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * TwistedGRHResidue.ex ((n : ℝ) * α)‖ ≤
        (Real.log q / Real.log 2) * Real.log M := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) (TwistedGRHResidue.nonunit_part_le hq1 M)
    rw [norm_mul, norm_mul, TwistedGRHResidue.norm_ex, mul_one, norm_vM]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hg n)
  set A : ZMod q → ℂ := fun r => ∑ n ∈ ((Finset.range M).filter (fun n => n.Coprime q)).filter
      (fun n : ℕ => ((n : ZMod q)) = r), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n with hA
  set e : ZMod q → ℂ := fun r => TwistedGRHResidue.ex (((r.val : ℕ) : ℝ) * α) with he
  have hunit : ∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * TwistedGRHResidue.ex ((n : ℝ) * α) =
        ∑ r ∈ Finset.univ.filter IsUnit, A r * e r := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.range M).filter (fun n => n.Coprime q))
      (t := Finset.univ.filter IsUnit) (g := fun n : ℕ => ((n : ZMod q)))]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [hA, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnr : ((n : ZMod q)) = r := (Finset.mem_filter.mp hn).2
      congr 1
      rw [he]
      have hval : r.val = n % q := by rw [← hnr, ZMod.val_natCast]
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
      have hdecomp : (n : ℝ) * α = ((r.val : ℕ) : ℝ) * α + ((((n / q : ℕ) : ℤ) * a : ℤ) : ℝ) := by
        rw [hval, hα]
        have hn' : (n : ℝ) = ((n % q : ℕ) : ℝ) + (q : ℝ) * ((n / q : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mod_add_div n q).symm
        rw [Int.cast_mul, Int.cast_natCast]
        conv_lhs => rw [hn']
        field_simp
      rw [hdecomp, TwistedGRHResidue.ex_add_int]
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hunitn n (Finset.mem_filter.mp hn).2
  have hchar' : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ r, A r * χ r‖ ≤ B := by
    intro χ hχ
    have h1 : ∑ r, A r * χ r = ∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * χ n := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.range M).filter (fun n => n.Coprime q))
        (t := Finset.univ) (g := fun n : ℕ => ((n : ZMod q))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hA, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(Finset.mem_filter.mp hn).2]
    have h2 : ∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * χ n =
          ∑ n ∈ Finset.range M, (χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) * g n := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hc : n.Coprime q
      · rw [if_pos hc]; ring
      · rw [if_neg hc, MulChar.map_nonunit χ (hnotunit n hc)]; ring
    rw [h1, h2]
    exact hchar χ hχ
  have hdev := mean_dev_bound A e (fun r _ => TwistedGRHResidue.norm_ex _) B hB0 hchar'
  have hram : ∑ r ∈ Finset.univ.filter IsUnit, e r = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
    rw [he]; exact TwistedGRHResidue.ramanujan_units_eq_moebius a ha
  have hsumA : ∑ r ∈ Finset.univ.filter IsUnit, A r =
      ∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n := by
    rw [hA]
    refine Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ => ((n : ZMod q))) ?_ _
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hunitn n (Finset.mem_filter.mp hn).2
  rw [hram, hsumA] at hdev
  rw [hunit]
  set Sc := ∑ n ∈ (Finset.range M).filter (fun n => n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n
  set NC := ∑ n ∈ (Finset.range M).filter (fun n => ¬ n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n * TwistedGRHResidue.ex ((n : ℝ) * α)
  set U := ∑ r ∈ Finset.univ.filter IsUnit, A r * e r
  have hre : U + NC - ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) * Sc =
      (U - Sc / (q.totient : ℂ) * ((ArithmeticFunction.moebius q : ℤ) : ℂ)) + NC := by ring
  rw [hre]
  exact (norm_add_le _ _).trans (add_le_add hdev hNC)

/-- The coprime sum against the main term `Wm`. -/
lemma mean_part_diff {K : ℝ} (hb : TP K) {N : ℕ} {Hw η : ℝ} (hH : 1 ≤ Hw) (hN : 2 + Hw ≤ N)
    (h16 : 16 ≤ N) (hη : |η| ≤ 1) {q : ℕ} (hq1 : 1 ≤ q) :
    ‖(∑ n ∈ (Finset.range N).filter (fun n => n.Coprime q),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (((wt N Hw n : ℝ) : ℂ) * exo (n * η))) -
        Wm N Hw η‖ ≤
      K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) +
        (Real.log q / Real.log 2) * Real.log N := by
  classical
  have h16' : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h16
  have h1 := hb N Hw η hH hN h16' hη 1 (1 : DirichletCharacter ℂ 1)
    (DirichletCharacter.isPrimitive_one_level_one) (by exact_mod_cast (show 1 ≤ N by omega)) N le_rfl
  rw [if_pos rfl] at h1
  have e1 : ∑ n ∈ Finset.range N, ((1 : DirichletCharacter ℂ 1) (n : ZMod 1) *
      (ArithmeticFunction.vonMangoldt n : ℂ)) * ((wt N Hw n : ℝ) : ℂ) * exo (n * η) =
      ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (((wt N Hw n : ℝ) : ℂ) * exo (n * η)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, mul_assoc]
  rw [e1] at h1
  set f : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (((wt N Hw n : ℝ) : ℂ) * exo (n * η)) with hf
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n => n.Coprime q) f
  have hNC : ‖∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Coprime q), f n‖ ≤
      (Real.log q / Real.log 2) * Real.log N := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) (TwistedGRHResidue.nonunit_part_le hq1 N)
    rw [hf]; dsimp only
    rw [norm_mul, norm_vM]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (norm_wexo_le N Hw η n)
  set Sc := ∑ n ∈ (Finset.range N).filter (fun n => n.Coprime q), f n
  set Sn := ∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Coprime q), f n
  set Sa := ∑ n ∈ Finset.range N, f n
  have hSc : Sc - Wm N Hw η = (Sa - Wm N Hw η) - Sn := by rw [← hsplit]; ring
  rw [hSc]
  exact (norm_sub_le _ _).trans (add_le_add h1 hNC)

/-- GRH major-arc asymptotic with the smooth weight: at `β = a/q + η` the weighted sum equals
`μ(q)/φ(q) · Wm` up to `(K + 2)(√q + 2) log² N (√N + √|η| N)`. -/
theorem major_arc_smooth {K : ℝ} (hK : 0 < K) (hb : TP K) {N : ℕ} {Hw η : ℝ} (hH : 1 ≤ Hw)
    (hN : 2 + Hw ≤ N) (h16 : 16 ≤ N) (hη : |η| ≤ 1) {q : ℕ} (hq : 0 < q) (hqN : q ≤ N) (a : ℤ)
    (ha : a.natAbs.Coprime q) :
    ‖(∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ((wt N Hw n : ℝ) : ℂ) *
        TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ) + η))) -
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) * Wm N Hw η‖ ≤
      (K + 2) * (Real.sqrt q + 2) * (Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N)) := by
  haveI : NeZero q := ⟨hq.ne'⟩
  have hNR : (16 : ℝ) ≤ N := by exact_mod_cast h16
  have hN0 : (0 : ℝ) < N := by linarith
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set L := Real.log N with hL
  have hL1 : 1 ≤ L := log_ge_one_of_16 hNR
  set E0 := Real.sqrt N + Real.sqrt |η| * N with hE0
  have hsN1 : 1 ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hE01 : 1 ≤ E0 := by
    have : 0 ≤ Real.sqrt |η| * N := by positivity
    rw [hE0]; linarith
  set c := Real.log q / Real.log 2 with hc
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hq1R
  have hc0 : 0 ≤ c := div_nonneg hlogq0 (by linarith)
  have hc2 : c ≤ 2 * L := by
    have h1 : Real.log q ≤ L := Real.log_le_log (by linarith) (by exact_mod_cast hqN)
    rw [hc, div_le_iff₀ (by linarith)]
    calc Real.log q ≤ L := h1
      _ = L * 1 := (mul_one L).symm
      _ ≤ L * (2 * Real.log 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 2 * L * Real.log 2 := by ring
  set g : ℕ → ℂ := fun n => ((wt N Hw n : ℝ) : ℂ) * exo (n * η) with hg
  have e0 : ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ((wt N Hw n : ℝ) : ℂ) * TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ) + η)) =
      ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n *
        TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ))) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    have : (n : ℝ) * ((a : ℝ) / (q : ℝ) + η) = (n : ℝ) * ((a : ℝ) / (q : ℝ)) + n * η := by ring
    rw [this, TwistedGRHResidue.ex_add]
    simp only [hg, exo_eq_ex]
    ring
  rw [e0]
  have hB0 : 0 ≤ K * L ^ 2 * E0 + c * L := by positivity
  have hdm := decomp_main a ha N g (fun n => norm_wexo_le N Hw η n) (K * L ^ 2 * E0 + c * L) hB0
    (fun χ hχ => char_bound_all hb hH hN h16 hη χ hχ hqN)
  have hmp := mean_part_diff hb hH hN h16 hη hq
  set S := ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n *
        TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ)))
  set Sc := ∑ n ∈ (Finset.range N).filter (fun n => n.Coprime q),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n
  set μq : ℂ := ((ArithmeticFunction.moebius q : ℤ) : ℂ) with hμq
  set φ : ℝ := (q.totient : ℝ) with hφ
  have hφ1 : 1 ≤ φ := by rw [hφ]; exact_mod_cast Nat.totient_pos.mpr hq
  have hφq : φ ≤ q := by rw [hφ]; exact_mod_cast Nat.totient_le q
  have hμ : ‖μq / (q.totient : ℂ)‖ ≤ 1 / φ := by
    rw [norm_div, Complex.norm_natCast, hμq, Complex.norm_intCast]
    apply div_le_div_of_nonneg_right _ (by linarith)
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hsplit : S - μq / (q.totient : ℂ) * Wm N Hw η =
      (S - μq / (q.totient : ℂ) * Sc) + μq / (q.totient : ℂ) * (Sc - Wm N Hw η) := by ring
  have hT : K * L ^ 2 * E0 + c * L ≤ (K + 2) * (L ^ 2 * E0) := by
    have : c * L ≤ 2 * (L ^ 2 * E0) := by
      have h1 : c * L ≤ 2 * L * L := mul_le_mul_of_nonneg_right hc2 (by linarith)
      have h2 : 2 * L * L ≤ 2 * (L ^ 2 * E0) := by nlinarith
      linarith
    nlinarith
  have hrφ : Real.sqrt φ ≤ Real.sqrt q := Real.sqrt_le_sqrt hφq
  have hY0 : 0 ≤ (K + 2) * (L ^ 2 * E0) := by positivity
  calc ‖S - μq / (q.totient : ℂ) * Wm N Hw η‖
      ≤ ‖S - μq / (q.totient : ℂ) * Sc‖ + ‖μq / (q.totient : ℂ)‖ * ‖Sc - Wm N Hw η‖ := by
        rw [hsplit]; exact (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ (Real.sqrt φ * (K * L ^ 2 * E0 + c * L) + c * L) + 1 / φ * (K * L ^ 2 * E0 + c * L) := by
        apply add_le_add hdm
        exact mul_le_mul hμ hmp (norm_nonneg _) (by positivity)
    _ ≤ (Real.sqrt q * ((K + 2) * (L ^ 2 * E0)) + (K + 2) * (L ^ 2 * E0)) +
          1 * ((K + 2) * (L ^ 2 * E0)) := by
        have h1 : Real.sqrt φ * (K * L ^ 2 * E0 + c * L) ≤ Real.sqrt q * ((K + 2) * (L ^ 2 * E0)) :=
          mul_le_mul hrφ hT hB0 (Real.sqrt_nonneg _)
        have h2 : c * L ≤ (K + 2) * (L ^ 2 * E0) := by
          have : 0 ≤ K * L ^ 2 * E0 := by positivity
          linarith
        have h3 : 1 / φ * (K * L ^ 2 * E0 + c * L) ≤ 1 * ((K + 2) * (L ^ 2 * E0)) := by
          apply mul_le_mul _ hT hB0 zero_le_one
          rw [div_le_one (by linarith)]; exact hφ1
        linarith
    _ = (K + 2) * (Real.sqrt q + 2) * (L ^ 2 * E0) := by ring

/-- GRH major-arc asymptotic, sharp cutoff: at `β = a/q + η` with `q ≤ N`,
`∑_{n<N} Λ(n) e(nβ) = μ(q)/φ(q) · Wm N √N η + O((√q + 2) log² N (√N + √|η| N))`. -/
theorem major_arc_of {K : ℝ} (hK : 0 < K) (hb : TP K) :
    ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ), 0 < q → q ≤ N → ∀ (a : ℤ), a.natAbs.Coprime q →
      ‖(∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ) + η))) -
        ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) * Wm N (Real.sqrt N) η‖ ≤
        (K + 4) * (Real.sqrt q + 2) * (Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N)) := by
  intro N η h16 hη q hq hqN a ha
  have hNR : (16 : ℝ) ≤ N := by exact_mod_cast h16
  have hN0 : (0 : ℝ) < N := by linarith
  have hsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hs4 : 4 ≤ Real.sqrt N := by
    have h := Real.sqrt_le_sqrt hNR
    rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  set H := Real.sqrt (N : ℝ) with hHdef
  have hH1 : 1 ≤ H := by linarith
  have hHN : 2 + H ≤ (N : ℝ) := by nlinarith
  have hsm := major_arc_smooth hK hb hH1 hHN h16 hη hq hqN a ha
  have hss := sharp_smooth hH1 hHN (fun n => TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ) + η)))
    (fun n => le_of_eq (TwistedGRHResidue.norm_ex _))
  set L := Real.log N with hL
  have hL1 : 1 ≤ L := log_ge_one_of_16 hNR
  set E0 := Real.sqrt N + Real.sqrt |η| * N with hE0
  have hHE : H ≤ E0 := by
    have : 0 ≤ Real.sqrt |η| * N := by positivity
    rw [hE0, hHdef]; linarith
  have hsq0 : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
  have hcost : (H + 1) * L ≤ 2 * (Real.sqrt q + 2) * (L ^ 2 * E0) := by
    have h1 : (H + 1) * L ≤ 2 * H * L := by nlinarith
    have h2 : 2 * H * L ≤ 2 * (L ^ 2 * E0) := by nlinarith
    have h3 : 2 * (L ^ 2 * E0) ≤ 2 * (Real.sqrt q + 2) * (L ^ 2 * E0) := by
      have : 0 ≤ L ^ 2 * E0 := by positivity
      nlinarith
    linarith
  set Ss := ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ) + η))
  set Sw := ∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ((wt N H n : ℝ) : ℂ) * TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ) + η))
  set Mt := ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) * Wm N H η
  calc ‖Ss - Mt‖ = ‖(Ss - Sw) + (Sw - Mt)‖ := by congr 1; ring
    _ ≤ ‖Ss - Sw‖ + ‖Sw - Mt‖ := norm_add_le _ _
    _ ≤ (H + 1) * L + (K + 2) * (Real.sqrt q + 2) * (L ^ 2 * E0) := add_le_add hss hsm
    _ ≤ (K + 4) * (Real.sqrt q + 2) * (L ^ 2 * E0) := by nlinarith

theorem major_arc (hGRH : GRHH) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ), 0 < q → q ≤ N → ∀ (a : ℤ), a.natAbs.Coprime q →
      ‖(∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ) + η))) -
        ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) * Wm N (Real.sqrt N) η‖ ≤
        K * (Real.sqrt q + 2) * (Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N)) := by
  obtain ⟨K, hK, hb⟩ := exists_TP hGRH
  exact ⟨K + 4, by linarith, major_arc_of hK hb⟩

/-- Every real `β`: by Dirichlet approximation with denominators up to `√N`, there are
`q ≤ √N` and `a` coprime to `q` with `|β - a/q| ≤ 1/(q√N)` and
`‖∑_{n<N} Λ(n) e(nβ)‖ ≤ C log² N · N / √(max q (q N |β - a/q|))`. -/
theorem all_beta_bound_of {K : ℝ} (hK : 0 < K) (hb : TP K) :
    ∀ (N : ℕ), 16 ≤ N → ∀ β : ℝ, ∃ (q : ℕ) (a : ℤ), 0 < q ∧ q ^ 2 ≤ N ∧
      a.natAbs.Coprime q ∧ |β - a / q| ≤ 1 / (q * Real.sqrt N) ∧
      ‖∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * TwistedGRHResidue.ex (n * β)‖ ≤
        (4 * K + 10) * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt (max (q : ℝ) (q * N * |β - a / q|))) := by
  intro N h16 β
  set n0 := Nat.sqrt N with hn0
  have hn0pos : 0 < n0 := Nat.sqrt_pos.mpr (by omega)
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le β hn0pos
  set r : ℚ := (j : ℚ) / (k : ℚ) with hr
  have hrR : ((r.num : ℝ) / (r.den : ℝ)) = (j : ℝ) / (k : ℝ) := by
    have h1 : ((r : ℚ) : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
    have h2 : ((r : ℚ) : ℝ) = (j : ℝ) / (k : ℝ) := by rw [hr]; push_cast; ring
    rw [← h1, h2]
  have hden_dvd : (r.den : ℤ) ∣ k := by
    have := Rat.den_dvd j k
    rwa [Rat.divInt_eq_div] at this
  have hden_le : (r.den : ℤ) ≤ k := Int.le_of_dvd hk0 hden_dvd
  have hqk : (r.den : ℝ) ≤ (k : ℝ) := by exact_mod_cast hden_le
  have hq0 : 0 < r.den := r.den_pos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkn' : (k : ℝ) ≤ n0 := by exact_mod_cast hkn
  have hNR : (16 : ℝ) ≤ N := by exact_mod_cast h16
  have hsqN : Real.sqrt N < (n0 : ℝ) + 1 := by
    have h := Nat.lt_succ_sqrt' N
    have h' : (N : ℝ) < ((n0 : ℝ) + 1) ^ 2 := by exact_mod_cast h
    rw [Real.sqrt_lt' (by positivity)]; exact h'
  refine ⟨r.den, r.num, hq0, ?_, r.reduced, ?_, ?_⟩
  · have h1 : r.den ≤ n0 := by
      have : (r.den : ℤ) ≤ (n0 : ℤ) := hden_le.trans (by exact_mod_cast hkn)
      exact_mod_cast this
    calc r.den ^ 2 ≤ n0 ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ N := Nat.sqrt_le' N
  · rw [hrR]
    have hqR : (0 : ℝ) < r.den := by exact_mod_cast hq0
    have hsN0 : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have e1 : β - (j : ℝ) / (k : ℝ) = ((k : ℝ) * β - j) / k := by field_simp
    rw [e1, abs_div, abs_of_pos hkR, div_le_div_iff₀ hkR (by positivity)]
    have h2 : |(k : ℝ) * β - j| ≤ 1 / ((n0 : ℝ) + 1) := by exact_mod_cast hjk
    have h3 : 1 / ((n0 : ℝ) + 1) ≤ 1 / Real.sqrt N :=
      one_div_le_one_div_of_le hsN0 hsqN.le
    have h4 : |(k : ℝ) * β - j| * Real.sqrt N ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (h2.trans h3) hsN0.le
      rwa [one_div_mul_cancel hsN0.ne'] at this
    calc |(k : ℝ) * β - j| * ((r.den : ℝ) * Real.sqrt N)
        = (|(k : ℝ) * β - j| * Real.sqrt N) * r.den := by ring
      _ ≤ 1 * r.den := mul_le_mul_of_nonneg_right h4 hqR.le
      _ ≤ 1 * k := by linarith
  · have hcop := r.reduced
    have hqN2 : r.den ^ 2 ≤ N := by
      have h1 : r.den ≤ n0 := by
        have : (r.den : ℤ) ≤ (n0 : ℤ) := hden_le.trans (by exact_mod_cast hkn)
        exact_mod_cast this
      calc r.den ^ 2 ≤ n0 ^ 2 := Nat.pow_le_pow_left h1 2
        _ ≤ N := Nat.sqrt_le' N
    have hβ : |β - (r.num : ℝ) / (r.den : ℝ)| ≤ 1 / ((r.den : ℝ) * Real.sqrt N) := by
      rw [hrR]
      have hqR : (0 : ℝ) < r.den := by exact_mod_cast hq0
      have hsN0 : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by linarith)
      have e1 : β - (j : ℝ) / (k : ℝ) = ((k : ℝ) * β - j) / k := by field_simp
      rw [e1, abs_div, abs_of_pos hkR, div_le_div_iff₀ hkR (by positivity)]
      have h2 : |(k : ℝ) * β - j| ≤ 1 / ((n0 : ℝ) + 1) := by exact_mod_cast hjk
      have h3 : 1 / ((n0 : ℝ) + 1) ≤ 1 / Real.sqrt N :=
        one_div_le_one_div_of_le hsN0 hsqN.le
      have h4 : |(k : ℝ) * β - j| * Real.sqrt N ≤ 1 := by
        have := mul_le_mul_of_nonneg_right (h2.trans h3) hsN0.le
        rwa [one_div_mul_cancel hsN0.ne'] at this
      calc |(k : ℝ) * β - j| * ((r.den : ℝ) * Real.sqrt N)
          = (|(k : ℝ) * β - j| * Real.sqrt N) * r.den := by ring
        _ ≤ 1 * r.den := mul_le_mul_of_nonneg_right h4 hqR.le
        _ ≤ 1 * k := by linarith
    exact main_bound hK hb r.num β h16 hq0 hqN2 hcop hβ

theorem all_beta_bound (hGRH : GRHH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 16 ≤ N → ∀ β : ℝ, ∃ (q : ℕ) (a : ℤ), 0 < q ∧ q ^ 2 ≤ N ∧
      a.natAbs.Coprime q ∧ |β - a / q| ≤ 1 / (q * Real.sqrt N) ∧
      ‖∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * TwistedGRHResidue.ex (n * β)‖ ≤
        C * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt (max (q : ℝ) (q * N * |β - a / q|))) := by
  obtain ⟨K, hK, hb⟩ := exists_TP hGRH
  exact ⟨4 * K + 10, by linarith, all_beta_bound_of hK hb⟩




/-- Summation by parts with a nonincreasing nonnegative real weight. -/
lemma abel_antitone (a : ℕ → ℂ) (w : ℕ → ℝ) (n : ℕ) (B : ℝ)
    (hw : ∀ i, w (i + 1) ≤ w i) (hw0 : ∀ i, 0 ≤ w i)
    (hA : ∀ m ≤ n, ‖∑ i ∈ Finset.range m, a i‖ ≤ B) :
    ‖∑ i ∈ Finset.range n, (w i : ℂ) * a i‖ ≤ w 0 * B := by
  have hB0 : 0 ≤ B := by
    have := hA 0 (Nat.zero_le _)
    simpa using this
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    exact mul_nonneg (hw0 0) hB0
  have e : ∑ i ∈ Finset.range n, (w i : ℂ) * a i = ∑ i ∈ Finset.range n, w i • a i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.real_smul]
  rw [e, Finset.sum_range_by_parts]
  have h1 : ‖w (n - 1) • ∑ i ∈ Finset.range n, a i‖ ≤ w (n - 1) * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 _)]
    exact mul_le_mul_of_nonneg_left (hA n le_rfl) (hw0 _)
  have h2 : ‖∑ i ∈ Finset.range (n - 1),
      (w (i + 1) - w i) • ∑ j ∈ Finset.range (i + 1), a j‖ ≤
      ∑ i ∈ Finset.range (n - 1), (w i - w (i + 1)) * B := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [hw i]), neg_sub]
    apply mul_le_mul_of_nonneg_left _ (by linarith [hw i])
    exact hA (i + 1) (by have := Finset.mem_range.mp hi; omega)
  have h3 : ∑ i ∈ Finset.range (n - 1), (w i - w (i + 1)) * B = (w 0 - w (n - 1)) * B := by
    rw [← Finset.sum_mul, Finset.sum_range_sub']
  calc _ ≤ ‖w (n - 1) • ∑ i ∈ Finset.range n, a i‖ +
        ‖∑ i ∈ Finset.range (n - 1), (w (i + 1) - w i) • ∑ j ∈ Finset.range (i + 1), a j‖ :=
          norm_sub_le _ _
    _ ≤ w (n - 1) * B + (w 0 - w (n - 1)) * B := by rw [← h3]; exact add_le_add h1 h2
    _ = w 0 * B := by ring

/-- Initial-segment sums of the sharp twisted sum, for every cutoff up to `t`. -/
lemma partial_twisted_le {K : ℝ} (hK : 0 < K)
    (hsharp : ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → q ≤ N →
      ‖∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          exo (n * η)‖ ≤ K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {η : ℝ} (hη : |η| ≤ 1)
    {t : ℕ} (ht : 16 ≤ t) :
    ∀ m ≤ t, ‖∑ n ∈ Finset.range m, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        exo (n * η)‖ ≤
      K * Real.log t ^ 2 * (Real.sqrt t + Real.sqrt |η| * t) + ((q : ℝ) + 16) * Real.log t := by
  intro m hm
  have htR : (16 : ℝ) ≤ t := by exact_mod_cast ht
  have hLt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hmain0 : 0 ≤ K * Real.log t ^ 2 * (Real.sqrt t + Real.sqrt |η| * t) := by positivity
  have hq0 : 0 ≤ ((q : ℝ) + 16) * Real.log t := by positivity
  by_cases hbig : 16 ≤ m ∧ q ≤ m
  · have h := hsharp m η hbig.1 hη q χ hχ hbig.2
    have hmR : (16 : ℝ) ≤ m := by exact_mod_cast hbig.1
    have hmt : (m : ℝ) ≤ t := by exact_mod_cast hm
    have hlog : Real.log m ≤ Real.log t := Real.log_le_log (by linarith) hmt
    have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
    have hE : Real.sqrt m + Real.sqrt |η| * m ≤ Real.sqrt t + Real.sqrt |η| * t := by
      have h1 := Real.sqrt_le_sqrt hmt
      have h2 : Real.sqrt |η| * m ≤ Real.sqrt |η| * t :=
        mul_le_mul_of_nonneg_left hmt (Real.sqrt_nonneg _)
      linarith
    have hmono : K * Real.log m ^ 2 * (Real.sqrt m + Real.sqrt |η| * m) ≤
        K * Real.log t ^ 2 * (Real.sqrt t + Real.sqrt |η| * t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogm0 hlog 2) hK.le) hE
        (by positivity) (by positivity)
    linarith
  · have hsmall : m ≤ q + 16 := by
      by_cases h16 : 16 ≤ m
      · have : ¬ q ≤ m := fun h => hbig ⟨h16, h⟩
        omega
      · omega
    have htriv : ‖∑ n ∈ Finset.range m, χ (n : ZMod q) *
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η)‖ ≤ m * Real.log m := by
      refine (norm_sum_le _ _).trans ?_
      refine le_trans (Finset.sum_le_sum fun n _ => ?_) (TwistedGRHResidue.vonMangoldt_sum_le m)
      rw [norm_mul, norm_mul, norm_vM, exo_eq_ex, TwistedGRHResidue.norm_ex, mul_one]
      exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
        (DirichletCharacter.norm_le_one _ _)
    have hlogm0 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
    have hlogmt : Real.log m ≤ Real.log t := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0; simp only [Nat.cast_zero, Real.log_zero]; exact hLt
      · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hm)
    have hmq : (m : ℝ) ≤ (q : ℝ) + 16 := by exact_mod_cast hsmall
    have : (m : ℝ) * Real.log m ≤ ((q : ℝ) + 16) * Real.log t :=
      mul_le_mul hmq hlogmt hlogm0 (by positivity)
    linarith

/-- `∑_{i<J} 1/(i+1)² ≤ 2`. -/
lemma sum_inv_succ_sq_le (J : ℕ) :
    ∑ i ∈ Finset.range J, (((i : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
  have key : ∀ J : ℕ, 1 ≤ J → ∑ i ∈ Finset.range J, (((i : ℝ) + 1) ^ 2)⁻¹ ≤ (2 : ℝ) - 1 / (J : ℝ) := by
    intro J hJ
    induction J, hJ using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [Finset.sum_range_succ]
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hstep : (((n : ℝ) + 1) ^ 2)⁻¹ ≤ 1 / n - 1 / ((n : ℝ) + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity)]
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast
      linarith
  rcases Nat.eq_zero_or_pos J with h0 | hpos
  · subst h0; simp
  · have h1 := key J hpos
    have h2 : (0 : ℝ) ≤ 1 / (J : ℝ) := by positivity
    linarith

/-- `∑_{j<J} e^{-j} (j+1)³ ≤ 1921`. -/
lemma exp_cube_sum_le (J : ℕ) :
    ∑ j ∈ Finset.range J, Real.exp (-(j : ℝ)) * ((j : ℝ) + 1) ^ 3 ≤ 1921 := by
  have hterm : ∀ j : ℕ, Real.exp (-((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) + 1) ^ 3 ≤
      960 * (((j : ℝ) + 1) ^ 2)⁻¹ := by
    intro j
    set x : ℝ := ((j + 1 : ℕ) : ℝ) with hx
    have hx1 : (1 : ℝ) ≤ x := by rw [hx]; push_cast; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have hxj : x = (j : ℝ) + 1 := by rw [hx]; push_cast; ring
    have hexp : x ^ 5 / 120 ≤ Real.exp x := by
      have := Real.pow_div_factorial_le_exp x (by linarith) 5
      norm_num [Nat.factorial] at this
      linarith
    have hpos : 0 < Real.exp x := Real.exp_pos _
    have hx2 : 0 < x ^ 2 := by positivity
    rw [← hxj, Real.exp_neg]
    have hc : (x + 1) ^ 3 ≤ 8 * x ^ 3 := by
      have : x + 1 ≤ 2 * x := by linarith
      calc (x + 1) ^ 3 ≤ (2 * x) ^ 3 := pow_le_pow_left₀ (by linarith) this 3
        _ = 8 * x ^ 3 := by ring
    have key : (x + 1) ^ 3 * x ^ 2 ≤ 960 * Real.exp x := by
      have h5 : 8 * x ^ 5 ≤ 960 * Real.exp x := by linarith
      nlinarith
    rw [inv_mul_le_iff₀ hpos, mul_comm (Real.exp x)]
    rw [show 960 * (x ^ 2)⁻¹ * Real.exp x = 960 * Real.exp x / x ^ 2 by field_simp]
    rw [le_div_iff₀ hx2]
    exact key
  rcases Nat.eq_zero_or_pos J with h0 | hpos
  · subst h0; simp
  · obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have h1 : ∑ j ∈ Finset.range J', Real.exp (-((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) + 1) ^ 3 ≤
        ∑ j ∈ Finset.range J', 960 * (((j : ℝ) + 1) ^ 2)⁻¹ := Finset.sum_le_sum fun j _ => hterm j
    rw [← Finset.mul_sum] at h1
    have h2 := sum_inv_succ_sq_le J'
    simp only [Nat.cast_zero, neg_zero, Real.exp_zero, zero_add, one_pow, mul_one]
    push_cast at h1 ⊢
    linarith

/-- Splitting a range into `J` blocks of length `L`. -/
lemma sum_range_blocks (f : ℕ → ℂ) (L J : ℕ) :
    ∑ n ∈ Finset.range (J * L), f n =
      ∑ j ∈ Finset.range J, ∑ i ∈ Finset.range L, f (j * L + i) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih, show (J + 1) * L = J * L + L by ring, Finset.sum_range_add]

/-- Scaling the segment-sum bound from `L0` to `(j + 1) L0`. -/
lemma scale_bound {K : ℝ} (hK : 0 ≤ K) {L0 : ℕ} (hL0 : 16 ≤ L0) (j : ℕ) (η q : ℝ) (hq : 0 ≤ q) :
    K * Real.log (((j + 1) * L0 : ℕ) : ℝ) ^ 2 *
        (Real.sqrt (((j + 1) * L0 : ℕ) : ℝ) + Real.sqrt |η| * (((j + 1) * L0 : ℕ) : ℝ)) +
      (q + 16) * Real.log (((j + 1) * L0 : ℕ) : ℝ) ≤
    ((j : ℝ) + 1) ^ 3 * (K * Real.log L0 ^ 2 * (Real.sqrt L0 + Real.sqrt |η| * L0) +
      (q + 16) * Real.log L0) := by
  have hL0R : (16 : ℝ) ≤ L0 := by exact_mod_cast hL0
  set y : ℝ := (j : ℝ) + 1 with hy
  have hy1 : 1 ≤ y := by rw [hy]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hcast : (((j + 1) * L0 : ℕ) : ℝ) = y * L0 := by rw [hy]; push_cast; ring
  rw [hcast]
  set ℓ := Real.log L0 with hℓ
  have hℓ1 : 1 ≤ ℓ := log_ge_one_of_16 hL0R
  have hlog : Real.log (y * L0) ≤ y * ℓ := by
    rw [Real.log_mul (by linarith) (by linarith)]
    have h1 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos (by linarith)
    nlinarith
  have hlog0 : 0 ≤ Real.log (y * L0) := Real.log_nonneg (by nlinarith)
  have hsq : Real.sqrt (y * L0) ≤ y * Real.sqrt L0 := by
    rw [Real.sqrt_mul (by linarith)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hsL0 : 0 ≤ Real.sqrt (L0 : ℝ) := Real.sqrt_nonneg _
  have hse : 0 ≤ Real.sqrt |η| := Real.sqrt_nonneg _
  have hL2 : Real.log (y * L0) ^ 2 ≤ (y * ℓ) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
  have hE : Real.sqrt (y * L0) + Real.sqrt |η| * (y * L0) ≤ y * (Real.sqrt L0 + Real.sqrt |η| * L0) := by
    nlinarith
  have hE0 : 0 ≤ Real.sqrt (y * L0) + Real.sqrt |η| * (y * L0) := by positivity
  have t1 : K * Real.log (y * L0) ^ 2 * (Real.sqrt (y * L0) + Real.sqrt |η| * (y * L0)) ≤
      K * (y * ℓ) ^ 2 * (y * (Real.sqrt L0 + Real.sqrt |η| * L0)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hL2 hK) hE hE0 (by positivity)
  have t2 : (q + 16) * Real.log (y * L0) ≤ (q + 16) * (y * ℓ) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  have hy3 : y ≤ y ^ 3 := by
    have hy2 : 1 ≤ y ^ 2 := by nlinarith
    calc y = y * 1 := (mul_one y).symm
      _ ≤ y * y ^ 2 := mul_le_mul_of_nonneg_left hy2 (by linarith)
      _ = y ^ 3 := by ring
  have t3 : (q + 16) * (y * ℓ) ≤ y ^ 3 * ((q + 16) * ℓ) := by
    have h0 : 0 ≤ (q + 16) * ℓ := by positivity
    calc (q + 16) * (y * ℓ) = y * ((q + 16) * ℓ) := by ring
      _ ≤ y ^ 3 * ((q + 16) * ℓ) := mul_le_mul_of_nonneg_right hy3 h0
  have t4 : K * (y * ℓ) ^ 2 * (y * (Real.sqrt L0 + Real.sqrt |η| * L0)) =
      y ^ 3 * (K * ℓ ^ 2 * (Real.sqrt L0 + Real.sqrt |η| * L0)) := by ring
  nlinarith

/-- Exponentially weighted twisted sums: for any nonprincipal `χ`, any truncation `M`, and
`X ≥ 16`, `‖∑_{n<M} χ(n) Λ(n) e^{-n/X} e(nη)‖ ≤ C (log² X (√X + √|η| X) + q log X)`. -/
theorem exp_twisted_bound_of {K : ℝ} (hK : 0 < K) (hsharp : ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → q ≤ N →
      ‖∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          exo (n * η)‖ ≤ K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N)) :
    ∀ (X : ℝ) (M : ℕ) (η : ℝ), 16 ≤ X → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ‖∑ n ∈ Finset.range M, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ((Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * exo (n * η)‖ ≤
        (2 * 1921 * (8 * K + 34)) * (Real.log X ^ 2 * (Real.sqrt X + Real.sqrt |η| * X) + q * Real.log X) := by
  intro X M η hX hη q _ χ hχ
  set a : ℕ → ℂ := fun n => χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
    exo (n * η) with ha
  set L0 : ℕ := ⌈X⌉₊ with hL0
  have hXL : X ≤ L0 := Nat.le_ceil X
  have hL0X : (L0 : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hL016 : 16 ≤ L0 := by exact_mod_cast (show (16 : ℝ) ≤ L0 by linarith)
  have hL0pos : 0 < L0 := by omega
  set J := M / L0 + 1 with hJ
  have hJM : M ≤ J * L0 := by
    have := Nat.lt_mul_div_succ M hL0pos
    rw [hJ, mul_comm]; exact this.le
  set w : ℕ → ℝ := fun n => if n < M then Real.exp (-(n : ℝ) / X) else 0 with hw
  have hX0 : 0 < X := by linarith
  have hw_anti : ∀ n, w (n + 1) ≤ w n := by
    intro n
    simp only [hw]
    by_cases h1 : n + 1 < M
    · rw [if_pos h1, if_pos (by omega)]
      apply Real.exp_le_exp.mpr
      rw [div_le_div_iff_of_pos_right hX0]; push_cast; linarith
    · rw [if_neg h1]
      split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
  have hw0 : ∀ n, 0 ≤ w n := by
    intro n; simp only [hw]; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
  -- rewrite as a weighted sum over J blocks
  have e1 : ∑ n ∈ Finset.range M, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ((Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * exo (n * η) =
      ∑ n ∈ Finset.range (J * L0), (w n : ℂ) * a n := by
    rw [← Finset.sum_range_add_sum_Ico _ hJM]
    have hz : ∑ n ∈ Finset.Ico M (J * L0), (w n : ℂ) * a n = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have : ¬ n < M := by have := (Finset.mem_Ico.mp hn).1; omega
      simp only [hw, if_neg this, Complex.ofReal_zero, zero_mul]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun n hn => ?_
    have : n < M := Finset.mem_range.mp hn
    simp only [hw, ha, if_pos this]
    ring
  rw [e1, sum_range_blocks]
  -- block bounds
  set B0 := K * Real.log L0 ^ 2 * (Real.sqrt L0 + Real.sqrt |η| * L0) +
    ((q : ℝ) + 16) * Real.log L0 with hB0
  have hblock : ∀ j ∈ Finset.range J, ‖∑ i ∈ Finset.range L0, (w (j * L0 + i) : ℂ) * a (j * L0 + i)‖ ≤
      Real.exp (-(j : ℝ)) * (2 * (((j : ℝ) + 1) ^ 3 * B0)) := by
    intro j _
    have ht : 16 ≤ (j + 1) * L0 := le_trans hL016 (Nat.le_mul_of_pos_left L0 (by omega))
    have hpart := partial_twisted_le hK hsharp χ hχ hη ht
    set Bt := K * Real.log (((j + 1) * L0 : ℕ) : ℝ) ^ 2 *
        (Real.sqrt (((j + 1) * L0 : ℕ) : ℝ) + Real.sqrt |η| * (((j + 1) * L0 : ℕ) : ℝ)) +
      ((q : ℝ) + 16) * Real.log (((j + 1) * L0 : ℕ) : ℝ) with hBt
    have hA : ∀ m ≤ L0, ‖∑ i ∈ Finset.range m, a (j * L0 + i)‖ ≤ 2 * Bt := by
      intro m hm
      have e2 : ∑ i ∈ Finset.range m, a (j * L0 + i) =
          (∑ n ∈ Finset.range (j * L0 + m), a n) - ∑ n ∈ Finset.range (j * L0), a n := by
        rw [Finset.sum_range_add]; ring
      rw [e2]
      have h1 := hpart (j * L0 + m) (by nlinarith)
      have h2 := hpart (j * L0) (by nlinarith)
      calc _ ≤ ‖∑ n ∈ Finset.range (j * L0 + m), a n‖ + ‖∑ n ∈ Finset.range (j * L0), a n‖ :=
            norm_sub_le _ _
        _ ≤ Bt + Bt := add_le_add h1 h2
        _ = 2 * Bt := by ring
    have hab := abel_antitone (fun i => a (j * L0 + i)) (fun i => w (j * L0 + i)) L0 (2 * Bt)
      (fun i => by
        show w (j * L0 + (i + 1)) ≤ w (j * L0 + i)
        rw [← Nat.add_assoc]; exact hw_anti (j * L0 + i)) (fun i => hw0 _) hA
    have hwj : w (j * L0 + 0) ≤ Real.exp (-(j : ℝ)) := by
      show (if j * L0 + 0 < M then Real.exp (-((j * L0 + 0 : ℕ) : ℝ) / X) else 0) ≤ _
      split_ifs
      · apply Real.exp_le_exp.mpr
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ hX0]
        push_cast
        nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
      · exact (Real.exp_pos _).le
    have hsc := scale_bound hK.le hL016 j η q (Nat.cast_nonneg q)
    rw [← hBt] at hsc
    have hBt0 : 0 ≤ Bt := le_trans (norm_nonneg _) (hpart 0 (Nat.zero_le _))
    calc _ ≤ w (j * L0 + 0) * (2 * Bt) := hab
      _ ≤ Real.exp (-(j : ℝ)) * (2 * (((j : ℝ) + 1) ^ 3 * B0)) := by
          apply mul_le_mul hwj _ (by positivity) (Real.exp_pos _).le
          linarith
  have hB00 : 0 ≤ B0 := by
    have : (1 : ℝ) ≤ Real.log L0 := log_ge_one_of_16 (by exact_mod_cast hL016)
    positivity
  have hsum : ∑ j ∈ Finset.range J, Real.exp (-(j : ℝ)) * (2 * (((j : ℝ) + 1) ^ 3 * B0)) ≤
      2 * 1921 * B0 := by
    have : ∑ j ∈ Finset.range J, Real.exp (-(j : ℝ)) * (2 * (((j : ℝ) + 1) ^ 3 * B0)) =
        2 * B0 * ∑ j ∈ Finset.range J, Real.exp (-(j : ℝ)) * ((j : ℝ) + 1) ^ 3 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [this]
    have := exp_cube_sum_le J
    nlinarith
  -- B0 in terms of X
  have hlogX1 : 1 ≤ Real.log X := log_ge_one_of_16 hX
  have hlogL : Real.log L0 ≤ 2 * Real.log X := by
    have h1 : Real.log L0 ≤ Real.log (2 * X) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlogL0 : 0 ≤ Real.log L0 := Real.log_nonneg (by linarith)
  have hsqL : Real.sqrt L0 ≤ 2 * Real.sqrt X := by
    have h1 : Real.sqrt L0 ≤ Real.sqrt (4 * X) := Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
  have hsX1 : 1 ≤ Real.sqrt X := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  set A := Real.log X ^ 2 * (Real.sqrt X + Real.sqrt |η| * X) with hAdef
  have hA1 : Real.log X ≤ A := by
    have : 0 ≤ Real.log X ^ 2 * (Real.sqrt |η| * X) := by positivity
    rw [hAdef, mul_add]; nlinarith
  have hB0X : B0 ≤ (8 * K + 34) * (A + q * Real.log X) := by
    have hEL : Real.sqrt L0 + Real.sqrt |η| * L0 ≤ 2 * (Real.sqrt X + Real.sqrt |η| * X) := by
      have : Real.sqrt |η| * L0 ≤ Real.sqrt |η| * (2 * X) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      linarith
    have hl2 : Real.log L0 ^ 2 ≤ 4 * Real.log X ^ 2 := by
      have := pow_le_pow_left₀ hlogL0 hlogL 2
      nlinarith
    have t1 : K * Real.log L0 ^ 2 * (Real.sqrt L0 + Real.sqrt |η| * L0) ≤ 8 * K * A := by
      have hE0 : 0 ≤ Real.sqrt L0 + Real.sqrt |η| * L0 := by positivity
      calc K * Real.log L0 ^ 2 * (Real.sqrt L0 + Real.sqrt |η| * L0)
          ≤ K * (4 * Real.log X ^ 2) * (2 * (Real.sqrt X + Real.sqrt |η| * X)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hl2 hK.le) hEL hE0 (by positivity)
        _ = 8 * K * A := by rw [hAdef]; ring
    have t2 : ((q : ℝ) + 16) * Real.log L0 ≤ 2 * q * Real.log X + 32 * A := by
      have h1 : ((q : ℝ) + 16) * Real.log L0 ≤ ((q : ℝ) + 16) * (2 * Real.log X) :=
        mul_le_mul_of_nonneg_left hlogL (by positivity)
      nlinarith
    have hqlog : 0 ≤ (q : ℝ) * Real.log X := by positivity
    have hA0 : 0 ≤ A := by linarith
    rw [hB0]; nlinarith
  calc _ ≤ ∑ j ∈ Finset.range J,
        ‖∑ i ∈ Finset.range L0, (w (j * L0 + i) : ℂ) * a (j * L0 + i)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range J, Real.exp (-(j : ℝ)) * (2 * (((j : ℝ) + 1) ^ 3 * B0)) :=
        Finset.sum_le_sum hblock
    _ ≤ 2 * 1921 * B0 := hsum
    _ ≤ 2 * 1921 * ((8 * K + 34) * (A + q * Real.log X)) := by nlinarith
    _ = 2 * 1921 * (8 * K + 34) * (A + q * Real.log X) := by ring

theorem exp_twisted_bound (hGRH : GRHH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (M : ℕ) (η : ℝ), 16 ≤ X → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ‖∑ n ∈ Finset.range M, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ((Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * exo (n * η)‖ ≤
        C * (Real.log X ^ 2 * (Real.sqrt X + Real.sqrt |η| * X) + q * Real.log X) := by
  obtain ⟨K, hK, hsharp⟩ := sharp_twisted_bound hGRH
  exact ⟨2 * 1921 * (8 * K + 34), by positivity, exp_twisted_bound_of hK hsharp⟩




/-- The explicit constant: `Kexp = 2 · Kc 50000 Czeta`. -/
noncomputable def Kexp : ℝ := 2 * Kc 50000 Czeta

lemma Kexp_pos : 0 < Kexp := by
  unfold Kexp
  have := Kc_pos (by norm_num : (1 : ℝ) ≤ 50000) Czeta_nonneg
  positivity

/-- Under GRH, the primitive twisted bound holds with the explicit constant `Kexp`. -/
theorem TP_Kexp (hGRH : GRHH) : TP Kexp :=
  twisted_prim_of (by norm_num) Czeta_nonneg
    (char_twist_bound_of hGRH (by norm_num) S_bound Czeta_nonneg window_count)

lemma TP_mono {K K' : ℝ} (h : K ≤ K') (hb : TP K) : TP K' := by
  intro N H η hH hN h16 hη q _ χ hχ hqN M hM
  refine (hb N H η hH hN h16 hη q χ hχ hqN M hM).trans ?_
  have hE : 0 ≤ Real.sqrt N + Real.sqrt |η| * N := by
    have : (0 : ℝ) ≤ N := by linarith
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg _)) hE

lemma log_le_of_le_pow {x : ℝ} {n : ℕ} (hx : 0 < x) (h : x ≤ (27 / 10 : ℝ) ^ n) :
    Real.log x ≤ n := by
  rw [Real.log_le_iff_le_exp hx]
  refine h.trans ?_
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (27 / 10 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) he n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

/-- `Kexp ≤ 825000`. -/
lemma Kexp_le : Kexp ≤ 825000 := by
  unfold Kexp Kc Czeta
  have h1 : Real.log (96 * (58368 * (50000 : ℝ) ^ 2 + 2 + 4)) ≤ 38 := by
    have := log_le_of_le_pow (x := 96 * (58368 * (50000 : ℝ) ^ 2 + 2 + 4)) (n := 38)
      (by positivity) (by norm_num)
    exact_mod_cast this
  have h2 : Real.log (58368 * (50000 : ℝ) ^ 2 + 2) ≤ 33 := by
    have := log_le_of_le_pow (x := 58368 * (50000 : ℝ) ^ 2 + 2) (n := 33)
      (by positivity) (by norm_num)
    exact_mod_cast this
  have h3 : Real.log 1600 ≤ 8 := by
    have := log_le_of_le_pow (x := 1600) (n := 8) (by norm_num) (by norm_num)
    exact_mod_cast this
  have l1 : 0 ≤ Real.log (96 * (58368 * (50000 : ℝ) ^ 2 + 2 + 4)) := Real.log_nonneg (by norm_num)
  have l2 : 0 ≤ Real.log (58368 * (50000 : ℝ) ^ 2 + 2) := Real.log_nonneg (by norm_num)
  have l3 : 0 ≤ Real.log 1600 := Real.log_nonneg (by norm_num)
  set a1 := Real.log (96 * (58368 * (50000 : ℝ) ^ 2 + 2 + 4))
  set a2 := Real.log (58368 * (50000 : ℝ) ^ 2 + 2)
  set l := Real.log 1600
  have f1 : 8.2 * (a1 + 5) + 2 * (23 / 5 * l) ≤ 8.2 * (38 + 5) + 2 * (23 / 5 * 8) := by linarith
  have f2 : 2 + 21 * (a2 + 5) + 167 ≤ 2 + 21 * (33 + 5) + 167 := by linarith
  have f10 : 0 ≤ 8.2 * (a1 + 5) + 2 * (23 / 5 * l) := by positivity
  have f20 : 0 ≤ 2 + 21 * (a2 + 5) + 167 := by positivity
  have hp := mul_le_mul f1 f2 f20 (by norm_num)
  nlinarith

/-- **Explicit constant.** Under GRH the twisted bound for primitive characters holds with
`K = 825000`. -/
theorem twisted_prim_explicit (hGRH : GRHH) : TP 825000 :=
  TP_mono Kexp_le (TP_Kexp hGRH)

/-- **Explicit.** Sharp twisted sums, any nonprincipal `χ` mod `q ≤ N`. -/
theorem sharp_twisted_bound_explicit (hGRH : GRHH) :
    ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → q ≤ N →
      ‖∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          exo (n * η)‖ ≤ (825000 + 4) * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) :=
  sharp_twisted_bound_of (by norm_num) (twisted_prim_explicit hGRH)

/-- **Explicit.** Residue classes `n ≡ a (mod q)` against `1/φ(q)` times the coprime sum. -/
theorem residue_twisted_bound_explicit (hGRH : GRHH) :
    ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → q ≤ N →
      ‖(∑ n ∈ (Finset.range N).filter (fun n : ℕ => ((n : ℕ) : ZMod q) = a),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η)) -
        (1 / (q.totient : ℂ)) * ∑ n ∈ (Finset.range N).filter (fun n : ℕ => IsUnit ((n : ℕ) : ZMod q)),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * exo (n * η)‖ ≤
        ((825000 + 4)) * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) :=
  residue_twisted_bound_of (by norm_num) (sharp_twisted_bound_explicit hGRH)

/-- **Explicit.** Major-arc asymptotic, sharp cutoff. -/
theorem major_arc_explicit (hGRH : GRHH) :
    ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
      ∀ (q : ℕ), 0 < q → q ≤ N → ∀ (a : ℤ), a.natAbs.Coprime q →
      ‖(∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          TwistedGRHResidue.ex ((n : ℝ) * ((a : ℝ) / (q : ℝ) + η))) -
        ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) * Wm N (Real.sqrt N) η‖ ≤
        (825000 + 4) * (Real.sqrt q + 2) * (Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N)) :=
  major_arc_of (by norm_num) (twisted_prim_explicit hGRH)

/-- **Explicit.** Every real `β`, after Dirichlet approximation. -/
theorem all_beta_bound_explicit (hGRH : GRHH) :
    ∀ (N : ℕ), 16 ≤ N → ∀ β : ℝ, ∃ (q : ℕ) (a : ℤ), 0 < q ∧ q ^ 2 ≤ N ∧
      a.natAbs.Coprime q ∧ |β - a / q| ≤ 1 / (q * Real.sqrt N) ∧
      ‖∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * TwistedGRHResidue.ex (n * β)‖ ≤
        (4 * 825000 + 10) * Real.log N ^ 2 * ((N : ℝ) / Real.sqrt (max (q : ℝ) (q * N * |β - a / q|))) :=
  all_beta_bound_of (by norm_num) (twisted_prim_explicit hGRH)

/-- **Explicit.** Exponential weight `e^{-n/X}`, uniform in the truncation. -/
theorem exp_twisted_bound_explicit (hGRH : GRHH) :
    ∀ (X : ℝ) (M : ℕ) (η : ℝ), 16 ≤ X → |η| ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ‖∑ n ∈ Finset.range M, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ((Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * exo (n * η)‖ ≤
        (2 * 1921 * (8 * (825000 + 4) + 34)) * (Real.log X ^ 2 * (Real.sqrt X + Real.sqrt |η| * X) + q * Real.log X) :=
  exp_twisted_bound_of (by norm_num) (sharp_twisted_bound_explicit hGRH)

/-- **Explicit.** The rational-shift bound with `K = 825000`. -/
theorem main_bound_explicit (hGRH : GRHH) {N q : ℕ} (a : ℤ) (β : ℝ) (h16 : 16 ≤ N)
    (hq : 0 < q) (hqN : q ^ 2 ≤ N) (ha : a.natAbs.Coprime q)
    (hβ : |β - a / q| ≤ 1 / (q * Real.sqrt N)) :
    ‖∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * TwistedGRHResidue.ex (n * β)‖ ≤
      (4 * 825000 + 10) * Real.log N ^ 2 *
        ((N : ℝ) / Real.sqrt (max (q : ℝ) (q * N * |β - a / q|))) :=
  main_bound (by norm_num) (twisted_prim_explicit hGRH) a β h16 hq hqN ha hβ


end TwistedGRH
