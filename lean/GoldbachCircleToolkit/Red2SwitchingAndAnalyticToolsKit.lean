import Mathlib

/-!
# Red2SwitchingAndAnalyticToolsKit

Pure-Mathlib formalization of reusable combinatorial, sieve-switching, explicit
Chebyshev-smoothing, local-spacing Hilbert diagonal energy, and primorial sieve-free
tools. All definitions and proofs in this file were written fresh for this PR
from the underlying mathematics only (no proof code was copied or adapted from
ProofMesh or third-party repositories).

## Sections

1. **5-Rough Multiplicity Partition & Ordered-Factor Switching Fiber Bijections**:
   Exact `Ω ∈ {2, 3, 4}` partition for composite `N^(1/5)`-rough translates and
   the ordered-prime-pair switching fiber bijection (directly reusable for Chen's
   `1 + 2` theorem and Buchstab switching).
2. **Arithmetic Progression Divisibility Fiber Counting & Reciprocal-Square Tails**:
   Uniform `Ioc` AP residue counting bound `(b - a - 1) / d + 1`, central-window
   specialization `N / (3 * d) + 1`, and elementary `∑ 1/q² ≤ 1/(a - 1)` telescoping.
3. **Smoothed Chebyshev `ψ₁` Difference Sandwich & 3-4-1 Nonnegativity**:
   Exact discrete difference sandwich bounding `Chebyshev.psi x` by `ψ₁(x ± h)`
   and the classical de la Vallée Poussin `3 + 4 cos θ + cos(2θ) ≥ 0` Dirichlet
   nonnegativity engine.
4. **Local-Spacing Weighted Diagonal Bound (Constant 4) for Hilbert Energy**:
   Exact telescoping bound `∑_{r ≠ s} δ_r / (x_r - x_s)² ≤ 4 / δ_s` and its
   weighted quadratic form `≤ 4 ∑ (a_s² + b_s²) / δ_s`, the diagonal engine of
   the local-spacing Montgomery–Vaughan Hilbert inequality.
5. **Primorial Sieve-Free Translate Counting Identity**:
   Exact identity showing that when every prime `q ≤ z` divides `N`, every prime
   `p ∈ (z, N)` produces a translate `N - p` free of all prime divisors `≤ z`.
-/

open scoped BigOperators
open Finset

namespace GoldbachCircleToolkit.Red2Tools

/-! ### Section 1: 5-Rough Partition & Ordered-Factor Switching Fiber Bijections -/

/-- Auxiliary lemma: `m.minFac ^ Ω(m) ≤ m` for every positive integer `m`. -/
lemma minFac_pow_cardFactors_le (m : ℕ) (hm : 0 < m) :
    m.minFac ^ ArithmeticFunction.cardFactors m ≤ m := by
  have hlen : m.primeFactorsList.length = ArithmeticFunction.cardFactors m := rfl
  rw [← hlen]
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList (Nat.ne_of_gt hm)
  conv_rhs => rw [← hprod]
  have hle : ∀ p ∈ m.primeFactorsList, m.minFac ≤ p := fun p hp =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      (Nat.dvd_of_mem_primeFactorsList hp)
  have hlist : ∀ l : List ℕ, (∀ p ∈ l, m.minFac ≤ p) → m.minFac ^ l.length ≤ l.prod := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (hl a (by simp)) (ih (fun p hp => hl p (by simp [hp])))
  exact hlist m.primeFactorsList hle

/-- Every `N^(1/5)`-rough integer `1 < m ≤ N` has at most 4 prime factors counted with
multiplicity. -/
theorem five_rough_cardFactors_le_four {N m : ℕ} (hm1 : 1 < m) (hmN : m ≤ N)
    (hrough : N < m.minFac ^ 5) :
    ArithmeticFunction.cardFactors m ≤ 4 := by
  have hmin : 1 < m.minFac := (Nat.minFac_prime (Nat.ne_of_gt hm1)).one_lt
  have hpow : m.minFac ^ ArithmeticFunction.cardFactors m < m.minFac ^ 5 :=
    lt_of_le_of_lt (le_trans (minFac_pow_cardFactors_le m (lt_trans Nat.zero_lt_one hm1)) hmN) hrough
  have hlt : ArithmeticFunction.cardFactors m < 5 :=
    (Nat.pow_lt_pow_iff_right hmin).mp hpow
  omega

/-- Every composite `N^(1/5)`-rough integer `1 < m ≤ N` has `Ω(m) ∈ {2, 3, 4}`. -/
theorem five_rough_composite_cardFactors_mem {N m : ℕ} (hm1 : 1 < m) (hnp : ¬ m.Prime)
    (hmN : m ≤ N) (hrough : N < m.minFac ^ 5) :
    ArithmeticFunction.cardFactors m = 2 ∨
    ArithmeticFunction.cardFactors m = 3 ∨
    ArithmeticFunction.cardFactors m = 4 := by
  have hle4 := five_rough_cardFactors_le_four hm1 hmN hrough
  have hlen : ArithmeticFunction.cardFactors m = m.primeFactorsList.length := rfl
  have hne0 : ArithmeticFunction.cardFactors m ≠ 0 := by
    intro h0
    rw [h0] at hlen
    have hnil : m.primeFactorsList = [] := List.eq_nil_of_length_eq_zero hlen.symm
    have hprod := Nat.prod_primeFactorsList (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hm1))
    rw [hnil, List.prod_nil] at hprod
    omega
  have hne1 : ArithmeticFunction.cardFactors m ≠ 1 := by
    intro h1
    rw [h1] at hlen
    obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp hlen.symm
    have hqmem : q ∈ m.primeFactorsList := by rw [hq]; simp
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactorsList hqmem
    have hprod := Nat.prod_primeFactorsList (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hm1))
    rw [hq, List.prod_singleton] at hprod
    exact hnp (hprod ▸ hqprime)
  omega

/-- Exact disjoint cardinality partition of composite `N^(1/5)`-rough elements into
`Ω = 2`, `Ω = 3`, and `Ω = 4`. -/
theorem five_rough_composite_partition_card {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℕ) (N : ℕ)
    (hcomp : ∀ x ∈ S, 1 < f x ∧ ¬ (f x).Prime ∧ f x ≤ N ∧ N < (f x).minFac ^ 5) :
    S.card =
      (S.filter (fun x => ArithmeticFunction.cardFactors (f x) = 2)).card +
      (S.filter (fun x => ArithmeticFunction.cardFactors (f x) = 3)).card +
      (S.filter (fun x => ArithmeticFunction.cardFactors (f x) = 4)).card := by
  have h23 : Disjoint (S.filter (fun x => ArithmeticFunction.cardFactors (f x) = 2))
      (S.filter (fun x => ArithmeticFunction.cardFactors (f x) = 3)) := by
    rw [Finset.disjoint_filter]
    intro _ _ h2 h3; omega
  have h234 : Disjoint
      (S.filter (fun x => ArithmeticFunction.cardFactors (f x) = 2) ∪
       S.filter (fun x => ArithmeticFunction.cardFactors (f x) = 3))
      (S.filter (fun x => ArithmeticFunction.cardFactors (f x) = 4)) := by
    rw [Finset.disjoint_left]
    intro x hx hx4
    simp only [Finset.mem_union, Finset.mem_filter] at hx hx4
    rcases hx with ⟨_, h2⟩ | ⟨_, h3⟩ <;> omega
  have hunion :
      S = (S.filter (fun x => ArithmeticFunction.cardFactors (f x) = 2) ∪
           S.filter (fun x => ArithmeticFunction.cardFactors (f x) = 3)) ∪
           S.filter (fun x => ArithmeticFunction.cardFactors (f x) = 4) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      obtain ⟨h1, hnp, hle, hrough⟩ := hcomp x hx
      rcases five_rough_composite_cardFactors_mem h1 hnp hle hrough with h2 | h3 | h4
      · exact Or.inl (Or.inl ⟨hx, h2⟩)
      · exact Or.inl (Or.inr ⟨hx, h3⟩)
      · exact Or.inr ⟨hx, h4⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint h234, Finset.card_union_of_disjoint h23]

/-- Structural factorization of a squarefree semiprime (`Ω(m) = 2`, `Squarefree m`):
`m = u * v` with `u = m.minFac`, `v = m / m.minFac`, both prime, and `u < v`. -/
theorem squarefree_semiprime_eq_minFac_mul {m : ℕ}
    (h2 : ArithmeticFunction.cardFactors m = 2) (hsq : Squarefree m) :
    m.minFac.Prime ∧ (m / m.minFac).Prime ∧ m.minFac < m / m.minFac ∧
      m = m.minFac * (m / m.minFac) := by
  have hm0 : m ≠ 0 := by
    intro h0; subst h0; simp at h2
  have hm1 : m ≠ 1 := by
    intro h1; subst h1; simp at h2
  have hu : m.minFac.Prime := Nat.minFac_prime hm1
  have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hmul : m.minFac * (m / m.minFac) = m := Nat.mul_div_cancel' hdvd
  have hv0 : m / m.minFac ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact hm0 hmul.symm
  have hΩ : ArithmeticFunction.cardFactors (m.minFac * (m / m.minFac)) =
      ArithmeticFunction.cardFactors m.minFac + ArithmeticFunction.cardFactors (m / m.minFac) :=
    ArithmeticFunction.cardFactors_mul hu.ne_zero hv0
  rw [hmul, h2, ArithmeticFunction.cardFactors_apply_prime hu] at hΩ
  have hvΩ : ArithmeticFunction.cardFactors (m / m.minFac) = 1 := by omega
  have hv_len : (m / m.minFac).primeFactorsList.length = 1 := hvΩ
  obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp hv_len
  have hqmem : q ∈ (m / m.minFac).primeFactorsList := by rw [hq]; simp
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactorsList hqmem
  have hqprod := Nat.prod_primeFactorsList hv0
  rw [hq, List.prod_singleton] at hqprod
  have hv : (m / m.minFac).Prime := hqprod ▸ hqprime
  have hdvdv : m / m.minFac ∣ m := ⟨m.minFac, by rw [mul_comm, hmul]⟩
  have hle : m.minFac ≤ m / m.minFac := Nat.minFac_le_of_dvd hv.two_le hdvdv
  have hne : m.minFac ≠ m / m.minFac := by
    intro heq
    have hsqdvd : m.minFac * m.minFac ∣ m :=
      ⟨1, by calc m = m.minFac * (m / m.minFac) := hmul.symm
        _ = m.minFac * m.minFac * 1 := by rw [← heq, mul_one]⟩
    exact hu.ne_one (Nat.isUnit_iff.mp (hsq m.minFac hsqdvd))
  exact ⟨hu, hv, lt_of_le_of_ne hle hne, hmul.symm⟩

/-- For distinct primes `u < v`, `(u * v).minFac = u`. -/
lemma minFac_mul_of_prime_lt {u v : ℕ} (hu : u.Prime) (hv : v.Prime) (huv : u < v) :
    (u * v).minFac = u := by
  have huv1 : u * v ≠ 1 := by
    have := hu.two_le; have := hv.two_le; nlinarith
  have hmp : (u * v).minFac.Prime := Nat.minFac_prime huv1
  have hle : (u * v).minFac ≤ u := Nat.minFac_le_of_dvd hu.two_le (dvd_mul_right u v)
  have hdvd : (u * v).minFac ∣ u * v := Nat.minFac_dvd (u * v)
  rcases hmp.dvd_mul.mp hdvd with hdu | hdv
  · exact ((Nat.prime_dvd_prime_iff_eq hmp hu).mp hdu)
  · have heq := (Nat.prime_dvd_prime_iff_eq hmp hv).mp hdv
    omega

/-- Exact ordered-prime-pair switching fiber bijection for squarefree semiprime translates
`N - p = u * v` (`u < v` primes, `0 < p < N`), generalizing RED2 and Chen switching fiber
decompositions. -/
theorem squarefree_semiprime_fiber_card_eq (N : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (Q : ℕ → Prop) [DecidablePred Q] :
    ((Finset.range N).filter (fun p =>
        0 < p ∧ P p ∧ 1 < N - p ∧ ArithmeticFunction.cardFactors (N - p) = 2 ∧
        Squarefree (N - p) ∧ Q (N - p).minFac)).card =
      ∑ u ∈ (Finset.range N).filter (fun u => u.Prime ∧ Q u),
        ((Finset.range N).filter (fun v =>
          v.Prime ∧ u < v ∧ u * v < N ∧ P (N - u * v))).card := by
  let S := (Finset.range N).filter (fun p =>
    0 < p ∧ P p ∧ 1 < N - p ∧ ArithmeticFunction.cardFactors (N - p) = 2 ∧
    Squarefree (N - p) ∧ Q (N - p).minFac)
  let U := (Finset.range N).filter (fun u => u.Prime ∧ Q u)
  let V : ℕ → Finset ℕ := fun u =>
    (Finset.range N).filter (fun v => v.Prime ∧ u < v ∧ u * v < N ∧ P (N - u * v))
  change S.card = ∑ u ∈ U, (V u).card
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => ⟨(N - p).minFac, (N - p) / (N - p).minFac⟩) ?_ ?_ ?_
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hpN, hp0, hPp, h1, h2, hsq, hQ⟩ := hp
    obtain ⟨hu, hv, huv, hmul⟩ := squarefree_semiprime_eq_minFac_mul h2 hsq
    have hmN : N - p < N := by omega
    have huN : (N - p).minFac < N := lt_of_le_of_lt (Nat.minFac_le (by omega)) hmN
    have hvN : (N - p) / (N - p).minFac < N := lt_of_le_of_lt (Nat.div_le_self _ _) hmN
    have hprod_lt : (N - p).minFac * ((N - p) / (N - p).minFac) < N := by
      rw [← hmul]; exact hmN
    have hsub : N - (N - p).minFac * ((N - p) / (N - p).minFac) = p := by
      rw [← hmul]; omega
    simp only [Finset.mem_sigma, U, V, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨huN, hu, hQ⟩, ⟨hvN, hv, huv, hprod_lt, hsub.symm ▸ hPp⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [S, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
    obtain ⟨hp₁N, _, _, _, h2₁, hsq₁, _⟩ := hp₁
    obtain ⟨hp₂N, _, _, _, h2₂, hsq₂, _⟩ := hp₂
    obtain ⟨_, _, _, hmul₁⟩ := squarefree_semiprime_eq_minFac_mul h2₁ hsq₁
    obtain ⟨_, _, _, hmul₂⟩ := squarefree_semiprime_eq_minFac_mul h2₂ hsq₂
    have h1 : (N - p₁).minFac = (N - p₂).minFac := congrArg Sigma.fst heq
    have h2 : (N - p₁) / (N - p₁).minFac = (N - p₂) / (N - p₂).minFac := by
      simpa using congrArg Sigma.snd heq
    have hsub : N - p₁ = N - p₂ := by rw [hmul₁, hmul₂, h2, h1]
    omega
  · rintro ⟨u, v⟩ huv_mem
    simp only [Finset.mem_sigma, U, V, Finset.mem_filter, Finset.mem_range] at huv_mem
    obtain ⟨⟨_, hu, hQu⟩, ⟨_, hv, huv, huvN, hP⟩⟩ := huv_mem
    refine ⟨N - u * v, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_range]
      have h1uv : 1 < u * v := by
        have := hu.two_le; have := hv.two_le; nlinarith
      have hsub : N - (N - u * v) = u * v := by omega
      have hΩ : ArithmeticFunction.cardFactors (u * v) = 2 := by
        rw [ArithmeticFunction.cardFactors_mul hu.ne_zero hv.ne_zero,
            ArithmeticFunction.cardFactors_apply_prime hu,
            ArithmeticFunction.cardFactors_apply_prime hv]
      have hcop : Nat.Coprime u v := (Nat.coprime_primes hu hv).mpr (Nat.ne_of_lt huv)
      have hsq : Squarefree (u * v) := (Nat.squarefree_mul hcop).mpr ⟨hu.squarefree, hv.squarefree⟩
      have hmin : (u * v).minFac = u := minFac_mul_of_prime_lt hu hv huv
      refine ⟨by omega, by omega, hP, ?_, ?_, ?_, ?_⟩
      · rw [hsub]; exact h1uv
      · rw [hsub]; exact hΩ
      · rw [hsub]; exact hsq
      · rw [hsub, hmin]; exact hQu
    · have hsub : N - (N - u * v) = u * v := by omega
      have hmin : (u * v).minFac = u := minFac_mul_of_prime_lt hu hv huv
      have hdiv : u * v / u = v := Nat.mul_div_cancel_left v hu.pos
      simp [hsub, hmin, hdiv]

/-! ### Section 2: AP Divisibility Fiber Counting & Reciprocal-Square Tails -/

/-- Exact residue-class cardinality bound on any half-open interval `Finset.Ioc a b`:
at most `(b - a - 1) / d + 1` integers in `(a, b]` share a residue modulo `d > 0`. -/
theorem ap_divisibility_Ioc_card_le {a b d r : ℕ} (_hd : 0 < d) :
    ((Finset.Ioc a b).filter (fun p => p % d = r % d)).card ≤ (b - a - 1) / d + 1 := by
  by_cases hab : b ≤ a
  · have hempty : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty_of_le hab
    simp [hempty]
  · have hlt : a < b := Nat.lt_of_not_ge hab
    have hcard := Finset.card_le_card_of_injOn (fun p => (p - (a + 1)) / d)
      (s := (Finset.Ioc a b).filter (fun p => p % d = r % d))
      (t := Finset.range ((b - a - 1) / d + 1))
      (by
        intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hp
        simp only [Finset.mem_coe, Finset.mem_range]
        have hle : p - (a + 1) ≤ b - a - 1 := by omega
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hle))
      (by
        intro p₁ hp₁ p₂ hp₂ hdiv
        dsimp only at hdiv
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hp₁ hp₂
        have hmod : p₁ ≡ p₂ [MOD d] := hp₁.2.trans hp₂.2.symm
        have hmod_sub : (p₁ - (a + 1)) % d = (p₂ - (a + 1)) % d := by
          have h1 : (p₁ - (a + 1)) + (a + 1) = p₁ := by omega
          have h2 : (p₂ - (a + 1)) + (a + 1) = p₂ := by omega
          exact Nat.ModEq.add_right_cancel' (a + 1) (by rwa [h1, h2])
        have heq_sub : p₁ - (a + 1) = p₂ - (a + 1) := by
          rw [← Nat.div_add_mod (p₁ - (a + 1)) d, ← Nat.div_add_mod (p₂ - (a + 1)) d,
              hdiv, hmod_sub]
        omega)
    simpa [Finset.card_range] using hcard

/-- Central-window AP fiber counting bound used across RED2 and Chen's `1 + 2` sieve:
at most `N / (3 * d) + 1` integers `p` with `N < 3 * p < 2 * N` satisfy `p ≡ r [MOD d]`. -/
theorem central_window_ap_fiber_card_le {N d r : ℕ} (hd : 0 < d) :
    ((Finset.range N).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ p % d = r % d)).card ≤
      N / (3 * d) + 1 := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hsub :
        (Finset.range N).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ p % d = r % d) ⊆
        (Finset.Ioc (N / 3) ((2 * N - 1) / 3)).filter (fun p => p % d = r % d) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp ⊢
      exact ⟨⟨by omega, by omega⟩, hp.2.2.2⟩
    have h1 := Finset.card_le_card hsub
    have h2 := ap_divisibility_Ioc_card_le (a := N / 3) (b := (2 * N - 1) / 3) (r := r) hd
    have hwidth : (2 * N - 1) / 3 - N / 3 - 1 ≤ N / 3 := by omega
    have hdiv : ((2 * N - 1) / 3 - N / 3 - 1) / d ≤ N / (3 * d) := by
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right hwidth
    omega

/-- Elementary reciprocal-square telescoping upper bound:
for every `2 ≤ a` and `b : ℕ`, `∑_{q = a}^{b} 1 / q² ≤ 1 / (a - 1)`. -/
theorem inv_sq_sum_Icc_le_inv_pred {a b : ℕ} (ha : 2 ≤ a) :
    ∑ q ∈ Finset.Icc a b, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 / ((a : ℝ) - 1) := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    positivity
  · have hterm : ∀ q ∈ Finset.Icc a b,
        (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 / ((q : ℝ) - 1) - 1 / (q : ℝ) := by
      intro q hq
      have hqa : a ≤ q := (Finset.mem_Icc.mp hq).1
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_trans ha hqa)
      have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
      have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      rw [div_sub_div _ _ (ne_of_gt hqm1) (ne_of_gt hq0)]
      have hnum : (1 : ℝ) * (q : ℝ) - ((q : ℝ) - 1) * 1 = 1 := by ring
      rw [hnum]
      apply one_div_le_one_div_of_le (mul_pos hqm1 hq0)
      nlinarith
    have hsum_le : ∑ q ∈ Finset.Icc a b, (1 : ℝ) / ((q : ℝ) ^ 2) ≤
        ∑ q ∈ Finset.Icc a b, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) :=
      Finset.sum_le_sum hterm
    have htele : ∀ n : ℕ, a ≤ n →
        ∑ q ∈ Finset.Icc a n, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) =
          1 / ((a : ℝ) - 1) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
        push_cast
        ring
    have hba : a ≤ b := Nat.le_of_not_lt hab
    rw [htele b hba] at hsum_le
    have hb0 : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith

/-! ### Section 3: Smoothed Chebyshev `ψ₁` Difference Sandwich & 3-4-1 Nonnegativity -/

/-- First Cesàro-smoothed Chebyshev sum `ψ₁(x) = ∑_{0 < n ≤ ⌊x⌋} Λ(n) * (x - n)`. -/
noncomputable def smoothedPsi1 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x - (n : ℝ))

/-- Exact discrete difference sandwich bounding `Chebyshev.psi x` between backward and
forward first differences of `smoothedPsi1` for every `0 < h ≤ x`. -/
theorem psi1_diff_sandwich {x h : ℝ} (hh : 0 < h) (hhx : h ≤ x) :
    (smoothedPsi1 x - smoothedPsi1 (x - h)) / h ≤ Chebyshev.psi x ∧
    Chebyshev.psi x ≤ (smoothedPsi1 (x + h) - smoothedPsi1 x) / h := by
  have hx0 : 0 ≤ x := le_trans (le_of_lt hh) hhx
  have hxh0 : 0 ≤ x - h := sub_nonneg.mpr hhx
  have hpsi_eq : Chebyshev.psi x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n := by
    rw [Chebyshev.psi_eq_sum_Icc]
    have hIcc : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Ioc 0 ⌊x⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp
  constructor
  · rw [div_le_iff₀ hh]
    have hsub : Finset.Ioc 0 ⌊x - h⌋₊ ⊆ Finset.Ioc 0 ⌊x⌋₊ :=
      Finset.Ioc_subset_Ioc_right (Nat.floor_mono (by linarith))
    have hsplit : smoothedPsi1 x =
        (∑ n ∈ Finset.Ioc 0 ⌊x - h⌋₊, ArithmeticFunction.vonMangoldt n * (x - (n : ℝ))) +
        (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ \ Finset.Ioc 0 ⌊x - h⌋₊,
          ArithmeticFunction.vonMangoldt n * (x - (n : ℝ))) := by
      unfold smoothedPsi1
      exact (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
    rw [hsplit, smoothedPsi1]
    have hdiff1 :
        (∑ n ∈ Finset.Ioc 0 ⌊x - h⌋₊, ArithmeticFunction.vonMangoldt n * (x - (n : ℝ))) -
        (∑ n ∈ Finset.Ioc 0 ⌊x - h⌋₊, ArithmeticFunction.vonMangoldt n * ((x - h) - (n : ℝ))) =
        ∑ n ∈ Finset.Ioc 0 ⌊x - h⌋₊, ArithmeticFunction.vonMangoldt n * h := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_; ring
    have hdiff2 :
        ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ \ Finset.Ioc 0 ⌊x - h⌋₊,
          ArithmeticFunction.vonMangoldt n * (x - (n : ℝ)) ≤
        ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ \ Finset.Ioc 0 ⌊x - h⌋₊,
          ArithmeticFunction.vonMangoldt n * h := by
      refine Finset.sum_le_sum fun n hn => ?_
      simp only [Finset.mem_sdiff, Finset.mem_Ioc] at hn
      have hn_gt : ⌊x - h⌋₊ < n := by omega
      have hxh_lt : x - h < (n : ℝ) := (Nat.floor_lt hxh0).mp hn_gt
      exact mul_le_mul_of_nonneg_left (by linarith) ArithmeticFunction.vonMangoldt_nonneg
    have htot :
        (∑ n ∈ Finset.Ioc 0 ⌊x - h⌋₊, ArithmeticFunction.vonMangoldt n * h) +
        (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ \ Finset.Ioc 0 ⌊x - h⌋₊,
          ArithmeticFunction.vonMangoldt n * h) = Chebyshev.psi x * h := by
      rw [add_comm, Finset.sum_sdiff hsub, ← Finset.sum_mul, hpsi_eq]
    linarith
  · rw [le_div_iff₀ hh]
    have hsub : Finset.Ioc 0 ⌊x⌋₊ ⊆ Finset.Ioc 0 ⌊x + h⌋₊ :=
      Finset.Ioc_subset_Ioc_right (Nat.floor_mono (by linarith))
    have hsplit : smoothedPsi1 (x + h) =
        (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * ((x + h) - (n : ℝ))) +
        (∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊ \ Finset.Ioc 0 ⌊x⌋₊,
          ArithmeticFunction.vonMangoldt n * ((x + h) - (n : ℝ))) := by
      unfold smoothedPsi1
      exact (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
    rw [hsplit, smoothedPsi1]
    have hdiff1 :
        (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * ((x + h) - (n : ℝ))) -
        (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x - (n : ℝ))) =
        Chebyshev.psi x * h := by
      rw [← Finset.sum_sub_distrib, hpsi_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_; ring
    have htail_nonneg :
        0 ≤ ∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊ \ Finset.Ioc 0 ⌊x⌋₊,
          ArithmeticFunction.vonMangoldt n * ((x + h) - (n : ℝ)) := by
      refine Finset.sum_nonneg fun n hn => ?_
      simp only [Finset.mem_sdiff, Finset.mem_Ioc] at hn
      have hn_le : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith)).mp hn.1.2
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith)
    linarith

/-- Classical de la Vallée Poussin 3-4-1 trigonometric identity. -/
theorem trig_341_identity (θ : ℝ) :
    3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 := by
  rw [Real.cos_two_mul]
  ring

/-- Nonnegativity of `3 + 4 cos θ + cos(2θ)` for all `θ : ℝ`. -/
theorem trig_341_nonneg (θ : ℝ) : 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  rw [trig_341_identity]
  positivity

/-- Finite Dirichlet-polynomial 3-4-1 nonnegativity engine for `vonMangoldt`. -/
theorem vonMangoldt_341_finite_sum_nonneg (S : Finset ℕ) (σ t : ℝ) :
    0 ≤ ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * ((n : ℝ) ^ (-σ)) *
      (3 + 4 * Real.cos (t * Real.log (n : ℝ)) + Real.cos (2 * t * Real.log (n : ℝ))) := by
  refine Finset.sum_nonneg fun n _ => ?_
  have h1 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have h2 : 0 ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h3 : 0 ≤ 3 + 4 * Real.cos (t * Real.log (n : ℝ)) +
      Real.cos (2 * t * Real.log (n : ℝ)) := by
    have heq : 2 * t * Real.log (n : ℝ) = 2 * (t * Real.log (n : ℝ)) := by ring
    rw [heq]
    exact trig_341_nonneg _
  exact mul_nonneg (mul_nonneg h1 h2) h3

/-! ### Section 4: Local-Spacing Weighted Diagonal Bound (Constant 4) for Hilbert Energy -/

/-- Right-side telescoping bound for strictly increasing locally-spaced points:
`∑_{r > s} δ_r / (x_r - x_s)² ≤ 2 / δ_s`. -/
theorem local_spacing_right_inv_sq_sum_le {R : ℕ} {x δ : Fin R → ℝ}
    (hx : StrictMono x) (hδ : ∀ r, 0 < δ r)
    (hsep : ∀ r s, r ≠ s → δ r ≤ |x r - x s|) (s : Fin R) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin R => s < r), δ r / (x r - x s) ^ 2 ≤ 2 / δ s := by
  by_cases hlast : s.1 + 1 < R
  · let r1 : Fin R := ⟨s.1 + 1, hlast⟩
    have hsplit :
        Finset.univ.filter (fun r : Fin R => s < r) =
          insert r1 (Finset.univ.filter (fun r : Fin R => r1 < r)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                 Fin.lt_def, Fin.ext_iff, r1]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hsr1 : s < r1 := by simp [Fin.lt_def, r1]
    have hdx1_pos : 0 < x r1 - x s := sub_pos.mpr (hx hsr1)
    have hδs_le : δ s ≤ x r1 - x s := by
      have h := hsep s r1 (ne_of_lt hsr1)
      rw [abs_sub_comm, abs_of_pos hdx1_pos] at h
      exact h
    have hδ1_le : δ r1 ≤ x r1 - x s := by
      have h := hsep r1 s (ne_of_gt hsr1)
      rw [abs_of_pos hdx1_pos] at h
      exact h
    have hfirst : δ r1 / (x r1 - x s) ^ 2 ≤ 1 / δ s := by
      calc
        δ r1 / (x r1 - x s) ^ 2 ≤ (x r1 - x s) / (x r1 - x s) ^ 2 :=
          div_le_div_of_nonneg_right hδ1_le (sq_nonneg _)
        _ = 1 / (x r1 - x s) := by field_simp
        _ ≤ 1 / δ s := one_div_le_one_div_of_le (hδ s) hδs_le
    -- Telescoping bound on the tail `r > r1` via index sum over `Ico (s.1 + 2) R`.
    have htail_eq :
        ∑ r ∈ Finset.univ.filter (fun r : Fin R => r1 < r), δ r / (x r - x s) ^ 2 =
        ∑ k ∈ Finset.Ico (s.1 + 2) R,
          if hk : k < R then δ ⟨k, hk⟩ / (x ⟨k, hk⟩ - x s) ^ 2 else 0 := by
      refine Finset.sum_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, r1] at hr
        simp only [Finset.mem_Ico]
        exact ⟨by omega, r.2⟩
      · intro a _ b _ hab; exact Fin.ext hab
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        refine ⟨⟨k, hk.2⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, r1]
        omega
      · intro r _; simp [r.2]
    have htail_le :
        ∀ m : ℕ, s.1 + 1 ≤ m → ∀ hmR : m < R,
          ∑ k ∈ Finset.Ico (s.1 + 2) (m + 1),
            (if hk : k < R then δ ⟨k, hk⟩ / (x ⟨k, hk⟩ - x s) ^ 2 else 0) ≤
          1 / (x r1 - x s) - 1 / (x ⟨m, hmR⟩ - x s) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        intro hmR
        have hempty : Finset.Ico (s.1 + 2) (s.1 + 1 + 1) = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hempty, Finset.sum_empty]
        simp [r1]
      | succ k hk ih =>
        intro hmR
        have hkR : k < R := by omega
        have hIco : Finset.Ico (s.1 + 2) (k + 1 + 1) =
            insert (k + 1) (Finset.Ico (s.1 + 2) (k + 1)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
        rw [dite_eq_left_of_eq_true (eq_true hmR)]
        let rk : Fin R := ⟨k, hkR⟩
        let rk1 : Fin R := ⟨k + 1, hmR⟩
        have hsrk : s < rk := by simp [Fin.lt_def, rk]; omega
        have hrkrk1 : rk < rk1 := by simp [Fin.lt_def, rk, rk1]
        have hdxk_pos : 0 < x rk - x s := sub_pos.mpr (hx hsrk)
        have hdxk1_pos : 0 < x rk1 - x s := sub_pos.mpr (hx (lt_trans hsrk hrkrk1))
        have hstep_pos : 0 < x rk1 - x rk := sub_pos.mpr (hx hrkrk1)
        have hδk1_le : δ rk1 ≤ x rk1 - x rk := by
          have h := hsep rk1 rk (ne_of_gt hrkrk1)
          rw [abs_of_pos hstep_pos] at h
          exact h
        have hstep_bound :
            δ rk1 / (x rk1 - x s) ^ 2 ≤ 1 / (x rk - x s) - 1 / (x rk1 - x s) := by
          calc
            δ rk1 / (x rk1 - x s) ^ 2
                ≤ (x rk1 - x rk) / (x rk1 - x s) ^ 2 :=
                  div_le_div_of_nonneg_right hδk1_le (sq_nonneg _)
            _ ≤ (x rk1 - x rk) / ((x rk - x s) * (x rk1 - x s)) := by
                  apply div_le_div_of_nonneg_left (le_of_lt hstep_pos) (mul_pos hdxk_pos hdxk1_pos)
                  have hlt : x rk - x s < x rk1 - x s := by linarith
                  nlinarith
            _ = 1 / (x rk - x s) - 1 / (x rk1 - x s) := by
                  field_simp
                  ring
        have hih := ih hkR
        linarith
    have htail :
        ∑ r ∈ Finset.univ.filter (fun r : Fin R => r1 < r), δ r / (x r - x s) ^ 2 ≤ 1 / δ s := by
      rw [htail_eq]
      have hR1 : R - 1 + 1 = R := by omega
      have hbound := htail_le (R - 1) (by omega) (by omega)
      rw [hR1] at hbound
      have hlast_pos : 0 < x ⟨R - 1, by omega⟩ - x s :=
        sub_pos.mpr (hx (by simp [Fin.lt_def]; omega))
      have hinv_last : 0 < 1 / (x ⟨R - 1, by omega⟩ - x s) := one_div_pos.mpr hlast_pos
      have hinv1 : 1 / (x r1 - x s) ≤ 1 / δ s := one_div_le_one_div_of_le (hδ s) hδs_le
      linarith
    have h2 : 1 / δ s + 1 / δ s = 2 / δ s := by ring
    linarith
  · have hempty : Finset.univ.filter (fun r : Fin R => s < r) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
                 Fin.lt_def]
      omega
    rw [hempty, Finset.sum_empty]
    have := hδ s
    positivity

/-- Left-side telescoping bound for strictly increasing locally-spaced points:
`∑_{r < s} δ_r / (x_r - x_s)² ≤ 2 / δ_s`, deduced from the right-side bound by reversal. -/
theorem local_spacing_left_inv_sq_sum_le {R : ℕ} {x δ : Fin R → ℝ}
    (hx : StrictMono x) (hδ : ∀ r, 0 < δ r)
    (hsep : ∀ r s, r ≠ s → δ r ≤ |x r - x s|) (s : Fin R) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin R => r < s), δ r / (x r - x s) ^ 2 ≤ 2 / δ s := by
  let x' : Fin R → ℝ := fun i => -x i.rev
  let δ' : Fin R → ℝ := fun i => δ i.rev
  have hx' : StrictMono x' := by
    intro a b hab
    simp only [x', neg_lt_neg_iff]
    exact hx (Fin.rev_lt_rev.mpr hab)
  have hδ' : ∀ r, 0 < δ' r := fun r => hδ r.rev
  have hsep' : ∀ r t, r ≠ t → δ' r ≤ |x' r - x' t| := by
    intro r t hrt
    have hrev : r.rev ≠ t.rev := fun h => hrt (Fin.rev_injective h)
    have h := hsep r.rev t.rev hrev
    have habs : |x' r - x' t| = |x r.rev - x t.rev| := by
      simp only [x']
      rw [show -x r.rev - -x t.rev = -(x r.rev - x t.rev) by ring, abs_neg]
    simpa [δ', habs] using h
  have hright := local_spacing_right_inv_sq_sum_le hx' hδ' hsep' s.rev
  have heq :
      ∑ r ∈ Finset.univ.filter (fun r : Fin R => r < s), δ r / (x r - x s) ^ 2 =
      ∑ r ∈ Finset.univ.filter (fun r : Fin R => s.rev < r), δ' r / (x' r - x' s.rev) ^ 2 := by
    refine Finset.sum_bij (fun r _ => r.rev) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact Fin.rev_lt_rev.mpr hr
    · intro a _ b _ hab; exact Fin.rev_injective hab
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨r.rev, ?_, Fin.rev_rev r⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using Fin.rev_lt_rev.mpr hr
    · intro r _
      simp only [x', δ', Fin.rev_rev]
      congr 1
      ring
  rw [heq]
  simpa [δ', Fin.rev_rev] using hright

/-- Full weighted diagonal bound for strictly increasing locally-spaced points:
`∑_r δ_r * (1 / (x_r - x_s))² ≤ 4 / δ_s` (the diagonal term `r = s` vanishes since `1 / 0 = 0`). -/
theorem local_spacing_weighted_diagonal_inv_sq_le_four {R : ℕ} {x δ : Fin R → ℝ}
    (hx : StrictMono x) (hδ : ∀ r, 0 < δ r)
    (hsep : ∀ r s, r ≠ s → δ r ≤ |x r - x s|) (s : Fin R) :
    ∑ r : Fin R, δ r * (1 / (x r - x s)) ^ 2 ≤ 4 / δ s := by
  have hdisj1 : Disjoint (Finset.univ.filter (fun r : Fin R => r < s))
      (Finset.univ.filter (fun r : Fin R => s < r)) := by
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2; exact lt_asymm h1 h2
  have hdisj2 : Disjoint ({s} : Finset (Fin R))
      (Finset.univ.filter (fun r : Fin R => r < s) ∪
       Finset.univ.filter (fun r : Fin R => s < r)) := by
    rw [Finset.disjoint_singleton_left]
    simp
  have huniv :
      (Finset.univ : Finset (Fin R)) =
        {s} ∪ (Finset.univ.filter (fun r : Fin R => r < s) ∪
               Finset.univ.filter (fun r : Fin R => s < r)) := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
               true_and, true_iff]
    rcases lt_trichotomy r s with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · exact Or.inl heq
    · exact Or.inr (Or.inr hgt)
  conv_lhs => rw [huniv]
  rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hdiag : δ s * (1 / (x s - x s)) ^ 2 = 0 := by simp
  rw [hdiag, zero_add]
  have hrew : ∀ r : Fin R, δ r * (1 / (x r - x s)) ^ 2 = δ r / (x r - x s) ^ 2 := fun r => by
    rw [one_div, inv_pow, div_eq_mul_inv]
  simp_rw [hrew]
  have hL := local_spacing_left_inv_sq_sum_le hx hδ hsep s
  have hR := local_spacing_right_inv_sq_sum_le hx hδ hsep s
  have h4 : 2 / δ s + 2 / δ s = 4 / δ s := by ring
  linarith

/-- Quadratic weighted diagonal bound (explicit constant 4) for the local-spacing
Montgomery–Vaughan Hilbert inequality decomposition. -/
theorem local_spacing_weighted_diagonal_quadratic_bound4 {R : ℕ} {x δ a b : Fin R → ℝ}
    (hx : StrictMono x) (hδ : ∀ r, 0 < δ r)
    (hsep : ∀ r s, r ≠ s → δ r ≤ |x r - x s|) :
    ∑ s : Fin R, (a s ^ 2 + b s ^ 2) * (∑ r : Fin R, δ r * (1 / (x r - x s)) ^ 2) ≤
      4 * ∑ s : Fin R, (a s ^ 2 + b s ^ 2) / δ s := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have hcoef : 0 ≤ a s ^ 2 + b s ^ 2 := by positivity
  have hdiag := local_spacing_weighted_diagonal_inv_sq_le_four hx hδ hsep s
  calc
    (a s ^ 2 + b s ^ 2) * (∑ r : Fin R, δ r * (1 / (x r - x s)) ^ 2)
        ≤ (a s ^ 2 + b s ^ 2) * (4 / δ s) := mul_le_mul_of_nonneg_left hdiag hcoef
    _ = 4 * ((a s ^ 2 + b s ^ 2) / δ s) := by ring

/-! ### Section 5: Primorial Sieve-Free Translate Counting Identity -/

/-- If every prime `q ≤ z` divides `N`, then for any prime `p` with `z < p < N`,
no prime `q ≤ z` divides `N - p`. -/
theorem primorial_sievefree_translate_no_small_prime {N z p : ℕ}
    (hdiv : ∀ q, q.Prime → q ≤ z → q ∣ N)
    (hp : p.Prime) (hzp : z < p) (hpN : p < N) :
    ∀ q, q.Prime → q ≤ z → ¬ q ∣ (N - p) := by
  intro q hq hqz hqdvd
  have hqN : q ∣ N := hdiv q hq hqz
  have hqp : q ∣ p := by
    have hadd : (N - p) + p = N := by omega
    exact (Nat.dvd_add_right hqdvd).mp (hadd.symm ▸ hqN)
  have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
  omega

/-- Exact primorial sieve-free counting identity: when every prime `q ≤ z` divides `N`,
filtering primes `p ∈ (z, N)` by the condition that `N - p` has no prime divisor `≤ z` is a no-op. -/
theorem primorial_sievefree_count_eq {N z : ℕ}
    (hdiv : ∀ q, q.Prime → q ≤ z → q ∣ N) :
    ((Finset.range N).filter (fun p =>
        p.Prime ∧ z < p ∧ ∀ q ∈ Finset.Icc 1 z, q.Prime → ¬ q ∣ (N - p))).card =
      ((Finset.range N).filter (fun p => p.Prime ∧ z < p)).card := by
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hpN, hp, hzp, _⟩; exact ⟨hpN, hp, hzp⟩
  · rintro ⟨hpN, hp, hzp⟩
    refine ⟨hpN, hp, hzp, fun q hqz hq => ?_⟩
    exact primorial_sievefree_translate_no_small_prime hdiv hp hzp hpN q hq hqz.2

end GoldbachCircleToolkit.Red2Tools
