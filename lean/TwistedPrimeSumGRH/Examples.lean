import TwistedPrimeSumGRH.TwistedPrimeSumGRH

/-!
Usage examples. GRH is a hypothesis here so that this file needs no GRH package.
With the pinned GRH package, replace `hGRH` by `LFunction_ne_zero_of_half_lt_re`.
-/

open TwistedGRH

/-- Explicit sharp twisted sum for a nonprincipal character of modulus at most `N`. -/
example (hGRH : GRHH) (N : ℕ) (η : ℝ) (h16 : 16 ≤ N) (hη : |η| ≤ 1) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hqN : q ≤ N) :
    ‖∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        exo (n * η)‖ ≤ (825000 + 4) * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) :=
  sharp_twisted_bound_explicit hGRH N η h16 hη q χ hχ hqN

/-- Explicit rational-shift bound near `a/q`. -/
example (hGRH : GRHH) {N q : ℕ} (a : ℤ) (β : ℝ) (h16 : 16 ≤ N) (hq : 0 < q) (hqN : q ^ 2 ≤ N)
    (ha : a.natAbs.Coprime q) (hβ : |β - a / q| ≤ 1 / (q * Real.sqrt N)) :
    ‖∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * TwistedGRHResidue.ex (n * β)‖ ≤
      (4 * 825000 + 10) * Real.log N ^ 2 *
        ((N : ℝ) / Real.sqrt (max (q : ℝ) (q * N * |β - a / q|))) :=
  main_bound_explicit hGRH a β h16 hq hqN ha hβ

/-- Residue classes `n ≡ a (mod q)`, centred at `1/φ(q)` times the coprime sum. -/
example (hGRH : GRHH) := residue_twisted_bound_explicit hGRH

/-- Major arcs: the sum near `a/q` against the main term `μ(q)/φ(q) · Wm N √N η`. -/
example (hGRH : GRHH) := major_arc_explicit hGRH

/-- Every real `β`: Dirichlet approximation picks `q² ≤ N` and the explicit GRH bound follows. -/
example (hGRH : GRHH) := all_beta_bound_explicit hGRH

/-- Exponential weight `e^{-n/X}`, uniform in the truncation `M`. -/
example (hGRH : GRHH) := exp_twisted_bound_explicit hGRH

/-- The `N^ε` bound near a rational `a/q` with `q² ≤ N`, for all `n` and for primes only. -/
example (hGRH : GRHH) (ε : ℝ) (hε : 0 < ε) := eps_bound hGRH ε hε

/-- The desk statements use `Complex.exp (2 π i n β)`; it is `exo (n * β)`. -/
example (n : ℕ) (β : ℝ) :
    Complex.exp (↑((2 : ℝ) * Real.pi * ↑n * β) * Complex.I) = exo (n * β) := by
  rw [exo_eq_ex]; exact TwistedGRHResidue.exp_eq_ex n β

/-- The explicit weight: `|S k| ≤ 50000` for the first three derivatives of the step. -/
example : ∀ k ≤ 3, ∀ x, |S k x| ≤ 50000 := S_bound

/-- `Kexp ≤ 825000`. -/
example : Kexp ≤ 825000 := Kexp_le

#print axioms TwistedGRH.twisted_prim_explicit
#print axioms TwistedGRH.sharp_twisted_bound_explicit
#print axioms TwistedGRH.residue_twisted_bound_explicit
#print axioms TwistedGRH.major_arc_explicit
#print axioms TwistedGRH.main_bound_explicit
#print axioms TwistedGRH.all_beta_bound_explicit
#print axioms TwistedGRH.exp_twisted_bound_explicit
#print axioms TwistedGRH.eps_bound
