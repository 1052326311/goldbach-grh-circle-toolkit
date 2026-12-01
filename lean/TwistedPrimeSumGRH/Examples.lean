import TwistedPrimeSumGRH.TwistedPrimeSumGRH

/-!
Usage examples. GRH is a hypothesis here so that this file needs no GRH package.
With the pinned GRH package, replace `hGRH` by `LFunction_ne_zero_of_half_lt_re`.
-/

open TwistedGRH

/-- Sharp twisted sum for a nonprincipal character of modulus at most `N`. -/
example (hGRH : GRHH) : ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (η : ℝ), 16 ≤ N → |η| ≤ 1 →
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → q ≤ N →
    ‖∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        exo (n * η)‖ ≤ K * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) :=
  sharp_twisted_bound hGRH

/-- Instantiating the constant at a concrete length and modulus. -/
example (hGRH : GRHH) (χ : DirichletCharacter ℂ 7) (hχ : χ ≠ 1) (η : ℝ) (hη : |η| ≤ 1) :
    ∃ K : ℝ, 0 < K ∧
      ‖∑ n ∈ Finset.range 1000000, χ (n : ZMod 7) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          exo (n * η)‖ ≤
        K * Real.log ((1000000 : ℕ) : ℝ) ^ 2 *
          (Real.sqrt ((1000000 : ℕ) : ℝ) + Real.sqrt |η| * ((1000000 : ℕ) : ℝ)) := by
  obtain ⟨K, hK, h⟩ := sharp_twisted_bound hGRH
  exact ⟨K, hK, h 1000000 η (by norm_num) hη 7 χ hχ (by norm_num)⟩

/-- Residue classes `n ≡ a (mod q)`, centred at `1/φ(q)` times the coprime sum. -/
example (hGRH : GRHH) := residue_twisted_bound hGRH

/-- The `N^ε` bound near a rational `a/q` with `q² ≤ N`, for all `n` and for primes only. -/
example (hGRH : GRHH) (ε : ℝ) (hε : 0 < ε) := eps_bound hGRH ε hε

/-- The desk statements use `Complex.exp (2 π i n β)`; it is `exo (n * β)`. -/
example (n : ℕ) (β : ℝ) :
    Complex.exp (↑((2 : ℝ) * Real.pi * ↑n * β) * Complex.I) = exo (n * β) := by
  rw [exo_eq_ex]; exact TwistedGRHResidue.exp_eq_ex n β

/-- Main term for the trivial character: `‖Wm‖ ≤ min (2N) (1/|η|)`. -/
example {N H η : ℝ} (hH : 0 < H) (hN : 3 / 2 ≤ N) : ‖Wm N H η‖ ≤ 2 * N := norm_Wm_le hH hN

/-- Major arcs: the sum near `a/q` against the main term `μ(q)/φ(q) · Wm N √N η`. -/
example (hGRH : GRHH) := major_arc hGRH

/-- Every real `β`: Dirichlet approximation picks `q² ≤ N` and the pointwise GRH bound follows. -/
example (hGRH : GRHH) := all_beta_bound hGRH

/-- Exponential weight `e^{-n/X}`, uniform in the truncation `M`. -/
example (hGRH : GRHH) := exp_twisted_bound hGRH

#print axioms TwistedGRH.major_arc
#print axioms TwistedGRH.major_arc_smooth
#print axioms TwistedGRH.all_beta_bound
#print axioms TwistedGRH.exp_twisted_bound
#print axioms TwistedGRH.sharp_twisted_bound
#print axioms TwistedGRH.residue_twisted_bound
#print axioms TwistedGRH.eps_bound
#print axioms TwistedGRH.main_bound
