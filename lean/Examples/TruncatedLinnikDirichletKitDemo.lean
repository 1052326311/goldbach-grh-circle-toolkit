import Mathlib
import GoldbachCircleToolkit.TruncatedLinnikDirichletKit

/-!
# TruncatedLinnikDirichletKitDemo

Minimal runnable smoke examples demonstrating the general pure-Mathlib
identities in `GoldbachCircleToolkit.TruncatedLinnikDirichletKit`.
-/

namespace GoldbachCircleToolkit.TruncatedLinnikDirichletDemo

open scoped ArithmeticFunction
open GoldbachCircleToolkit.TruncatedLinnikDirichlet

theorem demo_dirichletLogDeriv_mul (f g : ArithmeticFunction ℝ) :
    dirichletLogDeriv (f * g) = dirichletLogDeriv f * g + f * dirichletLogDeriv g :=
  dirichletLogDeriv_mul f g

theorem demo_coprimeFilter_vonMangoldt (W n : ℕ) :
    (dirichletLogDeriv (coprimeFilter W) * coprimeFilterInv W) n =
      coprimeFilter W n * Λ n :=
  dirichletLogDeriv_coprimeFilter_mul_inv W n

theorem demo_truncated_linnik_conv {A : ArithmeticFunction ℝ} {m : ℕ}
    (hA : ∀ d < m, A d = 0) (K n : ℕ) (hn : n < m ^ (K + 1)) :
    ((1 + A) * linnikTrunc A K) n = dirichletLogDeriv (1 + A) n :=
  truncated_linnik_conv_identity hA K n hn

theorem demo_truncated_sieve_splitting
    {W B : ℕ} {S S_inv Q : ArithmeticFunction ℝ}
    (hfactor : coprimeFilter W = S * (1 + Q))
    (hSinv : S * S_inv = 1)
    (hQ : ∀ d ≤ B, Q d = 0)
    {n : ℕ} (hn : n < (B + 1) ^ 2) :
    coprimeFilter W n * Λ n =
      (dirichletLogDeriv S * S_inv + dirichletLogDeriv Q) n :=
  truncated_sieve_splitting_identity hfactor hSinv hQ hn

theorem demo_avgLogConductorPrimePower {p : ℕ} (hp : p.Prime) (m : ℕ) :
    avgLogConductorPrimePower p m =
      ((m : ℝ) - (1 - ((p : ℝ) ^ m)⁻¹) / ((p : ℝ) - 1)) * Real.log (p : ℝ) :=
  avgLogConductorPrimePower_eq hp m

end GoldbachCircleToolkit.TruncatedLinnikDirichletDemo
