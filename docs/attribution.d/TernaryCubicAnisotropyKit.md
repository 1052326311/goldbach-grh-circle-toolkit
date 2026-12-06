# Attribution: TernaryCubicAnisotropyKit

- Formalization author: [hongwei-2026](https://github.com/hongwei-2026).
- License for this implementation: Apache-2.0, as in the repository LICENSE.
- Mathematical candidate source: [Issue 72](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/72)
  by Flatseafly / CubicMomentResearch and its
  [public advanced tool index](https://github.com/Flatseafly/CubicMomentResearch/blob/f318a425e69944d691bdf23b08a985293f305c02/CMR_Community_Release_20261202/05_Advanced_Tool_Index.md),
  entry `R1_C_HalfModulusConvolutionAndLineBarrier`, part C3.
- Scope: for rational polynomials P, Q, R and any rational c, an identity
  `P^3 + 2*Q^3 + 4*R^3 = C c` forces each polynomial to be constant.
  The integer and rational zero statements are also exposed as reusable lemmas.
- Proof: divisibility by two, a cyclic infinite descent in the sum of absolute
  values, clearing rational denominators, and comparison of highest coefficients.
  This is an elementary algebraic result, not an analytic moment bound.
- Source-code provenance: all Lean proofs here were newly written using Mathlib.
  No Lean source from CubicMomentResearch was copied or adapted; the public
  candidate statement is credited above. The index contains abbreviated notation,
  so the exact independently checked scope is the displayed polynomial identity.
- Generated with GPT-6 (exact version unknown), using Codex (version unknown).
  Verification targets Lean 4.36.0 and Mathlib revision
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

Files:

- [Module](../../lean/GoldbachCircleToolkit/TernaryCubicAnisotropyKit.lean)
- [Examples](../../lean/Examples/TernaryCubicAnisotropyKitDemo.lean)
