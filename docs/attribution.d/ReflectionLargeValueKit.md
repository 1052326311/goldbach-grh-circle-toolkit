# Attribution: ReflectionLargeValueKit

- Author: [hongwei-2026](https://github.com/hongwei-2026).
- License: Apache-2.0, as in the repository LICENSE.
- Newly written elementary proofs using Mathlib's finite-set bijections,
  finite-sum inequalities and conjugation of complex exponentials. No external
  proof source was copied. Reflection of a real-weight Fourier sum is a standard identity.
- Relationship to existing results:
  - `weightedExpSum_reflect` generalizes
    `GoldbachCircleToolkit.realWeightedFourierSum_reflect` in
    [CenteredBilinearReflectionKit](../../lean/GoldbachCircleToolkit/CenteredBilinearReflectionKit.lean),
    contributed by ntzhouhao-code in
    [PR 141](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/141).
    That theorem uses `Finset.range (n + 1)`; this version allows any `Finset ℕ`.
    Its phase calculation is the same standard identity as
    `GoldbachCircleToolkit.arcReflectPhase_reflect`. The generalization is independently proved.
  - `upper_card_energy` combines the pairing identity with the `k = 2`
    second-moment/Markov argument of
    `GoldbachCircleToolkit.LargeValuesRankinSieve.card_large_le_div_moment` in
    [LargeValuesRankinSieveKit](../../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean).
    The present division-free form uses a strict level set, allows `V = 0`, and
    requires no sign restriction on `F` outside that level set.
  - The new mathematical interface is the exact pairing count
    `card_large_eq_two_mul_upper`; Fourier reflection and the moment inequality
    are existing tools combined with that interface, not new analytic estimates.
- Scope: for an odd modulus and a reflection-invariant large-value set in
  `0 < a < p`, its cardinality is exactly twice that of the strict upper half.
  A nonempty set therefore has at least two elements. The upper-half second-moment
  bound retains the resulting factor two. The exponential-sum specialization
  proves the required symmetry for arbitrary finite supports and real weights.
- The [example](../../lean/Examples/ReflectionLargeValueKitDemo.lean) specializes
  to von Mangoldt weights, a prime modulus other than two, and threshold `N^(3/4)`.
  A concrete modulus-five example also computes the reflected large-value set's
  cardinality as two and its upper half's cardinality as one.
- Mathematical limitation: this is an auxiliary combinatorial step. It supplies
  a constant factor, no new analytic cancellation or power saving. It does not
  bound the total moment, solve a sparse-denominator large-value estimate, or prove
  any unproved Goldbach statement. Existing generic moment tools can be used after
  this symmetry step when a separate moment estimate is available.
- [Module](../../lean/GoldbachCircleToolkit/ReflectionLargeValueKit.lean).
- Generated using GPT-6 through Codex; exact model and app versions unknown.
  Formal checks use Lean 4.36.0 and the locked Mathlib revision
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
