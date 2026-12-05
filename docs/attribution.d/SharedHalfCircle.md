# Shared half-circle refinement

Prepared by ZanyDReam with OpenAI Codex (GPT-6 family). Apache-2.0. The finite Lean proofs use Mathlib. This combines half-circle collision counts, nonnegative weighted averaging and a signed upper bound for a diagonal sum. Character orthogonality, the cyclic-image argument and averaging are standard ingredients. The contribution is their quantitative assembly and the Lean interfaces. No literature priority is claimed.

- Model: OpenAI GPT-6.2-sol
- Harness: OpenAI Codex
- Review scope: machine compilation, axiom auditing, and Lean kernel replay cover the finite code and examples. An independent human line-by-line review has not been recorded.

## How to use this tool

Suppose each row has finitely many distinct characters and an existing partition of the characters. Attach nonnegative mass to each ordered pair of different characters in the same cell. The rows may have different groups and weights. Choose one common group element and one common half-circle cut, then split each old cell by the two half-circles containing the character values at that element. Some choice leaves at most `5/9` of the total pair mass in common cells.

Call `FiniteGroupCut.exists_character_cut` when the characters are all evaluated on one finite group. For row-specific groups, give `FiniteGroupCut.exists_pulledBack_character_cut` the surjective projections from the common evaluation group. For modular phase homomorphisms, call `FiniteGroupCut.exists_modular_cut`. For a different finite choice law, `exists_shared_cut` takes the pairwise survival bounds as hypotheses. The [demo](../../lean/Examples/SharedHalfCircleDemo.lean) verifies sharpness on the order-three grid and invokes the character theorem for two rows with independent weights and relative orders two and three. See the [implementation](../../lean/GoldbachCircleToolkit/SharedHalfCircle.lean).

## Choosing a common law

Let the character groups be finite abelian groups \(G_r\) reached by surjective homomorphisms from a common finite abelian group \(G\). One can always choose their direct product. For unit groups of several integer moduli, the units modulo their least common multiple give another choice.

Take a uniform \(b\in G\), evaluate each character at its row image, and use an independent uniform cut \(k/(2N)\), with \(N>0\) and the exponent of \(G\) dividing \(2N\). One choice is \(N=|G|\). Label a character by whether its argument after subtracting the cut belongs to the half-open interval \([0,1/2)\) modulo 1. The Lean definition `characterPhase` uses the bijection between `ZMod (2 * N)` and the corresponding roots of unity. The lemma `toCircle_characterPhase_sub` verifies that subtraction of the cut gives the actual rotation on the circle.

For two distinct characters the ratio has an image of size \(d\ge2\). The Lean proof of `pair_collision_density` identifies the image phases as the mesh points \(j/d\) and uses the equal size of the fibers of the homomorphism onto that image. For each relative phase \(j/d\), exactly a fraction \(2\min(j,d-j)/d\) of the common grid cuts separate the phases. Averaging gives collision probability \(1/2\) for even \(d\) and \(1/2+1/(2d^2)\) for odd \(d\). The weighted choice theorem applies the bound to all pairs at once.

For complex lists \(x_i,y_i\) in one cell, use the pair mass \(|x_i||y_j|+\operatorname{Re}(x_i y_j)\). The lemma `SignedBucketBound.gap_eq_sum_offDiagonal` identifies the sum over ordered off-diagonal pairs with the surplus of the signed upper bound

\[
\operatorname{Re}\left((\sum_i x_i)(\sum_j y_j)\right)
 + \sum_{i\ne j}|x_i||y_j|
\]

over \(\operatorname{Re}\sum_i x_i y_i\). Refinement deletes exactly the separated pairs. Iterating gives a factor \((5/9)^k\) on that surplus after \(k\) choices. The diagonal value itself requires separate control.
