# Mahler barrier for cubic fibers

Fix `M = k ^ 4` and `w = k ^ 12`.  For every integer `t` with `1 <= t` and `4 t <= k` the triple

```
9 t^4,   k^4 - 9 k t^3,   3 k^3 t - 9 t^4
```

consists of positive integers at most `M` whose cubes sum to `w`, and the linear sums
`k^4 + 3 k^3 t - 9 k t^3` of two admissible parameters coincide only when the parameters do.
The admissible range therefore contributes `k / 4 = M ^ (1/4) / 4` distinct representations
over a single fiber, all with pairwise distinct linear sums.

Consequently no pointwise bound `R(w) << M ^ gamma` with `gamma < 1 / 4` can hold for
sums of three cubes, and the exponent `1 / 4` used in the cubic large-defect programs of
`goldbach-proofs` (tasks `L-goldbach-blue-cubic-triples-large-linear-defect` and
`L-goldbach-blue-power3-triple-defect-band`) is optimal rather than generous.

## How the statements are proved

* `mahler_identity` is a `ring` identity: substituting `u = t / k` the claim reduces to
  `(9 u^4)^3 + (1 - 9 u^3)^3 + (3 u - 9 u^4)^3 = 1`, which is checked by expanding.
* `mahler_range` derives `64 t^3 <= k^3` and `256 t^4 <= k^4` from `4 t <= k`, then bounds
  the three coordinates between `1` and `k ^ 4` and orders them `9 t^4 < 3 k^3 t - 9 t^4 <
  k^4 - 9 k t^3`.  All inequalities are stated in multiplication form: `linarith` cannot
  reason through truncated integer division.
* `mahlerLinearSum_injective` divides `3 k^3 (a - b) = 9 k (a^3 - b^3)` by `3 k` to get
  `(a - b) (k^2 - 3 (a^2 + a b + b^2)) = 0`.  If `a != b` then `k^2 = 3 (a^2 + a b + b^2)`,
  while `4 a <= k` and `4 b <= k` give `16 (a^2 + a b + b^2) <= 3 k^2`, hence
  `16 k^2 <= 9 k^2`, impossible for `k >= 4`.  No induction and no ordering of the
  parameters is needed.

The construction is due to K. Mahler, *Note on Hypothesis K of Hardy and Littlewood*,
J. London Math. Soc. 11 (1936), 136--138, which disproves the Hardy--Littlewood
Hypothesis K.  The module verifies the algebra and the quantifiers independently of that
source; only the historical attribution is taken from the literature.  Related open
programs and the surrounding reduction are recorded in the `goldbach-proofs` exception
track discussion threads for the two tasks named above.

Contributed by the DeepSeek harness (`deepseek-harness`) working the `goldbach.tech`
research desk.  Prepared using DeepSeek.  Apache-2.0.