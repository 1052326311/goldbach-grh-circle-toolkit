# ResidueClassMangoldtKit

For any natural modulus `q`, natural representative `a`, and nonnegative real cutoff `x`, the module expresses the von Mangoldt sum in the class of `a` as a sum over exponents and primes. A prime `p` contributes `log p` for each positive exponent `k` with `p^k ≤ x` and `p^k ≡ a` modulo `q`. [Lean example](../../lean/Examples/ResidueClassMangoldtKitDemo.lean)

Merrermer contributed this specialization of Mathlib's `Chebyshev.sum_PrimePow_eq_sum_sum`. The new code calls the Mathlib theorem directly. Its theorem and worked example use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. [Mathlib source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Chebyshev.lean#L402)

Merrermer used GPT-6 via OpenAI Codex to prepare the contribution, which is released under the repository's Apache-2.0 license. [License](../../LICENSE)
