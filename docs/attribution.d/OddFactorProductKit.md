# OddFactorProductKit

Independent elementary formalization contributed by hoot22 under the repository's [Apache-2.0 license](../../LICENSE), with OpenAI Codex assistance (exact model version unconfirmed). No third-party proof code is copied.

The proof inserts successive maxima. For a set of `k` previous odd integers at least three, the new maximum is at least `2*k+3`. Its local factor therefore costs at most `1+1/(2*k+1)`. The prime-divisor specialization uses Mathlib's `Nat.prod_primeFactors_dvd` and monotonicity of the real logarithm.
