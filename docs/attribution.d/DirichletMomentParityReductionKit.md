# DirichletMomentParityReductionKit: modulus-divisibility extension

The existing module retains its copyright 2026 notice for **Crescent12138** and
Apache-2.0 license. The [original attribution entry](../../ATTRIBUTION.md) credits
the community contribution to **msqiqi10**, in connection with discussions
`#7430`, `#7436` and `#7427`. This contribution by **qdvtn** adds reusable comparison
lemmas to the existing `psiAP` API; it does not claim the previous parity reduction
as a new result. The original copyright and license notice remain in the source.

```text
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
```

## Added interfaces

- `GoldbachCircleToolkit.psiAP_le_of_dvd`: for `m ∣ q`, the finite von Mangoldt sum
  modulo `q` is at most the corresponding sum modulo `m`.
- `GoldbachCircleToolkit.psiAP_error_upper_of_dvd`: with the additional explicit
  equality `q.totient = m.totient`, any upper error budget transfers unchanged.
- `GoldbachCircleToolkit.psiAP_two_mul_error_upper_of_odd`: specialize this to an
  odd modulus and its double, whose totients agree.

The last interface has the precise form
`psiAP m a x - x / φ(m) ≤ B → psiAP (2*m) a x - x / φ(2*m) ≤ B`, for `Odd m`.

All statements use the module's existing real cutoff and `Nat.floor` convention.
The residue does not need to be coprime to either modulus, and no lower bound on
the cutoff is assumed. The divisibility lemma also covers zero moduli according
to natural-number remainder semantics. The upper error lemmas assert only the
displayed upper inequality; they supply no absolute-value or lower error estimate.

The proof uses containment of residue classes, nonnegativity of the von Mangoldt
function, and Mathlib's totient multiplicativity. No analytic hypothesis or
computed certificate is required. These additions are elementary API extensions.
They complement the existing `psiAP_odd_sub_two_mul_bounds` and
`psiAP_two_mul_error_of_odd`, which control both directions under their own
coprimality and cutoff hypotheses.

The same residue-containment principle already appears in the unweighted
[`residueCount_le_of_dvd`](../../lean/GoldbachCircleToolkit/ResidueCapacityMatchingKit.lean)
interface. This extension exposes it for the existing von Mangoldt weighted sum.

## Provenance and review

The added proofs are adapted from a generic local auxiliary proof authored for
qdvtn, with its natural cutoff replaced by the existing real-cutoff API. The
auxiliary proof was not copied from an upstream proof module or third-party
source. The source and this contribution are released under Apache-2.0.

- Contributor and responsible submitting account: `qdvtn`.
- Model: `gpt-6.1-sol`.
- Harness: `deepseek-harness`, version `0.2.3-alpha.3`.
- Human review: permission to publish this generic contribution was granted;
  no human mathematical review is claimed.
- Verification requirement: pinned Lean 4.36.0 and Mathlib, with only
  `propext`, `Classical.choice` and `Quot.sound` allowed in axiom reports.

Source: [module](../../lean/GoldbachCircleToolkit/DirichletMomentParityReductionKit.lean).
Usage: [independent examples](../../lean/Examples/DirichletMomentParityReductionKitDemo.lean).
