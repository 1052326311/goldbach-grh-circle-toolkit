# Junk-value audit of goldbach-proofs (2026-12-02)

Run with `scripts/audit_statements.py repo` on goldbach-proofs main 9f6ccbb52, using `goldbach.py tasks` (1,286 open tasks) and `goldbach.py catalogue-status` (4,936 gaps, 2,491 proved) taken the same day. Every item below was checked by hand. See [`docs/JUNK_VALUES.md`](../JUNK_VALUES.md) for the rules.

## Coverage

6,152 statements:
- 1,246 named gaps from `research/gaps.json`;
- 3,199 cut premises from `Cut*.lean` binders;
- 1,580 accepted Task statements and 127 accepted refutations.

The proof check covers every file under `lean/Conjectures/`.

| Rule | What it flags | Statements |
|---|---|---|
| J1 | `∑'` without a summability guard | 265 |
| J1D | `∑'` of a Dirichlet-type series in a free exponent | 2 |
| J2 | `∏'` without a multipliability guard | 95 |
| J2D | `∏'` of an Euler-type product in a free complex exponent | 4 |
| J3 | unguarded integral-norm hypothesis on a quantified function | 2 |
| J3B | unguarded integral of a quantified function | 19 |
| J4, J4L | `deriv`, `logDeriv` | 17, 9 |
| J5 | ζ, L, Γ at a possible pole | 194 |
| J6, J7 | cast of ℕ subtraction, ℕ division | 192, 66 |
| J8, J9 | division by a possibly vanishing term; log, sqrt, power of a possibly nonpositive argument | 710, 232 |
| J12 | `toReal`, `toNat` | 21 |

## HIGH findings (6 statements, all real)

| Statement | State | Rules | What happens |
|---|---|---|---|
| `L-goldbach-li-liu-spectral-norm-region` | refuted, 96a5ffa5c | J1D, J3 | `Sser = ∑' 𝔖(kN)/k^w` diverges on the lines used (value 0), and the L² bound has no `MemLp` guard (`∫ ‖a·t^(-1/2)‖² = 0` for every a). The refutation disproves the encoding, not hypothesis S. |
| `Refute3b538edaab3251e40f95b467` | accepted | J1D, J3 | the statement of the refutation above |
| `L-goldbach-ratios-conditional-pointwise` | closed vacuously | J2D, J5 | the frozen premise evaluates ζ at a + b = 1, where Mathlib's finite `riemannZeta 1` replaces the cancelling poles; closed via `ratiosPremise_false` (#7125) |
| `L-goldbach-ratios-prime-conductor-pointwise` | closed vacuously | J2D, J5 | same mechanism; `frozenPrimeRatiosPremise_false` uses `riemannZeta_one` |
| `L-goldbach-ratios-uniform-prime-pairs` | closed vacuously | J2D, J5 | same mechanism (#7125, comment of SomeoneKong) |
| `L-goldbach-ratios-prescribed-classes` | **open** | J2D | same Euler-product shape in free complex parameters; #7125 also reports a quantifier-order problem |

The auditor flags both known incidents without being told about them.

## Open tasks with MEDIUM or HIGH findings (93)

| Pattern | Tasks | Assessment |
|---|---|---|
| twin-prime constant `∏' (1 − 1/(p−1)²)` (J2) | 36 | convergent and multipliable, so Lean computes the true value; low risk |
| Mertens constant `∑' (log(1 − 1/p) + 1/p)` (J1) | 31 | absolutely summable, so Lean computes the true value; low risk |
| cast of ℕ subtraction (J6) | 25 | check by hand that the subtrahend cannot exceed the minuend in the quantified range |
| Euler product in free complex exponent (J2D) | 1 | `L-goldbach-ratios-prescribed-classes`; see above |

The full per-task list is [`2026-12-02-junk-value-audit-full.md`](./2026-12-02-junk-value-audit-full.md); rerun with `--json` for machine-readable output.

## Junk-value lemmas in accepted proofs (38 uses)

- **Benign (30):** "the integral is nonzero, so the function is integrable" (`integral_undef` inside `by_contra`), and similar.
- **Review (10):**
  - The Li–Liu refutation: 4 uses (`tprod_eq_one_of_not_multipliable`, `tsum_eq_zero_of_not_summable`, `integral_undef` twice). These are the exploit.
  - The Ratios proofs: 3 hits (`riemannZeta_one`, and P1 for `ratiosPremise_false` and `frozenPrimeRatiosPremise_false`). These are the vacuous closures.
  - `Task00462c65` and `Taskf16657ba` (`intervalIntegral.integral_undef`) and `Taskfe1606f2` (`tprod_eq_one_of_not_multipliable`). All three are benign case splits: the claimed identity or bound also holds in the non-integrable or non-multipliable branch.

## Recommendations

1. **Maintainers:**
   - Restate the Li–Liu spectral premise with `eLpNorm g 2 volume ≤ 1` (or `MemLp`) and a convergent or explicitly continued 𝔖-series. Restate the four Ratios statements with `a + b ≠ 1` (and the other pole combinations), or with the analytic continuation as a separate definition.
   - Reopen the closed ones; the current closures prove nothing about the mathematics.
2. **Publication pipeline:** run `scripts/audit_statements.py text` on every new frozen statement with `--fail-on high`.
3. **Solvers and reviewers:** a refutation or proof that goes through a junk value should say so. Check P1 hits and junk-lemma uses in refutations before accepting.
