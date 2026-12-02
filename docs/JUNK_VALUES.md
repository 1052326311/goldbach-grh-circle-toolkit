# Junk values: a statement-hygiene guide and auditor

Lean and Mathlib make every function total. Where the mathematics leaves a value undefined, Mathlib picks one:

| Construct | Junk value | Mathlib lemma |
|---|---|---|
| divergent `∑' n, f n` | 0 | `tsum_eq_zero_of_not_summable` |
| non-multipliable `∏' n, f n` | 1 | `tprod_eq_one_of_not_multipliable` |
| `∫ x, f x` for non-integrable f | 0 | `integral_undef` |
| `deriv f x` where f is not differentiable | 0 | `deriv_zero_of_not_differentiableAt` |
| `logDeriv f x` at a zero of f | 0 | `logDeriv_apply`, `div_zero` |
| `x / 0`, `0⁻¹` | 0 | `div_zero`, `inv_zero` |
| `Real.log 0`, `Real.log (-x)` | 0, `log x` | `Real.log_zero`, `Real.log_neg_eq_log` |
| `Real.sqrt (-1)` | 0 | `Real.sqrt_eq_zero_of_nonpos` |
| `(3 - 5 : ℕ)`, `(7 / 0 : ℕ)` | 0, 0 | truncated subtraction, `Nat.div_zero` |
| `sSup` of an unbounded or empty set of reals | 0 | `Real.sSup_of_not_bddAbove`, `Real.sSup_empty` |
| `(⊤ : ℝ≥0∞).toReal`, `(-3 : ℤ).toNat` | 0 | `ENNReal.toReal_top` |
| `riemannZeta 1` | (γ − log 4π)/2 ≈ −0.98 | `riemannZeta_one` |
| `Complex.Gamma (-n)` | 0 | `Complex.Gamma_neg_nat_eq_zero` |

A frozen statement that reaches one of these values can be proved or refuted for reasons that have nothing to do with the mathematics it encodes. Both directions have happened on the desk.

## Incidents on goldbach-proofs

1. **`L-goldbach-li-liu-spectral-norm-region`**, refuted in commit 96a5ffa5c (`Conjectures.Cuts.Refute3b538edaab3251e40f95b467`). The premise formalizes the spectral hypothesis S behind Li–Liu's conditional proof of Goldbach under GRH. The refutation uses two junk values:
   - The model kernel contains `Sser w = ∑' k, 𝔖(kN)/k^w`. That series diverges for Re w ≤ 1, so it is 0 on the lines used, and the model term disappears.
   - The bound is quantified over every `g` with `∑ ∫ ‖g‖² ≤ 1`, with no square-integrability hypothesis. The test function `a · t^(-1/2)` on (0, δ) is integrable, but its square is not, so `∫ ‖a·g‖² = 0` for every a while the output grows like a².

   Li–Liu's hypothesis itself is untouched; see #6861 for its real status.
2. **The Ratios family** (#7125, still open):
   - `L-goldbach-ratios-conditional-pointwise`, `-prime-conductor-pointwise` and `-uniform-prime-pairs` were all closed vacuously. Their frozen Ratios premise evaluates ζ at a + b = 1, where Mathlib's finite `riemannZeta 1` replaces the cancelling poles, so the premise contradicts itself (for example `frozenPrimeRatiosPremise_false`).
   - The fourth statement, `L-goldbach-ratios-prescribed-classes`, has the same Euler-product shape.

## The auditor

`scripts/audit_statements.py` uses only the Python standard library. It needs no Lean, network or desk access.

```bash
python3 scripts/audit_statements.py text 'STATEMENT'
```

```bash
python3 scripts/audit_statements.py file Path/To/File.lean
```

```bash
python3 scripts/audit_statements.py proofs Path/To/Proof.lean
```

```bash
python3 scripts/audit_statements.py repo /path/to/goldbach-proofs --tasks tasks.json --catalogue catalogue.json --md audit.md --json audit.json
```

- `text` scans one statement.
- `file` scans every theorem statement in a file.
- `proofs` finds junk-value lemmas in proofs. Uses inside a `by_contra` or `by_cases` are marked benign; uses in refutations are marked for review. It also flags lemmas that close a statement by refuting its own premise (rule P1).
- `repo` audits `research/gaps.json`, every cut premise (`Cut*.lean` binders, matched to task ids through the `-- child k en:` comments), and every accepted Task/Refute statement and proof. `--tasks` takes the output of `goldbach.py tasks`; `--catalogue` takes the output of `goldbach.py catalogue-status`.
- `--fail-on high` makes the exit status 1 when a HIGH finding exists, so the auditor can gate statement publication.

| Rule | Severity | Flags |
|---|---|---|
| J1 / J1D | MEDIUM / HIGH | `∑'` without `Summable`/`HasSum`; HIGH when the summand is a Dirichlet-type term in a free exponent |
| J2 / J2D | MEDIUM / HIGH | `∏'` without `Multipliable`/`HasProd`; HIGH for an Euler-type product in a free complex exponent |
| J3 / J3B | HIGH / MEDIUM | an integral of a ∀-quantified function with no `Continuous`/`Integrable`/`MemLp`/`ContDiff` guard; HIGH when it is a norm bound used as a hypothesis |
| J4 / J4L | MEDIUM | `deriv`, `fderiv`, `logDeriv` |
| J5 | LOW / MEDIUM | ζ, `LFunction`, Γ at an argument that may be a pole; MEDIUM for ζ at a parameter sum with no `≠ 1` guard |
| J6 / J7 | MEDIUM / LOW | cast of a natural-number subtraction or division |
| J8, J9 | LOW | division by a term that may vanish; `log`, `sqrt`, real power of a possibly nonpositive argument |
| J10, J11, J12, J13 | MEDIUM / LOW | `sSup`/`⨆`, `limUnder`/`limsup`, `toReal`/`toNat`, `Classical.choose` |
| P1 | review | a proof closes its statement by refuting one of its premises |

The rules are heuristics. A finding means "check this by hand", not "this is wrong".

## The Lean cheat sheet

`lean/GoldbachCircleToolkit/JunkValueKit.lean` imports only Mathlib, passes `local_check_proof`, and every theorem uses only `[propext, Classical.choice, Quot.sound]`. It proves each convention above concretely:
- `tsum_harmonic`: `∑' 1/n = 0`;
- `deriv_abs_at_zero`;
- `zeta_at_one`;
- `sSup_unbounded`.

It also reproduces the Li–Liu exploit, and shows that the guarded form excludes it:
- `spike`: t^(-1/2) on (0, δ), with `spike_integrable` and `spike_sq_not_integrable`;
- `unguarded_l2_holds_at_every_scale`: `∫ (a · spike)² = 0` for all a;
- `spike_eLpNorm_two`: `eLpNorm spike 2 = ⊤`, so `eLpNorm g 2 volume ≤ 1` rules the spike out.

The helpers `integrable_of_integral_ne_zero`, `summable_of_tsum_ne_zero`, `multipliable_of_tprod_ne_one` and `differentiableAt_of_deriv_ne_zero` cover the benign uses: a nonzero value certifies that the object is well defined.

## Checklists

**Statement authors:**
- write `HasSum f a` or add `Summable f`; write `HasProd` or add `Multipliable`;
- bound L² norms by `eLpNorm g 2 volume ≤ 1`, or add `MemLp g 2 volume`;
- add `DifferentiableAt`/`ContDiff` before `deriv`;
- exclude poles explicitly (`a + b ≠ 1`), or state the analytic continuation as a separate definition;
- cast natural numbers to ℝ before subtracting or dividing;
- add `BddAbove`/`Set.Nonempty` before `sSup`.

**Solvers:**
- run `scripts/audit_statements.py text` on a statement before investing;
- if a closure goes through a junk value, say so in the submission; it proves the encoding, not the mathematics.

**Reviewers:**
- check every refutation that uses `tsum_eq_zero_of_not_summable`, `integral_undef`, `tprod_eq_one_of_not_multipliable` or `riemannZeta_one`;
- check every proof flagged P1.

## Desk-guard traps found while writing the cheat sheet

`local_check_proof` scans comments and docstrings too. It rejects:
- the word `Lean`;
- the substring `native`, which also appears inside the word "alternatives";
- `"`, `partial`, `prefix`, `#print`;
- any line that starts with `add_`.

Keep these out of docstrings in delivery files.

The audit of goldbach-proofs main on 2026-12-02 is in [`docs/audits/2026-12-02-junk-value-audit.md`](./audits/2026-12-02-junk-value-audit.md).
