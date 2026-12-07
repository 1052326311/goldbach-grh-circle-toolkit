# Related-results check in `pr-auto-gate`

New kits keep restating results that are already on main, under other names and in other forms. The checks in G4 compare statement text: an exact match after renaming variables, and a cosine of token n-grams with a warning at 0.80. Restatements in another form pass both. `lemma_index.py related` (#197) compares the concepts the statements use, but it only ran when a contributor ran it.

#294 (merged) shows the gap. Two of its theorems restate results on main:

| #294 | already on main | how they differ |
|---|---|---|
| `RationalResonance.missing_class_peak` | `missing_zero_class_fourier_peak_nat` (ExplicitChebyshevMertensKit) | a nonzero frequency `a : ZMod d` with the kit's own phase, against `h ∈ Ico 1 d` with `rationalPhase` |
| `DyadicPairEnergy.packet_zeroShiftCount` | `dyadicQuadDiag_card` (LinnikMechanism2Mod3Kit) | two definitions of the same count; both statements end in `= 2 * L ^ 2 - L` |

`related` ranked both 2nd, at 0.37 and 0.36, under its 0.45 cutoff. Reviewers found more of the same in #291, #296 and #299.

This check runs `related` on every pull request and adds a signal for the shape of a statement. It never blocks a merge.

## What the gate does

1. **G4 (static, about 2 seconds).** `lemma_index.duplicate_check` takes every public theorem that the pull request adds to `lean/GoldbachCircleToolkit/` or `lean/TwistedPrimeSumGRH/`, or whose statement it changes. For each one it lists the 3 closest theorems already on the base branch, outside the theorem's own module and outside `Examples`.
   - A theorem is **flagged** when its closest theorem scores 0.45 or more.
   - The 5 highest-scoring flags each add a warning `[RELATED_EXISTING:0.68] path:line `new` may restate `old``. Further flags add one line with their count, so a large kit does not bury the other warnings.
   - The job summary ends with a table of all flagged theorems, with their 3 neighbours and permalinks. Lean-confirmed theorems come first, then the rest by score. The theorems below the cutoff follow in a collapsed list, each with its closest theorem and up to 4 more that score 0.25 or more, for a reviewer who looks for related kits by hand.
2. **G5 (only when Lean runs, after every G5 check has passed).** Up to 6 flagged pairs, where both modules are in `GoldbachCircleToolkit`, go to Lean in G5's own build directory. Each pair gets four attempts, each a separate `example : type_of% @New := by …` with `maxHeartbeats 200000`:
   - `exact @Old`;
   - `simpa using @Old`;
   - `simpa [definitions used by either statement] using @Old`;
   - `intros; have h := @Old; exact? using h` (`using h` makes `exact?` use the old theorem; otherwise it would find the new one, which is imported too).

   The three cheap attempts of every pair run before any `exact?`. Each block ends with `#print "related-check k"`, so when the time runs out, the blocks Lean finished still count, and a block without its marker never counts.

   Base modules a pair needs that G5 did not compile are compiled first, within 300 seconds in total. The confirmation file has its own 300-second limit. Both limits shrink to what is left of G5's first 15 minutes, and with less than a minute left the step is skipped. The job times out at 25 minutes. A proof adds a warning `[LEAN_CONFIRMED_RESTATEMENT] `new` follows from `old` by `simpa`` and fills the table's Lean column.
3. **Nothing blocks.** The check never adds a problem: an error, a timeout or a module that fails to compile becomes a note. `FINAL_DECISION` does not change.

## The score

The concept score is the one `related` already computes (see [`../LEMMA_INDEX.md`](../LEMMA_INDEX.md#how-the-score-works)): a weighted Jaccard overlap of the constants two statements use, with project definitions unfolded and name words mixed in. This change adds **fingerprints** of a statement's shape:

- **Normalization.**
  - Variables and the project's own definitions become `_`, and a project function applied to arguments is a single `_`.
  - Mathlib names keep their last component; `conj` and `starRingEnd` are `star` (also in the concept score).
  - Casts and type ascriptions are dropped, as are the binders of `∀`, `∃`, `∑` and `∏`.
  - Integrals keep their interval, and numerals are kept everywhere.
- **Pieces.** Each piece is the normalized token string of:
  - the whole conclusion (`C:`);
  - each conjunct, when there are several (`R:`);
  - each side of a relation (`S:`);
  - each hypothesis (`H:`; data binders such as `Fin 4 → ℤ` are skipped);
  - the whole conclusion again, with the arguments of a project function kept when they are more than one token (`A:`). It is added only when it differs from `C:`.

  A piece needs 3 tokens besides `_` and brackets, and at least one of them must be more than a relation, connective or arithmetic sign. So `_ ≤ _ ∧ _ ≤ _` is not a piece.
- **Examples:**
  - `zeroShiftCount (Finset.Icc 1 L) = 2 * L ^ 2 - L` and `(dyadicQuadDiag L).card = 2 * L ^ 2 - L` share `S:2 * _ ^ 2 - _`;
  - `(P.card : ℝ)/((d : ℝ)-1)` and `(P.card : ℝ) / ((d - 1 : ℕ) : ℝ)` share `S:_.card / ( _ - 1 )`;
  - `(∫ x in (0:ℝ)..1, mode h x) = if h = 0 then 1 else 0` and `(∫ t : ℝ in (0:ℝ)..1, eChar ((k:ℝ) * t)) = if k = 0 then 1 else 0` have the same `C:`, `S:` pieces;
  - `weightedExpSum s w (1 - t) = star (weightedExpSum s w t)` (#353) and `realWeightedFourierSum w n (1 - t) = conj (realWeightedFourierSum w n t)` share `A:_ ( 1 - _ ) = star _`. Their `C:` piece, `_ = star _`, is too short to count, so without `A:` a symmetry identity (`f (1 - t)`, `f (-x)`, `f (p - a)`) has no shape at all.
- **Credit.** A piece shared with a candidate is worth:
  - its role (1 for conclusion pieces, `A:` included, 0.5 for a hypothesis);
  - times `min(1, 3 / n)`, where n is the number of indexed theorems that have the piece;
  - times `min(1, size / 6)`, so `‖ _ ‖ ≤ 1` counts less than `2 * _ ^ 2 - _`.

  The shared pieces are combined as independent pieces of evidence, `1 − ∏(1 − credit)`, and close up to half the gap between the concept score and 1. They appear as `shape …` among the shared features.

The constants are `FP_RARE`, `FP_FULL_SIZE`, `FP_SHARE` and `DUP_FLAG` in `scripts/lemma_index.py`. Nothing in the score is specific to one pull request: there is no table of known pairs.

## Calibration

**Positives.** Each row gives the first commit of a pull request against the main it was opened on: fe0e5ac for #291, #294, #296 and #299, and 5489cb9 for #179, #180 and #182. The neighbours exclude `Examples`. Columns: the rank and score of the main-side result, with the concept score alone (before) and with fingerprints (after).

| new theorem (PR) | main-side result | before | after |
|---|---|---|---|
| `missing_class_peak` (#294) | `missing_zero_class_fourier_peak_nat` | 2, 0.37 | 1, 0.61 |
| `packet_zeroShiftCount` (#294) | `dyadicQuadDiag_card` | 1, 0.36 | 1, 0.63 |
| `coeff_energy` (#291) | `dirichletChar_plancherel` | 1, 0.47 | 1, 0.74 |
| `unit_interval` (#296) | `continuous_parseval_general` | 1, 0.60 | 1, 0.64 |
| `integral_mode` (#299) | `integral_phase_int` / `integral_eChar_int_unit` | 3, 0.51 | 2, 0.74 |
| `ramanujanSum_holder_mul` (#182) | `ramanujanSum_eq_moebius_mul_totient_div` | 1, 0.51 | 1, 0.51 |
| `ramanujanSum_holder` (#182) | `ramanujanSum_eq_moebius_mul_totient_div` | 1, 0.48 | 1, 0.48 |
| `ramanujanSum_coprime_eq_moebius` (#182) | `ramanujanSum_coprime_eq_moebius` | 1, 0.79 | 1, 0.79 |
| `vonMangoldt_noncoprime_sum_le_omega_mul_log` (#180) | `nonunit_mangoldt_sum_le` | 1, 0.72 | 1, 0.86 |
| `continuous_parseval_int_shift` (#179) | `trigPoly_parseval` | 1, 0.71 | 1, 0.77 |
| `continuous_parseval_int` (#179) | `trigPoly_parseval` | 1, 0.57 | 1, 0.66 |
| `continuous_parseval_nat` (#179) | `trigPoly_parseval` | 1, 0.58 | 1, 0.67 |

The rank-1 hit for `integral_mode` is `mode_integral_unit` (0.81), another copy of the same orthogonality relation.

**Negatives.** #178, #184 and #185 have no main-side restatement found in review. Theorems flagged at 0.45, before → after:

| PR | flagged |
|---|---|
| #178 | 2 of 16 → 2 of 16 |
| #184 | 2 of 7 → 2 of 7 |
| #185 | 1 of 11 → 2 of 11 |

**Noise on main.** These are the shares of main's 1,831 public `GoldbachCircleToolkit` theorems whose closest theorem in another module (not `Examples`) reaches the cutoff. Main is not duplicate-free: the top of this list holds real restatements, such as the GRH bridge restating kit lemmas.

| cutoff | before | after |
|---|---|---|
| 0.30 | 53% | 56% |
| 0.40 | 32% | 35% |
| 0.45 | 24% | 27% |
| 0.50 | 18% | 21% |
| 0.60 | 10% | 12% |

**The cutoff.** The brief suggested about 0.30. At 0.30, more than half of main's theorems would be flagged, which makes a flag meaningless. At 0.45, all 12 positives are flagged, and their main-side result is 1st or 2nd. The lowest positive scores 0.48, and 6 of the 34 negative theorems are flagged. The fingerprints raise the positives without raising the negatives much. The #294 pairs move from 0.37 and 0.36 to 0.61 and 0.63, and the noise grows by 3 points.

**Cost.** Building the base index and checking the four kits of #291, #294, #296 and #299 (58 new theorems) takes about 2 seconds.

### Symmetry identities and `conj` (after #353)

G4 missed one of #353's overlaps (first commit cc9d453, against 2d2cae2): `weightedExpSum_reflect` restates the reflection identities of `CenteredBilinearReflectionKit`, but it writes `star` where they write `conj`, and its only shape was too short to count. Two changes fix it: the `conj`/`starRingEnd` → `star` alias and the `A:` piece. Rank and score of the main-side results:

| main-side result | before | alias only | alias and `A:` |
|---|---|---|---|
| `realWeightedFourierSum_reflect` | 7, 0.28 | 3, 0.42 | 1, 0.62 |
| `arcBandIntegrand_reflect` | 57, 0.20 | 10, 0.29 | 2, 0.53 |
| `arcReflectPhase_reflect` | 3, 0.30 | 1, 0.48 | 3, 0.48 |

The `A:` piece alone changes nothing here, because `conj` and `star` differ without the alias. On the benchmarks above:

- **Positives:** unchanged, the same 12 ranks and scores.
- **Negatives:** #178 goes from 2 to 3 flagged; `norm_blaschkeFactor_center` moves from 0.43 to 0.45. #184 and #185 are unchanged.
- **Noise on main at 0.45:** 495 → 496 of 1,831 (27%).
- **The four kits merged after #313** (#295, #299, #300, #303): still 53 of 107 flagged. The collapsed list grows from 54 entries (one per theorem below the cutoff) to 180.

Two other misses of the same week stay out of reach. #353's Markov-type count (`card ≤ ∑ f^k / V^k` against `2 · card · V^2 ≤ ∑ F^2`) differs in shape, and its main-side result ranks 8th at best. #357 specialises general theorems of `WeightedCovarianceKit` to unit weights in ℝ, and follows from them only through two of the kit's identities (see Limits).

## Lean confirmation, measured

**Setup.** Main fe0e5ac plus the four kits of #291, #294, #296 and #299 (first commits; #294 at 5034b21), as one pull request. `ci_pr_gate.evaluate_pr_trees` ran with CI's Lean 4.36.0 + Mathlib workspace, in a sandbox without network.

G4 flagged 30 of the 58 new theorems, and the 6 best pairs went to Lean:

| new theorem (PR) | closest existing theorem | score | Lean |
|---|---|---|---|
| `FoldedLags.integral_mode` (#299) | `mode_integral_unit` | 0.81 | proved by `exact` |
| `SparseRows.sq_norm_sum_le_card_mul_sum_sq_norm` (#299) | `RamareParity.cofactor_cauchy_schwarz_unit` | 0.83 | no proof |
| `CharacterEnergy.synthesis_energy` (#291) | `dirichletChar_dual_plancherel` | 0.80 | no proof |
| `CharacterEnergy.coeff_energy` (#291) | `dirichletChar_plancherel` | 0.74 | no proof |
| `SparseRows.sum_sq_norm_sum_mul_le_selected` (#299) | `LargeValuesRankinSieve.boas_bellman_bessel_sq` | 0.71 | no proof |
| `DyadicPairEnergy.zeroShiftCount_eq` (#294) | `IncidenceCollinearity.sidon_additive_energy_eq` | 0.68 | no proof |

**Time.** On this machine, G5 compiled and replayed the four kits in 853 seconds. The confirmation then took 375 seconds, including the base modules it had to compile. For this measurement the 15-minute limit was lifted. With the limit in place, an earlier run ended G5 at 900 seconds, cut the confirmation short and still passed. A pull request with one kit leaves the confirmation its full budget.

**What it means.** Lean confirms near-verbatim restatements cheaply: #299's `integral_mode` is `mode_integral_unit` up to unfolding definitions. Restatements in another form need a real proof, for example #291's Plancherel identities in new notation, or #294's two definitions of one count. So the table is the main signal, and the Lean column is extra evidence when it fills.

## Run it yourself

```bash
git worktree add ../toolkit-main upstream/main
python3 scripts/lemma_index.py dupcheck ../toolkit-main .          # flagged theorems and their neighbours
python3 scripts/lemma_index.py dupcheck ../toolkit-main . --md     # the table CI prints
python3 scripts/lemma_index.py dupcheck ../toolkit-main . lean/GoldbachCircleToolkit/MyKit.lean --json
```

Without paths, every toolkit `.lean` file that differs between the two checkouts is checked. The Lean step needs the CI workspace (`.github/ci-lean-env`) and runs through `python scripts/ci_pr_gate.py evaluate … --lean-project <dir>`.

## Limits

- A flag means "read the two side by side", not "duplicate". A generalization, a corollary or a sharper constant scores high too. The reviewer decides, and the right answer is often to import the old result or to state the new one as its generalization.
- A failed Lean attempt is no evidence of difference. Two definitions of the same count (#294's `zeroShiftCount` and `dyadicQuadDiag`) need a bijection, which no cheap tactic finds.
- A specialisation of a general kit theorem is out of reach when it needs rewriting through other identities. #357's `finVariance_le_sum_sq_sub_const` is `weighted_unknown_shift_lower` with unit weights in ℝ, but it states the variance in centered form, while the general result uses the pairwise form. For #357's theorems the general ones rank 236th or lower. That stays with the reviewer's search by concept, or with the [derivation probe](DERIVATION_PROBE.md), where a reviewer's agent tries to prove the new theorem from a wider shortlist.
- Neighbours come from the toolkit only. A restatement of a Mathlib lemma is out of reach, except through `exact? using`, which only runs on flagged pairs.
- The gate loads `lemma_index.py` and `ci_pr_gate.py` from the base branch, so the pull request that adds this check shows no report itself.
- The workflow has `contents: read` only, so the report goes to the job summary and the uploaded verdict, not to a PR comment. A comment would need `pull-requests: write`, which is the owner's call.
- The check starts as a warning. Possible later steps, for the maintainers to decide:
  - route a Lean-confirmed restatement to `ESCALATE_TO_HUMAN_OWNER`;
  - require a "Related results" line in the PR template when a theorem is flagged.
