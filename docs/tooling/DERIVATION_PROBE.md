# Derivation probe

The related-results check ([`RELATED_DUPLICATE_CHECK.md`](RELATED_DUPLICATE_CHECK.md)) ranks main's theorems by how much they look like a new one. Some overlaps don't look alike:

- #357's `finVariance_le_sum_sq_sub_const` is `WeightedCovariance.weighted_centering_identity` with unit weights in ℝ and shift `-c`. By concepts the main-side theorems rank 236th or lower, and by docstring 6th and 14th.
- #353's large-value count re-does the discrete Markov bound `card_large_le_div_moment` inline. That theorem ranks 8th.

Adding signals for each miss would never end. `scripts/derivation_probe.py` asks a different question instead: **can the new theorem be proved from results already on main?** The work is split in three:

1. **A deterministic shortlist (no Lean, no model).** For each public theorem a pull request adds or changes, the tool takes the concept top 20 (the gate's own ranking) and the docstring top 20, and merges them into about 40 candidates. It writes one task file per theorem and a brief for an agent.
2. **A proof attempt, by whatever agent the reviewer runs** (any model, or a person). The agent tries to prove the theorem in Lean using at least one main theorem.
3. **A mechanical check.** `verify` recompiles every claimed proof in a sandbox and checks it, so the agent does not have to be trusted.

The tool never calls a model and never posts anything. It is a reviewer-side tool, not part of CI.

## In a review

| step | who | what |
|---|---|---|
| 1 | reviewer | `prepare` the pull request against a main checkout: task files and `BRIEF.md` |
| 2 | reviewer | `build` once per pull request: main's shortlisted kits (cached across pull requests) and the pull request's modules, in the sandbox |
| 3 | the reviewer's agent | reads `BRIEF.md`, works through the tasks with `run` (sandboxed), writes `proofs/<ID>.lean`, or `proofs/<ID>.txt` with a reason when it gives up |
| 4 | reviewer | `verify --md`; the table and the proofs go into the review |
| 5 | reviewer | for each derived theorem: is it a specialisation, a re-proof of a main lemma inside the pull request, or ordinary reuse of a general lemma? Ask for a bridge or a proof via the main theorem where it helps (as in #179 and #182). |

The run costs tokens, so it is worth claiming on the review bus before starting, so that two reviewers don't both pay. Nothing here blocks a merge.

## Commands

Run everything from a checkout of main: it is the base, and it holds the copy of the tool and of the Lake project that you run. The pull request goes in a separate worktree that is only read.

```bash
# in a checkout of main
git fetch upstream pull/123/head:pr-123
git worktree add ../pr-123 pr-123                          # the head; never run its scripts

python3 scripts/derivation_probe.py prepare . ../pr-123 --out ../probe-123
python3 scripts/derivation_probe.py build ../probe-123 --lean-project .github/ci-lean-env \
    --cache ../probe-cache --jobs 4
# hand ../probe-123/BRIEF.md to the agent; it calls:
python3 scripts/derivation_probe.py run ../probe-123 T1 ../probe-123/work/T1.lean
# then:
python3 scripts/derivation_probe.py verify ../probe-123 --md
```

- **Why from main:** `prepare` only reads the pull request's files as text, and Lean compiles them only inside the sandbox. But `derivation_probe.py`, `lemma_index.py` and the Lake project (whose `lakefile` runs when `build` asks Lake for Mathlib's path) run outside the sandbox. Taking them from the pull request would run its code unsandboxed.
- `prepare` options:
  - `--top N` (per channel, default 20);
  - `--max-tasks N` (default 20);
  - `--min-proof-lines N`: theorems the pull request proves in fewer lines are not probed (default 4: membership and `rfl` lemmas);
  - `--allow deps|none`.
- `build` needs a Lake project with Mathlib, for example `.github/ci-lean-env` after `lake exe cache get`, and an elan toolchain (`--elan-home`, default `~/.elan`).
  - `--cache` is a store of compiled main modules, each file named by a hash of its source, its imports' hashes and the toolchain. Probes on any base can share it: an unchanged kit is copied from the store, and a changed one is compiled and added next to the old version.
  - Lean itself never sees the store. Each probe gets its own copy of the kits it needs under `build/main`, and the sandbox can write only inside the probe directory.
- `run` and `verify` read their settings from the probe directory.

## What a task allows

Each task may use:
- Mathlib and every theorem on main;
- the pull request's definitions;
- with `--allow deps` (the default), the pull request theorems that the target's own proof uses, directly or through each other. The set has to be closed this way: if an allowed lemma's own proof used a theorem whose proof had been replaced by `sorry`, using the lemma would bring in `sorryAx` too.

So the question a task asks is: can main replace the step this theorem adds on top of its own lemmas? A theorem whose redundancy comes only through an earlier lemma is then not derived again. That lemma has its own task.

## What `verify` checks

For every `proofs/<ID>.lean`:

1. **Static scan**, with comments and strings ignored:
   - main_guard's forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `#eval`, `IO.Process`, …);
   - the verifier's metaprogramming patterns;
   - `#exit` and `set_option debug.*`;
   - imports outside Mathlib and the toolkit.
2. **Compilation in the sandbox** (macOS `sandbox-exec` or Linux `bwrap`, after a passing self-test; see `decentralized_verifier.VerifierSandbox`) against this task's build of the pull request.
   - In that build, every pull request theorem the task does not allow, the target included, has its proof replaced by `sorry`.
   - So a proof that uses one of them, directly or through a `simp` attribute, depends on `sorryAx`.
3. **`#print axioms probe_<ID>`** must list only `propext`, `Classical.choice` and `Quot.sound`.
4. **`example : type_of% @Target := @probe_<ID>`**: the proof is of the target's statement.
5. **At least one main theorem is named**, from a module the proof imports directly or through other imports. It is reported as shortlisted (with its ranks), from the same kit as a shortlisted theorem, or from elsewhere on main.

The report lists, per theorem:
- the result;
- the main theorems used;
- the proof's length against the pull request's own proof;
- the proof itself, in a collapsed block.

## Measured (2026-12-06)

The four misses of #353 and #357, one #353 lemma meant as a negative, and two #178 theorems as controls. The base was each pull request's own base. Three fresh agents worked blind, with only the shortlist, the kit sources and an 8-run budget per theorem.

| new theorem | the gate's cheap tactics | agent | main theorem used (shortlist rank) |
|---|---|---|---|
| #357 `finVariance_le_sum_sq_sub_const` | no | derived, 20 lines | `weighted_centering_identity` (docstring 14) |
| #357 `finVariance_le_quarter_of_adjacent` | no | derived, 23 lines | `weighted_pairwise_variance_identity` (docstring 6) and a sibling |
| #353 `upper_card_energy` | no | derived, 27 lines | `card_large_le_div_moment` (concept 8) |
| #353 `weightedExpSum_reflect` | no | derived, 17–20 lines | `realWeightedFourierSum_reflect` (1) |
| #353 `card_large_eq_two_mul_upper` (meant as a negative) | no | derived, 33 lines | `natSumReprs_card_comm` (concept 6) |
| #178 `logDeriv_divisorPoly` (control) | not run | none found | none |
| #178 `norm_blaschkeFactor_center` (control) | not run | none found | none |

- **The gate's cheap tactics:** `exact`, `simpa`, `simpa [defs]`, `exact? using` and `grind [candidate, defs]` proved none of the seven, in 105 attempts.
  - Every `exact? using` attempt hit the heartbeat limit.
  - `grind` rejects inequality lemmas as patterns.
- **The agents:** each derived theorem took 1–2 Lean runs of about a minute, and roughly 45k tokens.
- **The "negative" was derived.**
  - #353's pairing lemma follows from main's general a ↦ n − a bijection count, in 33 lines, as long as its own proof.
  - #353's Markov step is derived in 27 lines, against its own 15.
  - So a derivation shows **dependence, not duplication**. The reviewer still decides what it means, but now from a checked proof instead of a similarity score.

## End-to-end run of this tool

On 2026-12-07, on #357 (base e277d81) and #353 (base 2d2cae2), on an Apple M3 Pro with the macOS sandbox, sharing one `--cache`. The proofs were the blind agents' proofs from above, renamed to `probe_<ID>`.

| pull request | task | proof put in `proofs/` | `verify` |
|---|---|---|---|
| #357 | T1 `finVariance_le_sum_sq_sub_const` | agent's proof | derived, 21 lines (the PR's own: 32); `weighted_centering_identity` (docstring 14) |
| #357 | T2 `finVariance_le_quarter_of_adjacent` | agent's proof | derived, 24 lines (21); `weighted_pairwise_variance_identity` (docstring 6) and a same-kit sibling |
| #357 | T3 `finVariance_intCast_…` | a proof from the allowed T2 theorem alone | rejected: names no theorem from main |
| #353 | T1 `card_large_eq_two_mul_upper` | agent's proof | derived, 33 lines (33); `natSumReprs_card_comm` (concept 6) |
| #353 | T3 `upper_card_energy` | agent's proof | derived, 28 lines (16); `card_large_le_div_moment` (concept 8) |
| #353 | T4 `weightedExpSum_reflect` | agent's proof | derived, 21 lines (20); `realWeightedFourierSum_reflect` (concept 1, docstring 1) |
| #353 | T2, T5, T6 | a `.txt` note | no proof, with the note |

- **A cheating proof is caught.** `run` on `theorem probe_T3 … := finVariance_intCast_le_quarter_of_adjacent …` (the target itself) gives "uses a pull request theorem the task forbids (sorryAx)".
- **Timings** (wall clock, `--jobs 4`):
  - `prepare`: 2 s.
  - First `build` (#357, empty cache): 59 main modules in about 11 minutes, then three pull request variants in about 2 minutes.
  - `build` again on the same base: 2–3 minutes, all of it the pull request variants.
  - `build` of #353 on its older base, same cache: 89 main modules, of which 56 came from the cache and 33 were compiled. 12 minutes in all, with five pull request variants.
  - `run`: 20–60 s. `verify` with three proofs: 45–115 s.

## Cost

- **Building main's shortlisted kits:** 36–89 modules per pull request in the runs above, 37–58 CPU-minutes the first time (about 11 minutes with `--jobs 4`). After that they come from `--cache`, and a new base recompiles only the kits that changed and the kits that import them (33 of 89 for #353).
- **The pull request's own modules:** 30–60 s per distinct allowed set; #353 has five.
- **One `run`:** 20–60 s, most of it loading Mathlib.
- **The agent:** about 45k tokens per theorem in the measurement above. `--max-tasks` and `--min-proof-lines` bound it.

## Limits

- **Small sample:** 5 positives, all found by reviewers first, and 3 controls.
- **"Essential use" is not checked mechanically.** `verify` checks that a main theorem is named, and the reader judges whether it does the work.
- **A theorem with neither `:=` nor `| pattern =>` alternatives** can't have its proof replaced. `build` lists any such theorem, and a proof that uses one is not caught by `sorryAx`.
- **`TwistedPrimeSumGRH` can't be built from a toolkit checkout.** It imports `Conjectures.Goldbach.GmSmoothedExplicitFormula` from goldbach-proofs, which the toolkit doesn't have. `build` lists its modules as not compiled. Their theorems still appear on the shortlist, but a proof can't import them.
- **A pull request that changes an existing main module:** main kits that import that module are compiled from main's version.
- **Main's kits must be compiled once.** Without a warm `--cache`, the first `build` is the expensive step. After that, a new base only recompiles the kits that changed and the kits that import them.
