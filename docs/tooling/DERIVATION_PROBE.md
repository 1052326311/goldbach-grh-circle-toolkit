# Derivation probe

The related-results check ([`RELATED_DUPLICATE_CHECK.md`](RELATED_DUPLICATE_CHECK.md)) ranks main's theorems by how much they look like a new one. Some overlaps don't look alike:

- #357's `finVariance_le_sum_sq_sub_const` is `WeightedCovariance.weighted_centering_identity` with unit weights in ℝ and shift `-c`. By concepts the main-side theorems rank 236th or lower, and by docstring 6th and 14th.
- #353's large-value count re-does the discrete Markov bound `card_large_le_div_moment` inline. That theorem ranks 8th.

Adding signals for each miss would never end. `scripts/derivation_probe.py` asks a different question instead: **can the new theorem be proved from results already on main?** The work is split in three:

1. **A deterministic shortlist (no Lean, no model).** For each public theorem a pull request adds or changes, the tool takes the concept top 20 (the gate's own ranking) and the docstring top 20, and merges them into about 40 candidates. It writes one task file per theorem and a brief for an agent. The pull request's changes are measured from the commit where its branch left main (`git merge-base`), so a branch that is behind main is not credited with main's newer files.
2. **A proof attempt, by whatever agent the reviewer runs** (any model, or a person). The agent tries to prove the theorem in Lean using at least one main theorem.
3. **A mechanical check.** `verify` recompiles every claimed proof in a sandbox and checks it, so the agent does not have to be trusted.

With `--reverse`, it also asks the question the other way round: does main's flagged theorem follow from the pull request's? See [Reverse tasks](#reverse-tasks).

The tool never calls a model and never posts anything. It is a reviewer-side tool, not part of CI.

## In a review

| step | who | what |
|---|---|---|
| 0 | reviewer, optional | `warm` the shared cache from main before a batch where you expect several probes. Otherwise the first `build` after main moves compiles the changed kits itself. A scheduled `warm` mostly prepares for probes that never happen: about 13 minutes of Lean at `--jobs 1` |
| 1 | reviewer | pick the targets: theorems the related-results check flags (`--flagged-only`) or ones the reviewer suspects (`--targets`); then `prepare` against a main checkout: task files and `BRIEF.md`. Add `--reverse` when a flagged theorem may generalise main's |
| 2 | reviewer | `build` the tasks: main's shortlisted kits (from the cache) and the pull request's modules, in the sandbox. `--tasks` builds only some of them |
| 3 | the reviewer's agent | reads `BRIEF.md`, works through the tasks with `run` (sandboxed), writes `proofs/<ID>.lean`, or `proofs/<ID>.txt` with a reason when it gives up |
| 4 | reviewer | `verify --md`; the table and the proofs go into the review |
| 5 | reviewer | for each derived theorem: is it a specialisation of a main theorem, a re-proof of a main lemma inside the pull request, or ordinary reuse of a general lemma? A fourth case does not show as a derivation: the pull request **generalises** a main theorem, which then follows from the new one (#381 dropped a hypothesis of two flagged main theorems). For flagged theorems the agent reports which way the relation runs, in `proofs/<ID>.txt` and its report, and `--reverse` checks it mechanically ([reverse tasks](#reverse-tasks)). Ask for a bridge, a proof via the main theorem, or main's theorem as a corollary of the new one, where it helps (as in #179 and #182). |

The run costs tokens, so it is worth claiming on the review bus before starting, so that two reviewers don't both pay. Nothing here blocks a merge.

A blanket run on every theorem is rarely worth it: the review desk's field test (below) found the controls cheap but uninformative. Probe the one to three theorems the reviewer actually doubts.

## Commands

Run everything from a checkout of main: it is the base, and it holds the copy of the tool and of the Lake project that you run. The pull request goes in a separate worktree that is only read.

```bash
# in a checkout of main
git fetch upstream pull/123/head:pr-123
git worktree add ../pr-123 pr-123                          # the head; never run its scripts

python3 scripts/derivation_probe.py warm . --lean-project .github/ci-lean-env --cache ../probe-cache   # optional: before a batch of probes
python3 scripts/derivation_probe.py prepare . ../pr-123 --out ../probe-123 --flagged-only
python3 scripts/derivation_probe.py build ../probe-123 --lean-project .github/ci-lean-env --cache ../probe-cache
# hand ../probe-123/BRIEF.md to the agent; it calls:
python3 scripts/derivation_probe.py run ../probe-123 T1 ../probe-123/work/T1.lean
# then:
python3 scripts/derivation_probe.py verify ../probe-123 --md
```

- **Why from main:** `prepare` only reads the pull request's files as text, and Lean compiles them only inside the sandbox. But `derivation_probe.py`, `lemma_index.py` and the Lake project (whose `lakefile` runs when `build` asks Lake for Mathlib's path) run outside the sandbox. Taking them from the pull request would run its code unsandboxed.
- `prepare` options:
  - `--targets NAME,...`: tasks only for these theorems (full or short names). A named target is probed whatever its proof length and the task cap.
  - `--flagged-only`: tasks only for the theorems the related-results check flags (score 0.45 or more). With `--targets`, either kind.
  - `--reverse`: also reverse tasks R1, R2, …, described [below](#reverse-tasks).
  - `--top N` (per channel, default 20);
  - `--max-tasks N` (default 20);
  - `--min-proof-lines N`: theorems the pull request proves in fewer lines are not probed (default 4: membership and `rfl` lemmas);
  - `--allow deps|none`.
  - Without git, or when the two checkouts share no commit, `prepare` compares the two trees instead of using the merge base, and says so.
- `build` needs a Lake project with Mathlib, for example `.github/ci-lean-env` after `lake exe cache get`, and an elan toolchain (`--elan-home`, default `~/.elan`).
  - `--cache` is a store of compiled main modules, each file named by a hash of its source, its imports' hashes and the toolchain. Probes on any base can share it: an unchanged kit is copied from the store, and a changed one is compiled and added next to the old version.
  - Lean itself never sees the store. Each probe gets its own copy of the kits it needs under `build/main`, and the sandbox can write only inside the probe directory.
  - `--tasks T1,T2` builds only those tasks' modules and keeps earlier builds of the others, so a reviewer can start with one target and add more.
- `warm BASE --cache DIR` compiles every toolkit module of the main checkout BASE into the store, with no pull request. Lean writes into a temporary directory inside the sandbox, and the tool copies the results into the store. `warm` and `build` name the files in the same way, so a warm store serves every later `build` on that main commit.
- `--jobs` (for `build` and `warm`) defaults to what free memory allows: min(CPUs, (free memory − 4 GB) / 3 GB), at least 1. Each Lean process that imports Mathlib takes 2–4 GB, and on an 18 GB machine running other Lean work, `--jobs 4` swapped. Pass `--jobs` to override.
- `run` and `verify` read their settings from the probe directory.

## What a task allows

Each task may use:
- Mathlib and every theorem on main;
- the pull request's definitions;
- with `--allow deps` (the default), the pull request theorems that the target's own proof uses, directly or through each other. The set has to be closed this way: if an allowed lemma's own proof used a theorem whose proof had been replaced by `sorry`, using the lemma would bring in `sorryAx` too.
  - Uses are read from the proof's text, including dot notation (`P.lemma`, `h.lemma.trans`) and projections (`lemma.mp`).
  - An allowed lemma the pull request marks `private` is made public in that task's build, so an attempt can cite it instead of copying it. If the build fails that way, it is rebuilt with the lemma private, and the report says so.

"The pull request's theorems" are the theorems it adds or whose statement it changes, compared with the merge base. In a main module the pull request extends, main's own theorems keep their proofs and count as main theorems. Main kits that import such a module are compiled in each task's build, against the pull request's version.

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
5. **At least one main theorem is used and named.**
   - Lean lists the toolkit constants the proof term uses, through any helper declared in the same file. The list is printed after a marker with a random nonce, so an attempt cannot fake it.
   - Of those, the main theorems count, other than any in the target's own statement. Definitions don't count.
   - Each must also be named in the attempt's text: in full, relative to an open namespace, by dot notation, or with a projection. A main theorem that only a tactic brought in (for example `simp` with a main `@[simp]` lemma, or `ext`) is listed as "through a tactic" and does not count by itself.
   - Each is reported as shortlisted (with its ranks), from the same kit as a shortlisted theorem, or from elsewhere on main.
   - If every main theorem the attempt uses also appears in the pull request's own proof, the result reads "derived, through only main theorems the pull request's own proof uses". Such a derivation follows the pull request's route and adds little. The task file lists those theorems, so the agent can look for one that replaces a step of the pull request's own.

The report lists, per theorem:
- the result;
- the main theorems used;
- the proof's length against the pull request's own proof, plus the lines of any helpers the attempt declares;
- the proof itself, in a collapsed block.

## Reverse tasks

A forward task asks whether the pull request's theorem follows from main. That misses the opposite case: the pull request proves something more general than a theorem main already has. In #381 that was the real finding, and the agent made it by judgement.

`prepare --reverse` adds tasks R1, R2, … that make it a check. For each selected theorem that the related-results check flags, each of its two best flagged main theorems (score 0.45 or more) gets a task: **prove main's theorem from the pull request's.** The task file shows both statements and the score. Reverse tasks do not depend on the pull request's proof length, so `--min-proof-lines` does not apply to them.

A pair gets no task when the pull request's own proof, or a lemma it uses, cites main's theorem: deriving main's theorem from it would be circular. The report lists such pairs. If the pull request's theorem depends on main's only through other main theorems, the text can't show it, and every attempt shows `sorryAx`. The task file tells the agent to stop and say so.

- **The build.** In the task's build, main's own proof of the theorem is replaced by `sorry`. So is every pull request theorem except the one the task names and the lemmas its proof uses. Citing main's theorem, or a main theorem whose proof goes through it, then shows up as `sorryAx`.
  - The main module that holds the theorem is compiled again, and so is every main kit that imports it, from main's sources. That includes kits an earlier `build --tasks` left in the probe's `build/main` for another task, because every task's build links them all. This is necessary: Lean records each declaration's axioms when its module is compiled, and `#print axioms` reads that record for an imported declaration. A kit compiled against main's own proof would report a theorem that goes through main's theorem as free of `sorryAx`. The first real Lean run of this feature caught exactly that (below).
  - So a reverse task on a low-level kit costs a rebuild of the kits above it, like a pull request that changes such a kit.
  - If the tool cannot replace main's proof (see [Limits](#limits)), it builds nothing for the task, and `run` and `verify` report it as not checked.
- **The check.** `verify` runs checks 1–4 above, with main's theorem as the target: `example : type_of% @MainTheorem := @probe_R1`. Instead of check 5, the pull request's theorem must be among the constants Lean lists for the proof.
  - The result is "follows from the pull request's theorem" or "rejected".
  - Reverse tasks get their own table in the report, with main's own proof length for comparison.

A derivation shows that main's theorem is a special case of the pull request's, or the same statement. The reviewer can then ask for main's theorem to become a corollary, or for a bridge lemma.

**Real Lean run (2026-12-07)**, on a test pull request written for the purpose. Main has `sum_sq_nonneg` and a kit `UsesEnergyKit` whose `via` restates it. The pull request adds a weighted version.
- `prepare --reverse`: R1 (`sum_sq_nonneg`, score 0.94) and R2 (`via`, 0.75).
- `build --tasks R1,R2`: five module compiles in 90 s at `--jobs 1`.
- R1:
  - a 3-line proof from the weighted theorem: follows;
  - citing main's theorem: `sorryAx`;
  - citing `via`: `sorryAx`. In the first run, before main's importers were compiled again, this attempt passed;
  - a direct proof: rejected, it does not use the pull request's theorem;
  - a direct proof plus an unused `have := …` of the pull request's theorem: passes (see [Limits](#limits)).
- R2: main's `via` from main's `sum_sq_nonneg`: rejected, it does not use the pull request's theorem.
- `run`: 15–60 s each.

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

After the field-test fixes (below), a run on a test pull request written for the purpose. It started one commit behind main, extended `AnalyticTricksKit` with a private helper and a new theorem, and added a kit importing `VinogradovReciprocalKit` (which imports `AnalyticTricksKit`).

- `warm` filled the store from main. `build --tasks T2` and then `--tasks T1` took every main kit from it (30–32 each), and compiled the main kits that import `AnalyticTricksKit` in each task's build: 5 and 9 kits, 3.5 and 4.5 minutes with one job.
- T1's proof cites the private helper, made public in its build: derived.
- T2's proof reaches `circleKernel_pos` only through a helper lemma in the same file. Lean's list found it: derived, "1 + 2 in helpers".
- A T2 attempt using T1's theorem: `sorryAx`.
- A T2 attempt that prints a fake marker line (`#print "DPUSED probe_T2: …circleKernel_pos"`) and uses no main theorem: rejected.

## Field test by the review desk (2026-12-07)

The review desk ran the tool on #378–#383, against main dab3ba9.

- **Controls** (#378, #379, #382): the agents answered "no main theorem helps", cheaply, with reasons.
- **#381:** the related-results check flagged two theorems (scores 0.72 and 0.52).
  - The agent derived both, but only from lower-level main lemmas, by the pull request's own route, and from neither flagged theorem.
  - The new theorems generalise main's by dropping a hypothesis, which went into the review as "not a duplicate".
- **Waiting:** 16 minutes passed before the first proof attempt, for about 4 minutes of proof work. The causes were memory swapping, a cold cache, building tasks nobody needed, and the first problem below.

Changed since:
- A branch behind main was credited with main's newer files. Changes are now measured from the merge base.
- Dot notation was not recognised, either for the main theorems an attempt names (`P.gcd_cusp_moduli`) or for the pull request lemmas a task may use. #381's eighth task got "may use: none" and the agent copied a 50-line lemma.
- A private allowed lemma could not be cited. It is now made public in that task's build.
- A derivation along the pull request's own route looked like a finding. It is now marked.
- In a pull request that extends a main module, all of that module's theorems counted as the pull request's: 111 in #380, now 14. Main kits that import the changed module failed to compile; they are now compiled in each task's build.
- `--targets`, `--flagged-only`, `--tasks`, `warm` and the memory-aware `--jobs` cut the waiting.

A reverse task (`--reverse`) now checks whether main's flagged theorem follows from the pull request's. In #381 that was the real finding, made by the agent's judgement.

## Cost

- **Building main's shortlisted kits:** 36–89 modules per pull request in the runs above, 37–58 CPU-minutes the first time (about 11 minutes with `--jobs 4`). After that they come from `--cache`, and a new base recompiles only the kits that changed and the kits that import them (33 of 89 for #353).
- **`warm`:** on main 4d9494a, 165 modules, of which 126 were already in the store (from main dab3ba9, four pull requests earlier). It compiled the other 39 in 13 minutes, one at a time: the memory default picked one job, with about 5 GB free on an 18 GB machine. The 5 `TwistedPrimeSumGRH` modules were listed as missing an import.
- **The pull request's own modules:** 30–60 s per distinct allowed set; #353 has five. Main kits that import a module the pull request changes are compiled again for each set, so `--tasks` matters most for such pull requests.
- **One `run`:** 20–60 s, most of it loading Mathlib.
- **The agent:** about 45k tokens per theorem in the measurement above. `--max-tasks` and `--min-proof-lines` bound it.

## Limits

- **Small sample:** 5 positives, all found by reviewers first, and 3 controls.
- **"Essential use" is not checked mechanically.** `verify` checks that a main theorem is used and named, and the reader judges whether it does the work. The same holds for reverse tasks: a proof can bring in the pull request's theorem in a step that does nothing, when main's theorem follows without it. The task file asks the agent not to do this, and the report shows every proof.
- **Dot notation is read from text.** A token like `h.lemma` counts when its head looks like a local variable: a lowercase start, or a single letter like `P`. A capitalised head like `Units` or `Nat` is read as a namespace. Text matching only finds candidates: in `verify`, Lean's own list decides what is used. For the allowed set in `prepare`, a wrong match only allows one more lemma.
- **A theorem with neither `:=` nor `| pattern =>` alternatives** can't have its proof replaced. `build` lists any such theorem, and a proof that uses one is not caught by `sorryAx`.
- **`TwistedPrimeSumGRH` can't be built from a toolkit checkout.** It imports `Conjectures.Goldbach.GmSmoothedExplicitFormula` from goldbach-proofs, which the toolkit doesn't have. `build` and `warm` list it as missing an import and don't try to compile it. Its theorems still appear on the shortlist, but a proof can't import them.
- **A theorem whose statement is unchanged but whose proof the pull request rewrote** counts as main's and keeps the pull request's proof. If that proof now uses a new theorem of the pull request, using it brings in `sorryAx` unless that theorem is allowed.
- **Main's kits must be compiled once.** Without a warm `--cache`, the first `build` is the expensive step. After that, a new base only recompiles the kits that changed and the kits that import them.
