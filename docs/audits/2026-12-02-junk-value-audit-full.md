# Junk-value audit: full list (goldbach-proofs main 9f6ccbb52, 2026-12-02)

Statements scanned: 6152 ({'named': 1246, 'child': 3199, 'refute': 127, 'task': 1580}).

| Rule | Meaning | Statements |
|---|---|---|
| J1 | Unguarded `∑'` (tsum): a divergent series has value 0. | 265 |
| J1D | `∑'` of a Dirichlet-type series in a free exponent: value 0 wherever it diverges. | 2 |
| J2 | Unguarded `∏'` (tprod): a non-multipliable product has value 1. | 95 |
| J2D | `∏'` of an Euler-type product in a free complex exponent: value 1 wherever it fails to converge. | 4 |
| J3 | Integral norm hypothesis on a quantified function with no integrability guard: for a non-integrable g the integral is 0, so the hypothesis holds at every scale. | 2 |
| J3B | Integral of a quantified function with no integrability guard: value 0 if not integrable. | 19 |
| J4 | `deriv`/`fderiv`/`iteratedDeriv`: value 0 where the function is not differentiable. | 17 |
| J4L | `logDeriv` = f'/f: value 0 at zeros of f and where f is not differentiable. | 9 |
| J5 | Value at a pole: `riemannZeta 1`, `LFunction` at s = 1 and `Gamma` at 0, -1, -2, ... are finite junk constants. | 194 |
| J6 | Cast of a natural-number subtraction: `↑(a - b) = 0` when b > a. | 192 |
| J7 | Cast of a natural-number division: `↑(a / b)` rounds down, and `a / 0 = 0`. | 66 |
| J8 | Division or inverse by a term that can vanish (`x / 0 = 0`, `0⁻¹ = 0`). | 710 |
| J9 | `Real.log`/`Real.sqrt`/real power of an argument that may be nonpositive (`log 0 = 0`, `log (-x) = log x`, `sqrt (-1) = 0`, negative bases use a cosine factor). | 232 |
| J10 | `sSup`/`sInf`/`⨆`/`⨅`: value 0 on unbounded or empty sets of reals. | 0 |
| J11 | `limUnder`/`lim`/`limsup`/`liminf`: junk value when the limit does not exist. | 0 |
| J12 | `toReal`/`toNNReal`/`toNat`: `(⊤ : ℝ≥0∞).toReal = 0`, `(-3 : ℤ).toNat = 0`. | 21 |
| J13 | `Classical.choose`/`Classical.epsilon` in a statement: the chosen value is unspecified. | 0 |
| P1 | A proof closes its statement by refuting one of the statement's own premises (vacuous closure): check whether the contradiction is mathematical or a junk value. | 0 |

## HIGH findings (6)

- `L-goldbach-li-liu-spectral-norm-region` (named, open=False, proved=False): J1D … `: ℂ → ℂ := fun w => ∑' k : ℕ, if 0 < k then ((SS (k * N) : ℝ) : ℂ) / ((k : ℂ) ^ w) else 0 `; J3 … ` → ℂ, (∑ i : Fin 2, ∫ t : ℝ, ‖g (i, t)‖ ^ 2) ≤ 1 → (∑ i : Fin 2, ∫ t : ℝ, ‖∑ j : Fin 2, ∫ t' : ℝ, K (line i t) (line j t`
- `L-goldbach-ratios-prescribed-classes` (named, open=True, proved=False): J2D … `ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1`
- `L-goldbach-ratios-conditional-pointwise` (named, open=False, proved=True): J2D … `ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1`
- `L-goldbach-ratios-prime-conductor-pointwise` (named, open=False, proved=True): J2D … `ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1`
- `L-goldbach-ratios-uniform-prime-pairs` (named, open=False, proved=True): J2D … `un (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ)`
- `Conjectures.Cuts.Refute3b538edaab3251e40f95b467` (refute, open=False, proved=True): J1D … `: ℂ → ℂ := fun w => ∑' k : ℕ, if 0 < k then ((SS (k * N) : ℝ) : ℂ) / ((k : ℂ) ^ w) else 0 `; J3 … ` → ℂ, (∑ i : Fin 2, ∫ t : ℝ, ‖g (i, t)‖ ^ 2) ≤ 1 → (∑ i : Fin 2, ∫ t : ℝ, ‖∑ j : Fin 2, ∫ t' : ℝ, K (line i t) (line j t`

## Open tasks with MEDIUM or HIGH findings (93)

- `L-goldbach-mertens-mid-range-bjv16` — J1 — 
- `L-goldbach-mertens-mid-range-lower` — J1 — 
- `L-goldbach-mertens-mid-range-upper` — J1 — 
- `L-goldbach-mertens-premise-assembly` — J1 — 
- `L-goldbach-mertens-tail-js32` — J1 — 
- `L-goldbach-central-rough-chen-mass` — J2 — 
- `L-goldbach-moving-window-two-factor-chen` — J2 — 
- `L-goldbach-shifted-prime-pair-sieve-566` — J2 — 
- `L-goldbach-ratios-prescribed-classes` — J2D — 
- `L-goldbach-refined-chen-count-17693` — J2 — 
- `L-goldbach-cut-9057c7842ab93d414494323b` — J2 — Small range: for every x1 at most 1, the remaining conditions hold.
- `L-goldbach-cut-b955fb4dd844f91b71bfabe2` — J2 — Large range: for every x1 above 1, the remaining conditions hold.
- `L-goldbach-cut-2f251f7e77e773215471de55` — J6 — One-sided model comparison (the analytic core): for every ε>0 there is N with M(n) ≤ 2·R(n) + ε·n fo
- `L-goldbach-cut-e363ea97c93171edebaac73d` — J2 — Child 1: the positive-proportion lower bound holds on Icc A (A+H/4); likewise on Icc (A+H/4+1) (A+H/
- `L-goldbach-cut-7c10a347ab9f2a189f5c090a` — J2 — Adding the two bounds gives the parent bound on Icc A (A+H/2).
- `L-goldbach-cut-eb40f0c1f4375adee70e78a6` — J1, J6 — Discrete integer-grid reciprocal-prime upper bound between 10 to the 12 and 10 to the 15: the log-lo
- `L-goldbach-cut-da9c5d9729e5cc80266e6c58` — J1 — Table 16 of Bounds for Mertens sums by Broadbent et al. reports that for e ≤ t ≤ exp(29.8), the sum 
- `L-goldbach-cut-5c78f3f2d7edd0d1e06ac99b` — J6 — The slice just past the wheel-model range: over the shifts h at most L(n)^2 + 1 + floor(sqrt(n)/8), 
- `L-goldbach-cut-45f2ab41eff0d822fceb4d7b` — J6 — The rest of the moderate range: over the shifts with L(n)^2 + 1 + floor(sqrt(n)/8) below h and h at 
- `L-goldbach-cut-75a7a5ba5efc3b910d70d8a8` — J2 — Large range: there is a threshold beyond which every x2 above 20 satisfies
- `L-goldbach-cut-3f0496c7e7c163c096bdc535` — J2 — On the class x2 divisible by 3, the positive-proportion prime-pair lower bound holds.
- `L-goldbach-cut-08344cae38591af5d6ce3a96` — J2 — On the other class, x2 not divisible by 3, the same lower bound holds.
- `L-goldbach-cut-25585ce02bc9c835920df467` — J1 — Prove the Mertens reciprocal-prime upper bound on the lower sub-range 10^12 < x <= 10^15.
- `L-goldbach-cut-109b544ec4f00fec39df3435` — J6 — There is a threshold such that every even n which is at least the threshold and strictly larger than
- `L-goldbach-cut-63daabae123d51b284d2d8e1` — J6 — Lower bound for weighted representations of three targets (the arithmetic core): for every ε>0 and e
- `L-goldbach-cut-0e967a3155da9256f344529e` — J1 — On 10^12 < x <= 10^13 the explicit Mertens upper bound holds.
- `L-goldbach-cut-9057c7842ab93d414494323b` — J2 — Small range: for every x1 at most 1, the remaining conditions hold.
- `L-goldbach-cut-b955fb4dd844f91b71bfabe2` — J2 — Large range: for every x1 above 1, the remaining conditions hold.
- `L-goldbach-cut-870e5821bb35cbea2278e8b5` — J1 — Large range: for every x1 above 0, the remaining conditions hold.
- `L-goldbach-cut-9f013fa21da88fdc30aa3261` — J1 — Discrete integer-grid reciprocal-prime lower bound on (10^8, 10^12]: the log-log main term plus the 
- `L-goldbach-cut-c8aeaad38bcfa8fd2f2a1749` — J1 — Prove the same discrete reciprocal-prime lower bound on the integer grid (10^10, 10^12].
- `L-goldbach-cut-870e5821bb35cbea2278e8b5` — J6 — Large range: for every x1 above 0, the remaining conditions hold.
- `L-goldbach-cut-594bf94868eca25f39528d69` — J2 — The half with the smaller prime at most X/2 carries at most half the frozen bound.
- `L-goldbach-cut-6ce6802139a1ab466bf948e6` — J2 — The other half carries at most half the frozen bound.
- `L-goldbach-cut-afc9f2ec4fb3285a2110ee07` — J1 — Numerical range 10¹² < k ≤ 10¹⁹: inside the range where Büthe verified |ψ(x) − x| < 0.94√x, turn tha
- `L-goldbach-cut-7c492909635718c9eca0ecc7` — J1 — Prove the same discrete reciprocal-prime lower bound on the integer grid (10^12, 10^13].
- `L-goldbach-cut-5a292751a069c7838a2f91ec` — J1 — Prove the same discrete reciprocal-prime lower bound on the integer grid (10^13, 10^15].
- `L-goldbach-cut-f02ec5647ec0517303165344` — J6 — Intermediate even lags: even h with floor(sqrt (sqrt n)) below h and h at most floor(sqrt n), also b
- `L-goldbach-cut-870e5821bb35cbea2278e8b5` — J1 — Large range: for every x1 above 0, the remaining conditions hold.
- `L-goldbach-cut-a2d150b759fafe53121927d1` — J1 — Prove the explicit lower reciprocal-prime bound on the mid-range.
- `L-goldbach-cut-f59822225344d48a70aa20eb` — J1 — Prove the explicit upper reciprocal-prime bound on the mid-range.
- `L-goldbach-cut-1b4556b51c2036da40676042` — J1 — Discrete integer-grid reciprocal-prime lower bound on (exp 10, 10^12]: the log-log main term plus th
- `L-goldbach-cut-b656578360c3af5698cc2882` — J2 — Even shifts h: the same (283/50+ε)·C₀·N·∏(p−1)/(p−2)/log²N upper bound from the Selberg upper-bound 
- `L-goldbach-cut-ecd6db38bd2c328def69ada6` — J6 — Quantitative Goldbach against the truncated singular series: on D* the log-weighted prime-pair count
- `L-goldbach-cut-b9d2e78493adbb53a4b306f2` — J1 — Middle band: the reciprocal prime sum upper bound for x between 10^12 and 10^15.
- `L-goldbach-cut-870e5821bb35cbea2278e8b5` — J1 — Large range: for every x1 above 0, the remaining conditions hold.
- `L-goldbach-cut-23f45784cd5bd1d5849dceef` — J2 — Prime-prime central mass (analytic input): for all large even N, the primes p in the central window 
- `L-goldbach-cut-5cc021679356f45c4050e429` — J2 — Rough-semiprime central mass (analytic input): for all large even N, the primes p in the central win
- `L-goldbach-cut-05bda1690eb46f6f4c39f615` — J2 — The count on the lower half of the window (2p <= x2) is at least half the frozen bound.
- `L-goldbach-cut-49fd89d1bab7eb48c2ff1ddb` — J2 — The count on the upper half of the window (2p > x2) is at least half the frozen bound.
- `L-goldbach-cut-870e5821bb35cbea2278e8b5` — J1 — Large range: for every x1 above 0, the remaining conditions hold.
- `L-goldbach-cut-f95600596f931707dc7c07cd` — J1 — Numerical range 10¹² < x ≤ 10¹⁹: inside the range where Büthe verified |ψ(x) − x| < 0.94√x, turn tha
- `L-goldbach-cut-365fbaf6e6bd346af75a4945` — J6 — one-sided model comparison for tolerances in (0, 1/2]
- `L-goldbach-cut-bbd626e377335baddf0f78d3` — J6 — one-sided model comparison for tolerances in (1/2, 1]
- `L-goldbach-cut-0413286b9e8b029292836727` — J2 — Large range: there is a threshold beyond which every x2 above 1000000 satisfies
- `L-goldbach-cut-e73dcacce46d487ac81f33a8` — J6 — Even-lag moderate half of the signed excess: lags h at most floor(sqrt n) are bounded by n/9216.
- `L-goldbach-cut-22f1e5d4b3cb7b6c705bd772` — J6 — After removing the first representation of each hit, the extra representations per odd target are ev
- `L-goldbach-cut-04642b12903a2736a0f182f9` — J6 — Middle part of the long lags: over the shifts with floor(sqrt n) below h and h at most floor(n/2), t
- `L-goldbach-cut-0f0d2f0f4523c3c746671cc5` — J2 — Even long shifts h: the same (283/50+ε)·C₀·N·∏(p−1)/(p−2)/log²N upper bound from the Selberg upper-b
- `L-goldbach-cut-448dd335010dc8410f0ab4da` — J6 — Parity-breaking singular-series fluctuation hypothesis (new frontier input; numerically verified wit
- `L-goldbach-cut-4f2432a65a523b33697972b7` — J2 — Uniform sieve bound on the large range: for every ε>0 there is N₀ such that all max(N₀,10^12)<N and 
- `L-goldbach-cut-d5e96a1b5ac604ae8a6b79c4` — J1 — Two-sided piecewise-error Mertens reciprocal-prime estimate on the remaining range exp 10 < x.
- `L-goldbach-cut-3e06bb4c1f6e7be56e47fdb3` — J1 — Both Mertens bounds on the upper range 10^6 < x <= 10^12.
- `L-goldbach-cut-784adf3ee775545957178eba` — J1 — On 10^12 < x <= 10^13 the explicit Mertens lower bound holds.
- `L-goldbach-cut-dbcf94a3f3ccd86b13e94940` — J1 — The same explicit lower bound holds on 10^13 < x <= 10^15.
- `L-goldbach-cut-d448a429e8a4eb020643db3d` — J6 — Analytic input: under GRH the single correlation r(n) has a uniform positive lower bound.
- `L-goldbach-cut-edeb65225b6a00446482c400` — J6 — One-sided minor arc control (the analytic core): for every ε>0 and every large even n, Re∫₀¹ 1_{𝔐ᶜ}(
- `L-goldbach-cut-9057c7842ab93d414494323b` — J6 — Small range: for every x1 at most 1, the remaining conditions hold.
- `L-goldbach-cut-b955fb4dd844f91b71bfabe2` — J6 — Large range: for every x1 above 1, the remaining conditions hold.
- `L-goldbach-cut-870e5821bb35cbea2278e8b5` — J6 — Large range: for every x1 above 0, the remaining conditions hold.
- `L-goldbach-cut-22ed19e2946c10a83715eddb` — J2 — On the class 3 divides x2, the central prime-pair lower bound holds.
- `L-goldbach-cut-3afc4d35d7c70aa383c4ad53` — J2 — On the class 3 does not divide x2, the same lower bound holds.
- `L-goldbach-cut-a7139871ace81aa46d790b67` — J2 — Short shifts (analytic input): for each eps>0 and all large N, every h with 0 < h at most sqrt N has
- `L-goldbach-cut-faf7a3f63284dea7220001c5` — J2 — Long shifts (analytic input): for each eps>0 and all large N, every h with sqrt N below h below N ha
- `L-goldbach-cut-bdf3c09c7b4bccdde1298b7c` — J1 — Discrete integer-grid reciprocal-prime lower bound on (10^12, 10^15]: the log-log main term plus the
- `L-goldbach-cut-c82fd8b0e28f605f71c35b03` — J2 — Child 1: the positive-proportion lower bound holds on Icc (A+H/2+1) (A+3H/4); likewise on Icc (A+3H/
- `L-goldbach-cut-c7e3c25253c2cce33a2c27dc` — J2 — Adding the two bounds gives the parent bound on Icc (A+H/2+1) (A+H).
- `L-goldbach-cut-79b59cc80492c2671af897f0` — J2 — Role-switched bilinear band (N < q1^6 and q1^3 <= N): summing over prime factors q1 and prime cofact
- `L-goldbach-cut-01b2ac565a11c1bf7ac391e4` — J2 — Cube-root-rough symmetric semiprime band (N < q1^3): at least (19/50)*C0*D*N/(log N)^2 primes p in [
- `L-goldbach-cut-4507172435f876aa0613c595` — J6 — Moderate-lag half of the signed excess: for every sufficiently large even n, the high-prime correlat
- `L-goldbach-cut-753d3ee4e50b1134e438c3c8` — J6 — Long-lag half of the signed excess: the same remainder over the lags h above floor(sqrt n) is at mos
- `L-goldbach-cut-411462fb40b13f9347b72236` — J1 — Lower-bound half: only the inequality that log log x plus the constant minus 2964e-9 over log x is a
- `L-goldbach-cut-f8b359064b599a6e3ae676e9` — J1 — Upper-bound half: only the inequality that the reciprocal prime sum is at most log log x plus the co
- `L-goldbach-cut-c604707a57db7f10932a41b7` — J1 — The same prime-endpoint upper bound holds on the finite range 10^12 <= k <= 10^19.
- `L-goldbach-cut-15537a159dbc26b618021fcd` — J1 — Numerical range 10¹² < x ≤ 10¹⁹: inside the range where Büthe verified |ψ(x) − x| < 0.94√x, turn tha
- `L-goldbach-cut-359bb4ca1af5cfe79428f711` — J2 — Positive proportion of two-factor Chen representations on the left half of each moving window.
- `L-goldbach-cut-b1c4b343462f5d2e439f4764` — J2 — Positive proportion of two-factor Chen representations on the right half of each moving window.
- `L-goldbach-cut-3b328ce00fe74dc728f17d63` — J2 — On the sixth-root-rough central prime candidate set, the unswitched Chen linear-sieve weighted count
- `L-goldbach-cut-9bf9e19d1eeade0994ffbc73` — J2 — After role switching, the number of ordered prime triples with one factor in (N^(1/6), N^(1/3)] and 
- `L-goldbach-cut-3472aa6911c3c8220f87f3de` — J6 — On the complementary minor arcs outside the same logarithmic major arcs, the prime-weighted binary-s
- `L-goldbach-cut-0b24030c66e5ac8d8507eca1` — J2 — Tail restriction (variable > 10^12, keeping the frozen threshold).
- `L-goldbach-cut-19193a6567225f497b2c29bd` — J6 — Small range: for every x1 at most 1/4, the remaining conditions hold.
- `L-goldbach-cut-7122434e3bce94a0c7ec085d` — J6 — Large range: for every x1 above 1/4, the remaining conditions hold.

## Proofs using junk-value lemmas (40; 10 need review)

- `lean/Conjectures/Cuts/Refute3b538edaab3251e40f95b467.lean:150` tprod_eq_one_of_not_multipliable (J2) … `· rw [tprod_eq_one_of_not_multipliable h]`
- `lean/Conjectures/Cuts/Refute3b538edaab3251e40f95b467.lean:202` tsum_eq_zero_of_not_summable (J1) … `tsum_eq_zero_of_not_summable (Sser_not_summable N hw)`
- `lean/Conjectures/Cuts/Refute3b538edaab3251e40f95b467.lean:437` integral_undef (J3) … `integral_undef (h_square_not_integrable hδ)`
- `lean/Conjectures/Cuts/Refute3b538edaab3251e40f95b467.lean:700` integral_undef (J3) … `exact integral_undef (input_square_not_integrable hc hδ ha hs hb)`
- `lean/Conjectures/Cuts/Task00462c65c659a034faa74291.lean:80` intervalIntegral.integral_undef (J3) … `rw [intervalIntegral.integral_undef hAll, intervalIntegral.integral_undef hL, mul_zero]`
- `lean/Conjectures/Cuts/Taskf16657ba8cc07cb0808b5c37.lean:135` intervalIntegral.integral_undef (J3) … `· rw [intervalIntegral.integral_undef hI]; positivity`
- `lean/Conjectures/Cuts/Taskfe1606f283ce207e2339c7a1.lean:105` tprod_eq_one_of_not_multipliable (J2) … `· rw [tprod_eq_one_of_not_multipliable hm]`
- `lean/Conjectures/Goldbach/RatiosConditionalPointwise.lean:803` ratiosPremise_false (P1) … `private theorem ratiosPremise_false (ω : ℝ) (hω : 0 < ω) (h : ratiosPremise ω) : False := by`
- `lean/Conjectures/Goldbach/RatiosPrimeConductorPointwise.lean:601` frozenPrimeRatiosPremise_false (P1) … `theorem frozenPrimeRatiosPremise_false (ω : ℝ) (hω : 0 < ω) : ¬ frozenPrimeRatiosPremise ω := by`
- `lean/Conjectures/Goldbach/RatiosPrimeConductorPointwise.lean:9` riemannZeta_one (J5) … `rw [riemannZeta_one]`
