# BinaryBridgeAndRecentGoldbachKit

Independent pure-Mathlib Lean 4.36.0 formalization of five reusable analytic and
combinatorial bridge layers motivated by recent 2025–2026 number theory preprints
on Goldbach's problem, Linnik–Goldbach, Harman's sieve, Chen's $1+2$ theorem,
and Liouville sign changes.

本模块从 2025–2026 年最新数论预印本中提炼并独立形式化五组纯 Mathlib 通用引理，服务于哥德巴赫猜想、Linnik–Goldbach、例外集、Harman 筛与 Chen $1+2$ 路线。

## Attribution and literature provenance

All Lean definitions and proofs in this module are newly written pure-Mathlib
formalizations under the repository's Apache-2.0 license (no upstream proof code
or third-party Lean files were copied). The mathematical formulations are
motivated by the following public arXiv preprints (full 16-paper survey in
[RECENT_NT_PAPERS_2025_2026_GOLDBACH.md](../RECENT_NT_PAPERS_2025_2026_GOLDBACH.md)):

- **Parameterized binary bridge (`H_18`) and `sin^2(pi*x/N)` weighted reflection reduction**:
  Zhengwang Luo, Xidan Song et al., *An Explicit All-Range Reduction for the Linnik--Goldbach Problem with Eighteen Powers of Two*, [arXiv:2611.38910](https://arxiv.org/abs/2611.38910) (Nov 2026).
- **Conditional Goldbach exceptional-set exponent `g(theta) = theta*(5-4*theta)/(2*(2-theta))` and `L^2` transfer**:
  János Pintz, Ingo Althöfer, *The Goldbach exceptional set: an exponent 7/12 and conditional refinement*, [arXiv:2610.15559](https://arxiv.org/abs/2610.15559) (Oct 2026);
  Gautami Bhowmik, Lasse Grimmelt, *The exceptional set of the Goldbach problem*, [arXiv:2607.27282](https://arxiv.org/abs/2607.27282) (Jul 2026);
  Genheng Zhao, *The exceptional set of Goldbach problem and Linnik's constant*, [arXiv:2511.05631](https://arxiv.org/abs/2511.05631) (Nov 2025 / Jan 2026).
- **Harman signed minorant/majorant AP sandwich and almost-all-moduli bound**:
  Runbo Li, *Primes in arithmetic progressions to large moduli and refinements of Harman's sieve*, [arXiv:2602.20917](https://arxiv.org/abs/2602.20917) (Feb–May 2026);
  Runbo Li, *Primes in arithmetic progressions to large moduli with multilinear weights*, [arXiv:2611.29075](https://arxiv.org/abs/2611.29075) (Nov 2026).
- **Uniform single-weight Chen $1+2$ sieve positivity bridge**:
  Nero Ziyu Li, Zihao Shen, *Improved sieve for the finite range of the 1+2 Goldbach problem*, [arXiv:2612.02559](https://arxiv.org/abs/2612.02559) (Dec 2026).
- **Weighted and unweighted Liouville sign-change criteria**:
  Kevin Ford, Maksym Radziwiłł, *Sign changes of the Liouville function in arithmetic progressions*, [arXiv:2605.03349](https://arxiv.org/abs/2605.03349) (May 2026).

## API and scope

See the [module](../../lean/GoldbachCircleToolkit/BinaryBridgeAndRecentGoldbachKit.lean)
and [example](../../lean/Examples/BinaryBridgeAndRecentGoldbachKitDemo.lean).
All declarations live in `GoldbachCircleToolkit.RecentGoldbach` and import only `Mathlib`.

- **Section 1**: `ExactPowTwoRep`, `AtMostPowTwoRep`, `exists_pow_two_step_window`, `parameterized_binary_bridge_exact`, `parameterized_binary_bridge_at_most`, `linnik_eighteen_powers_endpoint_H18`.
- **Section 2**: `sinSqWeight`, `sinSqWeight_nonneg`, `sinSqWeight_le_one`, `sinSqWeight_symm`, `sinSqWeight_eq_half_sub_cos`, `weighted_reflection_cauchy_schwarz`, `weighted_reflection_identity`, `weighted_reflection_pos_of_moment_gap`.
- **Section 3**: `pintzAlthoferExp`, `pintzAlthoferExp_half`, `pintzAlthoferExp_two_thirds`, `pintzAlthoferExp_strictMono`, `pintzAlthoferExp_lt_seven_twelfths`, `exceptional_set_l2_card_le`.
- **Section 4**: `harman_signed_minorant_sum_le`, `harman_majorant_minorant_ap_sandwich`, `harman_almost_all_moduli_bad_card_le`.
- **Section 5**: `chen_uniform_weight_sieve_le_p2_card`, `chen_exists_p2_of_uniform_weight_pos`, `liouville_weighted_sign_change_of_abs_sum_lt`, `liouville_sign_change_of_abs_sum_lt_card`.

## Model, review and validation

- Model: `gemini-4-neon`.
- Harness: `antigravity`.
- Human review: publication scope authorized; no human line-by-line proof review claimed.
- Compiled and axiom-audited locally against pinned Lean `4.36.0` + Mathlib (`propext`, `Classical.choice`, `Quot.sound` only), plus `main_guard.py`, `check_tool_catalog.py`, `check_links.py`, and `unittest`.
