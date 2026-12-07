# PowerSumGridKit

- Contributor: @sdasdwcccs.
- License: Apache-2.0.
- Nature: adapted and reorganized from the contributor's independently developed generic finite-power-sum auxiliary lemmas, with a strict-margin corollary and standalone examples.
- Context: the general interpolation tools were identified during the [public Red2 progress report](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7985#discussioncomment-20198322). This module contains no task-specific arithmetic bridge, task proof, frozen task statement, finite numerical table, or claim to solve that task.
- Mathematical input: Mathlib `abs_pow_sub_pow_le`, finite-sum triangle inequalities, finite fiber grouping, and the real floor function. These existing results and their authors remain Mathlib's work.
- AI assistance: GPT-6 / Codex desktop, exact model subversion and harness version unknown. The initial generic lemmas span earlier model sessions whose precise subversions are not recorded.
- Human review: no human line-by-line review has been confirmed. Local compilation, axiom audits and checks are reported in the PR; they do not constitute upstream acceptance.

For a finite real power sum P(t)=sum c_i t^(d_i), the slope cost on [-1,1] is
sum |c_i| d_i. A mesh of spacing 1/K on [0,1] gives the additional cost L/(2K).
Grouping coefficients with equal exponents before taking absolute values yields
a smaller or equal cost. This is useful for signed polynomial certificates where
coefficient cancellation would otherwise be lost.

The grid value bounds remain hypotheses; this kit neither generates numerical
certificates nor supplies an arithmetic cancellation estimate. Its hypotheses and
conclusions are independent of any particular research task. The nearest existing
related toolkit result is the elementary trigonometric-polynomial Lipschitz bound
in `WeilDispersionKit`; this module treats real monomial power sums and adds the
nearest-mesh and degree-fiber cancellation interfaces.

Only Mathlib is required. The certified core must use only `propext`,
`Classical.choice`, and `Quot.sound`, as checked before submission.
