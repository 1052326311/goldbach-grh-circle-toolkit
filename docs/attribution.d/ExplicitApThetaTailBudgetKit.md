# Explicit AP theta tail budget / 显式尾项预算

Pure Mathlib module: `GoldbachCircleToolkit.ExplicitApThetaTailBudgetKit`.
Namespace: `GoldbachCircleToolkit.ExplicitApThetaTailBudgetKit`. Only `Mathlib` is imported.

## Scope and use / 结论与用法

For real `x ≥ 200000000000000` and `1 ≤ q ≤ 105`, `tail_budget`
proves `G(x,q) + 2 * D(x) ≤ x / (3360 * log x)`, where

- `G(x,q) = sqrt(x) * (log(x)^2/(8*pi) + log(q)*log(x)/(2*pi) + 3*log(x)/4 + log(q)/2)`;
- `D(x) = log(4)*sqrt(x) + 2*x^(1/3)*log(x)`.

`theta_error_of_bounds` takes the explicit hypotheses
`|psi-mu| ≤ G(x,q)` and `|theta-psi| ≤ D(x)` and returns
`|theta-mu| ≤ x/(3360*log(x)) - D(x)`.
These are scalar inequalities. The module does not establish any arithmetic
interpretation of `psi`, `theta`, or `mu`, or prove the supplied error estimates.
The interval below the stated threshold is outside its scope.

该模块提供纯实分析预算，不引入 GRH 假设，也不声称证明素数分布估计。
转移定理要求调用者明确提供两条误差上界；完整调用见
[Lean examples](../../lean/Examples/ExplicitApThetaTailBudgetKitDemo.lean)。

Other reusable results: monotonicity of `log(x)^k/sqrt(x)` for `k ≥ 1`
and `log(x) ≥ 2*k`; rational logarithmic bounds at the endpoint;
`200*x^(1/3) ≤ sqrt(x)` and a polynomial envelope budget.

## Attribution and license / 归属与许可

The calculus proof of `log_pow_div_sqrt_antitone` is **adapted** from
**socralee**, fixed upstream commit
`da8d48f7cc2cc3bf7c68256664b339a95aaa69ca`:
[source](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/da8d48f7cc2cc3bf7c68256664b339a95aaa69ca/lean/Conjectures/Cuts/Taskce118ba595c8acdefcfb4802.lean).
The upstream file contains no file-specific copyright or license notice.
Its [repository license](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/da8d48f7cc2cc3bf7c68256664b339a95aaa69ca/LICENSE) is Apache-2.0; the standard
license notice is reproduced below and in the module header.
No upstream PR number was established; the fixed commit is the source reference.
The remaining scalar estimates and explicit transfer interface were developed
with Codex assistance; no novelty claim is made for the analytic method.
This contribution is released under Apache-2.0, as in [LICENSE](../../LICENSE).

```text
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
```

## Verification and generation / 核验与生成声明

Pinned environment: Lean 4.36.0, compiler commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Reproduce the main audit with:

```sh
python scripts/verify_full_mathlib.py lean/GoldbachCircleToolkit/ExplicitApThetaTailBudgetKit.lean GoldbachCircleToolkit.ExplicitApThetaTailBudgetKit.tail_budget --repo UPSTREAM --allowed-axioms propext,Classical.choice,Quot.sound
python scripts/to_delivery_fragment.py --module ExplicitApThetaTailBudgetKit --repo UPSTREAM --out OUTPUT
```

Audit the transfer theorem separately by replacing the theorem argument with
`GoldbachCircleToolkit.ExplicitApThetaTailBudgetKit.theta_error_of_bounds`.
Only the standard axioms `propext`, `Classical.choice`, `Quot.sound` are allowed.
The PR records the actual local compilation and per-declaration audit results;
local success does not claim upstream CI or platform acceptance.

Model: **unknown** (exact model/version not exposed).
Harness: **Codex desktop**, version unknown.
Human mathematical review: **none claimed**. A separate assistant reviewed
the precursor scalar proof and its hypotheses; the adapted module and examples
are checked by the pinned Lean environment. Permission to publish is not
represented as human mathematical review.
