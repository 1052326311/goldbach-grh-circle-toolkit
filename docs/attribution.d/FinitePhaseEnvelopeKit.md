# FinitePhaseEnvelopeKit

Finite sine-gain models admit a phase-independent upper envelope before any search over the phase. For positive frequencies, `2*(1-sin(t*L))/t ≤ 4/t`. This module combines that inequality with exact integer reciprocal caps for arbitrary valid lists. The public height-data example gives cap sum `7455348/10^6`, and the named final theorem uses the conservative bound `7.456`.

模块提供与相位无关的有限正弦和上界及精确整数证书，适合在开展相位搜索前核对可用增益预算。

## Attribution and license

- **Adapted data**, from the Goldbach project contributors' public verified [Task647b6b0fc8cb8af726d26c3b](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ff25fed9b65c0043b519e313b27b34270da892d4/lean/Conjectures/Cuts/Task647b6b0fc8cb8af726d26c3b.lean), specifically `G6HeightData.ordinates`.
- Upstream commit: `ff25fed9b65c0043b519e313b27b34270da892d4`; source SHA-256: `8e86ef2ef827885d508147d81f347815a1e5d982a5bb940a10812e852dd24ee5`.
- The upstream file contains no separate per-file copyright notice. Its project license is Apache-2.0; the complete short license notice is preserved below and in the module header. The repository [LICENSE](../../LICENSE) supplies the license terms.
- The reciprocal caps and finite-model envelope proofs are new pure-Mathlib certificates. No upstream task proof is copied or imported.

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

## API and scope

See the [module](../../lean/GoldbachCircleToolkit/FinitePhaseEnvelopeKit.lean) and [example](../../lean/Examples/FinitePhaseEnvelopeKitDemo.lean). All definitions and lemmas are in `GoldbachCircleToolkit.FinitePhaseEnvelope`.

- `valid`, `reciprocal_cap`: check a positive height encoding and its integer reciprocal cap.
- `mass_le`: sum the caps for any valid list.
- `gain_le_mass`: uniform upper envelope for any valid list and real phase.
- `finite_gain_cap`: the conservative public-data cap.

The result does not certify the input heights as new zeros, does not claim that the envelope is attained, and does not bound an actual complete zero contribution. It has no RH/GRH or community-proof dependency. The only direct import is `Mathlib`.

## Model, review and validation

- Model: `gpt-6.1-sol`.
- Harness: DeepSeek Harness `0.2.3-alpha.3`.
- Human review: publication scope authorized; no human line-by-line proof review claimed.
- A separate AI reviewer checked every public height/cap, its minimality and exact sum, and the original proof bodies. Integration retains those bodies unchanged; the public API example and documentation are new integration files.
- Reproduce affected-declaration axiom audits using `scripts/verify_full_mathlib.py` with `--allowed-axioms propext,Classical.choice,Quot.sound`, and export using `scripts/to_delivery_fragment.py --module FinitePhaseEnvelopeKit --repo UPSTREAM --drop-header --out OUT`.
- The PR records the actual command results against Lean 4.36.0 and the pinned Mathlib commit. Local validation does not constitute maintainer acceptance or an upstream research-task verdict.
