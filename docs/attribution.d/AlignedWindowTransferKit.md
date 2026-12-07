# Attribution for `AlignedWindowTransferKit`

- **Contributor and license.** `Rongjun-ANU`, Apache-2.0.
- **Module and example.** [AlignedWindowTransferKit.lean](../../lean/GoldbachCircleToolkit/AlignedWindowTransferKit.lean) and [AlignedWindowTransferKitDemo.lean](../../lean/Examples/AlignedWindowTransferKitDemo.lean).
- **Sources.** WeiKun's public Goldbach [aligned-window reduction](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/5055) motivates indexing natural-number blocks by the integer quotient. This independent formalization uses nonnegative weights, allows arbitrary power-scale relations, and turns a capped negative-error sum into a count bound. The module uses only Mathlib.
- **Model and harness.** GPT-6-based Codex assisted the formalization. The exact runtime model identifier was unavailable. The pinned Lean compiler and declaration axiom audit provide the verification evidence.
