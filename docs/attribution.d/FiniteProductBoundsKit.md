# Attribution Shard: `FiniteProductBoundsKit`

- **组件路径**：`lean/GoldbachCircleToolkit/FiniteProductBoundsKit.lean` 与 `lean/Examples/FiniteProductBoundsKitDemo.lean`。
- **性质与许可**：@CCCAUCHY 独立编写的纯 Mathlib Lean 4.36.0 通用实分析乘积估计模块，按 Apache-2.0 发布。零外部公理，仅依赖 `[propext, Classical.choice, Quot.sound]`。
- **内容**：`prod_one_add_le_exp_sum`（`∏ (1 + a i) ≤ exp (∑ a i)`，`0 ≤ a i`）、`prod_one_sub_le_exp_neg_sum`（`∏ (1 - a i) ≤ exp (-∑ a i)`，`a i ≤ 1`），以及 Weierstrass 乘积不等式 `one_sub_sum_le_prod_one_sub`（`0 ≤ a i ≤ 1`、`∑ a i ≤ 1` 时 `1 - ∑ a i ≤ ∏ (1 - a i)`）。
- **与 Mathlib 的关系**：只组合 Mathlib 的 `Real.add_one_le_exp`、`Real.one_sub_le_exp_neg`、`Real.exp_sum` 与 `Finset.prod_le_prod`；Mathlib 没有对应的 `Finset` 打包形式。不复制任何第三方源码。
- **查重记录**：`git grep` 检索 `one_sub_sum`、`prod_one_sub`、`prod.*exp` 未发现同型陈述；工具库现有模块没有乘积型不等式。
- **生成与复核声明**：生成模型：gpt-6.2-astra。Harness：DeepSeek Harness，版本 unknown。人工复核范围：核对三条定理的假设与证明思路、目录与归属分片；静态检查本地通过，Lean 编译与公理审计交由 PR 的 `pr-auto-gate`。
