# Attribution Shard: `DiskTaylorCoeffKit`

- **组件路径**：[`lean/GoldbachCircleToolkit/DiskTaylorCoeffKit.lean`](../../lean/GoldbachCircleToolkit/DiskTaylorCoeffKit.lean)、[`lean/Examples/DiskTaylorCoeffKitDemo.lean`](../../lean/Examples/DiskTaylorCoeffKitDemo.lean)
- **性质**：**原创** Lean 4.36.0 代码（纯 Mathlib）。
- **与 Mathlib 现有 API 的差异**：Mathlib 的 `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`（Cauchy 估计）要求在球面上有界且在闭包上连续；本模块只假设开球上有界，通过半径 r → 1 取极限得到同样的系数界，并打包为幂级数存在性。
- **来源与许可**：证明方法在 `goldbach-proofs` 研究台任务 `L-goldbach-gas-bounded-disk-cauchy-tempered` 攻关中得出（请注意：该任务已由他人先行核验合入）。本模块不引用上游 `Conjectures.*`，仅依靠 Mathlib 现有 API（`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`、`Complex.hasSum_taylorSeries_on_ball`、`DiffContOnCl`），按 Apache-2.0 许可发布。
- **生成与工具声明**：由 AI agent（DeepSeek Harness，模型 `deepseek-flash`）辅助完成定理化与文档；在 Lean 4.36.0 + 锁定 Mathlib 下编译通过。
- **公理审计**：`exists_powerSeries_of_bounded_unitBall`、`norm_iteratedDeriv_le_of_bounded_unitBall` 及 `diffContOnCl_of_ball` 均为标准三公理。
