# Attribution Shard: `LegacyExamplesSplit`

- **组件路径**：
  - [`lean/Examples/LegacyAdditiveAndResidueDemo.lean`](../../lean/Examples/LegacyAdditiveAndResidueDemo.lean)
  - [`lean/Examples/LegacyArcsAndKernelDemo.lean`](../../lean/Examples/LegacyArcsAndKernelDemo.lean)
  - [`lean/Examples/LegacyExplicitAndCertDemo.lean`](../../lean/Examples/LegacyExplicitAndCertDemo.lean)
  - [`lean/Examples/LegacyHarmonicAndDirichletDemo.lean`](../../lean/Examples/LegacyHarmonicAndDirichletDemo.lean)
  - [`lean/Examples/LegacyLinnikAndCongruenceDemo.lean`](../../lean/Examples/LegacyLinnikAndCongruenceDemo.lean)
  - [`lean/Examples/LegacyOptimizationAndAuditDemo.lean`](../../lean/Examples/LegacyOptimizationAndAuditDemo.lean)
  - [`lean/Examples/LegacyPolynomialAndDispersionDemo.lean`](../../lean/Examples/LegacyPolynomialAndDispersionDemo.lean)
  - [`lean/Examples/LegacySieveAndBuchstabDemo.lean`](../../lean/Examples/LegacySieveAndBuchstabDemo.lean)
- **性质与来源**：纯重构迁移（Adapted / Structural Sharding，Part 1/2）。原 [`lean/Examples.lean`](../../lean/Examples.lean) 中各端到端示例定理由 `@Crescent12138` 与各对应模块原贡献者编写（版权通知 `Copyright (c) 2026 Crescent12138` 已在全部拆分分片文件头逐字保留；各具体模块归属见 [`ATTRIBUTION.md`](../../ATTRIBUTION.md) 与 `docs/attribution.d/`）。本次重构（Part 1/2）在不删改任何原有定理陈述与证明的前提下，将历史共享总表中的 47 个模块导入与全部端到端示例按数学主题与依赖链拆分为 8 个内聚独立子命名空间 `GoldbachCircleToolkitExamples.Legacy*` 分片 `lean/Examples/Legacy*Demo.lean`（Part 2/2 紧随其后将 `lean/Examples.lean` 切换为零导入冻结索引桩），消除单模块修改触发全量传递闭包 `leanchecker -v Examples` 导致的 CI 内存峰值溢出（OOM）。
- **许可与公理边界**：遵循 [Apache-2.0](../../LICENSE) 许可发布；全部 8 个示例分片仅依赖标准公理子集（`propext`、`Classical.choice`、`Quot.sound`），零 `sorry`、零外部或 GRH 公理。
- **生成工具与人工复核声明**（[`CONTRIBUTING.md`](../../CONTRIBUTING.md) §8）：
  - 生成模型：`Gemini 4 Carbon`
  - Harness：`Antigravity`
  - 复核范围：逐项核对原 `lean/Examples.lean` 全部导入与公开/私有声明 100% 完整迁移且无跨模块重名冲突，并在锁定 Lean `4.36.0` 工具链与云端 CI（run `47544393791`）下核验全部 8 个 `Examples.Legacy*Demo` 模块通过编译、纯内核公理审计与 `leanchecker -v` 独立重放。
