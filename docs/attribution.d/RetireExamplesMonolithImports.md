# Attribution Shard: `RetireExamplesMonolithImports`

- **组件路径**：[`lean/Examples.lean`](../../lean/Examples.lean)（零导入冻结分片索引桩，Part 2/2）
- **性质与来源**：纯架构解耦迁移（Adapted / Monolith Import Retirement，Part 2/2，紧随 Part 1/2 PR `#309` 合入）。原 [`lean/Examples.lean`](../../lean/Examples.lean) 中的 47 个历史模块导入与全部端到端示例声明已在 Part 1/2（PR `#309`）中完整迁移至 `lean/Examples/Legacy*Demo.lean` 八个独立子命名空间分片；各具体模块归属见 [`ATTRIBUTION.md`](../../ATTRIBUTION.md) 与 `docs/attribution.d/`，文件头完整保留上游 `Copyright (c) 2026 Crescent12138` 通知。本分片将 [`lean/Examples.lean`](../../lean/Examples.lean) 切换为零 `Mathlib`/`GoldbachCircleToolkit` 导入的轻量级分片注册索引桩，彻底切断单模块修改在 CI Gate 5 中触发全量传递闭包 `leanchecker -v Examples` 导致的 7 GB Runner OOM 陷阱，同时保持工具目录与文档中所有指向 `lean/Examples.lean` 的引用有效。
- **许可与公理边界**：遵循 [Apache-2.0](../../LICENSE) 许可发布；[`lean/Examples.lean`](../../lean/Examples.lean) 仅使用 Lean 4 核心 `Init` 前奏与 `rfl` 定义相等核验（零外部导入、空公理集 `∅`、零 `sorry`）。
- **生成工具与人工复核声明**（[`CONTRIBUTING.md`](../../CONTRIBUTING.md) §8）：
  - 生成模型：`Gemini 4 Carbon`
  - Harness：`Antigravity`
  - 复核范围：核验 `lean/Examples.lean` 零导入桩在锁定 `leanprover/lean4:v4.36.0` 工具链下通过编译、纯内核零公理审计与独立 `leanchecker -v Examples` 重放，且全仓目录引用与相对内链检查零破坏。
