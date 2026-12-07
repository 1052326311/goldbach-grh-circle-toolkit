# IntervalOverlapKit

[模块](../../lean/GoldbachCircleToolkit/IntervalOverlapKit.lean) · [调用示例](../../lean/Examples/IntervalOverlapKitDemo.lean) · [许可证](../../LICENSE)

**性质：独立原创。** 本模块由本 PR 独立形式化，未改编自上游 `goldbach-proofs`、`lsernau/grh-lean` 或任何第三方仓库的代码；无外部公理，`#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`。

**内容。** 对实数区间 `(a, b]` 与 `(x, y]`，用 `overlap a b x y = max 0 (min b y − max a x)` 表示交长（不使用测度论）。模块给出：

* `overlap_eq`：交长是势函数 `t ↦ max 0 (min b t − a)` 的增量，因此 `overlap_split` 可加；
* `sum_overlap_eq`：对单调分划 `g 0 ≤ g 1 ≤ ⋯ ≤ g n`，若 `(a, b] ⊆ (g 0, g n]`，则各段交长之和恰为 `b − a`；
* `sum_fin_le`：`Fin` 索引的前缀和化为 `range` 和（带依赖 `if`），以及由它得到的截断望远镜 `sum_prefix_telescope_nat`。

这些是重排/优序（majorization）论证的基本零件：当两族区间分别铺满同一段时，交长矩阵的行和、列和可由望远镜恒等式直接算出。

**来源说明（诚实性）。** 本模块的通用事实是在攻关一个**现已关闭**的 Goldbach 研究台任务时提炼的：该任务的题面与接受证明均已公开发布，本文件不含该任务的任何参数形状或原始命题。

**生成声明。** 生成模型：deepseek-flash；Harness：DeepSeek Harness。人工复核：逐条核对本地 `lake env lean` 编译（零警告）与 `#print axioms` 输出，PR 描述的检查命令附真实退出码。