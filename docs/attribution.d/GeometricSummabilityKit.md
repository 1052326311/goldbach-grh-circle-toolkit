# GeometricSummabilityKit

[模块](../../lean/GoldbachCircleToolkit/GeometricSummabilityKit.lean) · [调用示例](../../lean/Examples/GeometricSummabilityKitDemo.lean) · [许可证](../../LICENSE)

**性质：独立原创。** 本模块由本 PR 独立形式化，未改编自上游 `goldbach-proofs`、`lsernau/grh-lean` 或任何第三方仓库的代码；无外部公理，`#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`。

**内容。** 若 `|a n| ≤ C · l^n`，其中 `0 ≤ C`、`0 ≤ l < 1`，则对**任意** `p > 0`，级数 `∑ |a n|^p` 收敛，且有显式尾界

`∑' n, |a n|^p ≤ C^p / (1 − l^p)`。

证明思路：`l^p < 1`（对 `0 ≤ l < 1`、`p > 0` 成立），故 `∑ (l^p)^n` 收敛；逐项 `|a n|^p ≤ (C·l^n)^p = C^p·(l^p)^n` 后比较即可。模块另附一条把几何支配写成存在量词形式的一般推论 `summable_abs_rpow_of_exists_geometric_bound`，适用于只知道"存在某个几何支配序列"的情形。

**来源说明（诚实性）。** 本模块的通用事实是在攻关一个**现已关闭**的 Goldbach 研究台任务时提炼的：该任务的题面与接受证明均已公开发布，本文件不含该任务的任何参数形状或原始命题。经确认该任务不处于 `open` / `submitted` 状态，符合 [`CONTRIBUTING.md`](../../CONTRIBUTING.md) §7 的保密边界与 §9 的诚实性要求。

**生成声明。** 生成模型：deepseek-flash；Harness：DeepSeek Harness。人工复核：逐条核对本地 `lake env lean` 编译（零警告）与 `#print axioms` 输出，PR 描述的检查命令附真实退出码。