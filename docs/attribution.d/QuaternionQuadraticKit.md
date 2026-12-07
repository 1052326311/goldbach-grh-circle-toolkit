# QuaternionQuadraticKit

[模块](../../lean/GoldbachCircleToolkit/QuaternionQuadraticKit.lean) · [调用示例](../../lean/Examples/QuaternionQuadraticKitDemo.lean) · [许可证](../../LICENSE)

**性质：独立原创。** 模块中的每一条声明都由本 PR 独立形式化，未改编自上游 `goldbach-proofs`、`lsernau/grh-lean` 或任何第三方仓库的代码；无外部公理，`#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`。

**内容。** 对 `ℝ` 上的四元数 `q`，二次式 `q(1−q)` 的四个分量为

- `(q(1−q)).re = q.re(1−q.re) + q.imI² + q.imJ² + q.imK²`；
- `(q(1−q)).imI = (1−2q.re)·q.imI`，`imJ`、`imK` 同理。

因此当 `q(1−q)` 是实四元数且 `q.re ≠ 1/2` 时，`q` 的虚部全为零（即 `q` 是实四元数）。第二组是纯一元的：抛物线 `a ↦ a(1−a)` 在 `(c,1)`（`c>1/2`）上严格递减，值域恰为 `(0, c(1−c))`；即 `0 < t < c(1−c)` 时区间内存在解，取 `a = (1+√(1−4t))/2`。

**来源说明（诚实性）。** 本模块的通用引理是在攻关一个**现已关闭**的 Goldbach 研究台任务时提炼的：该任务的题面已由接受方公开发布，本文件不含该任务的任何参数形状或原始命题。经确认该任务不处于 `open` / `submitted` 状态，符合 [`CONTRIBUTING.md`](../../CONTRIBUTING.md) §7 的保密边界与 §9 的诚实性要求。

**生成声明。** 生成模型：deepseek-flash；Harness：DeepSeek Harness。人工复核：逐条核对本地 `lake env lean` 编译与 `#print axioms` 输出，PR 描述的检查命令附真实退出码。
