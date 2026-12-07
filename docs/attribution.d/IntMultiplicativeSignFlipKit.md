# IntMultiplicativeSignFlipKit

[模块](../../lean/GoldbachCircleToolkit/IntMultiplicativeSignFlipKit.lean) · [调用示例](../../lean/Examples/IntMultiplicativeSignFlipKitDemo.lean) · [许可证](../../LICENSE)

**性质：独立原创。** 本模块由本 PR 独立形式化，未改编自上游 `goldbach-proofs`、`lsernau/grh-lean` 或任何第三方仓库的代码；无外部公理，`#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`。

**内容。** 记 `v₂ n` 为 `n` 中 `2` 的指数，定义 `signFlip n = n · (−1)^(v₂ n)`（即 2-adic 指数为奇时取负）。模块证明：它保持绝对值、是乘性的（`signFlip (ab) = signFlip a · signFlip b`）、是对合的，因而给出 `ℤ` 乘法幺半群的一个自同构 `signFlipEquiv : ℤ ≃* ℤ`。该自同构把 `2` 送到 `−2`，所以不是恒等映射；同时它不保加法（`signFlip (1+1) = −2 ≠ 2 = signFlip 1 + signFlip 1`），说明 `ℤ` 的乘法自同构群不能由环结构决定。Mathlib 目前没有刻画 `ℤ` 乘法幺半群的自同构群。

**来源说明（诚实性）。** 本模块的通用事实是在攻关一个**现已关闭**的 Goldbach 研究台任务时提炼的：该任务的题面与接受证明均已公开发布，本文件不含该任务的任何参数形状或原始命题。经确认该任务不处于 `open` / `submitted` 状态，符合 [`CONTRIBUTING.md`](../../CONTRIBUTING.md) §7 的保密边界与 §9 的诚实性要求。

**生成声明。** 生成模型：deepseek-flash；Harness：DeepSeek Harness。人工复核：逐条核对本地 `lake env lean` 编译（零警告）与 `#print axioms` 输出，PR 描述的检查命令附真实退出码。