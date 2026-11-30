# Authorship & Attribution / 原创与上游来源归属说明

本仓库严格区分**我们独立编写的代码/证明**与**上游平台及社区作者的工作**。

This repository explicitly distinguishes between **components authored independently by us** and **upstream / community works created by others**.

---

## 1. 本仓库中由我们独立原创的部分 / Independently Authored by Us

| 文件 / 模块 | 性质 | 说明 |
| :--- | :--- | :--- |
| `lean/GoldbachCircleToolkit/FareySobolevKit.lean` | 原创 Lean 4.36.0 代码（纯 Mathlib） | 从零独立编写：无平方因子 Euler 乘积倒数和上界、完整 Farey 序列剖分（含 Bézout 后继与区间积分切分）、复值区间积分 Cauchy–Schwarz、FTC $L^2\text{--}H^1$ 逐点界、三角多项式 Parseval、以及 Farey 弧上的 Gallagher–Sobolev 短窗口包络。零外部公理，仅依赖 `[propext, Classical.choice, Quot.sound]`。 |
| `lean/GoldbachCircleToolkit/GreedyHittingSet.lean` | 原创 Lean 4.36.0 代码（纯 Mathlib） | 从零独立编写：基于 `Finset` 双重计数归纳的确定性贪心命中集引理（`greedy_hitting_set`），可在零概率论依赖下替代加性组合与稀疏基构造中的 Erdős 概率法。 |
| `lean/GoldbachCircleToolkit/AnalyticTricksKit.lean` | 精简重构的纯 Mathlib Lean 4.36.0 工具模块（启发来源见第 2 节致谢） | 提炼自 `goldbach-proofs` 主干已合并证明的三大高频纯 Mathlib 技巧：可数相位同时回归、零三角函数单位圆/单位根下界、`AddCircle 1` 卷积核代数与指数倾斜 Dirichlet 核。零外部公理，仅依赖 `[propext, Classical.choice, Quot.sound]`。 |
| `docs/MASTER_TECHNIQUES_HANDBOOK.md` | 内部工具书与精读笔记（致谢上游启发模块） | 滚动记录对 `goldbach-proofs` 主干社区大佬证明的精读简化笔记、证明模式提炼与路线启发。 |
| `lean/Examples.lean` | 原创 Lean 4.36.0 调用示例（纯 Mathlib） | 独立编写的 3 个端到端示例（`fareyUnitIntegralOrderThree`、`shortWindowSobolevDemo`、`greedyHittingSetDemo`），演示上述两个纯 Mathlib 模块的直接调用。 |
| `verify.py` | 原创一键复验脚本 | 自动检测 `goldbach-proofs/lean` 缓存，将 `FareySobolevKit`、`GreedyHittingSet`、`Examples` 编译至临时目录并对 6 条公开声明执行 `#print axioms` 严格白名单核验。 |
| `scripts/build_grh_stub.py` | 原创工程脚本（内嵌上游签名镜像） | 本地增量编译加速桩生成器本身由我们独立编写；其生成的 `Statements.lean` / `Main.lean` 5 条命题签名镜像自上游 `lsernau/grh-lean`（见下方第 2 节致谢）。 |
| `scripts/compile_fast.py` | 原创工程脚本 | 基于缓存 `LEAN_PATH` 与分层本地 `.olean` 的秒级增量类型检查脚本。 |
| `scripts/verify_full_mathlib.py` | 原创工程脚本 | 提交前全量 `import Mathlib` 注入模拟、`#print axioms` 严格公理白名单检查与 LF 行尾校验工具。 |
| `scripts/check_guards.py` | 原创薄封装脚本（调用上游守卫） | CLI 封装脚本由我们独立编写；其内部调用的 `tools/goldbach.py` 与 `.github/scripts/outside-guard.mjs` 均为上游 `CGandGameEngineLearner/goldbach-proofs` 原作（见下方第 2 节）。 |
| `scripts/assemble_module.py` | 原创工程脚本 | 多文件分层 `.lean` 合并为严格 LF 单文件的通用拼装器（含导入剥离与命题 SHA-256 校验）。 |
| `scripts/scan_open_gaps.py` | 原创工程脚本 | 基于本地 `gaps.json` 的未解决任务扫描与社区模块传递依赖闭包（`comm_deps`）计算脚本。 |
| `docs/LINNIK_GRH_ROADMAP.md` | 原创题库路线分析文档 | 结合社区 PR `#7017` / Discussion `#7018`（Ruelle 转移算子）与主干 `Main`（GRH）底座，对 2026-12-01 实时题库逐题核验形成的可解路线图与硬障碍排查说明。 |
| `docs/WINDOWS_WORKFLOW.md` | 原创工程文档 | Windows 下 `gh` 代理变量清理、`GODEBUG=http2client=0`、多工作区本地克隆复用等实战笔记。 |

> **附：已在主干公开合并的我们独立完成的 GRH 底座模块（不在本仓库重复拷贝）**
> - `lean/Conjectures/Goldbach/FrontierSqrtModulusArcBand.lean`（已在 `CGandGameEngineLearner/goldbach-proofs` `main` 合并，对应任务 `L-goldbach-frontier-sqrt-modulus-arc-band`）：其中 4,161 行的高斯 Plancherel、平滑/尖锐乘法差分、离散方差桥接与平方根模长 $L^2$ 能量定理 `per_denominator_energy_sqrt` 为我们独立编写，但构建于上游社区模块 `Conjectures.Goldbach.FrontierGrhMediumZones` 与无条件 GRH 底座 `Main` 之上（见下方致谢）。

---

## 2. 他人 / 上游与社区的工作（非我们原创，完整致谢）/ Upstream & Community Works (By Others)

本仓库**不包含**任何第三方源码拷贝，但在工作流与参考中依赖或对接了以下他人成果，特此明确标注：

| 项目 / 模块 | 作者 / 来源 | 与本仓库的关系 |
| :--- | :--- | :--- |
| **`CGandGameEngineLearner/goldbach-proofs`** 协作平台、`tools/goldbach.py`、`.github/scripts/outside-guard.mjs`、`gaps.json`、`CheckLemma` | `CGandGameEngineLearner/goldbach-proofs` 维护团队 | 上游评测平台与 CI 守卫基础设施。`scripts/check_guards.py` 仅在本地调用用户 checkout 中的这些上游脚本，**并非我们编写**。 |
| **`lsernau/grh-lean`**（已迁移入 `goldbach-proofs` 的 `Main` / `Statements` / `Lib.*` / `New.*`） | `lsernau` 及迁移团队 | 提供了无条件 GRH 形式化证明及 `LFunction_eq_zero_re` 等 5 条主定理声明。`scripts/build_grh_stub.py` 仅在本地生成用于快速迭代的同构签名桩（绝不提交），其命题类型签名完全归属于 `lsernau/grh-lean`。 |
| **`Conjectures.Goldbach.FrontierGrhMediumZones`** | `goldbach-proofs` 社区上游作者 | 提供了 GRH 中等模长圆法底座（包括 `GoldbachGRHPrimeError.twisted_prime_interval`、`GoldbachGRHSignedModel`、`GoldbachGRHWindow` 等）。本仓库的纯 Mathlib Lean 模块**不依赖**此文件；我们在主干上已验收的 `FrontierSqrtModulusArcBand.lean` 构建于其上。 |
| **PR `#7017` / Discussion `#7018` (`research/linnik-direct-signed-ruelle/`)** | `goldbach-proofs` 社区作者 | 提供了带符号 Ruelle 转移算子与 3-模直接 Linnik 底座（见上游 PR `#7017` 与讨论 `#7018`）。本仓库不拷贝其代码，仅在 `docs/LINNIK_GRH_ROADMAP.md` 中结合其接口与主干 GRH 底座进行题库路线分析。 |
| **`Conjectures.Cuts.Refute4e48e364488d66608d49c449`、`DigitSetIntrinsicSquareRoot`、`PrimeSquareDenominatorCancellation`、`BinaryShiftSimultaneousRichness`** | `goldbach-proofs` 主干已合并证明的社区作者 | 为 `AnalyticTricksKit.lean` 与 `docs/MASTER_TECHNIQUES_HANDBOOK.md` 第 1 期提供了核心技巧启发（Kronecker 相位回归、平行四边形相位亏损与零三角单位根下界、指数倾斜 Dirichlet 核与 `g_mul` 卷积不等式、素数幂修剪）。本仓库仅收录精简重组后的纯 Mathlib 通用引理并明确标注来源。 |
| **`Mathlib` (`v4.36.0`)** | Lean Community / Mathlib Contributors | 所有 Lean 模块的基础数学库。 |

---

## 3. 保密与非剧透声明 / Confidentiality Notice

本仓库**不包含**任何尚处于 `open` 或 `submitted/checking` 状态的 `goldbach-proofs` 任务证明文件或特定题目的剧透代码；仅开源通用的纯 Mathlib 数学基础设施与开发/验真工程脚本。
