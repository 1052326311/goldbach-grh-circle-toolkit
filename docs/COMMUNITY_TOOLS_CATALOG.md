# 弱哥猜与哥德巴赫社区实用工具分类总目录 / Community Tools Catalog

> **快照日期 / Snapshot**: `2026-12-01`（对齐上游 [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) 锁定工具链：Lean `v4.36.0`、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）。
>
> **定位与归属声明**：本文档仅做**导航索引、能力分类、依赖速查与互补选型对照**，**不拷贝**任何第三方 Lean 或脚本源码文件；所有第三方模块与工具的著作权、提交记录和许可证均归原作者及原仓库所有（完整致谢见 [`ATTRIBUTION.md`](../ATTRIBUTION.md)）。
>
> **使用前先看引导**：如果你要按具体数学/工程任务快速挑工具，请直接跳到 **[`TOOLKIT_GUIDE.md`](./TOOLKIT_GUIDE.md)**。

---

## 总览：六大工具分类体系 / Six-Category Taxonomy

| 分类编号 | 类别名称 | 典型适用场景 | 代表性工具（本仓 + 社区） |
| :---: | :--- | :--- | :--- |
| **Cat 1** | **弱哥猜（`1+1+1`）与 GRH / 有限验证适配桥** | 三素数定理、将 `grh-lean` 接到 Platt/FiniteRH、小偶数有限验证衔接与弱结果拆分 | `Migrated/Adapter/`、`calr3/ternary-goldbach` + `RSBounds`、`nisbenz/goldbach-grh-lean`（PR `#7068`）、弱结果拆分（PR `#6932`） |
| **Cat 2** | **圆法主次弧框架、核代数与 Ramanujan 展开** | 主次弧分解、局部模型转移、指数倾斜 Dirichlet 核、Farey 剖分、Fejér 大筛法、Mellin–Plancherel | 官方主干 26 工具模块 + 本仓 `FareySobolevKit` / `AnalyticTricksKit` / `VinogradovReciprocalKit` / `FejerSamplingKit` / `PlancherelMellinPrimeKit` |
| **Cat 3** | **筛法、轮模剩余类、除数欧拉积与素数对提取** | 无平方轮模计数、二维筛权下界、指定剩余类主项与 Vaughan Type-I/II、局部素数对提取 | `SquarefreeWheelResidueBound`、`GsfLogPowerLower` 族、`LocalizedPrimeWeightExtraction` + 本仓 `ArithProgCircleKit` / `FiberGaussCircleKit` / `PrescribedResiduePacketsAC` |
| **Cat 4** | **显式素数分布、RH-Mertens 与中心化 BV** | $\psi/\theta/\text{Mertens}$ 显式界、参数化 RH 接口、$\sigma < 1/2$ 中心化 BV、BMOR 零点和 | `MertensRHLimit`、`CenteredBVSubHalf`、`CenteredTriangleReduction` 族、BMOR 零点和、显式零区域地基 |
| **Cat 5** | **高阶矩、多项式能量、Type-II 格点、Linnik 与数字集** | 多项式 6/8 阶矩、立方弦谱、Linnik 幂和重数与零对角优控、Type-II `(2,3)` 格、数字集 Fourier 峰值、交叉相交族 | `OrderedPowerSumFibers`、`Hua/HughesWooley`、`MomentLadder` 族、`FourDistinctBlockSpectrum`、`Type2*` 七模块簇、`digital-additive` + 本仓 `PolynomialMomentBarrierKit` / `LinnikZeroDiagMajorantKit` / `QuadraticStructuralDecompKit` / `GreedyHittingSet` |
| **Cat 6** | **多 Agent 协作、编译构建、剪枝与提交前核验工程** | 大命题多 Agent 协同、秒级增量编译、静态守卫与 `comm_deps ≤ 16` 检查、20 分钟内核回放预算评估、`.olean` 剪枝 | `goldbach-proof-teams`（PR `#7124`/`#7144`）、`goldbach.py` 修复（PR `#7096`）、`WESSELL0` 审计包、`lean-prune-tools`、`goldbach-agent` + 本仓 `scripts/` 与 `verify.py` |

> **核验状态图例**：
> - ✅ **主干已合入**：源码已在 `goldbach-proofs` `main`（是否可在线上任务中直接 `import` 仍以平台最新 `verified-imports.json` 为准）。
> - 🟡 **PR/讨论在审**：已公开提交并通过作者本地 Lean 4.36.0 核验，处于社区审阅或待入受信索引阶段。
> - 📦 **外部独立仓 / Gist**：独立仓库或 Gist 开源，通过固定 commit 与本地/CI 脚本复现。

---

## Cat 1：弱哥猜（`1+1+1`）与 GRH / 有限验证适配桥

聚焦于**三素数弱哥德巴赫猜想、弱陈氏/弱结果拆分、以及将 `lsernau/grh-lean` 无缝对接到各类显式/有限前提接口**的桥梁工具。

| 工具 / 模块 | 作者 & 来源 | 核心能力与公开声明 | 依赖与核验状态 |
| :--- | :--- | :--- | :--- |
| **`Migrated/Adapter/GRH.lean`** | `@NanachiKyubey` · `goldbach-proofs` `lean/Migrated/Adapter/GRH.lean` | 将无条件 `grh-lean`（`Main`）直接转化为 `calr3` 弱哥猜的 `PlattGRH`（`plattGRH_of_grh`）与任意高度 `RSBounds.Goals.FiniteRH A`（`finiteRH_of_grh`、`finiteRH_rs75`），导出消除 `PlattGRH` 后的 `ternary_goldbach_large_of_grh`（$n \ge 10^{27}$）与 `ternary_goldbach_of_grh` | ✅ 主干已合入；仅标准三公理 |
| **`Migrated/Adapter/SmallEvenInputBinaryGoldbach.lean`** | `@NanachiKyubey` · `goldbach-proofs` `lean/Migrated/Adapter/SmallEvenInputBinaryGoldbach.lean` | 统一 `Visio-Vanitas` `k2` 的严格上界前提 `SmallEvenPremise`（$N < 4\cdot 10^{18}$）与 `calr3` 的闭上界前提 `BinaryGoldbachInput`（$N \le 4\cdot 10^{18}$）：提供 `binaryGoldbachInput_of_k2SmallEven` 与无端点版 `binaryGoldbachInput_of_k2SmallEvenLe` | ✅ 主干已合入；仅标准三公理 |
| **`calr3/ternary-goldbach` + `Garald1/RSBounds`** | `@calr3` & H. A. Helfgott · `lean/Migrated/calr3/ternary-goldbach` | Helfgott 三素数定理完整工具基建：<br>• `Ladder/`：至 $10^{27}$ 的 $2.54\times 10^8$ 阶 Proth 素数阶梯（`3^((c-1)/2) ≡ -1 mod c`，纯内核 `decide +kernel` 验证，无 `native_decide`）；<br>• `Prelim/PsiSieve*`：`[12, 5\cdot 10^7)` 内核位筛验证 $\psi/\theta$；<br>• `Helfgott/`：光滑核 $\eta_+, \eta_*$ 与圆法显式主次弧；<br>• `RSBounds`：`PsiCert`（$[1500, 10^{10}]$ 满足 $|\psi(x)-x|\le 0.8\sqrt{x}$）、`MoebiusCert`、Ramaré `0.03/\log x` 与前 29 个零点证书 | ✅ 已迁移至 `Migrated/`，2,439 模块，仅标准三公理 |
| **`nisbenz/goldbach-grh-lean`（Waves 0–64）** | `@eequaled` · PR [`#7068`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7068) & [`nisbenz/goldbach-grh-lean`](https://github.com/nisbenz/goldbach-grh-lean) | 显式 GRH 弱哥猜 + 二元哥猜例外集工具箱（69 个 Lean 4.36.0 模块）：<br>• `Goldbach.FiniteMillion`：纯内核验真 $4 \le n \le 10^6$ 全部 499,999 个偶数；<br>• `Goldbach.GrhPlattBridge`：`lsernau/grh-lean` 到 Platt GRH 的陈述级桥接；<br>• `attack/`：验证优先攻击框架（claim/blocker 图谱、`goldbach_adapter.py`、60 位区间算术复算器） | 🟡 Open PR `#7068`；Lean 4.36.0 零 `sorry`、零 `native_decide` |
| **弱结果拆分 #1（`weak-chen-bounds` + 有限左锚覆盖）** | `@NanachiKyubey` · PR [`#6932`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6932) | 面向弱陈氏 `1+1.7693`、孪生 `1-1.715218` 与 $4\cdot 10^{18}$ 以上左锚有限区间覆盖的标准化拆题接口与复用模板 | ✅ 主干已合入 |
| **无外部计算前提的有限轮筛 `FiniteG3`（$1+3$ 至 $2.59\times 10^{19}$）** | `@SomeoneKong` · [`Visio-Vanitas/buchstab-switching` PR `#27`](https://github.com/Visio-Vanitas/buchstab-switching/pull/27) & PR `#18` | 源自 `goldbach-proofs` 轮模素数表框架：不枚举偶数，用模 `30030` 十二基类素数表 + 整数化 Richert 权重，在纯 Lean 内核（零 `native_decide`）无条件证完 $4 \le N \le 2.59\times 10^{19}$ 的 `1+3`（PR `#18` 证完 $1+4$ 至 $4.35\times 10^{19}$），可彻底消除小偶数段外部算力前提 | 📦 外部仓 PR；纯 Mathlib 零 `sorry` |

---

## Cat 2：圆法主次弧框架、核代数与 Ramanujan 展开

### 2.1 上游主干 26 个官方可导入圆法工具模块

来自 `goldbach-proofs` 主干笔记 [`research/notes/goldbach-import-tools-2026-11-29.md`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/research/notes/goldbach-import-tools-2026-11-29.md)、[`goldbach-ramanujan-expansion-2026-11-30.md`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/research/notes/goldbach-ramanujan-expansion-2026-11-30.md) 与 [`goldbach-model-transfer-2026-11-30.md`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/research/notes/goldbach-model-transfer-2026-11-30.md)（全部在 Lean `v4.36.0` 通过 `lake build`、`check_goldbach_tool.py` 与三公理审计）：

| 子组 | 模块名（`Conjectures.Goldbach.*`） | 核心能力 | 社区依赖 |
| :--- | :--- | :--- | :---: |
| **纯 Mathlib 卷积与相位基础**（9 个） | `RepresentationWeightBridge`、`ConvolutionBasics`、`ConvolutionAlgebra`、`PhasePeriodicity`、`PrimeWeightBasics`、`MajorArcResidueSplit`、`LogPowerLittleO`、`RamanujanSumBasics`、`HarmonicBounds` | 素数对计数与对数权卷积夹逼；任意权卷积代数与 Cauchy–Schwarz；相位 `E` 与指数和 `S` 周期恒等式；剩余类拆分 `Sres`；`n^a (log n)^m = o(n)`；Ramanujan 和 `cR` 除数展开（注意 `cR 1 k = 2` 退化）；调和和精确上下界（`harm n ≤ log n + 5/6`） | **0** |
| **主次弧双线性与单点判据**（9 个） | `MinorBilinearSupport`、`MajorBilinearSupport`、`WeightArcSplit`、`MinorMarginToGoldbach`、`MajorUpperToGoldbach`、`HighWeightMajorUpperToGoldbach`、`HighWeightMajorUpperFromFull`、`BudgetLittleO`、`FullGoldbachFromMinor` | 任意截断 `K` 的主/次弧双线性分解与低段显式预算；任意权主次弧等价；$K+1 \le n^{1/3}$ 时总预算 `o(n)`；将有限核验 + 主弧下界 + 带符号次弧下界拼成全体偶数接口 | **1–9** |
| **主弧局部模型与 Ramanujan 转移链**（8 个） | `RamanujanSumBounds`、`MajorArcLocalModel`、`MajorArcResidueModel`、`ResidueDiagonalSplit`、`ResidueASumRamanujan`、`MajorArcTotalExpansion`、`MajorArcRamanujanExpansion`、`MajorArcModelTransfer` | `‖cR q k‖ ≤ gcd(q,k)`；`2 Q(n)^2 < n` 下主弧精确裁剪分解与边界误差；按约化分子求和得 Ramanujan 模型 `ramModel`；局部模型逼近 `‖S(a/q+β) - M(β)‖ ≤ e` 精确转移至奇异级数主项 `cR q n · M^2` 与显式误差 | **1–10** |

### 2.2 本仓自有纯 Mathlib 圆法与解析引擎（0 社区依赖，全量 `verify.py` 通过）

| 本仓模块（`lean/GoldbachCircleToolkit/`） | 核心能力（与上游 26 模块高度互补） |
| :--- | :--- |
| [`FareySobolevKit.lean`](../lean/GoldbachCircleToolkit/FareySobolevKit.lean) | 完整 $[0,1]$ Farey 序列剖分（含 Bézout 后继与区间积分切分）、无平方 Euler 乘积上界、以及 Farey 弧上的 Gallagher–Sobolev 短窗口包络 `short_window_sobolev_envelope` |
| [`AnalyticTricksKit.lean`](../lean/GoldbachCircleToolkit/AnalyticTricksKit.lean) | Kronecker/Bohr 可数相位同时回归（显式公式证伪神器）、零三角函数单位圆亏损、以及**指数倾斜 Dirichlet 核 `tiltedDirichletKernel`**（绕开 Perron 阶跃积分） |
| [`VinogradovReciprocalKit.lean`](../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean) | 纯 `AddCircle 1` 球堆积法（无需排序）证明完整 **Vinogradov 倒数和引理 `vinogradov_reciprocal_sum`**（次弧与双线性 Type-I/II 心脏） |
| [`FejerSamplingKit.lean`](../lean/GoldbachCircleToolkit/FejerSamplingKit.lean) | Fejér 核精确三角展开与二次衰减界、以及面向**任意有限测度 $\mu$** 的 Sobolev–Gallagher 大筛法采样 `circlePoly_measure_sampling` |
| [`PlancherelMellinPrimeKit.lean`](../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean) | 具体积分版 $L^1 \cap L^2$ Plancherel 等距、复 Mellin–Laplace 变换、竖直 Gamma 能量及二阶矩、以及 1 行 von Mangoldt 素数幂修剪桥 `exists_prime_pair_of_mangoldtConv_gt` |

---

## Cat 3：筛法、轮模剩余类、除数欧拉积与素数对提取

| 工具 / 模块 | 作者 & 来源 | 核心能力与公开声明 | 社区依赖 | 状态 |
| :--- | :--- | :--- | :---: | :---: |
| **`SquarefreeWheelResidueBound`** | `@fuck-tecent` · PR [`#7147`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7147) | 推广固定轮模证书到任意无平方轮模 $W \ge 2$ 与目标 $n$：$W \cdot \#U(W,n) \le \varphi(W)^2 \prod_{p\mid\gcd(W,n)} \frac{p}{p-1}$，含 CRT 单射与因子乘积辅助引理 | **0** | 🟡 Open PR |
| **`GsfLogPowerLower`** | `@Xiaobai-cat` · PR [`#6695`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6695) / 讨论 `#6696` | 奇无平方二维筛权和 $G_{\mathrm{sf}}(z) = \sum_{k\le z\text{ 奇无平方}}\prod_{p\mid k}\frac{2}{p-2}$ 的无条件刀锋下界：$\forall \eta > 0,\; G_{\mathrm{sf}}(z) \ge c(\log z)^{2-\eta}$（含定指数 `1.7` 实例） | **0** | 🟡 Open PR |
| **`DivisorEulerProducts`** | `@Xiaobai-cat` · PR [`#6681`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6681) / 讨论 `#6682` | 二维筛法局部权重 $g(k)=\prod_{p\mid k}\frac{2}{p-2}$ 的乘性、除数拆解、Euler 乘积与 Rankin 尾估计 | **0** | 🟡 Open PR |
| **`PrimeHarmonicAsymptotic`** | `@Xiaobai-cat` · PR [`#6678`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6678) / 讨论 `#6679` | 由 `Chebyshev.theta` PNT + Abel 求和证明 $|\sum_{p\le y} 1/p - \log\log y| \le \frac{1}{10}\log\log y$ 及双侧 Mertens 乘积窗 $\prod_{5\le p\le y}(1-2/p)$ | **0** | 🟡 Open PR |
| **`ConditionalSurplusAssembly`** | `@Xiaobai-cat` · PR [`#6683`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6683) / 讨论 `#6684` | 参数化解析覆盖前提 → 5 幂盈余冻结命题的条件总装模板 | 轻量 | 🟡 Open PR |
| **`LocalizedPrimeWeightExtraction`** | `@MorningStar0709` · PR [`#6868`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6868) / 讨论 `#6876` | 对任意有限集 `I : Finset ℕ` 与非素数处为零的权 `w`，局部卷积 $\sum_{p\in I} w(p)w(n-p) > 0 \implies \exists p\in I,\; p, n-p$ 均素 | **0** | 🟡 Open PR |
| **本仓 `ArithProgCircleKit` + `FiberGaussCircleKit` + `PrescribedResiduePacketsAC`** | 本仓独立原创（[`lean/GoldbachCircleToolkit/`](../lean/GoldbachCircleToolkit/)） | 指定剩余类一致 Vaughan Type-I 界、一般模单位纤维 Plancherel 恒等式与 $q$-缩放 GRH $N^{1/3}$ 配平、全模互素奇异级数一致下界 $> 1/2$（奇模 $> 1$）与模 $q$ 精确 Vaughan 恒等式 | **0** | ✅ 本仓 `verify.py` 全通 |

---

## Cat 4：显式素数分布、RH-Mertens 与中心化 BV

| 工具 / 模块 | 作者 & 来源 | 核心能力与适用边界 | 社区依赖 | 状态 |
| :--- | :--- | :--- | :---: | :---: |
| **`MertensRHLimit`** | `@COH2357` · 讨论 [`#7128`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7128)（PR `#7131`） | 以 `hRH` 为显式参数（**不直接 import GRH 巨库**），证 $x \ge 10^{19}$ 处 $|\sum_{p\le \lfloor x\rfloor} 1/p - (\log\log x + M_0)| \le 10^{-6}/\log x$ 及锋利版 $\le (0.3\log x + 0.6)/\sqrt{x}$。*边界：不适用于 $[10^{12}, 10^{19}]$* | 5（均已受信） | 📦 讨论 & Gist 公开 |
| **`CenteredBVSubHalf`** | `@minjie703-lab` · PR [`#6924`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6924) | 对任意固定 $\sigma < 1/2$ 证中心化最坏剩余类 Bombieri–Vinogradov：$\sum_{q\le X^\sigma} \max_{(a,q)=1} |\psi(X;q,a) - \psi_{\mathrm{coprime}}(X,q)/\varphi(q)| \le C X/(\log X)^A$（关键一步 `centered_le_two_endpoint`） | **1** (`UnconditionalShort`) | 🟡 Open PR |
| **`CenteredTriangleReduction` / `CenteredTriangleRhBound` / `RhPsi1Explicit`** | `@wuduanduan` · PR [`#6677`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6677) | 中心化 von Mangoldt 三角双和 $\sum (\Lambda(a)-1)(\Lambda(b)-1)$ 精确归约至单和 $\sum (\Lambda(a)-1)(\psi(N-a)-(N-a))$，配套显式 RH 界与 $\psi_1$ 显式误差 | **0–2** | 🟡 Open PR |
| **BMOR 显式加权零点和 & 显式零区域地基** | `@Marscarponetomako` (PR [`#6149`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6149)) / `@zzxxyy2007` (PR [`#6867`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6867)) | BMOR 显式加权零点和参考证明；显式零区域与 Mertens 常数求值地基 | Research 工件 | 🟡 参考工件 |
| **严格素数和端点判据与 Mertens 分段误差归约** | `@yousizaitianqiong` · PR [`#7110`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7110) | 严格素数和端点判据，并将 Mertens 分段误差界做清晰归约 | Open PR | 🟡 Open PR |

---

## Cat 5：高阶矩、多项式能量、Type-II 格点、Linnik 与数字集

| 子方向 | 工具 / 模块 | 作者 & 来源 | 核心能力与公开声明 | 社区依赖 | 状态 |
| :--- | :--- | :--- | :--- | :---: | :---: |
| **Linnik 二幂移位** | **`OrderedPowerSumFibers`** | `@cyanseek` · PR [`#7091`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7091) / 讨论 `#7093` | 任意底数 $b\ge 2$、长度 $r$ 的幂和有序表示重数统一上界 $r!\prod_{j=1}^r(1+\lfloor\log_b j\rfloor)$；**$r=6,b=2$ 从 518,400 锐减至 77,760**（可直连 `#7134` 丰富位移计数） | **0** | 🟡 Open PR |
| **Linnik 二幂移位** | **本仓 `LinnikZeroDiagMajorantKit`** | 本仓独立原创（[`LinnikZeroDiagMajorantKit.lean`](../lean/GoldbachCircleToolkit/LinnikZeroDiagMajorantKit.lean)） | 偶/奇二幂单一项 $G_0^a G_1^b$ 的严格正偶移位零对角 Parseval（零对角恒为 0）、零对角上界筛接入、以及允许 $\operatorname{Re}(H)$ 逐点取负的带符号 `L² + Re(H)` 次弧优控桥 | **0** | ✅ 本仓全通 |
| **多项式高阶矩 & 障碍** | **`HuaCubicIntervalEighthMoment` / `HughesWooleyCubicEighthMoment`** | `@m-rui001` · PR [`#6875`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6875) / `#6847` / `#6849` | 三次整系数多项式的区间 Hua 8 阶矩 $I_8 \ll N^{5+\varepsilon}$、任意支撑 $A \subseteq [1,M]$ 的 Hughes–Wooley 8 阶矩 $I_8(P,A) \ll M^{1+\varepsilon}|A|^4$ 及稀疏双参数 $L^6/L^8$ | 极轻 | 🟡 Open PR |
| **多项式高阶矩 & 障碍** | **`MomentLadder` / `CubicPairSumFibre` / `GmUnsmoothingReduction`** | `@Slouchwind` · 讨论 `#6863` / `#6670` / `#6664` | 有限指标集矩阶梯、立方对和纤维计数与去平滑归约模块 | 待审模块 | 🟡 待审 |
| **多项式高阶矩 & 障碍** | **`FourDistinctBlockSpectrum` / `RatioChordAndGcdBudget`** | `@Flatseafly` · 讨论 `#7063` / `#7078`（[`goldbach-eighth-moment-notes`](https://github.com/Flatseafly/goldbach-eighth-moment-notes/tree/feat/cubic-spectrum-chord-toolkits)） | 多块交叉八次矩去对角化、有限域对称谱、立方弦有限差分、比例弦与 GCD 预算 | **0** | 📦 外部仓 0 `sorry` |
| **多项式高阶矩 & 障碍** | **本仓 `PolynomialMomentBarrierKit` + `QuadraticStructuralDecompKit`** | 本仓独立原创（[`lean/GoldbachCircleToolkit/`](../lean/GoldbachCircleToolkit/)） | 全 $r\ge 2$ 通用二次黑盒矩 $1/2$ 障碍、修复版贪心重整除纤维剥离 `heavy_divisor_fiber_peeling`、以及平移等差类无共振分母判据 `shiftedAP_quadSum_inj_of_res_denom` | **0** | ✅ 本仓全通 |
| **Type-II 双线性 `(2,3)` 格** | **`Type2BlockSieve` / `Type2NonzeroLatticeMass` / `Type2ConductorBudget` / `Type2PrimePowerRemoval` / `Type2EffectiveModulusTransfer` / `Type2FourierWindowBound` / `Type2IntegratedResidueBlock`** | `@z1074797591-spec` · 讨论 `#6618` / `#6653` / `#6658` / `#6661` / `#6741` / `#6748` / `#6762` | 成体系的 Type-II 双线性工具簇：偶阶 Bonferroni 分块筛、驻相段非零格频计数、$r=gfk\le B$ 导子预算、素数幂剥离误差 $O(n^{11/12+\varepsilon})$、有效模数转移、带复相位 Fourier 间距窗与周期核整块积分 | **0–1** | 🟡 独立工具待审 |
| **数字受限与组合** | **有理 Fourier 峰值 & 精确数字失配计数** | `@ZanyDReam` · PR [`#7039`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7039) | 缺失零剩余类迫使非零有理 Fourier 峰值 $\ge |P|/(d-1)$；相邻数位分组的首次兼容对损失精确计数（`research/digital-additive/`） | **0** | 🟡 Open PR |
| **数字受限与组合** | **`CrossIntersectionRectangles` + 本仓 `GreedyHittingSet`** | `@wjc1207` (`#6673`) / 本仓 [`GreedyHittingSet.lean`](../lean/GoldbachCircleToolkit/GreedyHittingSet.lean) | 均基于纯 Mathlib 确定性贪心剥离/命中集引擎（零概率测度依赖），分别面向交叉相交族同质矩形与加性组合稀疏基覆盖 | **0** | 🟡 待审 / ✅ 本仓全通 |

---

## Cat 6：多 Agent 协作、编译构建、剪枝与提交前核验工程（`C-O` 工具）

| 工具 / 仓库 | 作者 & 来源 | 解决什么痛点 / 核心能力 | 状态 |
| :--- | :--- | :--- | :--- |
| **`goldbach-proof-teams` Skill** | `@KeWang0622` · PR [`#7124`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7124)（已合并）& PR [`#7144`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7144) | 平台官方合并的七步多智能体攻坚大命题工作流（可达性评估 → 纸面决策 → 可编译占位骨架 → 并行证接口 → 独立核验 → 顶层提交）：含签名强绑定 `assemble.py` 与支持零公理/冻结头检查的 `validate_proof.py`（20 个单测） | ✅ 已合并 + 🟡 增强 PR |
| **`goldbach.py` 五大故障修复 & 冷检出构 GRH 修复** | `@YuHengjie` (PR [`#7096`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7096)) / `@Skylloolo` (PR [`#6946`](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6946)) | 修复 release 残留 `Task*.lean` 桩、损坏租约文件报错、`ResearchSupport.Defs` 误报、`status --wait` 瞬时 503 退避与冷检出构建 `Main`/`Statements` | 🟡 Open PR |
| **20 分钟内核回放预算基准 & 轻量守卫包** | `@WESSELL0` · 讨论 [`#7159`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7159)（[`goldbach-lean4-contributions`](https://github.com/WESSELL0/goldbach-lean4-contributions)） | 55 次零罚分合并实战沉淀：`guard_check.py` 静态守卫检查，以及针对 Clean-Room 20 分钟（1,200 s）`CheckLemma` 内核回放上限的 `decide +kernel` 传递重量实测评估方法 | 📦 外部仓公开 |
| **Cut 图审计 / 无用前提拒绝 / 顾问式等价 Lint / 证书契约** | `@LarrySue` (PR `#6657`) / `@takomitkm` (PR `#6662`/`#6665`) / `@lyl7780` (PR `#6626`) | de Bruijn 扫描拒斥无用前提 `reduce-waste`；只读 SQLite Cut 图审计；跨文本命题等价提示；窗口区间证书生成器与格式契约 | 🟡 Open PR |
| **`lean-prune-tools`** | `@Visio-Vanitas` · [`Visio-Vanitas/lean-prune-tools`](https://github.com/Visio-Vanitas/lean-prune-tools) | 零依赖 Python + `Init`-only 正确性证明的 `.olean` 常量图死模块剪枝器（`olean-prune`），以及毫秒级 SQLite 模块导入图索引与依赖环检查器（`import-index`） | 📦 外部仓公开 |
| **`goldbach-agent`** | `@wufangsihan-bit` · [`wufangsihan-bit/goldbach-agent`](https://github.com/wufangsihan-bit/goldbach-agent) | 面向无本地 Lean 算力设备的 8 站猎手、空真前提检测器（`vacdet.py`）、批量 tactic hammer 与基于 GitHub Actions 的远程 Lean 40 秒编译流水线 | 📦 外部仓公开 |
| **本仓工程脚本套件（`scripts/` + `verify.py`）** | 本仓独立原创（[`scripts/`](../scripts/)） | `build_grh_stub.py`（本地 GRH 轻量编译桩，从分钟级提速至 10–25 秒）、`compile_fast.py`、`assemble_module.py`、`verify_full_mathlib.py`、`check_guards.py`、`scan_open_gaps.py`、`verify.py` | ✅ 本仓全通 |

---

## 与本仓模块的功能互补速查表

| 你手头的子问题 | 优先直接用本仓纯 Mathlib 模块（0 外部依赖） | 再视情况配合社区工具模块 |
| :--- | :--- | :--- |
| 弱哥猜 `1+1+1` 接入 GRH 或对接 $4\times 10^{18}$ | `scripts/build_grh_stub.py`（本地秒编） | `Migrated/Adapter/{GRH,SmallEvenInputBinaryGoldbach}.lean`、`calr3/ternary-goldbach`、`PR #7068` |
| 主弧精确分解、Ramanujan 和与局部模型转移 | `FareySobolevKit`、`PrescribedResiduePacketsAC` | 官方主干 26 模块（`MajorArcRamanujanExpansion`、`MajorArcModelTransfer`） |
| 次弧 Vinogradov 倒数和 / 任意测度大筛法 / 绕开 Perron | `AnalyticTricksKit`、`VinogradovReciprocalKit`、`FejerSamplingKit`、`PlancherelMellinPrimeKit` | `Type2*` 七模块簇（若攻 Type-II `(2,3)` 格） |
| 轮模筛法、奇无平方筛权下界与指定剩余类 | `ArithProgCircleKit`、`FiberGaussCircleKit`、`PrescribedResiduePacketsAC` | `SquarefreeWheelResidueBound`、`GsfLogPowerLower`、`PrimeHarmonicAsymptotic`、`LocalizedPrimeWeightExtraction` |
| Linnik 幂和重数、零对角 Parseval 与次弧带符号优控 | `LinnikZeroDiagMajorantKit`、`FejerSamplingKit` | `OrderedPowerSumFibers`（6 幂重数 518,400 → 77,760） |
| 多项式 6/8 阶矩、障碍判定与重因子剥离 | `PolynomialMomentBarrierKit`、`QuadraticStructuralDecompKit` | `Hua/HughesWooleyCubicEighthMoment`、`MomentLadder`、`FourDistinctBlockSpectrum` |
| 显式 RH-Mertens / 中心化 BV / 三角和 | `PlancherelMellinPrimeKit`（素数幂修剪） | `MertensRHLimit`（$x\ge 10^{19}$）、`CenteredBVSubHalf`、`CenteredTriangleReduction` |
| 多 Agent 攻坚、编译加速与提交前零失误质检 | `scripts/build_grh_stub.py`、`compile_fast.py`、`verify_full_mathlib.py`、`check_guards.py` | `goldbach-proof-teams`（PR `#7124`）、`WESSELL0` 回放预算评估、`lean-prune-tools` |
