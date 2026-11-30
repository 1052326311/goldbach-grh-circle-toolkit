# goldbach-grh-circle-toolkit

面向 Lean 4（`v4.36.0` + Mathlib）与 [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) 协作平台的**圆法基础定理库 + GRH 增量开发与提交前全链路验真工具包**。

A reusable **pure-Mathlib Lean 4.36.0 circle-method & combinatorics library** paired with a **fast GRH incremental development and pre-submission verification toolkit** for [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs).

> **严格原创与归属标注 / Clear Attribution**: 详见 [`ATTRIBUTION.md`](./ATTRIBUTION.md)。本仓库仅包含我们独立编写的纯 Mathlib Lean 基础设施与通用开发脚本，**不含**任何未验收/开放任务的剧透证明，并明确致谢上游 `goldbach-proofs`、`lsernau/grh-lean` 与社区模块作者。

---

## 一、工具清单与归属总览 / Inventory & Provenance

### A. 独立原创 Lean 4.36.0 纯 Mathlib 数学模块（0 `sorry`，严格标准公理集）

全部已通过 Lean `v4.36.0` + 全量 `import Mathlib` 验证，公理严格仅为 `[propext, Classical.choice, Quot.sound]`（**不依赖 GRH，不依赖任何 `goldbach-proofs` 社区模块**）：

1. **[`lean/GoldbachCircleToolkit/FareySobolevKit.lean`](./lean/GoldbachCircleToolkit/FareySobolevKit.lean)**（1,478 行，独立原创）
   - **无平方因子 Euler 乘积上界**：`sum_telescoping_inv_mul_pred`、`sqfree_mult_sum_le_exp`、`sqfree_totient_eq_prod`、`sqfree_div_totient_eq_sum`、`sum_sqfree_q_div_totient_le`（$\sum_{q \le Q} \mu(q)^2 \frac{q}{\varphi(q)}$）、`sum_sqfree_inv_totient_sq_le`（$\sum_{q \le Q} \frac{\mu(q)^2}{\varphi(q)^2}$）。
   - **完整 Farey 序列剖分（$[0,1]$）**：`fareyPairs`、`fareyRatSet`、`fareyList`、`farey_bezout_successor`、`fareyExt_step`、`fareyPt_bounds`（每段弧宽精确落在 $[\frac{1}{2qQ}, \frac{1}{qQ}]$）、`farey_integral_split`（连续函数在 $[0,1]$ 上的积分精确拆分为所有 Farey 弧之和）、`farey_sum_reindex`。
   - **复值积分 Cauchy–Schwarz + Parseval + Gallagher–Sobolev 短窗口包络**：`intervalIntegral_cauchy_schwarz`、`ftc_pointwise_sq_le`、`mode_integral_unit`、`trigPoly_parseval`、以及核心定理 **`short_window_sobolev_envelope`**（对任意落在长度 $H$ 短区间内的集合 $E \subseteq [X-H, X]$ 与满足 $Q^2 \le H$ 的 Farey 阶数 $Q$，给出每条 Farey 弧上的逐点包络 $M_k \ge \sup_{t \in I_k} |\sum_{n \in E} e(-nt)|$ 且 $\sum_k M_k^2 \le 17 H |E|$）。

2. **[`lean/GoldbachCircleToolkit/GreedyHittingSet.lean`](./lean/GoldbachCircleToolkit/GreedyHittingSet.lean)**（104 行，独立原创）
   - **`greedy_hitting_set`**：纯 `Finset ℕ` 双重计数归纳的确定性贪心命中集引理：若集族 $\{S(n) \subseteq U\}_{n \in F}$ 满足每个 $|S(n)| \ge d$，则对任意步数 $t$ 存在 $B \subseteq U$ 满足 $|B| \le t$ 且未被命中的 $n \in F$ 个数至多为 $|F| (1 - d/|U|)^t$。
   - 无需引入任何概率测度空间即可替代稀疏素数基/加性组合中的 Erdős 概率法。

3. **[`lean/GoldbachCircleToolkit/AnalyticTricksKit.lean`](./lean/GoldbachCircleToolkit/AnalyticTricksKit.lean)**（~290 行，纯 Mathlib 精简工具集，归属致谢见 `ATTRIBUTION.md`）
   - **可数相位同时回归（Kronecker / Bohr 振荡与证伪引擎）**：`simultaneous_phase_recurrence`、`tsum_phase_recurrence`、`observable_arbitrarily_late_above`（15 行紧性子列证出任意绝对收敛零点级数的 $\Omega$-振荡与反例构造）。
   - **零三角函数单位圆与单位根下界**：`unit_sum_pair_deficit`（平行四边形法则 + `nlinarith` 消去 `sqrt`/`cos`）、`unit_root_norm_gap`（纯代数伸缩证出 `1/q ≤ ‖t - 1‖`，完全不碰 `sin`/`π`）。
   - **`AddCircle 1` 卷积核代数与指数倾斜 Dirichlet 核**：`circleKernel`、`circleKernel_mul_le`、`addCircle_lift_half`、`fourier_one_sub_norm_ge`、`tiltedDirichletKernel`、`tiltedDirichletKernel_norm_le`（用 $D_N(t)=\sum_{m<N} e^{m/N} e(mt)$ 无痛把指数平滑显式公式还原为锐截断素数和，彻底绕开 Perron 阶跃积分）。

4. **[`lean/Examples.lean`](./lean/Examples.lean)**（独立原创调用示例）与 **[`verify.py`](./verify.py)**（一键复验脚本）
   - 提供 3 个独立可编译调用例：`fareyUnitIntegralOrderThree`、`shortWindowSobolevDemo`、`greedyHittingSetDemo`。
   - `verify.py` 可自动编译上述 4 个 Lean 模块至临时目录，并对 10 条公开声明执行 `#print axioms` 严格白名单审计（仅允许 `[propext, Classical.choice, Quot.sound]`）。

> **关联已合并主干模块（上游平台已公开）**：我们独立完成的平方根模长 $L^2$ 能量底座 `per_denominator_energy_sqrt` 已随 `L-goldbach-frontier-sqrt-modulus-arc-band` 验收合并至上游主干 [`lean/Conjectures/Goldbach/FrontierSqrtModulusArcBand.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Goldbach/FrontierSqrtModulusArcBand.lean)（构建于社区作者的 `Conjectures.Goldbach.FrontierGrhMediumZones` 与 `lsernau/grh-lean` 的 `Main` 之上）。

---

### B. 独立原创工程开发与验真脚本（`scripts/`）

| 脚本 | 归属标注 | 核心功能 |
| :--- | :--- | :--- |
| [`scripts/build_grh_stub.py`](./scripts/build_grh_stub.py) | 脚本独立原创；内嵌 5 条类型签名镜像自上游 `lsernau/grh-lean` | 生成仅用于本地快速迭代的轻量 `Statements.olean` + `Main.olean`（将每次编译从分钟级降到 10~25 秒；**严禁提交桩文件**）。 |
| [`scripts/compile_fast.py`](./scripts/compile_fast.py) | 独立原创 | 复用缓存 `LEAN_PATH` 与本地分层 `.olean` 的秒级增量类型检查器。 |
| [`scripts/verify_full_mathlib.py`](./scripts/verify_full_mathlib.py) | 独立原创 | 提交前模拟 CI 全量 `import Mathlib`、校验严苛 LF 行尾、解析 `#print axioms` 并按白名单拦截非法公理。 |
| [`scripts/check_guards.py`](./scripts/check_guards.py) | 薄封装脚本独立原创；内部调用上游 `goldbach.py` 与 `outside-guard.mjs` | 一键串行运行 `local_check_proof`、`outside-guard.mjs imports` 与 `outside-guard.mjs closure`（检查 `comm_deps ≤ 16`）。 |
| [`scripts/assemble_module.py`](./scripts/assemble_module.py) | 独立原创 | 将本地分层开发的多个 `.lean` 模块剥离中间 `import` 合并为严格 LF 单文件，并可选核对目标命题 SHA-256。 |
| [`scripts/scan_open_gaps.py`](./scripts/scan_open_gaps.py) | 独立原创（读取上游 `gaps.json` 格式） | 扫描本地尚未落地的非 cut 命题，并计算任意社区模块的传递 `Conjectures.*` 依赖闭包大小。 |
| [`docs/LINNIK_GRH_ROADMAP.md`](./docs/LINNIK_GRH_ROADMAP.md) | 独立原创分析（致谢 #7018/#7017 与上游底座） | 2026-12-01 实时题库核验：结合 #7018 Ruelle 转移算子与 `Main`（GRH）的可解路线图（Linnik 三连星、数字集不平衡素数）与硬障碍排雷清单。 |
| [`docs/MASTER_TECHNIQUES_HANDBOOK.md`](./docs/MASTER_TECHNIQUES_HANDBOOK.md) | 内部工具书（明确标注上游启发模块） | 低强度精读 `goldbach-proofs` 主干大佬证明的滚动技巧工具书：第 1 期涵盖 Kronecker 相位回归证伪、零三角函数单位圆亏损、指数倾斜 Dirichlet 核绕开 Perron 积分与素数幂修剪。 |
| [`docs/WINDOWS_WORKFLOW.md`](./docs/WINDOWS_WORKFLOW.md) | 独立原创 | Windows 下 `gh` 代理清理、`GODEBUG=http2client=0`、多工作区克隆缓存复用及守卫避坑指南。 |

---

## 二、快速上手 / Quick Start

### 0. 一键复验本工具包全部纯 Mathlib 定理与示例（推荐）
```bash
# 在 goldbach-proofs 仓库根目录运行（挂载于 research/grh-circle-toolkit/ 时零参数即可）：
python research/grh-circle-toolkit/verify.py

# 或在独立克隆仓库中指定任意已完成 lake build 的 lean 目录：
python verify.py --project "$REPO/lean"
```

假设你已有一份完成 `lake build` 的本地 `goldbach-proofs` 仓库路径 `$REPO`，其余工程脚本用法如下：

### 1. 构建本地轻量 GRH 迭代桩（仅用于本地加速，绝不提交）
```bash
python scripts/build_grh_stub.py \
  --repo "$REPO" \
  --out ./work/grh_stub \
  --cache-lean-path ./work/base_lean_path.txt
```

### 2. 秒级增量编译分层模块
```bash
# 编译底座层并输出 .olean
python scripts/compile_fast.py MyBase.lean \
  --repo "$REPO" --stub-dir ./work/grh_stub \
  --cache-lean-path ./work/base_lean_path.txt \
  --olean-out ./work/MyBase.olean

# 增量检查业务层（直接复用 MyBase.olean）
python scripts/compile_fast.py MyProof.lean \
  --repo "$REPO" --stub-dir ./work/grh_stub \
  --cache-lean-path ./work/base_lean_path.txt
```

### 3. 合并单文件 + 全量 Mathlib 公理核验 + 上游守卫检查
```bash
python scripts/assemble_module.py \
  --base MyBase.lean --layers MyKit.lean MyProof.lean \
  --out ./out/FinalProof.lean

python scripts/verify_full_mathlib.py ./out/FinalProof.lean Conjectures.Goldbach.MyTheorem \
  --repo "$REPO" --stub-dir ./work/grh_stub \
  --cache-lean-path ./work/base_lean_path.txt --inject-mathlib

python scripts/check_guards.py ./out/FinalProof.lean \
  --repo "$REPO" \
  --module Conjectures.Goldbach.MyTheorem \
  --rel-path lean/Conjectures/Goldbach/MyTheorem.lean \
  --community-imports Conjectures.Goldbach.FrontierGrhMediumZones
```

### 4. 直接验证本仓库的纯 Mathlib 模块（零 GRH 依赖）
```bash
python scripts/verify_full_mathlib.py \
  lean/GoldbachCircleToolkit/FareySobolevKit.lean \
  GoldbachCircleToolkit.short_window_sobolev_envelope \
  --repo "$REPO" --allowed-axioms propext,Classical.choice,Quot.sound

python scripts/verify_full_mathlib.py \
  lean/GoldbachCircleToolkit/GreedyHittingSet.lean \
  GoldbachCircleToolkit.greedy_hitting_set \
  --repo "$REPO" --allowed-axioms propext,Classical.choice,Quot.sound
```

---

## 三、许可证 / License

本项目采用 [Apache License 2.0](./LICENSE)，与 `CGandGameEngineLearner/goldbach-proofs` 保持一致。详尽的原创与第三方归属清单请参阅 [`ATTRIBUTION.md`](./ATTRIBUTION.md)。
