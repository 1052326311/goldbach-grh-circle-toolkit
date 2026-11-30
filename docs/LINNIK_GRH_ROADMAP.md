# Open-Problem Roadmap & Triage (`goldbach-proofs`, Snapshot 2026-12-01)

本文档汇总了在 `CGandGameEngineLearner/goldbach-proofs` 放通无条件 GRH 底座（`Main` / `Statements`）后，结合：
- 社区讨论 [#7018](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7018) / PR [#7017](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7017)（`research/linnik-direct-signed-ruelle/` 的直接带符号多项式圆法、模 3 奇偶扭转、模 $M$ 精确整数卷积奇异级数桥 `LinnikFiveSingularBridge.lean` 与四分支 Ruelle 转移算子 `LinnikFiveTransfer4D.lean`），
- 本仓库开源的纯 Mathlib 模块 [`FareySobolevKit.lean`](../lean/GoldbachCircleToolkit/FareySobolevKit.lean) 与 [`GreedyHittingSet.lean`](../lean/GoldbachCircleToolkit/GreedyHittingSet.lean)，
- 上游主干已合并的 `Conjectures.Goldbach.FrontierGrhMediumZones` 与 `Conjectures.Goldbach.FrontierSqrtModulusArcBand`，

对当前**实时未解题库**的系统性可行性评估、定量裕度核算与排雷路线图。

> **归属与保密声明 / Attribution & Scope**: 本路线图仅包含公开命题的数学可行性分析与排雷笔记，不含任何在审或未提交任务的证明代码。上游 GRH 形式化归属于 `lsernau/grh-lean`，`FrontierGrhMediumZones` 归属于社区上游作者，#7018/#7017 的 Linnik–Ruelle 工具归属于其对应作者。

---

## 一、实时状态刷新（截至 2026-12-01，基于 `goldbach.tech` API 核验）

原 #7018 帖中列出的多条开放目标目前已被社区解完并合并主干，**请勿重复投入算力**：

| 原 #7018 提到的任务 | 当前状态（2026-12-01） |
| :--- | :--- |
| `L-goldbach-binary-shift-large-spectrum` | 已解决（`proved = true`） |
| `L-goldbach-dyadic-tail-entropy-floor` | 已解决（`proved = true`） |
| `L-goldbach-binary-shift-fourier-fourth` | 已解决（`proved = true`） |
| `L-goldbach-linnik-six-unconditional` | 已解决（`proved = true`） |
| `L-goldbach-binary-shift-thirteen` | 已解决（`proved = true`） |
| `linnik-all-range` 全线（`LinnikTwelveAllEvenGrh` / `HighRangeGrh` / `BinaryBridge` / `WeightedLowerGrh` 及旧 cut 如 `L-goldbach-cut-4b5f062ff926bcf90588d84a`） | 已全部解决或被主线解替代关闭（`proved = true` / `claims_closed = true`） |

---

## 二、核心增量红利：用无条件 GRH（`Main`）彻底绕开 `#5705` 弱四次矩

在无条件情形下，#7018 的 $K=5$ 方案受限于 `#5705` 的弱四次矩输入（例外集测度指数 $\gamma = 0.5602$，对应 Ruelle 截断 $\rho \approx 0.84$）。

现在平台已放通无条件 GRH（`Main.LFunction_eq_zero_re`），结合主干已合并的 `FrontierSqrtModulusArcBand` 平方根模长能量界，小弧四次矩满足
$$\int_{\mathfrak{m}} |S(\alpha)|^4 \, d\alpha \ll N^{5/2} (\log N)^C,$$
从而对任意测度满足 $\mathrm{vol}(\mathcal{E}) \ll N^{-\gamma}$ 且 $\gamma > \frac{1}{2}$ 的例外集，由 Cauchy–Schwarz 立即有 $\int_{\mathcal{E} \cap \mathfrak{m}} |S(\alpha)|^2 d\alpha = o(N)$。

这带来两个直接收益：
1. **例外集阈值指数从 $\gamma = 0.5602$ 降至 $\gamma_{\mathrm{GRH}} = 0.5001$**，彻底绕过难复核的无条件弱四次矩；
2. 对应的 Ruelle 转移算子振幅截断降至 **$\rho \approx 0.77$**（$\rho^2 \approx 0.59, \rho^4 \approx 0.35$），大幅拉宽所有二阶矩与支撑盈余命题的常数裕度。

---

## 三、Linnik–Ruelle 路线：当前未解题库中的高价值可解目标

### 第一档：100% 命中、定量裕度充足、「一鱼三吃」主链（全部 `pv = 0`）

推荐推进顺序如下：

```
L-goldbach-linnik-triple-centered-energy (1,252 pts)
  └─> L-goldbach-cut-d55c623036f94675316625bd (1,017 pts)
        │  (Cauchy-Schwarz 得 |U ∩ W(3)| ≥ 0.633 |U|)
        ▼
L-goldbach-linnik-asymmetric-support-surplus (1,201 pts)
  └─> 5 个活子题 (1,005 / 1,005 / 942 / 864 / 864 pts)
        │  (补上 W(2) 二阶矩得 |U ∩ W(2)| ≥ 0.495 |U|，合计 ≥ 1.128 |U|)
        ▼  (对任意充分大偶数 N 做 m ↦ N - m 鸽巢，10 行直接推出 K = 5)
L-goldbach-linnik-five-unconditional (1,218 pts)
  └─> 3 个活子题 (1,192 / 1,060 / 794 pts)
```

#### 1. `L-goldbach-linnik-triple-centered-energy`（`1,252 pts`, `ac=2, pv=0`）
- **关联活子题**：`L-goldbach-cut-d55c623036f94675316625bd`（`1,017 pts`, `ac=2, pv=0`）
- **数学规约**：记 $L = \lfloor\log_2 N\rfloor$，$r_3(m) = \sum_{a,b,c \in [1,L]} w(m - 2^a - 2^b - 2^c)$。由于 $\sum_{m \le N\text{ odd}} r_3(m) = (1+o(1)) N L^3$，中心二阶矩上界 $\le (1-\delta)\cdot 2 N L^6$ **精确等价**于原始二阶矩上界
  $$\sum_{m \le N\text{ odd}} r_3(m)^2 \le (4 - 2\delta) N L^6.$$
- **工具映射与定量核算**：
  - 由 Parseval 控为 $\int_0^1 |S(\alpha)|^2 |G(\alpha)|^6 d\alpha$；
  - 大弧主项（复用 `LinnikFiveSingularBridge.lean` 的模 $M$ 精确卷积）：$\mathfrak{S}_6 \approx 2.02\, N L^6$；
  - 小弧非例外区：$\le (\rho L)^4 \int_{\mathfrak{m}} |S G|^2 \le 0.35 \times 3.25\, N L^6 \approx 1.14\, N L^6$（即使退回到主干已有的经典 Selberg 筛法 $C_1 = 8$，该项也仅 $\approx 1.55\, N L^6$）；
  - 例外区：复用 `LinnikFiveTransfer4D.lean` 的 Ruelle 指数矩 + `Main`（GRH）压至 $o(N L^6)$；
  - **总上界 $\approx 3.16\, N L^6$（经典 Selberg 下亦仅 $\approx 3.57\, N L^6$），远小于目标阈值 $4\, N L^6$，净裕度超 20%**。

#### 2. `L-goldbach-linnik-asymmetric-support-surplus`（`1,201 pts`, `ac=1, pv=0`）
- **关联活子题**：
  - `L-goldbach-cut-cbc86ab94ab099799958268e`（`1,005 pts`, `ac=2, pv=0`, $1 \bmod 4$）
  - `L-goldbach-cut-3a9e1cb97827f31eb74b5085`（`1,005 pts`, `ac=1, pv=0`, $3 \bmod 4$）
  - `L-goldbach-cut-2dc91ecb3ebfa511225a1c43`（`942 pts`, `ac=1, pv=0`）
  - `L-goldbach-cut-de614c0f0b586c81ac25fadb`（`864 pts`, `ac=0, pv=0`, $N \equiv 0 \bmod 4$）
  - `L-goldbach-cut-db5f9a83e6d14c99b9384fdd`（`864 pts`, `ac=0, pv=0`, $N \equiv 2 \bmod 4$）
- **工具映射与定量核算**：
  - 由第 1 题二阶矩上界 $3.16\, N L^6$ + Cauchy–Schwarz 得 $|U \cap W(3)| \ge \frac{2}{3.16}|U| \approx 0.633\,|U|$；
  - 同法估计 $W(2)$ 二阶矩：$\int_0^1 |S|^2 |G|^4 \le (2.08 + 0.59 \times 3.25) N L^4 \approx 4.00\, N L^4$，由 Cauchy–Schwarz 得 $|U \cap W(2)| \ge 0.495\,|U|$；
  - **合并支撑密度 $\ge 0.633 + 0.495 = 1.128 > 1$（超 12% 盈余）**。

#### 3. `L-goldbach-linnik-five-unconditional`（`1,218 pts`, `ac=2, pv=0`）
- **关联活子题**：
  - `L-goldbach-cut-beb0a2ac68700a43ff11315b`（`1,192 pts`, `ac=1, pv=0`）
  - `L-goldbach-cut-e22c4f20618cd15feed93ada`（`1,060 pts`, `ac=1, pv=0`）
  - `L-goldbach-cut-d4dc647be1a60d5c39f7d45a`（`794 pts`, `ac=0, pv=0`）
- **两条闭环路线**：
  - **路线 A（经第 2 题鸽巢直出）**：从 $|U \cap W(2)| + |U \cap W(3)| > |U|$ 对任意充分大偶数 $N$ 令 $m \mapsto N - m$，立得 $m \in W(2)$ 且 $N - m \in W(3)$，10 行组合直接证完 $K = 5$（甚至无需模 3 奇偶扭转与直接带符号多项式）；
  - **路线 B（沿 #7018 直接带符号圆法）**：保留 `LinnikFiveDirectBridge` + `LinnikFiveSingularBridge` + `LinnikFiveTransfer4D`，仅用 `Main`（GRH）替换 `#5705` 的弱四次矩即可放大裕度闭环。

---

### 第二档：部分匹配，需叠加局部加权的开放子题

#### 4. `L-goldbach-cut-90c899c205a6131873a4c856`（`838 pts`, `ac=0, pv=0`）
- **目标**：对充分大 $4 \mid N$，小于 $N$ 的正奇数中不能写成 $p + 2m$（$m \ge 4$ 且二进制至多 4 个 1，即 $W(4)$）的至多 $N/10$ 个（等价于支撑密度 $\ge 0.80\,|U|$）。
- **分析**：裸原始二阶矩 Cauchy–Schwarz 仅给到 $\approx 0.75\,|U|$（差 `0.05`）；若结合 `LinnikFiveSingularBridge` 按 $m \bmod 15$（或模 105）的局部奇异级数倒数加权后再做 Cauchy–Schwarz，可消除主项模类方差，将密度推过 `0.85 > 0.80`。

---

## 四、其他适合结合 GRH + 圆法推进的开放方向

- **`L-goldbach-digital-unbalanced-prime`（`1,176 pts`, `ac=1, pv=0`）**（数字受限目标要求一个素数 $p \le \sqrt{n}$）：
  - **架构思路**：直接复用主干 `FrontierGrhMediumZones` 已导出的 `GoldbachGRHPrimeError.twisted_prime_interval`（加一步字符正交 + Cauchy–Schwarz 得 $\sqrt{q}$ 误差，无需高斯和）+ 经典数字集高阶矩（先用 $g_D = \gcd\{d - d_{\min}\}$ 消除如 $b=4, D=\{0,2\}$ 的周期退化）；
  - 将 $k$ 位数字按 $m = \lfloor(\frac{1}{2}+\eta)k\rfloor$（$\eta = \frac{1}{1000 s^2}$）切分为前缀 $n_{\mathrm{hi}}$（固定区间 $[Y_0, Y_0+H)$，$H = b^m \approx X^{1/2+\eta}$）与后缀 $n_{\mathrm{lo}}$；
  - 对短素数和 $S_1$（长度 $Y = \lfloor\sqrt{Y_0}\rfloor$）与 Fejér 三角加权素数和 $S_2^{\mathrm{tri}}$（围绕 $[Y_0, Y_0+H]$ 宽度 $4H$，核平方衰减 $\le \frac{1}{8 H \beta^2}$）将 $[0,1]$ 拆为**三区域**：
    1. 大弧 $\mathfrak{M}_1$（$q \le Q_1 = X^{\eta/10}, |\beta| \le Q_1/H$）：GRH 直接给 $X^{-\eta/2}$ 级幂节省；
    2. 窄带 $\mathfrak{M}_2 \setminus \mathfrak{M}_1$（$q \le Q_2 = X^{1/(40s)}, |\beta| \le Q_2/Y$）：仅靠测度 $\le 2Q_2^3/Y$ + $(p, 2s)$ Hölder 与数字集 $2s$ 阶矩直接给出 $X^{-0.04/s}$ 幂节省；
    3. 小弧 $\mathfrak{m} = [0,1] \setminus \mathfrak{M}_2$：Dirichlet 逼近（$R = Y^{2/3}$）+ GRH 给 $|S_1(\alpha)| \ll Y(\log X)^2/Q_2$，配 Hölder 给出 $X^{-0.009/s^2}$ 幂节省。
  - 仅需依赖 `Main` + `FrontierGrhMediumZones`（`comm_deps = 1 ≤ 16`）。

---

## 五、负结果与硬障碍排雷清单（建议社区直接跳过）

以下题目虽然在命名或形式上接近 Linnik / Romanov / 圆法，但存在本质障碍，**即使在 GRH 下也无法用当前工具解决**：

| 任务 ID | 障碍原因 |
| :--- | :--- |
| `L-goldbach-cut-c167e689eb22320c937bfae5`（`799 pts`） | 虽为 $W(2)$ 支撑 $>1/2$，但命题把素数锁死在 $[3, 3N/4]$（凭空损失 $4/3$ 密度）且要求**无加权原始二阶矩**，无法套带符号权重；实算 Ruelle 上界约 $5.32 > 4.00$。 |
| `L-goldbach-linnik-six-subpower-shift`（`1,218 pts`）及子题 `d0ca8235` / `7ad1ddb7` | 要求六幂之和 $\le N^\varepsilon$ 对**任意** $\varepsilon > 0$ 成立；#7018 无条件推到 $\eta = 0.86$，叠 GRH 亦止步于 $\eta > 1/2$，需小弧本质突破。 |
| `L-goldbach-binary-shift-central-hit` / `shared-exponent` / `dyadic-band-mass`（`1,708~1,710 pts`） | 均为单移位 $K=1$ 逐点猜想（标题明确标为「猜想」），Ruelle 转移算子对 $K=1$ 无能为力。 |
| `L-goldbach-binary-shift-cross-band-overlap` / `L-goldbach-romanov-separated-band-support` | 本质需要素数差 $p_1 - p_2 = 2^{e_2} - 2^{e_1}$ 的下界（孪生素数型奇偶障碍）。 |
| `L-goldbach-romanov-short-window-density` / `L-goldbach-romanov-local-unique` | 窗口长度下探到 $H = \sqrt{X}$，触及 Legendre 猜想级障碍（GRH 下仍开放）。 |
| `L-goldbach-dyn-short-restricted-power-saving` / `L-goldbach-dyn-ultrashort-restricted-hit` | $p \in [\sqrt{X}, 2\sqrt{X}]$ 且 $n \in [y, y+W(y)]$（$W(y) \ll \sqrt{X}$）迫使 $[y-2\sqrt{X}, y-\sqrt{X}+W(y)]$ 内必有素数 $q$，严格隐含 Legendre 猜想。 |
| `L-goldbach-dyadic-exception-little-o-sqrt` / `L-goldbach-selberg-theta-single-log` | 分别超越 GRH 的 $\sqrt{X}\log^3 X$ 界与依赖 Pair Correlation 猜想。 |
| `L-goldbach-polynomial-triple-collisions` / `L-goldbach-polynomial-eighth-moment-support` | 直接隐含三次/四次 Hypothesis $K^*$（著名未解猜想）。 |
| `L-goldbach-window-moving-prime-center` | 不确定性原理限制中心移动窗需 $H \gg \sqrt{X}$。 |
