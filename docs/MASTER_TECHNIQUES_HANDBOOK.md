# 社区大佬 Lean 4 解析数论工具书 / Master Techniques Handbook

> **定位**：持续低强度精读 `CGandGameEngineLearner/goldbach-proofs` 主干中社区高手已验收合并的证明，剥离具体题目外壳，将**最简洁、零外部依赖、高复用度**的 Lean 4 / 解析数论技巧沉淀为本仓库的内部工具书与纯 Mathlib 工具模块（[`lean/GoldbachCircleToolkit/AnalyticTricksKit.lean`](../lean/GoldbachCircleToolkit/AnalyticTricksKit.lean)）。
>
> **归属原则**：每条技巧严格标注上游启发来源模块；本仓库只收录独立精简重写后的纯 Mathlib 通用引理，不拷贝任何第三方整文件或未公开题目证明。

---

## 第一期（`2026-12-01`）：四大高复用技巧精粹

本期从 `origin/main` 近期合并的高难度证明中精选 4 份代表作：`Refute4e48e364488d66608d49c449`（`selberg-theta-single-log` 证伪）、`DigitSetIntrinsicSquareRoot`（缺位数字集平方根抵消）、`PrimeSquareDenominatorCancellation`（素数指数和平方分母相消）与 `BinaryShiftSimultaneousRichness`（二幂移位同时丰富性）。

---

### 技巧 1：15 行 Kronecker / Bohr 可数相位同时回归（显式公式 $\Omega$-振荡与证伪利器）
- **上游启发来源**：`Conjectures.Cuts.Refute4e48e364488d66608d49c449`（用于正式证伪 `L-goldbach-selberg-theta-single-log`）。
- **核心数学思想**：对任意可数个单位圆上的相位 `phase : ι → Circle`，轨道 `n ↦ (fun i => phase i ^ n)` 在紧空间 `ι → Circle` 上由列紧性（`SeqCompactSpace.tendsto_subseq`）必有收敛子列 `k n`。令差值移位 **`shift n := k (n + n) - k n`**（自动满足 `n ≤ shift n`），则 `phase i ^ shift n = phase i ^ k (n + n) * (phase i ^ k n)⁻¹ → z i * (z i)⁻¹ = 1` 同时对所有 `i` 成立！
- **绝妙用法**：配 `tendsto_tsum_of_dominated_convergence`，只需 10 行就能证明**任意绝对收敛的零点级数** $\sum_\rho a_\rho x^{i\gamma_\rho}$ 会在任意大的移位处无限逼近初值 $\sum_\rho a_\rho$。只要初值比某上界严格大出误差容限，就能一键构造反例证伪过紧的 $\theta(x)$ 或 $\psi(x)$ 猜想！
- **本仓库落袋 API**（`AnalyticTricksKit.lean` Section 1）：
  - `GoldbachCircleToolkit.simultaneous_phase_recurrence`
  - `GoldbachCircleToolkit.tsum_phase_recurrence`
  - `GoldbachCircleToolkit.observable_arbitrarily_late_above`

---

### 技巧 2：零三角函数单位圆相位亏损 & 单位根间距界
- **上游启发来源**：`Conjectures.Goldbach.DigitSetIntrinsicSquareRoot`（第 368–465 行）。
- **为什么极度省事**：在 Lean 4 里一碰 `Real.sin`、`Real.cos`、`Real.sqrt` 就会陷入繁琐的区间分类与三角恒等式。大佬用两招纯代数神来之笔彻底绕开了三角函数：
  1. **平行四边形法则 + 一行 `nlinarith` 消去 `Real.sqrt`**：
     对任意单位模长和 $\sum_{d \in D} f(d)$（$\|f(x)\|=1$），挑出任意两个不同元素 $a \ne c$，由 `parallelogram_law_with_norm ℂ (f a) (f c)` 得 $\|f(a)+f(c)\|^2 + \|f(a)-f(c)\|^2 = 8$，再喂给 **`nlinarith [sq_nonneg (‖f a + f c‖ - 2)]`**，一行立得
     $$\left\|\sum_{d \in D} f(d)\right\| \;\le\; |D| - \frac{\|f(a) - f(c)\|^2}{4}.$$
  2. **零 `sin / π` 证明单位根间距 `1 / q ≤ ‖t - 1‖`**：
     对非平凡 $q$ 次单位根 $t^q = 1, t \ne 1$，由等比求和 $\sum_{i<q} t^i = 0$ 得 $q = \|\sum_{i<q}(t^i - 1)\| \le \sum_{i<q} i\|t - 1\| \le q^2 \|t - 1\|$，20 行纯代数直接出 `1 / q ≤ ‖t - 1‖`！
  3. **缺位数字集乘积分解**：`digit_block_factorization` 15 行把任意 $b$-进制数字受限块分解成精确的 Riesz 乘积 $\prod_{j < k} \sum_{d \in D} z^{b^j d}$。
- **本仓库落袋 API**（`AnalyticTricksKit.lean` Section 2）：
  - `GoldbachCircleToolkit.unit_sum_pair_deficit`
  - `GoldbachCircleToolkit.unit_root_norm_gap`

---

### 技巧 3：指数倾斜 Dirichlet 核 `D(N, t)`（彻底绕开 Perron 阶跃积分！）+ `g(δ, t)` 卷积代数
- **上游启发来源**：`Conjectures.Goldbach.PrimeSquareDenominatorCancellation`（第 1–510 行）。
- **核心数学神招**：
  - 显式公式最容易给出的是**指数平滑素数和** $F(t) = \sum_{m \ge 1} \Lambda(m) e^{-m/N} e(mt)$，但圆法最终往往要的是**锐截断素数和** $S_N(x) = \sum_{m < N} \Lambda(m) e(mx)$。传统教材要动用不连续的 Perron 阶跃积分，形式化极其痛苦。
  - **大佬的降维打击**：定义指数倾斜 Dirichlet 核
    $$D_N(t) \;:=\; \sum_{m < N} e^{m/N} e(m t) \;=\; \sum_{m < N} \left(e^{1/N} e(t)\right)^m.$$
    因为 $e^{m/N} \cdot e^{-m/N} = 1$，在 `AddCircle 1` 上把 $D_N$ 与 $F$ 做一次**纯连续卷积**，直接精确还原出锐截断和：$S_N(x) = \int_{\mathbb{T}} D_N(x - t) F(t)\, dt$！
  - 而 $D_N(t)$ 的模长上界证明同样极简：令 $z = e^{1/N} e(t)$，由于 $r = e^{1/N} \ge 1$ 使 $\|z - 1\| \ge \|e(t) - 1\| \ge 4\|t\|$ 且 $\|z^N - 1\| \le e + 1 \le 4$，立得 $\|D_N(t)\| \le \frac{4}{1/N + \|t\|} = 4 g(1/N, t)$！
  - 再配 12 行核函数卷积三角不等式 `circleKernel_mul_le`：$g(\delta, s)\, g(\delta, t) \le g(\delta, s+t)\,(g(\delta, s) + g(\delta, t))$，卷积上界直接拆成两项单积分，极度丝滑！
- **本仓库落袋 API**（`AnalyticTricksKit.lean` Section 3）：
  - `GoldbachCircleToolkit.circleKernel`、`circleKernel_pos`、`circleKernel_mul_le`
  - `GoldbachCircleToolkit.addCircle_lift_half`、`fourier_one_sub_norm_ge`
  - `GoldbachCircleToolkit.tiltedDirichletKernel`、`tiltedDirichletKernel_continuous`、`tiltedDirichletKernel_norm_le`

---

### 技巧 4：von Mangoldt 卷积到真素数对计数的 50 行极简修剪
- **上游启发来源**：`Conjectures.Goldbach.BinaryShiftSimultaneousRichness`（第 130–200 行）。
- **核心写法**：定义 `np k := if k.Prime then 0 else vonMangoldt k`，只需 `np_sum : ∑_{k ≤ n} np k ≤ 2 √n log n`，立得 `mangoldtConvolution n ≤ (log n)^2 * cnt n + 4 √n (log n)^2`。适合在任意 Goldbach/Linnik 证明收尾时直接把 $\Lambda$-卷积换成真素数对存在性或计数下界。

---

## 对我们自身研究路线的直接启发

1. **加速 V3 短区间 Fejér–Gallagher 桥的形式化**：用技巧 3 的 `tiltedDirichletKernel` + `circleKernel_mul_le` 承接平滑显式公式，可以彻底省去手写 Perron 阶跃截断的几百行工程，直接把 GRH 短区间方差桥接到锐截断指数和。
2. **推广到 Cantor 缺位数字集多对数元定理**：技巧 2 的 `unit_sum_pair_deficit` + `unit_root_norm_gap` 与我们在 PR `#7017` 中的 Ruelle 转移算子天然互补——前者零三角函数给出任意缺位数字集的小弧衰退，后者给出大偏差测度指数，拼起来就是一套极简的分形集圆法引擎。
3. **自动排雷与寻找可证伪任务**：技巧 1 的 `observable_arbitrarily_late_above` 让我们手里多了一把 30 行就能出鞘的“反例手术刀”，以后遇到常数或对数阶疑似过紧的切题（cut），可以先数值检测初值裕度，再直接用这套模板秒杀证伪。
