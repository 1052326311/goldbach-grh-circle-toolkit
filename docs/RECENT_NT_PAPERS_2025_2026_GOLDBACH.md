# 2025–2026 最新数论论文调研与哥德巴赫工具化映射

本文系统梳理了 **16 篇 2025–2026 年 arXiv `math.NT` 最新预印本**（全部经 arXiv API 实测核验编号、作者、发布日期与摘要），按哥德巴赫研究路线分类评估其价值，并标明哪些可复用核心桥接引理已通过本仓库纯 Mathlib 模块 [`BinaryBridgeAndRecentGoldbachKit.lean`](../lean/GoldbachCircleToolkit/BinaryBridgeAndRecentGoldbachKit.lean) 形式化落地。

---

## 一、16 篇最新数论论文总览（2025–2026）

| # | arXiv 编号 | 发布日期 | 作者 | 论文标题 | 核心进展与哥德巴赫价值 | 工具化落地情况 |
|---:|---|---|---|---|---|---|
| 1 | [arXiv:2612.02559](https://arxiv.org/abs/2612.02559) | 2026-12-01 | Nero Ziyu Li, Zihao Shen | *Improved sieve for the finite range of the 1+2 Goldbach problem* | 用**单一加权筛权**替代原 2,019 段分区，在整个有限段 $42.83 \le \log N \le 4600$ 给出全局 $1+2$（Chen 定理）一致正下界 | 已形式化统一单权 Chen $1+2$ 筛正性桥（`chen_uniform_weight_sieve_le_p2_card`、`chen_exists_p2_of_uniform_weight_pos`） |
| 2 | [arXiv:2611.38910](https://arxiv.org/abs/2611.38910) | 2026-11-28 | Zhengwang Luo, Xidan Song et al. | *An Explicit All-Range Reduction for the Linnik--Goldbach Problem with Eighteen Powers of Two* | 提出参数化二进制桥（$1 \le r \le E, 2^E \le B-4$ 时将 $[4, B]$ 有限哥猜延拓至 $B + (2^{r+1}-2)2^E$，$H_{18} = 1208925207928610747318272$）及紧支撑权 $\sin^2(\pi x/N)$ 的加权反射二阶矩归约 | 已完整形式化参数化二进制桥（`parameterized_binary_bridge_exact` / `_at_most` / `linnik_eighteen_powers_endpoint_H18`）与 `sinSqWeight` 反射二阶矩归约（`weighted_reflection_identity` / `_pos_of_moment_gap`） |
| 3 | [arXiv:2611.29075](https://arxiv.org/abs/2611.29075) | 2026-11-21 | Runbo Li | *Primes in arithmetic progressions to large moduli with multilinear weights* | 针对可分解模 $q = q_1\cdots q_n$ 与多线性权，引入双因子均为 $x^{1/2}$ 的 Type-II 卷积估计，将双线性分布水平推进至 $x^{8/15-\varepsilon}$，三/四/五线性分别推进至 $145/266$、$457/814$、$3614/6353$（逼近 BFI $4/7$） | 已形式化 Harman 符号下界/上界夹逼与几乎所有模坏集计数桥（`harman_signed_minorant_sum_le` / `_ap_sandwich` / `_bad_card_le`）；可与 `KloostermanDispersionKit`、`DWellFactorizationKit` 联动 |
| 4 | [arXiv:2610.15784](https://arxiv.org/abs/2610.15784) | 2026-10-11 | Huixi Li, Zhixin Liu | *6 powers of 2 in the Linnik--Goldbach problem* | 证明大偶数可表为两素数加 **6 个 2 的幂**（无条件）或 **5 个 2 的幂**（GRH 下），刷新 Linnik–Goldbach 纪录 | 可直接配合 `LinnikZeroDiagMajorantKit`、`SelbergSieveWheelKit`（6 幂有序重数界 `77,760`）与本模块二进制桥构成全范围拼装 |
| 5 | [arXiv:2610.15559](https://arxiv.org/abs/2610.15559) | 2026-10-11 | János Pintz, Ingo Althöfer | *The Goldbach exceptional set: an exponent 7/12 and conditional refinement* | 结合 Pintz 主弧显式公式与 MPR 指数和估计，在统一无零半平面 $\operatorname{Re} s > \theta_0$ 下证 $E(X) \ll X^{7/12+\varepsilon}$；并在 $\operatorname{Re}\rho \le \theta \in [1/2, 2/3]$ 下给出条件指数 $g(\theta) = \frac{\theta(5-4\theta)}{2(2-\theta)}$（任意 $\theta < 2/3$ 严格优于 $7/12$） | 已形式化精确指数函数 `pintzAlthoferExp` 的端点值、严格单调性、`g(θ) < 7/12` 及通用 $L^2$ 例外集转移（`exceptional_set_l2_card_le`） |
| 6 | [arXiv:2610.15989](https://arxiv.org/abs/2610.15989) | 2026-10-11 | Yangbo Ye | *Zero density in short strips and short-interval bounds toward Hypothesis S* | 将 Guth–Maynard 大值估计与 Maynard–Pratt Type-II 零点论证引入短竖直带，得 $N_\zeta(\sigma; T, T+T^a) \ll T^{15a(1-\sigma)/(3+5\sigma)+\varepsilon}$ 及短区间素数幂指数和界 | 可与 `ZetaZeroDensityKit`、`LargeValuesRankinSieveKit` 衔接，用于短区间哥猜次弧/零点密度压缩 |
| 7 | [arXiv:2610.04045](https://arxiv.org/abs/2610.04045) | 2026-10-02 | Alexandre de Faveri | *Optimal large sieve for fixed order characters* | 改进固定阶特征的大筛法不等式至预期最优范围，导出三次特征二阶矩与改进的零点密度估计 | 可作为 `MixedLargeSieveKit` / `DIHybridLargeSieveKit` 后续向高阶特征拓展的理论参照 |
| 8 | [arXiv:2609.16048](https://arxiv.org/abs/2609.16048) | 2026-09-12 | YaoJie Guo | *The Waring-Goldbach problem in short intervals under the Generalized Riemann Hypothesis* | 在 GRH 下处理短区间 $[N-N^\theta, N+N^\theta]$（$\theta > 1/2$）中素数 $k$ 次幂和的次弧估计与渐近公式 | 与 `WeylDifferencingHuaKit`、`FareySobolevKit` 短窗 Gallagher–Sobolev 引擎互补 |
| 9 | [arXiv:2607.27282](https://arxiv.org/abs/2607.27282) | 2026-07-29 | Gautami Bhowmik, Lasse Grimmelt | *The exceptional set of the Goldbach problem* | 系统综述 Montgomery–Vaughan（1975）至 Pintz（2018）例外集圆法路线，并给出**完全显式的主弧公式**及稀疏 Hardy–Littlewood 猜想下无例外零点的结论 | 其 $L^2$ 例外集框架已由 `exceptional_set_l2_card_le` 抽象落地 |
| 10 | [arXiv:2607.15137](https://arxiv.org/abs/2607.15137) | 2026-07-16 | Péa Bazin | *A Bombieri-Vinogradov theorem for exponential sums over products of $k$ primes* | 证明 $k$-殆素数（$\Omega(m)=k$）乘性指数和的 Bombieri–Vinogradov 型均值定理与下界 $\gg x^{1/6-\varepsilon}$ | 对高因子分支（如粗五次窗 $B_2/B_3/B_4$ 殆素数分析）与指数和估计具有直接参考价值 |
| 11 | [arXiv:2605.19566](https://arxiv.org/abs/2605.19566) | 2026-05-19 | Michael Harm | *On the Goldbach problem with restricted primes* | 证明大奇数表为三素数之和且其中一素数 $< U$ 的渐近公式：无条件 $U = N^{4/49}\exp(\log^{2/3+\varepsilon} N)$，GRH 下 $U = \log^{4+\varepsilon} N$ | 为弱哥猜/受限素数变体提供明确的目标尺度与零点密度接口 |
| 12 | [arXiv:2605.03349](https://arxiv.org/abs/2605.03349) | 2026-05-05 | Kevin Ford, Maksym Radziwiłł | *Sign changes of the Liouville function in arithmetic progressions* | 证明对充分大素模 $q$ 与 $(a,q)=1$，在短范围 $m,n \le q^{5/2+\varepsilon}$ 内同时存在 $\lambda(m)=-1$ 与 $\lambda(n)=+1$ | 已形式化加权/无权 Liouville 变号判据（`liouville_weighted_sign_change_of_abs_sum_lt` / `liouville_sign_change_of_abs_sum_lt_card`） |
| 13 | [arXiv:2602.20917](https://arxiv.org/abs/2602.20917) | 2026-02-24 (v6) | Runbo Li | *Primes in arithmetic progressions to large moduli and refinements of Harman's sieve* | 结合多方算术信息与 Harman 筛变体构造素数示性函数 $\mathbf{1}_p$ 的上下优控函数 $\rho^\pm$，得到双线性 $x^{9/17}$ 与三线性 $x^{17/32}$ 均值定理及几乎所有模的 $\pi(x;q,a)$ 上下界 | 已形式化符号下界传递、上下优控等差数列夹逼与几乎所有模坏模计数上界（Section 4） |
| 14 | [arXiv:2512.22798](https://arxiv.org/abs/2512.22798) | 2025-12-28 | Zongkun Zheng | *Primes in simultaneous arithmetic progressions* | 结合 Kloosterman 和谱理论与 $q$-模拟 van der Corput 方法，建立素数在**两个同时等差数列**中的新均值定理 | 与仓库既有 `KloostermanDispersionKit`、`ArithProgCircleKit` 及 Kuznetsov 基础模块高度契合 |
| 15 | [arXiv:2511.05631](https://arxiv.org/abs/2511.05631) | 2025-11-07 (v2 2026-01) | Genheng Zhao | *The exceptional set of Goldbach problem and Linnik's constant* | 改进无条件哥德巴赫例外集上界至 $E(X) = O(X^{7/10})$，同方法导出 Linnik 常数 $P(q) = O(q^5)$ | 其例外集 $L^2$ 能量转化层与本模块 Section 3 直接对齐 |
| 16 | [arXiv:2507.15184](https://arxiv.org/abs/2507.15184) | 2025-07-21 (v2) | Shashi Chourasiya, Aleksander Simonič | *An explicit form of Ingham's zero density estimate* | 给出 Ingham 零点密度估计的**全显式版本**，并将对数指数优化为 $(7-5\sigma)/(2-\sigma)$，同时给出临界线四次矩主项显式估计 | 为后续将零点密度显式化接入 `ZetaZeroDensityKit` / 有限阈值哥猜桥提供直接公式来源 |

---

## 二、本次落地到工具库的纯 Mathlib Lean 4 模块

所有新形式化定理位于 [`lean/GoldbachCircleToolkit/BinaryBridgeAndRecentGoldbachKit.lean`](../lean/GoldbachCircleToolkit/BinaryBridgeAndRecentGoldbachKit.lean)（命名空间 `GoldbachCircleToolkit.RecentGoldbach`，仅 `import Mathlib`，严格标准三公理），配套可编译示例位于 [`lean/Examples/BinaryBridgeAndRecentGoldbachKitDemo.lean`](../lean/Examples/BinaryBridgeAndRecentGoldbachKitDemo.lean)：

1. **Luo–Song 参数化二进制桥（`arXiv:2611.38910`）**：完整证明对任意满足 $1 \le r \le E$ 且 $4 + 2^E \le B$ 的参数，有限哥猜覆盖 $[4, B]$ 自动无条件延拓为精确 $r$ 个正二幂表示（覆盖 $[2r+4, B+(2^{r+1}-2)2^E]$）与至多 $r$ 个正二幂表示（覆盖 $[4, B+(2^{r+1}-2)2^E]$），并直接验证论文显式端点 $H_{18} = 1208925207928610747318272$。
2. **紧支撑 $\sin^2(\pi x/N)$ 权与加权反射二阶矩归约（`arXiv:2611.38910`）**：证明 `sinSqWeight` 的非负性、$\le 1$、中心反射对称性 $w_N(N-x)=w_N(x)$、半角余弦展开、加权 Cauchy–Schwarz、精确加权反射恒等式，以及由一阶矩下界 + 反射差二阶矩上界直接推出加权卷积严格为正的归约定理。
3. **Pintz–Althöfer 条件例外集指数与 $L^2$ 例外集转移（`arXiv:2610.15559`, `2607.27282`, `2511.05631`）**：纯代数零微积分严格证明 $g(\theta)=\frac{\theta(5-4\theta)}{2(2-\theta)}$ 在 $[1/2, 2/3]$ 上严格单调递增、$g(1/2)=1/2$、$g(2/3)=7/12$、$\forall\theta\in[1/2,2/3),\; g(\theta) < 7/12$，并给出通用 $L^2$ 偏差到例外集基数上界定理。
4. **Harman 符号下界 / 上界夹逼与几乎所有模坏集计数（`arXiv:2602.20917`, `2611.29075`）**：覆盖允许取负值的 Harman 筛下优控函数传递、逐模上下夹逼不等式与几乎所有模例外模集合的 Markov 计数界。
5. **统一单权 Chen $1+2$ 筛正性与 Liouville 变号判据（`arXiv:2612.02559`, `2605.03349`）**：给出单权 $w \le 1$ 且在 $\Omega(n) \ge 3$ 上非正时的 $P_2$ 计数上界与存在性桥，以及加权/无权 Liouville 和严格抵消迫使 $\lambda = \pm 1$ 同时出现的变号定理。
