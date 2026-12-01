# AUDIT — 已证兄弟格点（B1B4 / B2B4 / B3B4 / B4B4）与 (1,1) 的复用性

审计对象（均已在 `official` 分支合并）：
- `FrontierType2B1B4.lean` 423 KB / 446 decls —— 证 **(1,4)** 格点：`Jdeep n (τ₁ n) (τ₄ n)`。
- `FrontierType2B2B4.lean` 423 KB / 447 decls —— (2,4)。
- `FrontierType2B3B4.lean` 530 KB / 574 decls —— (3,4)。
- `FrontierType2B4B4.lean` 126 KB / 168 decls —— 证 **(4,4)** 格点：`Jdeep n (τ₄ n) (τ₄ n)`。

B4B4 只有 B1B4 的 30% 长度，但**它走的路子完全不同、而且是通用的**，是本次审计最重要的发现（见 (b)(c)）。

已列出的桥梁模块（各只有 1 个顶层定理，都是纯 Prop 蕴含式，无中间可复用引理）：
- `FrontierType2MatrixBridge`：把 Type2 矩阵化成 **10 个格点**。假设 `(1,1),(1,2),(1,4),(4,4),(2,2),(2,4),(1,3),(2,3),(3,4)` 九个满足 `‖Jdeep‖≤e·n`、`(3,3)` 满足单侧 `-e·n ≤ Re`，外加两个替换步，推出 `(deepMinor n).re ≥ -e·n`。**我们负责的 (1,1) 是它的第 1 个假设**（`h11`），不是结论。它不提供任何界，纯组装。
- `DeepArcSecondMomentFloor`：对**素数权** `w k = log k·[k prime]`，证明 `∫_{(wideArcs n)ᶜ} ‖S n w u‖² ≥ c·n·log n`。这是**下界/障碍**：说明"二阶矩 + Cauchy–Schwarz"这条路对素数权必然停在 `n log n`，不可能给出 `o(n)`。它不涉及 τ₁。
- `ArcBudgetTransfer`：素数权下「优弧 ≥ c·n」+「劣弧 ≥ -e·n」⇒ Goldbach。最终组装，与格点估计无关。

---

## (a) 它们把 Jdeep 化成什么？

**B1B4（(1,4)，8000 行）——"系数四重和 + Ramanujan + 特征大筛"：**
1. `deepPairIntegral_split`：`Jdeep = outsidePairIntegral + exactNearPair`（远离有理中心 / 中心邻域），阈值来自 `cutoffH`、`maximumStep`。
2. `outsidePairIntegral`（远离部分）用**加权平方平均** `norm_outsidePairIntegral_le`，输入是系数上界 `A`（对 τ₁ 用 `abs_lowBandCoefficient_le`）和原子权上界 `W`（`atomWeight_bound`）。
3. 近中心部分用 **Ramanujan 和展开** + 原始特征（primitive character），把平滑积分化到 `∑_{q}` 的 `conductorBlock`，再用**特征大筛**（`characterLargeSieve`、`weightedCharacterPrefixSieve`、`mixed_character_prefix_moment`）在 dyadic 导体区间上求和，靠 ∑1/φ 与分母权收尾。
4. 残项再拆：`smoothedNearPair` → `primitiveNearPair` → dyadic `primitiveDyadPair`，最后 `norm_deepPairIntegral_le ≤ totalConstant · finalScale n T`，`finalScale = maximumStep/√n · (log)²…`，`eventually_finalScale_le` 收口。

**B4B4（(4,4)，2700 行）——"三因子原子 + 通用原子界 + 预算"：**
1. `mu_complement`：`∑_{d|a, d>U} μ d = -∑_{d|a, d≤U} μ d`（`a>1`）。
2. `expansion`：把 `∑_m τ₄ m·w m` 精确重写成**三因子和**
   `-∑_{b∈Ioc U (n/(B+1))} ∑_{d∈Icc 1 U} μ d·Λ b · ∑_{h∈Ioc (B/d) (n/(bd))} w(b·d·h)`。
   **关键**：第三个因子 `h` 是**自由变量**（只受 `bdh ≤ n` 约束，权为 1），所以内层和是一个**单位权几何和** `wave (b d) (B/d) (n/(bd))`。
3. `atom_sum`：`J4 = ∑_{i,j ∈ pairs×pairs} (cf i·cf j)·atom(step i, step j, …)`，其中 `pairs = (Ioc U (n/(T+1))) × (Icc 1 U)`，`step i = i.1·i.2`，`cf i = μ i.2·Λ i.1`。即**系数全在原子外面，原子内部是单位权 `wave`**。
4. `of_atoms`：只要有一个**对任意 `u v` 一致**的原子界 `‖atom n B H u v l r k s‖ ≤ C·cornerCost n M B H u v`，就把 `J4` 压到 `cornerBudget`，而 `cornerBudget_eventually` 说 `M ≤ n^{2/5}、B ≥ n^{1/3}` 时 `cornerBudget ≤ ε·n`。

所以两者都把 `Jdeep` 化成「**系数 × 单位权指数和**」再逐原子估；差别在 B1B4 用大筛处理带权内层和，B4B4 用三因子分解把权全提到外层、内层变单位权。

## (b) 可复用的通用引理（名字 + 陈述）

**B4B4 的原子层是全 `u v` 通用的，这是最有价值的一批（都可直接 import 复用，或抄进提交文件）：**

| 引理 | 陈述（化简） |
|---|---|
| `CornerFour.awayBound` | `∃ C>0, ∀ n M u v l r k s, 1≤u→1≤v→u≤M→v≤M→M≤n→r≤n/u→s≤n/v → ∫_{(near M (gcd u v))ᶜ} ‖wave u l r · wave v k s‖ ≤ C·((1+log(n+2))² + M·(gcd u v)²/(uv))` |
| `CornerFour.common_peak` | `∫_{near∩wideᶜ} osc = ∑_{q | gcd(u,v)} peakRam n q · ∫_{annulus} osc`（精确等式，全 `u v`） |
| `CornerFour.peakRam_le` | `‖peakRam n q‖ ≤ gcd(n,q)`（Ramanujan 和的上界） |
| `CornerFour.annulus_budget` | 每个 annulus 的 `osc` 积分界，全 `u v` |
| `CornerFour.assemble_atom` | `‖atom‖ ≤ (C+2π)·cornerCost n M B H u v`，由上面三条拼出，**全 `u v`** |
| `CornerFour.of_atoms` | `(∀ u v …, ‖atom‖≤C·cornerCost) → ∀e>0, ∃N, ∀n≥N, Even n → ‖J4‖ ≤ e·n` |
| `CornerFour.sum_budget` | 把原子界经 `pairs_le_fibers` 抬到 `∑_{u≤M}∑_{v≤M} d(u)d(v)(log)²·F u v` |
| `CornerFour.cornerBudget_eventually` | `M ≤ n^{2/5}, ⌊n^{1/3}⌋ ≤ B ≤ H` ⇒ `cornerBudget ≤ ε·n` |
| `CornerFour.latticeSum / spacingSum / coincidentCount` | 有理中心分离度 `∑ (sep)⁻¹ ≤ 8uv(1+log(n+2))`、重合数 `≤ 4·gcd(u,v)` |
| `CornerFour.expansion` | τ₄ 的三因子重写（τ₁ 需另写，见 (c)） |
| `CornerFour.wave_local / wave_sin / waveBound` | 单原子几何和的标准界 `‖wave u l r t‖ ≤ min(r, 2/u·smoothKernel…)` |

**B1B4 的通用部分**（更重，多数是 Mathlib 级一次性引理）：`norm_geometric_phase_sum_le`、`sineKernel`/`integral_sineKernel_uniform`、`hasDerivAt_slidingSineIntegral`、`kernel_sum_range_bound` + `scalarGradient_variation_le`（Abel/分部求和，用于带权内层和）、`additive_large_sieve`、`characterLargeSieve`、`dual_parseval`、`prefix_integral`、`abs_lowBandCoefficient_le`、`divisorPower`、`totalConstant_nonnegative`。

**我们自己的四个 helper 模块已经给了**：
- `FrontierType2B1B1TauSupport`：`m ≤ (U n)² ⇒ τ₁ n m = 0`（τ₁ 在 `n^{1/8}` 以下**恒为零**）。
- `FrontierType2B1B1WidearcsMeasurable`：`wideArcs n` 可测。
- `FrontierType2B1B1BilinearExpansion`：`S n (τ₁ n) t = ∑_{a∈(U,B₁]} c_a ∑_{r∈(U,n/a]} Λ r · E(a r t)` —— 与我们目标命题的 `S`,`τ₁`,`wideArcs` 定义逐字一致。
- `FrontierType2B1B1PhaseQuadrupleExpansion`：`S²E(-nt) = ∑_{a,b} c_a c_b ∑_{r,s} Λ r Λ s E((ar+bs-n)t)`。

## (c) 有没有已证格点**直接蕴含** (1,1)？

**没有。** 逐条否证：
1. **B1B4/B2B4/B3B4/B4B4 的顶层定理各自只含一个 `(τᵢ, τⱼ)` 对**（`(1,4),(2,4),(3,4),(4,4)`），陈述里 `Jdeep` 的两个实参是硬编码的，没有对 `u v` 量化的深次弧界。**不存在**形如 `∀ u v, ‖Jdeep n u v‖ ≤ (∑|u|)(∑|v|)·small` 的已证定理。
2. 唯一**对任意系数**的陈述是 B4B4 的原子层 `awayBound / assemble_atom / common_peak / peakRam_le / annulus_budget`（全 `u v`），但它们**只界单个原子** `atom n B H u v l r k s = ∫_{wideᶜ} osc n u v l r k s`，其中 `osc` 是**单位权** `wave u l r · wave v k s` 乘相位。它们**不含** `Λ`/`μ` 权。
3. 因此要把 (1,1) 接上去，必须先把 `S n (τ₁ n)` 写成「外层系数 × 原子」的形式。B1B1 已有 `BilinearExpansion`：`S n τ₁ t = ∑_{a∈(U,B₁]} c_a ∑_{r∈(U,n/a]} Λ r E(art)`。**这里 `Λ r` 在原子内部**，而 B4B4 的 `atom` 内部无权。所以不能直接套。
4. **结构性障碍（本次审计的硬结论）**：B4B4 之所以能把权全提到外层，是因为 `τ₄` 的条件 `a > B₃ = n^{2/3}` 是**单侧下界**，于是 `m = b·d·h` 中的 `h` 只受 `h > B₃/d` 与 `bdh ≤ n` 约束，是**自由变量**（范围 `(B/d, n/(bd))`，长度可观）。而 `τ₁` 的条件是 `U < a ≤ B₁ = n^{1/4}`，**上界封顶**，所以同一分解得到 `h ∈ (U/d, B₁/d]` —— h 的**范围只有 `n^{1/4}` 长且被封死**，第三个因子不再是"自由长变量"。
5. 更致命的是预算数字：`of_atoms`/`sum_budget` 需要 `n/(T+1)·U ≤ M` 且 `cornerBudget_eventually` 需要 **`M ≤ n^{2/5}`**。B4B4 取 `T = cutT = n^{2/3}` 得 `step ≤ n^{1/3+1/16} = n^{19/48} < n^{2/5}`，**刚好过线**。若按 τ₁ 的封顶取 `T = B₁ = n^{1/4}`，则 `step ≤ n/(n^{1/4})·n^{1/16} = n^{13/16} ≫ n^{2/5}`，`cornerBudget_eventually` 的前提**不成立**，`cornerBudget` 的 `M²(log)²` 项给 `n^{13/8}`，逐原子相加超过 `n`。

结论：**(1,1) 不能由已证模块一步代入得到**；B4B4 的原子层可以整块复用（它确实是 `∀ u v`），缺的是 τ₁ 侧的两样东西（见下）。

## (d) 证明长度与关键难点

| 格点 | Lean 行数/字节 | 关键难点 |
|---|---|---|
| (1,4) B1B4 | ~8140 行 / 423 KB / 446 decls | 系数带权 + 高带；Ramanujan 展开 → 原始特征 → **特征大筛**在 dyadic 导体上求和；Abel 求和 (`kernel_sum_range_bound`)；常数账 `776 + 10240000·gcdSeriesConstant` |
| (2,4) B2B4 | 423 KB | 同上，中带 |
| (3,4) B3B4 | 530 KB | 同上，最大，`B₂–B₃` 带 |
| (4,4) B4B4 | 2700 行 / 126 KB / 168 decls | **短得多**：三因子分解 + 通用原子界 + `cornerBudget_eventually`。难点全在"预算"：`divisorPower`、`cornerCost_sum`、`cornerBudget_eventually` 的 `n^{1/120}` 记账 |

即：「有一个自由因子」的高带格点走 B4B4 的路（2700 行）；「两个因子都封顶」的低带格点不得不走 B1B4 的（8000 行）大筛路。**(1,1) 属于后者。**

---

## 回答 lead 的两个定向问题

**Q1：有没有对任意系数对 `u v` 成立的深次弧界（形如 `‖Jdeep n u v‖ ≤ (∑|u|)(∑|v|)·小量`）？**
**没有。** 最接近的是 B4B4 的 `awayBound`（对任意 `u v` 的"远离中心"部分：`≤ C((log)² + M·gcd²/(uv))`）与 `assemble_atom`（对任意 `u v` 的**单位权原子**界）。两者都：(i) 只管一个原子/远离段，不含整个 `Jdeep`；(ii) 原子内层是单位权 `wave`，**不含 `Λ`**。所以"代入 `u=v=τ₁` 并估 `∑|τ₁|`"这一步在现有模块里**没有对应定理**——`τ₁` 进不去，因为进 `atom` 的必须是"外层常数 × 单位权 wave"。

**Q2：三个模块的顶层陈述、以及桥的两端。**
- `DeepArcSecondMomentFloor`（47 KB，1 个定理）：素数权下 `∫_{wideᶜ}‖S n w‖² ≥ c·n·log n`。这是**二阶矩的地板**（下界），不是桥。它告诉我们：任何"`‖Jdeep‖ ≤ ‖S‖_{L²(deep)}²` 型"的路线对素数权**必然失败**（`n log n` 无法压到 `o(n)`）。它是**反向证据**：说明 (1,1) 必须用 τ₁ 的算术结构（μ 抵消/大筛），不能只靠平方平均。
- `ArcBudgetTransfer`（7.6 KB，1 个定理）：素数权 `(major ≥ cn) ∧ (minor ≥ -εn) ⇒ Goldbach`。**与格点估计无关**（它消费结论，不生产估计）；`split_arc_integral` 是其中唯一的私有小引理（`∫_A + ∫_{Aᶜ} = ∫`）。
- `FrontierType2MatrixBridge`（7.3 KB，1 个定理）：**10 格点 + 2 替换步 ⇒ deepMinor ≥ -εn**。它的**消费端**是 `(deepMinor n).re ≥ -e·n`（素数权）；**生产端**是我们缺的 10 个格点，其中 **(1,1) 是 `h11` 假设**。
- **桥两端写清楚**：矩阵桥把「(1,1) 的深次弧界」当作**输入假设** `h11 : ∀e>0, ∃N, ∀n≥N, Even n → ‖Jdeep n (τ₁ n) (τ₁ n)‖ ≤ e·n`，输出是 (3,3) 的单侧下界。所以**缺的一端就是 (1,1) 本身**——它不在任何已证模块里；另一端（组装到 deepMinor）**已经现成**。

**关于 lead 提的 "宽弧项 ≈ R(n)"**：现有模块里**没有**"宽弧积分 ≈ 主项"的现成估计。(4,4) 的 `GoldbachExplicitModeledMajor`（B4B4 后半，1335–2671 行）证的是**另一个模型的优弧下界**（`kernelMass_floor`：`‖kernel n t‖ ≥ n/2` 在 0 附近，`kernelMass ≥ n/24`），那条是给素数权模型用的，**不能**搬到 τ₁×τ₁。所以 lead 设想的"`Jdeep = R(n) - ∑ ccΛΛ∫_{wide}E`，宽弧项 ≈ R(n)"这条捷径，在仓库里**没有现成件**，而且方向也反了：对 (1,1) 我们要证的是 `‖Jdeep‖ = o(n)`（深次弧本身小），不是"宽弧吃掉主项"。

---

## (1,1) 缺的那一块（一句话）

**缺一个「τ₁ 侧的三因子分解」**：τ₁ 的 `a` 有**上界** `B₁` 封顶，`m = b·d·h` 里 `h ∈ (U/d, B₁/d]` 范围太短、且步长 `u = b·d` 可达 `n^{13/16}`，使 `M ≤ n^{2/5}` 的预算前提失效。要么
- **路线 A（重）**：照 B1B4 走——保留 `Λ` 在原子内层，用 Abel/分部求和（`kernel_sum_range_bound` + `scalarGradient_variation_le`）把带权内层和换成单位权原子 + 变差项，再用特征大筛。约 8000 行量级。
- **路线 B（新）**：给 B4B4 的原子层加一个**带权原子** `atomW n B H u v (w : ℕ→ℂ) l r k s`（内层 `∑ w(h)·phase(u h t)`），把 `awayBound`/`assemble_atom` 的证明重做一遍（它们对权是线性的，`waveBound` 要换成带权版本：`‖∑_{h∈(l,r]} w h e(uh t)‖ ≤ ‖w‖_∞·min(r, 2/u·K)` 加 Abel 变差），并给 (1,1) 重做预算：只对**实际出现的步长** `u = b·d` 求和，而不是 `Icc 1 M`。这条明显短，但预算那一关（`M^{2}(log)^{2}` 项）必须用"步长稀疏性"绕过，是本格点真正的数学缺口。
