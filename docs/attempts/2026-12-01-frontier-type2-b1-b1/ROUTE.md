# ROUTE.md — (1,1) 格点的数学路线与缺口

目标：`∀ e>0, ∃N, ∀ n≥N, Even n → ‖Jdeep n (τ₁ n) (τ₁ n)‖ ≤ e·n`。

## 0. 已知素材（都能 import）

- `S n τ₁ t = ∑_{a∈(U,B₁]} c_a ∑_{r∈(U,n/a]} Λ r · E(art)`，`c_a = ∑_{d|a, d>U} μ d`（`BilinearExpansion`）。
- `S²E(-nt) = ∑_{a,b} c_a c_b ∑_{r,s} Λ r Λ s E((ar+bs-n)t)`（`PhaseQuadrupleExpansion`）。
- `τ₁ n m = 0` 当 `m ≤ (U n)² = n^{1/8}`（`TauSupport`）——**τ₁ 没有小频率**。
- `‖τ₁ n m‖ ≤ (log n)·d(m)`，`∑_{m≤n} d(m)² ≍ n(log n)³`。
- 单变量压缩：`‖S n τ₁ t‖ ≤ ∑_m |τ₁ m| ≤ L·∑_{a≤B₁}|c_a|·(n/a) ≪ n^{15/16} L²`（逐点，`L = 1+log(n+2)`）。

## 1. 为什么朴素路线不够（必须写下来的负结果）

**(i) 逐点 sup 不够。** `‖Jdeep‖ ≤ ‖S τ₁‖_∞² ≪ n^{15/8}L⁴ ≫ n`。

**(ii) L² / Cauchy–Schwarz 停在 `n log³ n`。**
`‖Jdeep n u v‖ ≤ ‖S u‖_{L²[0,1]}·‖S v‖_{L²[0,1]} = (∑|u k|²)^{1/2}(∑|v k|²)^{1/2}`（Parseval），
对 τ₁：`∑_m |τ₁ m|² ≤ L²∑_{m≤n} d(m)² ≍ n log³ n`，得 `‖Jdeep‖ ≪ n log³ n = n^{1+o(1)}`。
这正是 `DeepArcSecondMomentFloor` 的障碍在 τ₁ 侧的对应物：**任何纯二阶矩路线只能到 `n^{1+o(1)}`，凑不出 `e·n`**。这也说明本格点的 `o(n)` 必须来自**算术抵消**（μ 的 Vaughan 结构 / 大筛），不能来自范数插值。

**(iii) 原子直加也不够。** 用 B4B4 的原子框架（见 AUDIT (c)(d)）：τ₁ 的唯一三因子写法是
`m = b·d·h, d ≤ U, h ∈ (U/d, B₁/d], b > U 且带 Λ`
⇒ 步长 `u = b·d` 最大到 `n/U = n^{15/16}`，h 的窗口长 `≤ B₁ = n^{1/4}`。
原子数 `≈ n/U · U = n`（按 pairs 计 `n^{3/4+1/16} = n^{13/16}`），每个原子 `≤ r·s ≤ n^{1/2}`，
`∑ ≈ n^{13/16}·n^{1/2}·L² = n^{21/16} ≫ n`。**必须用 c_a 的 μ 抵消**，否则任何"逐原子取绝对值"的账都过不了。

## 2. 路线（推荐 A，可行 B）

### A. 照 B1B4 的带权原子路线（保守，约 8000 行量级）
1. `Jdeep = R - W`，`R = ∑_{a,b} c_a c_b ∑_{r,s} Λ r Λ s ∫_{deep} E((ar+bs-n)x)`，`W` 为宽弧同一被积函数。
2. 远离部分：`∫_{deep∩(near)ᶜ} |S τ₁|²` 用 B4B4 的 `awayBound`（对 `u v` 全通用，**但要把 `wave` 换成带 `Λ` 权**：`‖∑_{h∈(l,r]} Λ h e(uh t)‖ ≤ L·min(r-l, 1/‖u t‖)` 的 Abel 变差版本，`kernel_sum_range_bound`+`scalarGradient_variation_le` 可复用）。
3. 近中心部分：`near M g` 拆成 `q | g` 的 annulus，用 Ramanujan `peakRam n q`（`‖·‖ ≤ gcd(n,q)`，全 `u v` 通用）+ `annulus_budget`，把 `∑_{r,s} Λ r Λ s` 换成对 `q` 的 `∑ (gcd(n,q)/q)·…`，再用**特征大筛**（B1B4 已有 `characterLargeSieve`, `weightedCharacterPrefixSieve`, `mixed_character_prefix_moment`，可直接 import）在 dyadic 导体上收。
4. 常数账：目标 `o(n)`，允许任意 `log` 幂；只要 `n` 的指数 `1` 严格小于 1。

### B. 给 B4B4 的原子层加"带权原子"（新，估计 1500–2500 行）
1. 定义 `atomW n B H u v (w w' : ℕ→ℂ) l r k s := ∫_{wideᶜ} (∑_{h∈Ioc l r} w h·E(u h t))·(∑_{h'∈Ioc k s} w' h'·E(v h' t))·E(-nt)`。
2. 重证 `awayBound`（权的 `L¹`/变差进界）：`≤ ‖w‖_∞‖w'‖_∞·C((log)² + M g²/(uv))` 加变差项。
3. 重证 `common_peak`/`assemble_atom`：对权线性，只需把 `wave_cap`/`wave_sin` 换成带权版本。
4. **预算关（真缺口）**：`sum_budget` 用 `pairs_le_fibers` 把所有 `u ≤ M` 都算进去，`M = n^{13/16}` 时 `M²L²` 项爆炸。必须改为**只对实际步长集 `{b·d}` 求和**，用
   `∑_{(b,d), bd = u} 1 ≤ d(u)` 且 `∑_{u ≤ X} d(u) ≍ X log X` 但 `u` 只在 `{bd : b>U, d≤U}` 里取——这个集合的计数是 `n^{13/16}` 而非 `M = n^{13/16}`（数量级恰好相同，所以**必须**用 `u` 的乘法结构：`u = bd` 中 `d ≤ U` 强制 `u` 有一个 `≤ U` 的因子，`∑_{u ≤ M, ∃d≤U: d|u} d(u) ≍ M log M · (U/M)^{?}`… 这一条要重新算，是唯一可能翻车的地方）。

## 3. 我的判断：能否在现有模块上收口？

**不能。** 具体缺三样：
1. **没有**「(1,1) 格点」或「任意系数对深次弧界」的已证定理（AUDIT (c)）。
2. B4B4 的通用原子层只管**单位权** `wave`，`Λ`/`μ` 权进不去（AUDIT (c)(d)）。
3. 预算前提 `M ≤ n^{2/5}` 对低带 `T = B₁ = n^{1/4}` **失效**（步长可到 `n^{13/16}`），`cornerBudget_eventually` 不能直接用（AUDIT (c) 第 5 点）。

**可行的最短增量**：走 B，先补「带权原子 + 权的 Abel/变差界」（这两块是纯分析，无算术，最可能在 1–2 周内 Lean 化），再单独攻预算关。若预算关过不去，(1,1) 就得回到 A 的大筛路线。

## 4. 本次 Lean 产出

**`Est.lean`：编译通过（`lake env lean` 无 error，仅 1 条 `Set.mem_setOf_eq` deprecation warning），LF，5.7 KB，无 `sorry`/`axiom`/双引号/`%`/attribute。** 已证 9 项（全部用冻结目标的定义逐字写出，可直接搬进提交文件）：

| 名字 | 陈述 |
|---|---|
| `LabB.wideArcs_measurable` | `MeasurableSet (wideArcs n)`（自足重证，不依赖 helper 模块的 let 匹配） |
| `LabB.deep_measurable` | `MeasurableSet (deep n)` |
| `LabB.norm_E` | `‖E y‖ = 1` |
| `LabB.E_add` | `E x * E y = E (x + y)` |
| `LabB.norm_S_le` | `‖S n u t‖ ≤ ∑_{k≤n} |u k|` |
| **`LabB.norm_Jdeep_le`** | `‖Jdeep n u v‖ ≤ (∑_{k≤n}|u k|)·(∑_{k≤n}|v k|)` |
| `LabB.intervalIntegrable_indicator_phase` | `IntervalIntegrable (fun x => deep.indicator (fun y => E (c*y)) x)` |

（另有 3 个 `def`：`E, S, deep`；`Jdeep`/`tau1`/`wideArcs` 等按目标原样。）

**`Est_draft.lean`（草稿，含 `sorry`，不可提交）**：剩下的唯一目标是
`Jdeep_eq_sum_integral`（四重 Fubini 展开），`hpt` 逐点恒等式已经在 `Est.lean` 里证过，卡在
`intervalIntegral.integral_finsetSum` 的语法匹配（被积式里的内层和被展开了
`(fun x => …) x` 而不是求和指标的函数），修法两条已记在文件头注释里（`funext` 重述成函数等式，或改走 `MeasureTheory.integral_finset_sum` on `Set.Ioc 0 1`）。纯机械，无数学障碍。

**未 Lean 化、只在纸上的**：`∑_m |τ₁ m| ≪ n^{15/16}log²n` 的压缩、
L²/Parseval 的 `n log³ n` 界、以及 B4B4 原子层的带权版本（ROUTE §2 B）。
