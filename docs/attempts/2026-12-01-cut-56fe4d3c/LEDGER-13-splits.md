# 13 刀拆分账本：`L-goldbach-cut-56fe4d3c93ba2d0b10e28a6b`

> 任务：`n ≡ 4 (mod 6)` 偶数的**高带素数**次弧带符号贡献 `Re Jminor ≥ −n/288`（1245 分，`minor-truncation`，#3 premise of `L-goldbach-bulk-fixed-288`）。
> 结论：**13 刀全部走完，未完成证明**。前 4 刀在 Lean 中真证（`Split.lean`），第 5 刀引用现成定理，第 6–13 刀把问题精确归约到平台登记为未完成的那个核心。

| 刀 | 拆分内容 | 做法 | 结果 | 依据 / 产物 |
| :-- | :--- | :--- | :--- | :--- |
| S1 | 主弧集可测 | Lean 真证 | ✅ | `Split.lean` `arcs_measurable`（照 `FrontierType2B1B1WidearcsMeasurable` 改参数） |
| S2 | 补集恒等式 `∫_{Aᶜ} = ∫₀¹ − ∫_A` | Lean 真证 | ✅ | `Jminor_eq_full_sub_arc`（`Set.indicator_compl` + `integral_sub`） |
| S3 | 正交性/Parseval：全圆积分 = 表示数 | Lean 真证 | ✅ | `integral_S_mul_S`（`∫₀¹E(mt)dt = δ_{m,0}`，`integral_E_int`） |
| S4 | `Jminor = R_high − ∫_{arcs}` | Lean 真证 | ✅ | `Jminor_eq_Rhigh_sub_arc` |
| S5 | 主弧积分**下界** `n/144 ≤ Re ∫_{arcs} S_w²E(−n)` | 引用现成定理 | ✅ 已有 | `Conjectures.Goldbach.MajorFixed144`（常数 1/144，与冻结的 `Q=log²`、`arcs` 逐字一致；本机 `#print axioms` 干净）；另有 `ArcMajorFloor`（`∃c>0`） |
| S6 | 主弧积分**上界** `Re Jarc_Λ ≤ R_Λ + εn` | 审计 | ❌ 没有 | 全库该形状只出现在假设位/等价式：`MinorSavingIffMajorUpper`（等价，不证任一侧）、`MajorUpperToGoldbach`、`ArcBudgetTransfer`、`FullGoldbachFromMinor`、`Endgame`；平台登记为未完成目标 `L-goldbach-arc-minor-saving`（`ArcMinorSaving.lean` 不存在），brief 明说「均方估计只控制平均，**逐点下界是主要缺口**」 |
| S7 | 高带（`k>n^{1/3}`）的带符号单侧下界 | 审计 | ❌ 缺 | 平台 `L-goldbach-bulk-signed-floor`（`BulkSignedFloor.lean` 在 main **不存在**）；`Endgame` brief：「不是通往定理的一步，而是已经足够推出定理本身」，且 `k³≤n` 截断没有降低难度 |
| S8 | 主弧 Ramanujan 展开 `majorU = principalWindow + Σ_q ∫ ramModel` | 引用现成定理 | ✅ 已有 | `MajorArcRamanujanExpansion.majorU_eq_ramanujan`（对**任意**系数成立） |
| S9 | 模型传递：`‖majorU − 奇异模型‖ ≤ φ(q)(2‖M‖e + e²)` | 引用现成定理 | ⚠️ 条件式 | `MajorArcModelTransfer.norm_majorU_sub_singular_le`（误差 `Ee_q` 是**输入假设**） |
| S10 | `ψ(n;q,a) − n/φ(q)` 的显式误差（`q ≤ log^B n`） | 审计 | ⚠️ 半有 | `prime_progression_error`（`ArcMajorFloor:4204`）：`≤ M·n/(log n)^A + (log₂n)log q + 2√n·log n`，形式对但 `M, x₀` **非显式**（Siegel–Walfisz 底层）；`FixedApThetaHalfBudget` 只覆盖 `q ≤ 105`、`10^16 ≤ n < e^{e^{19/5}}` |
| S11 | `R_Λ(n) = 𝔖(n)·n·(1+o(1))` | 审计 | ❌ 没有 | 卷积只有平凡界 `≤(n+1)log²n`（`PrimeWeightBasics`）与「`conv=0 ⟺ 无素数对`」；奇异级数只到有限乘积下界 `≥75/128`（`FiniteSingularProductLower`）与扭结比值（`SharpSingularSeriesRatios`） |
| S12 | `Σ_{q≤Q}` 的误差求和 | 依赖 S10/S11 | ⚠️ 可做但无来源 | `ExplicitMajorProgressionBudget` 已把「主弧↔模型差」写成 AP 前缀偏差的预算，但 `discrepancy` 未数值化 |
| S13 | 组装（`n ≡ 4 mod 6` 分支） | 逻辑 | ❌ 卡在 S6/S7 | 见下 |

## 关键结构性发现

1. **对角/非对角分解**：令 `K(n,d) = ∫_{(arcs n)ᶜ} E(d t) dt`，则
   `I n = (1−|arcs n|)·R_high(n) + Σ_{d≠0} T(d)K(n,d)`，
   其中 `R_high(n) = Σ_{p+r=n, p,r>n^{1/3}} log p log r ≥ 0`，`T(d) = Σ_{p+r=n+d} high p high r`。
   对角项非负（`1−|arcs n| ≥ 0`），所以目标等价于**非对角项的模 ≤ n/288**。
2. **现成的非对角小位移段**：`BulkNearShiftBound`（已证）给出
   `‖Σ_{0<|d|≤H} T(d)K(d)‖ ≤ 4C·H·Q(1+log Q)²(C+1+log(n/H)+2log Q)`（`C=log4`）。
   大位移段没有现成件，且粗估 `Σ_{H<|d|≤n} T(d)|K(d)| ≍ n·Q²·log(n/H)` 会超过 `n`（`T(d)≈n`、`|K(d)|≲Q²(|d|/n²+1/|d|)`），必须用相位相消——这正对应 S6/S7 的核心。
3. **母题对照**：`L-goldbach-bulk-fixed-288` 的陈述**没有** mod 6 限制，本 cut 是它的**特例**；平台已把同一母题切成 `n≡2`、`n≡4`、上界/下界若干条，我们领的这条是"最薄"的一侧，但仍然触到同一个开放核心。
4. **两侧都没证**：`MinorSavingIffMajorUpper` 把「minor 下界」与「major 上界」证成**等价**，本 cut 用到的正是这个等价的两侧之一；平台 endgame 用的另一侧同样未证。

## 判定

`L-goldbach-cut-56fe4d3c93ba2d0b10e28a6b` **不能在现有模块上收口**：S1–S5、S8 都是现成的（前四条本轮已 Lean 化），S9/S10/S12 有条件或半成品，**S6/S7/S11/S13 合起来就是开放核心（minor 弧逐点下界 / major 弧上界）**。这条 cut 的"薄"只体现在常数与分支上，不在数学难度上。
