# split-b 审计：平台已合并的主弧 / 显式误差模块对 S5–S7 的覆盖

审计对象：`official/lean/Conjectures/Goldbach/`（1087 个 `.lean`，全部 `theorem Conjectures.Goldbach.*` 顶层结论）。
方法：只读 `Select-String` 抓顶层 `theorem` 签名 + 文件头注释，逐条比对冻结命题的 `w/E/S/Q/arcs` 定义；
未整篇读证明体，未做 `#print axioms` 的机器核验（见 §5 局限）。`official` 未改动。

---

## 1. 平台有没有「主弧积分 ≤ 主项 + 显式误差」的已证定理？

**没有。** 全库不存在以 `Re Jarc_Λ ≤ conv w w n + e·n`（或 `≤ 𝔖(n)n + err`）为**结论**的定理。
定向检索证据：`(major n).re ≤` 只出现在
`MajorUpperToGoldbach.lean:18`、`MinorSavingIffMajorUpper.lean:151/167/178`、`WeightArcSplit.lean:90/113`
——全是**假设位置**或**等价式**。

逐模块（顶层定理 / 实际内容）：

| 模块 | 顶层定理（行号） | 实际给出的东西 |
|---|---|---|
| `MajorArcLocalModel.lean` | `majorU_eq_sum` L312、`arcs_eq_iUnion` L71、`arcIcc_disjoint` L110 | 主弧 = 互不相交 `arcIcc` 的有限并；`majorU` = 逐弧积分之和。**恒等式** |
| `MajorArcResidueSplit.lean` | L194（bundle） | `S n u (a/q+β) = Σ_r E(ra/q)·Sres(r,β)`、`‖Sres‖` 质量界。**恒等式/逐点界** |
| `MajorArcResidueModel.lean` | `integral_arc_residue_model` L234、bundle L253 | 单弧被积函数的剩余类展开。**恒等式** |
| `MajorArcRamanujanExpansion.lean` | `majorU_eq_ramanujan` L465（需 `2Q²<n`） | `majorU = principalWindow + Σ_{q=2}^{Q} ∫ ramModel`。**精确恒等式**（把主弧拆成 q=1 主项 + 拉马努和项） |
| `MajorArcModelTransfer.lean` | `norm_majorU_sub_model_le` L218、**`norm_majorU_sub_singular_le` L268**、bundle L335 | 最接近「主项+显式误差」的一条：`‖majorU − principalWindow − Σ_q (c_q)²cR(q,n)∫(S n 1)²E(−nβ)‖ ≤ Σ_q width·φ(q)(2B·Ee_q+Ee_q²)`。但误差里的 `Ee` 是**假设输入的局部逼近误差**（`‖S n u(a/q+β) − c_q S n 1(β)‖ ≤ Ee_q`），主项是**模型**不是 `conv w w n`。**条件式** |
| `MajorArcAbelApproximation.lean` | L575 | Abel 求和/分类拆分。**恒等式与界** |
| `MajorArcTotalExpansion.lean` | L417 | 总和展开 + `‖majorU‖ ≤ 4Q²/n·(Σ|u|)²` 等粗上界。**粗上界，非 n 级主项** |
| `ExplicitMajorProgressionBudget.lean` | L790 | `n ≥ 10⁶ → ‖major n − modeledMajor n‖ ≤ progressionBudget n`；budget = Σ_{q≤log²}Σ_a ∫ prefixCost(discrepancy)。**把主弧误差化归为 AP 前缀偏差的形状**，`discrepancy` 未被数值界住 |
| `ExplicitModeledMajorFloor.lean` | L758 | `n ≥ 10⁶ 偶数 → Re modeledMajor ≥ n/72`。**模型的下界** |
| `ArcMajorFloor.lean` | **L5553** | `∃c>0 ∃N ∀n≥N Even n → c·n ≤ Re major n`。**下界** |
| `MajorFixed144.lean` | **L5555** | `∃N ∀n≥N Even n → n/144 ≤ Re major n`。**下界，常数显式 1/144** |
| `HighWeightMajorUpperFromFull.lean` | `high_major_upper_of_full` L173、L185 | `[Re major_w ≤ conv w w + c/4·n] + budgetMaj+budgetConv ≤ c/4·n ⇒ [Re major_{rest K} ≤ conv(rest K)(rest K) + c/2·n]`。**条件于全权上界** |
| `HighWeightMajorUpperToGoldbach.lean` | L51 | 逐 n：主弧地板 + 高带主弧上界 + 低段预算 ⇒ 存在素数对。**条件式归约** |
| `MinorSavingIffMajorUpper.lean` | `per_n` L150、`main_iff` L163、L178 | `−(e n) ≤ Re minor n ⟺ Re major n ≤ conv n + e n`，两个方向都证了**等价**；**两侧都没证** |
| `FrozenRelativeMajorMargin.lean` | L763（`core` L729） | `[c n ≤ Re major] + [−(c/2)n ≤ Re I(high,high)] ⇒ conv ≥ c n/4`。**条件式骨架** |

结论：平台有 (i) 主弧的**精确代数展开**（Ramanujan/局部模型/剩余类），(ii) 主弧的**线性下界** n/144，
(iii) 主弧误差到 **AP 偏差**的**预算式**，但**没有任何无条件的 n 级主弧上界**。这一条只以
等价式（`MinorSavingIffMajorUpper`）+ 条件归约（`ArcBudgetTransfer`、`MajorUpperToGoldbach`、
`FullGoldbachFromMinor`、`Endgame`）的形式存在。

---

## 2. ψ(n;q,a) − n/φ(q)（q ≤ log^A n）平台最强显式误差

最强**无条件**陈述在 `ArcMajorFloor.lean`：

**(a) 算术形式** `prime_progression_error`（L4204）：
```
∀ A B > 0, ∃ M > 0, ∃ x₀ > 1, ∀ N q b, x₀ ≤ N → 0 < q → (q:ℝ) ≤ (Real.log N)^B →
  b < q → b.Coprime q →
  |classMass (N+1) q b − N/q.totient| ≤ M·N·(log N)^(−A) + (log₂ N)·log q + 2√N·log N
```
- 误差形式：**N·(log N)^{−A}**（A 任取），不是 `N·exp(−c√log N)`；
- q 范围：**q ≤ (log N)^B**（B 任取）；
- **常数 M 非显式**（只 `∃ M > 0`），阈值 `x₀` 也非显式；
- 后两项是素数幂修正与 ψ→θ 截断的加性余项（`prime_progression_error` 的注释自述）。
- 同文件还有 `all_class_error`（L4245，含非既约类）、`classMass`（L4051）/`classError`（L4053）定义。

**(b) 特征形式** `SiegelWalfisz : Prop`（L56），`theorem siegelWalfisz`（L3701）：
```
∀ A B > 0, ∃ M > 0, ∃ x₀ > 1, ∀ x ≥ x₀, ∀ d > 0, (d:ℝ) ≤ (log x)^B,
  ∀ χ primitive (mod d): ‖primeCharacterError x χ‖ ≤ M·x·(log x)^(−A)
```
即 **Siegel–Walfisz**（`quadratic_siegel` L1704 供常数），常数**非有效**。

**(c) 实际在主弧证明里用的是特例**：`uniform_prefix_error`（L4340 附近）取
`all_class_error 16 4`，即 **A = 16, B = 4**，装进
`errorEnvelope M n = M·2^16·n/(log n)^16 + 32(log n)^3 + 2√n log n + 1 + (log4+1)(√n+1)`，
再由 `totalArcError_sublinear`（L4627）得 `totalArcError n / n → 0`。这是 S5 证明的引擎。

**(d) 其它路线（都不更强）**：
- `GrhProgressionError`（L3897）：**GRH 条件**下 `∃ C > 0, ∀ q≥1 coprime a, X≥2:
  |Σ_{k≤X,k≡a}Λ(k) − X/φ(q)| ≤ C·√X·(log(2qX))²`（所有 q，常数非显式）。**不是无条件**。
- `FixedApThetaHalfBudget`（L14144）：**显式数值证书**，`q ≤ 105`、`10^16 ≤ n < exp(exp(19/5))`
  时 `|Σ_{k≡a}Λ(k) − n/φ(q)| ≤ n/200`。范围有限、q 很小。
- `ExplicitMajorProgressionBudget`（L790）：只给「主弧 vs 模型」的预算形状，`discrepancy` 是输入。

结论：**曲线上最强 = N(log N)^{−A}（q ≤ (log N)^B），但常数非显式**；没有 `N exp(−c√log N)` 形态；
唯一带显式数值常数的是 q ≤ 105 的有限区间证书。

---

## 3. R_Λ(n) = 𝔖(n)·n·(1+o(1)) 有没有已证件？

**没有。** 平台**没有**任何 `conv w w n ~ 𝔖(n)·n`、也没有 `conv w w n = m n + o(n)` 形式的定理。

现有的是碎片：
- `conv` 只有**平凡界**与结构事实：`PrimeWeightBasics.lean:167` `conv w w n ≤ (n+1)(log n)²`；
  `:119` `conv w w n = 0 ↔ 该 n 无素数对`；`RepresentationWeightBridge.lean:21`、
  `WeightCountSandwich.lean:12`（`(log2)²·#reps ≤ conv`）。
- 奇异级数只到**有限乘积下界与比值**：`FiniteSingularProductLower.lean:3`
  （`S ⊇ {3,5,7}` 时 `∏_{p∈S}(1−(p−1)^{-2}) ≥ 75/128`）；`SharpSingularSeriesRatios.lean:4181`
  （扭结奇异级数的**比值**上界 √5/3、极值、正性地板；`InverseGoldbachSingularGap` L3502、
  `SharpTwistedGoldbachGap` L3372）。
- 主项形状只到**模型层**：`MajorArcModelTransfer.norm_majorU_sub_singular_le`（L268）给出
  `majorU ≈ principalWindow + Σ_q (c_q)²cR(q,n)·K_q`（奇异级数形状，但比较对象是模型）；
  `ExplicitModeledMajorFloor`/`ExplicitMajorProgressionBudget` 里的 `modeledMajor`（L790 定义）同层。
- 例外计数框架里出现的 `m`（`ExceptionDyadicBound.lean`、`ExceptionMainDeficit.lean`）是
  **抽象模型**（假设 `c·X ≤ m n` + 方差界），不是 `𝔖(n)n` 的渐近定理。

结论：𝔖(n) 的**有限乘积下界**与**扭结比值**有，`R_Λ ~ 𝔖 n` 的**渐近等式没有**。
（注：`R_Λ = Re Jarc + Re minor`，所以这条渐近本身要等 S6 才能落地。）

---

## 4. 结论：S5 / S6 / S7

### S5（主弧地板 / 主项下界）——**已有**
- `MajorFixed144.lean:5555`：`∃N, ∀n≥N, Even n → n/144 ≤ Re major n`（常数**显式 1/144**，与冻结的
  `w/E/S/Q=log²/arcs` 定义逐字一致）；
- `ArcMajorFloor.lean:5553`：`∃c>0, N` 同款（c 未写死）；
- 配套：`ExplicitModeledMajorFloor`（模型 n/72，n≥10⁶）、`ExplicitMajorProgressionBudget`（模型↔实际预算）、
  `SiegelWalfisz` + `totalArcError_sublinear`（误差 o(n) 的引擎）。
- 差什么：**没差**。要「显式阈值」的话只有 `∃N`（非数值），这是唯一可挑的点。

### S6（主弧 ≤ R_Λ + 显式误差 / 等价地次弧带符号下界）——**没有**
- 只有等价式 `MinorSavingIffMajorUpper`（L150/L163/L178）与条件归约
  `ArcBudgetTransfer`（L7）、`MajorUpperToGoldbach`（L5）、`FullGoldbachFromMinor`（L6）、`Endgame`（L3）。
- 平台自己的登记表 `research/gaps.json` 把它列为**未完成的研究目标**：
  `L-goldbach-arc-minor-saving`（模块 `Conjectures.Goldbach.ArcMinorSaving`，**该文件在 `main` 不存在**），
  brief 原文：「保留频率相位的抵消。均方估计只控制平均，**逐点下界是主要缺口**」。
- 还差的：`−(εn) ≤ Re minor n`（∀ε>0, 充分大偶数）这一条 n 级带符号下界；它**恰好等价于**主弧上界。
  （若按你给的写法 `R_Λ − Re Jarc_Λ ≤ n/288 + o(n)`，即 `Re minor ≤ n/288 + o(n)`，
  那是同一对不等式**另一侧**：由 `per_n` 它等价于 `Re major ≥ conv w w − n/288 − o(n)`。
  两侧都**没有**已证；平台端到端用的是**下界侧**。）

### S7（高带 k > n^{1/3}）——**半有**
已证（都在 `main`）：
- 拆分：`MinorBilinearSplit`（L5）`I(w,w) = I(low,low) + 2I(low,high) + I(high,high)`；
- 低低 o(n)：`SmallSmallSaving`（L5）`∀e>0 ∃N ∀n≥N, ‖I(low,low)‖ ≤ e·n`；
- 低高 o(n)：`SmallBulkSaving`（L254）`∀e>0 ∃N ∀n≥N, ‖I(low,high)‖ ≤ e·n`；
- 高带主弧上界由**全权**上界导出：`HighWeightMajorUpperFromFull`（`high_major_upper_of_full` L173 / L185），
  budget 里 `budgetMaj+budgetConv` 用 `K = n^{1/3}` 时为 `n^{2/3}log²n = o(n)`，成立；
- 逐 n 汇合：`HighWeightMajorUpperToGoldbach`（L51）、`MinorMarginToGoldbach`、
  `FrozenRelativeMajorMargin`（L763）、`Endgame`（L3）。
**缺的只有一条**：`L-goldbach-bulk-signed-floor`（`-(e n) ≤ Re I n (high n) (high n)`，逐偶数），
模块 `Conjectures.Goldbach.BulkSignedFloor` / 文件 **`BulkSignedFloor.lean` 在 `main` 不存在**。
`Endgame` 的 brief 原文：「六条已发布结论…它说明**唯一未决的 bulk-signed-floor 不是通往定理的一步，
而是已经足够推出定理本身**」；并（据该 brief，仓库内未搜到 `bulk_floor_of_minor` 实体）
「截断与不截断互相蕴含，所以 `k^3 ≤ n` 的拆分没有降低难度」。

### 最小缺口（一句话）
**平台缺的只有「高段（k > n^{1/3}）次弧的逐偶数带符号单侧下界 `−(εn) ≤ Re ∫_{arcsᶜ} |S_n(high)|²E(−nt)`」
这一条——它等价于全 Mangoldt 权的主弧上界 `Re Jarc_Λ ≤ R_Λ(n) + εn`；主弧地板 1/144、三项拆分、
低低/低高 o(n)、以及「全权上界 ⇒ 高带上界」都已证，`Endgame` 已把它接成端到端。**

---

## 5. 局限 / 未做
- 本审计是**陈述级**：未整篇读证明体。依据是
  (i) 这些 `theorem Conjectures.Goldbach.*` 位于官方 `main`（平台要求净室核验，含 `sorryAx` 一击封号），
  (ii) 我对 20 个目标模块做了 `sorry`/`axiom` 静态扫描，全部 0（见下）。
- **机器核验（局部）**：把 `MajorFixed144.lean` 复制到 `work/cut56/b/probe_MajorFixed144.lean`
  （`official` 未写），用锁定工具链 `lake env lean` 编译并 `#print axioms`，结果
  `'Conjectures.Goldbach.MajorFixed144' depends on axioms: [propext, Classical.choice, Quot.sound]`
  —— **无 `sorryAx`**，S5 的 1/144 主定理本机核验通过。其余模块未逐一编译，不作「已核验」断言。
- `sorry`/`axiom` 计数（20 模块全部 `sorry=0 axiom=0`）：ArcMajorFloor, MajorFixed144,
  ExplicitModeledMajorFloor, ExplicitMajorProgressionBudget, MajorArcModelTransfer, MajorArcTotalExpansion,
  HighWeightMajorUpperFromFull, HighWeightMajorUpperToGoldbach, MinorSavingIffMajorUpper,
  FrozenRelativeMajorMargin, FullGoldbachFromMinor, MajorUpperToGoldbach, Endgame, GrhProgressionError,
  FixedApThetaHalfBudget, MajorArcRamanujanExpansion, MajorArcLocalModel, MajorArcAbelApproximation,
  MajorArcResidueModel, MajorArcResidueSplit。
- 未审计：`VinogradovPolylogMinorSaving`（9065 行，点态次弧界 `‖S n w t‖ ≤ n(log n)^{−A}`，
  点态界**不能**直接给 n 级积分节省：∫|S|² 总量 ~ n log n，点态 n²log^{−A} 对固定 A 太粗）；
  `UnconditionalMinorFiveSixths`（Q = ⌊n^{1/3}⌋ 的**点态** 5/6 界，弧定义与冻结的 log² 不同）。
  两者都**不是** S6。

- HighWeightMajorUpperToGoldbach / HighWeightMajorUpperFromFull 的编译探针**失败**：它们 import 的`n  Conjectures.Goldbach.MinorBilinearSupport`n  等模块在本地 .lake 无 olean（object file ... does not exist），未预构建，故只做了陈述级审计。

