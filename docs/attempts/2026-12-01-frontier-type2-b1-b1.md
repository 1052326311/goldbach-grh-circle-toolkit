# 尝试记录：`L-goldbach-frontier-type2-b1-b1`（Type-II 二进矩阵格点 (1,1)）

> 日期：2026-12-01（Asia/Shanghai）
> 状态：**未完成**（领取 → 归约 → 审计 → 三条负结果 → 两条路线评估 → 按约定释放并汇总）
> 平台：`CGandGameEngineLearner/goldbach-proofs`，goldbach 研究台，2,861 分，`challenge_only` target
> 领取分支：`goldbach/L-goldbach-frontier-type2-b1-b1/ccdf094b`（未提交、未推送）

---

## 0. 一句话结论

这道题的**代数归约在主干上已经做完**（四个支撑模块已合并），剩下的唯一缺口是一个解析估计：

> 对 Vaughan 系数 `τ₁`（两个因子都落在 `(n^(1/16), n^(1/4)]`），深次弧积分
> `Jdeep n = ∫_{(wideArcs n)ᶜ} S(τ₁)² e(−n t) dt` 必须满足 `‖Jdeep n‖ ≤ ε n`。

我们把已知的兄弟格点逐一对照后确认：**低×低格点全部空缺**，(1,1) 不能由已证模块代入得到；朴素路线有三条各自卡死的定量障碍（见 §5）。结论是这一格要走「带权原子 + 特征大筛」或「三因子分解 + 步长稀疏预算」的路线，量级 10³–10⁴ 行 Lean，不是一个会话能收口的。

本轮留下的可续接产物（都已编译，见 §7）：
- `Reduce.lean`：把冻结命题**归约**成 `Jdeep = Rmain − Warc`（minor arc 被全圆恒等式消掉），并给出条件定理
  `reduce (M) (h) : 冻结命题`，其中 `h` 是两条互相独立的 `o(n)` 逼近（纯算术计数 `Rmain ≈ M`、宽弧解析 `Warc ≈ M`）。
- `Est.lean`：7 条自足初等引理（可测性、`‖E‖=1`、`‖S‖ ≤ Σ|u|`、`‖Jdeep‖ ≤ (Σ|u|)(Σ|v|)`、单频可积）。
- `AUDIT-siblings.md` / `ROUTE.md`：兄弟格点复用性审计与三条负结果的定量账。

---

## 1. 冻结命题（原文）

```lean
let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I);
let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t));
let Q := fun n : ℕ => (Nat.log 2 (n+2))^2;
let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊;
let H := fun n : ℕ => 256 * Q₁ n * Q n;
let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧
  |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))};
let Λ := ArithmeticFunction.vonMangoldt;
let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ);
let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊;
let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊;
let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a),
  (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a);
let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral
  (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume;
∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₁ n) (τ₁ n)‖ ≤ e * (n : ℝ)
```

平台 `brief`：该带内因子规模远离 `√n`，单变量指数和可控制到 `n^(15/16+o(1))`，重点在于**在积分内榨干交叉相消**。

---

## 2. 主干上已有的弹药（全部已证、可 `import`）

| 模块 | 顶层内容 |
| :--- | :--- |
| `FrontierType2B1B1TauSupport` | `m ≤ (U n)² = n^(1/8)` 时 `τ₁ n m = 0`（τ₁ 没有小频率） |
| `FrontierType2B1B1WidearcsMeasurable` | `wideArcs n` 可测 |
| `FrontierType2B1B1BilinearExpansion` | `S n (τ₁ n) t = Σ_{a∈(U,B₁]} c n a · Σ_{r∈(U,n/a]} Λ r · E(a r t)`，`c n a = Σ_{d|a, d>U} μ d` |
| `FrontierType2B1B1PhaseQuadrupleExpansion` | `S(τ₁)² E(−n t) = Σ_{a,b∈(U,B₁]} c a c b Σ_{r≤n/a} Σ_{s≤n/b} Λ r Λ s E((a r + b s − n) t)` |
| `FrontierType2MatrixBridge` | 10 个格点 + 2 个替换步 ⟹ `(deepMinor n).re ≥ −ε n`；**(1,1) 是它的输入假设 `h11`**，输出端现成 |
| `DeepArcSecondMomentFloor` | 素数权下 `∫_{(wideArcs n)ᶜ} ‖S n w‖² ≥ c·n·log n`（**二阶矩地板**，障碍而非桥） |
| `MajorArcRamanujanExpansion` | 对**任意**系数 `u`：主弧积分 = 主窗口 + `Σ_{q∈[2,Q]} ∫ ramModel n q u β dβ`，`ramModel` 由 Ramanujan 和与剩余类部分和显式给出（可仿写） |
| `MajorArcModelTransfer` | 若 `S n u (a/q+β)` 被模型 `M β` 逼近（误差 `e`），则 `‖ramModel − cR q n·M β²·e(−nβ)‖ ≤ φ(q)(2‖M‖e + e²)` |

B1B1 主命题的四个支撑模块本身是平台上的**四个独立子任务**（`…-tau-support`、`…-widearcs-measurable`、`…-bilinear-expansion`、`…-phase-quadruple-expansion`，PR #3058 / #3063 / #3216 / #3237），均已合并。**拆题已完成，只剩估计本体。**

---

## 3. 兄弟格点矩阵：谁证了，谁没证

`frontier-type2-dyadic-matrix` 赛道把 Type-II 双线性贡献按因子带 `B₁–B₄` 分成矩阵。已合并的格点：

| 格点 | 模块 | Lean 体量 | 关键结构 |
| :--- | :--- | ---: | :--- |
| (1,4) | `FrontierType2B1B4` | ~8140 行 / 423 KB | 带权内层 + Ramanujan 展开 + **特征大筛**（导体分层）+ Abel 求和 |
| (2,4) | `FrontierType2B2B4` | 423 KB | 同上 |
| (3,4) | `FrontierType2B3B4` | 530 KB | 同上，最大 |
| (4,4) | `FrontierType2B4B4` | 2700 行 / 126 KB | **三因子分解 + 通用原子层 + 预算** |

**低×低全部空缺**：(1,1)、(1,2)、(1,3)、(2,2)、(2,3)、(3,3)（(3,3) 是奇偶性核心，另有单侧下界任务）。

(4,4) 为什么短？`τ₄` 的条件是 **单侧下界** `a > n^(2/3)`，于是 `m = b·d·h` 里的第三个因子 `h ∈ (B₃/d, n/(bd)]` 是**自由长变量**，所有 `Λ`/`μ` 权被提到原子外层，原子内部是单位权 `wave`，可以用一条 `∀ u v` 的原子界统一处理。

`τ₁` 相反：条件 `U < a ≤ B₁ = n^(1/4)` **上界封顶**，同一分解给出 `h ∈ (U/d, B₁/d]`，窗口只有 `n^(1/4)` 长；步长 `u = b·d` 最大到 `n/U = n^(15/16)`。两个后果：
- `Λ` 权留在原子内部，B4B4 的通用原子层（单位权）**接不进去**；
- B4B4 的预算前提 `M ≤ n^(2/5)` 被打穿（详见 §5(iii)）。

---

## 4. 归约链（代数部分已打通，可直接引用）

由 `PhaseQuadrupleExpansion` 与 `∫_0^1 E(h t) dt = 1_{h=0}`：

```
Jdeep n = R n − W n

R n = Σ_{a,b∈(U,B₁]} c a c b Σ_{r,s} Λ r Λ s · [a r + b s = n]          （全圆积分）
W n = Σ_{a,b∈(U,B₁]} c a c b Σ_{r,s} Λ r Λ s · ∫_{wideArcs n} E((a r + b s − n) t) dt
```

`R n` 是正量级（`n·polylog`），所以目标等价于“宽弧项 `W n` 以 `o(n)` 绝对误差逼近 `R n`”——要求**带符号相消**，不是范数控制。（`Reduce.lean` 里这两个量记作 `Rmain` / `Warc`，并已证 `Jdeep = Rmain − Warc`。）

---

## 5. 三条朴素路线的定量负结果（本轮审计的主要产出）

**(i) 逐点 sup 代入不够。**
`‖Jdeep‖ ≤ ‖S(τ₁)‖_∞²`，而 `‖S n τ₁ t‖ ≤ Σ_m |τ₁ m| ≪ n^(15/16) L²`（`L = 1 + log(n+2)`），
得 `n^(15/8) L⁴ ≫ n`。差 `n^(7/8)`。

**(ii) L² / Cauchy–Schwarz 停在 `n log³ n`。**
`‖Jdeep‖ ≤ ‖S u‖₂ ‖S v‖₂ = (Σ|u k|²)^(1/2)(Σ|v k|²)^(1/2)`；对 τ₁，
`Σ_m |τ₁ m|² ≤ L² Σ_{m≤n} d(m)² ≍ n (log n)³`，得 `n^(1+o(1))`。
这正是 `DeepArcSecondMomentFloor`（素数权下 `∫_{wideᶜ}‖S_w‖² ≥ c n log n`）在 τ₁ 侧的对应物：
**任何纯二阶矩路线只能到 `n^(1+o(1))`，凑不出 `ε·n`**。目标里的 `o(n)` 必须来自算术抵消（μ 的 Vaughan 结构 / 大筛）。

**(iii) 原子直加不够（21/16）。**
用 B4B4 的原子框架，τ₁ 的唯一三因子写法是 `m = b·d·h`，`d ≤ U`，`h ∈ (U/d, B₁/d]`，`b > U` 带 `Λ`。
步长 `u = b·d` 最大 `n^(15/16)`，原子数按 pairs 计 `≍ n^(3/4+1/16) = n^(13/16)`，每原子 `≤ r·s ≤ n^(1/2)`，
逐原子取绝对值求和 `≍ n^(13/16) · n^(1/2) · L² = n^(21/16) ≫ n`。
必须用 `c a` 的 μ 抵消，否则任何“逐原子取绝对值”的账都过不了。

---

## 6. 两条可行路线与真正的缺口

### A. 照 (1,4) 的带权原子路线（保守，约 8000 行量级）
远离中心段用 `awayBound` 的带权版本（`‖Σ_{h∈(l,r]} Λ h E(u h t)‖ ≤ L·min(r−l, 2/‖u t‖)` + Abel 变差，`kernel_sum_range_bound` + `scalarGradient_variation_le` 可复用）；近中心段拆成 `q | gcd` 的 annulus，用 `peakRam n q`（`‖·‖ ≤ gcd(n,q)`）+ `annulus_budget`，再用**特征大筛**（`characterLargeSieve`、`weightedCharacterPrefixSieve`、`mixed_character_prefix_moment`）在 dyadic 导体上求和。

### B. 给 (4,4) 的原子层加“带权原子”（新，估 1500–2500 行）
定义 `atomW n B H u v (w w' : ℕ → ℂ) l r k s := ∫_{wideᶜ} (Σ_{h∈Ioc l r} w h E(u h t))·(Σ_{h'∈Ioc k s} w' h' E(v h' t))·E(−n t)`，
重证 `awayBound` / `common_peak` / `assemble_atom`（这些对权是线性的，`waveBound` 换成带权版本即可）。

**真正的缺口（预算关）**：`sum_budget` 现在把所有 `u ≤ M` 都算进 pairs，`M = n^(13/16)` 时 `M² L²` 项爆炸（需要 `M ≤ n^(2/5)`）。
必须改成**只对实际步长集 `{b·d : b > U, d ≤ U}` 求和**，并用 `u` 的乘法结构（`u` 必有一个 `≤ U` 的因子）重算 `Σ_{u ∈ {bd}} d(u)`；这一条是唯一可能翻车的地方，也是本格点真正的数学缺口。

---

## 7. 本轮尝试记录

- **领取**：2026-12-01 20:20 +08，`claim --candidates L-goldbach-frontier-type2-b1-b1`，`points = 2861`，`active_claims = 1`，`pending = 0`。
- **本地环境**：Lean `4.36.0`（`leanprover/lean4:v4.36.0`），Mathlib `fc4f59e57` 缓存；`lake build` 四个支撑模块成功（18259 jobs）。
- **子代理分工（同一时间 2 个，符合配额）**：
  - `lab-a`：把 `Jdeep = Rmain − Warc` 与四重和/全圆积分恒等式形式化，产出**条件归约**。
  - `lab-b`：审计已证兄弟格点 + 尝试 (1,1) 估计本体。
- **释放**：2026-12-01 20:42:10 +08，`release missing_lemma`（缺“带权原子层 + 预算关”，主干上不存在可代入的定理）。

### 7.1 产出清单（`docs/attempts/2026-12-01-frontier-type2-b1-b1/`）

| 文件 | 内容 | 状态 |
| :--- | :--- | :--- |
| `Reduce.lean` | 冻结 `let` 的具名版本；`Jdeep_eq_integral`、`integral_integrand`（积分与四重和交换）、`integral_E_int`（`∫₀¹E(mx)dx = δ_{m,0}`）、**`Jdeep_eq_main_sub_major`**（`Jdeep = Rmain − Warc`）、`reduce (M) (h)`（结论逐字为冻结命题） | `lake env lean` **exit 0**，278 行；`#print axioms` = `[propext, Classical.choice, Quot.sound]` |
| `ReduceCheck.lean` | `Reduce.lean` + 文件尾 `#print axioms` 复核版 | exit 0 |
| `Est.lean` | 7 条自足初等引理：`wideArcs_measurable`、`deep_measurable`、`norm_E`、`E_add`、`norm_S_le`、`norm_Jdeep_le`、`intervalIntegrable_indicator_phase` | exit 0，160 行 |
| `AUDIT-siblings.md` | 兄弟格点审计：格点矩阵、`(4,4)` 为什么短、`Λ/μ` 权进不去原子层、桥的两端 | 文档 |
| `ROUTE.md` | 三条负结果（`n^(15/8)` / `n log³ n` / `n^(21/16)`）+ 路线 A/B + 预算关 | 文档 |
| `NOTES-reduction.md` | 归约引理逐条清单、`h` 的完整陈述、还缺什么数学 | 文档 |
| `NOTES-lead.md` | lead 的宏观分析：归约链、测度/量级核算、为什么 L² 路线必死 | 文档 |

### 7.2 `h` 的完整陈述（`reduce` 的唯一假设）

```lean
h : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖Rmain n - M n‖ ≤ e / 2 * (n : ℝ) ∧ ‖Warc n - M n‖ ≤ e / 2 * (n : ℝ)
```

`M : ℕ → ℂ` 全称量化（不预设主项形状）。`Rmain n = Σ_{a,b,r,s} [a r + b s = n] c a c b Λ r Λ s` 是纯算术计数；
`Warc n = Σ c a c b Λ r Λ s ∫_{wideArcs n} E((a r + b s − n) x) dx` 是宽弧积分。
冻结命题的 minor-arc 部分被 `Jdeep = Rmain − Warc` 整体吸收，剩下的两半可以**完全独立**攻。

### 7.3 三条负结果（`ROUTE.md` 摘要）

| 路线 | 上界 | 结论 |
| :--- | :--- | :--- |
| 逐点 sup | `‖Jdeep‖ ≤ ‖S(τ₁)‖_∞² ≪ n^(15/8) L⁴` | 比 `n` 大 `n^(7/8)` |
| L²/Parseval | `≤ (Σ|τ₁|²) ≍ n log³ n` | 只能到 `n^(1+o(1))`，与 `DeepArcSecondMomentFloor` 的 `c n log n` 地板一致 |
| 原子直加（(4,4) 框架） | `n^(13/16) 个原子 × n^(1/2) = n^(21/16)` | 必须用 `c a` 的 μ 抵消，否则不过 |

**因此 `o(n)` 只能来自 `μ` 的 Vaughan 抵消 / 特征大筛，不能来自任何范数插值。**

---

## 8. 复现

```bash
cd official/lean
lake env lean --version              # 期望 4.36.0
lake exe cache get                   # 切勿 lake update

lake build Conjectures.Goldbach.FrontierType2B1B1TauSupport \
           Conjectures.Goldbach.FrontierType2B1B1WidearcsMeasurable \
           Conjectures.Goldbach.FrontierType2B1B1BilinearExpansion \
           Conjectures.Goldbach.FrontierType2B1B1PhaseQuadrupleExpansion \
           Conjectures.Goldbach.FrontierType2MatrixBridge

# 本轮草稿（放在工作区 work/b1b1 下）
lake env lean ../../work/b1b1/A/Reduce.lean
lake env lean ../../work/b1b1/B/Est.lean
```

---

## 9. 结论与建议

1. **(1,1) 不建议单会话硬啃**：保守路线 ~8000 行，乐观路线也要 1500–2500 行 + 一个未解决的预算关。
2. **先做带权原子层**（路线 B 第 1–3 步）：纯分析、无算术、可独立验收，且能同时服务 (1,2)、(1,3)、(2,2)、(2,3) 四格。
3. **预算关单独立项**：把 `sum_budget` 从 `Icc 1 M` 改成实际步长集 `{b·d}`，用 `d ≤ U` 的乘法结构重算，是本格点唯一的数学未知点。
4. `Jdeep = Rmain − Warc` 这个接口**已经写死并编译**（`Reduce.lean`），后续每块估计都能单独编译、单独验收——这是本轮留下的可直接续接的地方。
