# lab-a 笔记：把冻结命题归约成显式估计

工作目录：`work/b1b1/A/`；草稿：`Reduce.lean`（**只读** `official/`，未修改其中任何文件）。

## 0. 编译状态与命令

`Reduce.lean` 用下面命令编译：**exit code 0，零错误、零警告之外的输出**（246 行，11.6 KB）。

```
$env:PATH = "E:\development\fuck-around\goldbach-tools\elan;" + $env:PATH
$env:ELAN_HOME = "E:\development\fuck-around\goldbach-tools\elanhome"
Set-Location "E:\development\fuck-around\goldbach\official\lean"
lake env lean "E:\development\fuck-around\goldbach\work\b1b1\A\Reduce.lean"
```

另有 `ReduceCheck.lean`（= `Reduce.lean` + 文件尾 `#print axioms`），用于复核
`Conjectures.Goldbach.reduce` / `Jdeep_eq_main_sub_major` 不依赖 `sorryAx`。
`Probe.lean` / `Probe2.lean` 是查 Mathlib 引理名的探针，不是交付物。

守卫自查（PowerShell 脚本跑过）：无 CR（纯 LF）、无双引号、无紧贴字母数字的 `%`、
无 `sorry/admit/axiom/native_decide/bv_decide`、无 attribute、`set_option` 只有 3 处
`set_option maxHeartbeats 1000000 in`、import 只在第 1–3 行、11.6 KB ≤ 2 MiB。

## 1. 读通已有弹药（第 1 步）

`official/lean/Conjectures/Goldbach/` 下五个已 build 模块（都在 `namespace Conjectures.Goldbach`，
本任务只 import 了其中两个）：

| 模块 | 可用内容 |
|---|---|
| `FrontierType2B1B1TauSupport` | `τ₁ n m = 0`（`m ≤ (U n)^2` 时），τ₁ 的支撑下界 |
| `FrontierType2B1B1WidearcsMeasurable` | `∀ n, MeasurableSet (wideArcs n)` —— 本归约的 `indicator` 可测性来源 |
| `FrontierType2B1B1BilinearExpansion` | `S n (τ₁ n) t` 的二重和形式（`bilinear_exact`） |
| `FrontierType2B1B1PhaseQuadrupleExpansion` | 定义 `E S U B1 mu tau1 c`；引理 `tau1_eq_sum_Icc`、`inner_reindex`、`S_tau1_expand`、**`S_sq_phase_expand`**（S²·E 的四重相位展开）、`E_add`、`sum_mul_sum_four`、`c`，以及顶层定理 |
| `FrontierType2MatrixBridge` | 目标归结成 12 项分解不等式；最后一项就是冻结命题本身（`‖Jdeep n (τ₁ n) (τ₁ n)‖ ≤ ε n`） |

本归约唯一的原料是 `S_sq_phase_expand`：

```
S n (τ₁ n) t * S n (τ₁ n) t * E (-(n:ℝ)*t)
  = Σ_{a∈A} Σ_{b∈A} c_a c_b Σ_{r∈R_a} Σ_{s∈R_b} Λ r Λ s · E((a r + b s - n) t)
```

`A = Icc (U n+1) (B1 n)`，`R_a = Icc (U n+1) (n/a)`，`c_a = Σ_{d|a, d>U} μ d`。

## 2. 归约（第 2 步，`Reduce.lean`）

### 2.1 冻结 let 的具名版本

把冻结命题里的 let 全部落成全局 def（`namespace Conjectures.Goldbach`）：
`Q, Q₁, H, wideArcs, Jdeep`；`E S U B1 mu tau1 c` 直接复用 PhaseQuadrupleExpansion 的具名定义。
`theorem reduce` 的**陈述逐字照抄冻结命题**，证明里 `change` 到具名版本（zeta + delta 等价，已编译验证）。

### 2.2 已证引理（全部真证，零 sorry；按文件顺序）

1. `wideArcs_measurable (n)`：`MeasurableSet (wideArcs n)`，复用 `FrontierType2B1B1WidearcsMeasurable`。
2. `norm_E (y)`：`‖E y‖ = 1`（`Complex.norm_exp_ofReal_mul_I`）。
3. `continuous_E_phase (m)`：`Continuous fun x => E (m x)`（`unfold E; fun_prop`）。
4. `intervalIntegrable_E_indicator (s) (hs) (m)`：
   `IntervalIntegrable (fun t => s.indicator (E (m·)) t) volume 0 1`。
   关键技巧：由连续函数的 `IntervalIntegrable`（`Continuous.intervalIntegrable 0 1`）拿两个
   `IntegrableOn … (Ioc 0 1)` / `(Ioc 1 0)`，再用 **`IntegrableOn.indicator`** —— 完全绕开
   "有界可测 + 有限测度"那一套。
5. `phase_cast (n a b r s)`：`((phase n a b r s : ℤ) : ℝ) = a r + b s - n`（`push_cast; ring`）。
6. `S_tau1_expand' (n t)`：`S_tau1_expand` 的具名改写（`arcIdx/runIdx/Lam/c`）。
7. `integrand_quad (n t)`：`S n (τ₁ n) t * S n (τ₁ n) t * E (-(n:ℝ)*t) = quad n t`，
   其中 `quad n x = Σ_a Σ_b Σ_r Σ_s coef n a b r s · E(phase·x)`，
   `phase n a b r s = a r + b s - n : ℤ`，`coef = c_a c_b Λ r Λ s`。
8. `Jdeep_eq_integral (n)`：`Jdeep n τ₁ τ₁ = ∫₀¹ 1_{wideArcs nᶜ} (quad n)`。
9. `indicator_quad (n)`：`1_{wideArcs nᶜ} (quad n) = integrand n`（indicator 搬进四重有限和，
   逐点 `by_cases` + `simp`）。
10. `intervalIntegrable_sum_pi (s) (f)`：`IntervalIntegrable (∑ i ∈ s, f i) → IntervalIntegrable (fun x => ∑ i ∈ s, f i x)`
    （`convert` + `funext` + `Finset.sum_apply`；只为把 `IntervalIntegrable.sum` 的和函数形状
    转成 lambda 形状）。
11. `integral_integrand (n)`：**积分与四重有限和交换**
    （`intervalIntegral.integral_finsetSum` 四次 + `intervalIntegral.integral_const_mul`）。
    得 `Jdeep n τ₁ τ₁ = Σ_a Σ_b Σ_r Σ_s coef · ∫₀¹ 1_{wideArcs nᶜ} E(phase·x)`。
12. `integral_E_int (m)`：`∫₀¹ E(m x) dx = if m = 0 then 1 else 0`（m : ℤ）。
    `integral_exp_mul_complex` + `Complex.exp_int_mul_two_pi_mul_I`；m=0 分支 `simp`。
13. `split_single (n a b r s)`：`∫ 1_{sᶜ} f = ∫ f - ∫ 1_s f`
    （`Set.indicator_compl` + `Pi.sub_apply` + `integral_sub` + 第 12 条）。
14. `Jdeep_eq_main_sub_major (n)`：**主恒等式**
    `Jdeep n τ₁ τ₁ = Rmain n - Warc n`，其中
    - `Rmain n = Σ_a Σ_b Σ_r Σ_s, if phase = 0 then coef else 0` —— **纯算术计数**
      （`a r + b s = n` 的加权表示数，权重 `c_a c_b Λ r Λ s`，无积分、无 indicator）；
    - `Warc n = Σ_a Σ_b Σ_r Σ_s, coef · ∫₀¹ 1_{wideArcs n} E(phase·x)` —— **宽弧积分**。
    证法：第 11 条 + 第 13 条逐项展开，`mul_sub` 与 `Finset.sum_sub_distrib` 把差分配进四重和。
15. `reduce_core (M) (h)`：三角不等式组装（`norm_sub_le` + `linarith` + `ring`）。
16. `reduce (M) (h)`：结论**逐字是冻结命题**（含全部 let），`change` 后用第 15 条。

### 2.3 `h` 的完整陈述（唯一假设）

```lean
h : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖Rmain n - M n‖ ≤ e / 2 * (n : ℝ) ∧ ‖Warc n - M n‖ ≤ e / 2 * (n : ℝ)
```

`M : ℕ → ℂ` 是**任意**（全称量化）候选主项：归约不预设主项长什么样，只要求两条**独立**的
渐近逼近（一条纯算术、一条宽弧解析）。`reduce` 的完整签名是
`theorem reduce (M : ℕ → ℂ) (h : 上式) : <冻结命题>`。

## 3. 为什么 h 足以推出冻结命题

`Jdeep = Rmain - Warc`（第 14 条，已证），且
`Rmain - Warc = (Rmain - M) - (Warc - M)`（`ring`），故
`‖Jdeep n τ₁ τ₁‖ ≤ ‖Rmain n - M n‖ + ‖Warc n - M n‖ ≤ e n/2 + e n/2 = e n`（第 15 条）。

注意第 14 条把 `wideArcsᶜ` 上的积分**整体**换成了"全圆积分 − 宽弧积分"：全圆积分由
`∫₀¹ E(m x) dx = δ_{m,0}` 给出纯算术的 `Rmain`，于是冻结命题里唯一的 minor-arc 对象
`Jdeep` 被消掉，只剩两个**不涉及** `wideArcsᶜ` 的量。

## 4. 还缺什么（数学上的）

1. **主项 `M` 的选取与显式计算**：圆法取 `M n = 𝔖(n)·n`（奇异级数乘 n）或 major-arc 模型积分。
   归约把它留成全称变量，落地时须构造 `M` 并算出它的解析表达式。
2. **`Rmain n - M n = o(n)`**（纯算术）：`Rmain` 是 `a r + b s = n` 的带权计数
   （权重 `c_a c_b Λ r Λ s`，`c_a` 是二重 Moebius 截断）。要把它和 `𝔖(n) n` 对上，
   需要算清 `c_a` 筛权与 `Λ` 素数权重的卷积、以及 `U(n) ≤ a ≤ B₁(n) = n^{1/4}` 的截断误差。
   这是本题真正的算术核心（本质是带筛权重的二元加法问题）。
3. **`Warc n - M n = o(n)`**（解析）：`wideArcs`（分母 `q ≤ Q₁ = n^{1/3}`，高
   `H = 256 Q₁ Q`，`Q = (log₂(n+2))²`）上的指数和积分逼近主项，是标准 major-arc 展开；
   纯解析估计，不涉及 minor arc。
4. **重要**：1–3 中**没有**任何一条是关于 `wideArcsᶜ`（minor arc）的估计 —— 那部分已被
   `Jdeep = Rmain - Warc` 吸收。冻结命题的难度因此从"minor arc 上的 S²E 积分"变成了
   "宽弧逼近 + 表示数计数"，且这两半可以完全独立地攻。
5. 形式上没有证的东西：`h` 本身（即 2、3 两条）以及主项 `M` 的存在性。除此以外，
   冻结命题的其余全部内容（展开、可测、可积、积分交换、全圆恒等式、主恒等式、三角不等式）
   都已在 `Reduce.lean` 中真证。
