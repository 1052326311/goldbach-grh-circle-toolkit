# cut56 / split-a — 本地拆分 S1–S4 形式化笔记

任务：`L-goldbach-cut-56fe4d3c93ba2d0b10e28a6b`（Goldbach 协作台 cut），证明子代理 split-a。
草稿文件：`work/cut56/a/Split.lean`（443 行，namespace `SplitCut`，`noncomputable section`）。

## 编译状态（实测）

```
$env:PATH = "E:\development\fuck-around\goldbach-tools\elan;" + $env:PATH
$env:ELAN_HOME = "E:\development\fuck-around\goldbach-tools\elanhome"
cd E:\development\fuck-around\goldbach\official\lean
lake env lean E:\development\fuck-around\goldbach\work\cut56\a\Split.lean
[exit 0]
```

- **exit 0，全部真证**：文件内无 `sorry` / `admit` / `axiom` / `native_decide` / `bv_decide`，无 `attribute`，
  `set_option` 只出现两处且都是 `set_option maxHeartbeats N in` 形式（行 208、271），import 只有文件头一行 `import Mathlib`。
- 无双引号、无 `%`、LF 行尾、大小 10 KB 量级（远小于 2 MiB）。
- 剩余输出只有 deprecation warning（`Set.mem_setOf_eq` / `if_pos` / `if_neg`），不影响 exit code；这是本机
  Mathlib 版本已改名的提示（`ite_eq_left` 等），未逐个改写以免引入风险。
- 备份：`Split_ok1.lean`（S1–S6 首次全绿）、`Split_ok2.lean`（cuberoot 界为 `(n^(1/3)+1)·log n` 的那版）。当前版见 `Split.lean`（443 行，含精确形式）。

## 冻结命题 ↔ 本文件定义

| 冻结命题 | Split.lean | 行 |
|---|---|---|
| `w k = if Nat.Prime k then Real.log k else 0` | `w` | 26 |
| `E t = Complex.exp (2π i t)` | `E` | 11 |
| `S n u t = Σ_{k≤n} u k · E(k t)` | `S` | 22 |
| `Q n = (Nat.log 2 (n+2))^2` | `Q` | 14 |
| `arcs n` | `arcs` | 17 |
| `low n k = if k^3 ≤ n then w k else 0` | `low` | 29 |
| `high n k = w k − low n k` | `high` | 32 |
| `Jminor n u v = ∫₀¹ (arcs n)ᶜ.indicator (S u · S v · E(−n·))` | `Jminor` | 35 |
| （S4 需要的算术主项）| `Rhigh` | 39 |
| （辅助整数相位 a+b−n）| `ph` | 44 |

定义与冻结命题逐字一致（`∫ t in (0:ℝ)..1, (arcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ) * x)) t`）。

## 已证引理清单（陈述 + 行号 + 证明要点）

### S1 — 弧集可测

1. `arcs_measurable (n : ℕ) : MeasurableSet (arcs n)` — **行 48**。
   把 `arcs n` 写成 `⋃ q, ⋃ a, {t | 1≤q ∧ q≤Q n ∧ a≤q ∧ Coprime a q ∧ |t − a/q| ≤ Q n/(q n)}`；
   对固定 `(q,a)` 用 `by_cases`：条件成立时该集合等于闭区间
   `Icc (a/q − Q/(q n)) (a/q + Q/(q n))`（`abs_le`+`linarith`），用 `measurableSet_Icc`；不成立时等于 `∅`。
   与 `official/.../FrontierType2B1B1WidearcsMeasurable.lean` 的证明同构，只把 `H n` 换成 `Q n`（这正是本题冻结的宽弧半径），
   `Q₁` 约束去掉（本题的 `q ≤ Q n`），所以是那个模块的**直接特化**，不需要额外假设。

### S2 — 全圆 = 弧内 + 弧外

2. `Jminor_eq_full_sub_arc (n) (u v : ℕ → ℝ)` — **行 173**：

   ```
   Jminor n u v = (∫₀¹ S n u t * S n v t * E(−(n:ℝ)t))
                  − ∫₀¹ (arcs n).indicator (fun x => S n u x * S n v x * E(−(n:ℝ)x)) t
   ```

   证明：`unfold Jminor` → `Set.indicator_compl`（`sᶜ.indicator f = f − s.indicator f`）→
   `simp only [Pi.sub_apply]` → `intervalIntegral.integral_sub`；
   可积性用 `intervalIntegrable_integrand`（行 124，被积函数连续：`continuous_S`（行 109，`unfold S E; fun_prop`）×2 × `continuous_E`（行 89））
   与它的 `.1/.2.indicator (arcs_measurable n)`。
   这就是任务里"首选"的形状（比"∫_arcs + ∫_(arcs)ᶜ"更强，直接给差分）。

### S3 — 正交性

3. `integral_E_int (m : ℤ) : ∫₀¹ E (m x) = if m = 0 then 1 else 0` — **行 142**。
   逐字照搬 `work/b1b1/A/Reduce.lean:173-200` 的写法（`intervalIntegral.integral_exp_mul_complex` +
   `Complex.exp_int_mul_two_pi_mul_I`）。

4. `integral_S_mul_S (n) (u v : ℕ → ℝ)` — **行 209**（`set_option maxHeartbeats 800000 in`）：

   ```
   ∫₀¹ S n u t * S n v t * E(−(n:ℝ)t)
     = Σ_{a ∈ range(n+1)} Σ_{b ∈ range(n+1)}, ((u a * v b : ℝ) : ℂ) * (if a + b = n then 1 else 0)
   ```

   证明骨架：先把被积函数**逐点**展开成
   `Σ_a Σ_b ((u a)(v b) : ℂ) * E(((ph n a b : ℤ) : ℝ) * t)`——用 `Finset.sum_mul_sum`（乘积的求和）、
   `simp only [Finset.sum_mul]`（把 `*E(−nt)` 推进两层和）、以及私有引理 `E_three`（行 100：
   `E(a t) E(b t) E(−n t) = E(ph·t)`，由 `E_add`（行 93）两次 + `push_cast` + `ring`）；
   然后对 `t` 用 `intervalIntegral.integral_congr`，套两层 `intervalIntegral.integral_finsetSum`
   （内层抽成 `integral_inner`，行 196），每项
   `∫₀¹ (c : ℂ) E(m t) = c * (if m = 0 then 1 else 0)` 由 `integral_const_mul` + `integral_E_int`；
   最后把 `if ph n a b = 0` 换成 `if a + b = n`：`ph_eq_zero`（行 188，`ph n a b = 0 ↔ a+b = n`，
   走 `Int` 的 `sub_eq_zero` + `Nat.cast_inj`），并把 `(↑(u a) * ↑(v b))` 用 `push_cast` 化成 `↑(u a * v b)`。
   ——按任务要求没有消掉 `if`，保留 `Finset.filter`/`if` 形式。

### S4 — 主项 − 弧积分

5. `sum_ite_cast_Rhigh (n)` — **行 252**：

   ```
   Σ_a Σ_b ((high n a * high n b : ℝ) : ℂ) * (if a+b = n then 1 else 0) = (Rhigh n : ℂ)
   ```

   逐项 `by_cases` + `simp`，再用 `Complex.ofReal_sum`（`Mathlib.Basic.Complex.BigOperators`，
   `@[simp, norm_cast]`）把 `↑(Σ)` 拆两层，最后 `Rhigh` 展开后两边相同。

6. `Jminor_eq_Rhigh_sub_arc (n)` — **行 272**（`set_option maxHeartbeats 1600000 in`）：

   ```
   Jminor n (high n) (high n)
     = (Rhigh n : ℂ) − ∫₀¹ (arcs n).indicator (fun x => (S n (high n) x)^2 * E(−(n:ℝ)x)) t
   ```

   证明：`rw [Jminor_eq_full_sub_arc, integral_S_mul_S, sum_ite_cast_Rhigh]`，再 `congr 1`，
   剩下的 `S·S` 与 `S^2` 的差别先用 `funext` 把 `hfun : (fun x => S x * S x * E) = fun x => S x ^ 2 * E` 证好
   （`rw [sq]` 在自由变量上做，避免在 binder 下 rewrite 失败），再 `simp only [hfun]`。

### 附加（任务第 5、6 条）

7. `S_high_split (n) : S n (high n) = S n w − S n (low n)` — **行 286**。
   `high + low = w`（`funext` + `ring`）→ `S_add`（行 114，`Finset.sum_add_distrib` + `add_mul`）→ `abel`。

8. `S_low_bound (n) (t) : ‖S n (low n) t‖ ≤ Σ_{k≤n} low n k` — **行 329**。
   `norm_sum_le` + 每项 `‖(low n k : ℂ) * E‖ = low n k`（`norm_E`、`Complex.norm_real`、
   `Real.norm_of_nonneg (low_nonneg n k)`）；`low_nonneg`（行 305）、`w_nonneg`（行 298）是配套的非负性。

9. `sum_low_le (n) (hn : 1 ≤ n) : Σ_{k≤n} low n k ≤ ((n:ℝ) + 1) * Real.log n` — **行 339**（较粗的备用界）。
   逐项 `low n k ≤ log n`（`low_le_log`，行 312：素数 k 时 `Real.log_le_log` + `le_self_pow`，
   非素数时 `log n ≥ 0`），再 `Finset.sum_const` + `card_range`。

10. **`sum_low_le_cuberoot (n) (hn : 1 ≤ n) : Σ_{k≤n} low n k ≤ ((n:ℝ)^(1/3:ℝ)) * Real.log n`
    — 行 379**。这就是任务第 6 条要求的**精确形式**（不是退让版）。证明：
    `low n k = if k^3 ≤ n then w k else 0`（`Finset.sum_filter`）→ 丢掉 `k=0,1` 两个零权重项
    （`hdrop`：`Σ_{filter} w = Σ_{filter.filter (2 ≤ ·)} w`，因为 `w 0 = w 1 = 0`）→
    `card ≤ ⌊n^{1/3}⌋₊`：`filter(2≤·) ⊆ Icc 2 ⌊n^{1/3}⌋₊`（用 `le_third_of_cube_le`（行 373：
    `k^3 ≤ n → k ≤ n^{1/3}`，走 `Real.rpow_le_rpow` + `rpow_cube_third`（行 361：`(x^3)^{1/3} = x`））
    + `Nat.le_floor`），`Nat.card_Icc` 给 `⌊n^{1/3}⌋₊ + 1 - 2 ≤ ⌊n^{1/3}⌋₊`（`omega`）→
    每项 `≤ log n` → `card * log n ≤ ⌊n^{1/3}⌋₊ * log n ≤ n^{1/3} * log n`（`Nat.floor_le`）。
    配套：`rpow_third`（行 357，`(x^{1/3})^3 = x`）、`lt_cube_of_third_lt`（行 366，反方向）。

## 没证成 / 与任务要求的真实差距（诚实清单）

- **第 6 条的界已经拿到精确形式**：`Σ_{k≤n} low n k ≤ (n:ℝ)^(1/3) * Real.log n`（行 379，n ≥ 1），
  与任务要求逐字一致；另有备用粗界 `≤ ((n:ℝ)+1) * log n`（行 339）。两条都是 `o(n)`，足以支撑 S3。
- **第 7 条 `arcs_measure_bound` 完全没做**。`volume (arcs n) ≤ C * Q n ^ 3 / n` 需要
  `measure_iUnion_le` + 每个 `Icc` 长度 `2Q/(q n)`（`Real.volume_Icc`）+ 对 `q ≤ Q`、`a ≤ q` 计数
  （粗算 `∑_q (q+1)·2Q/(q n) ≤ 4Q²/n` 就够，比 `Q^3/n` 更紧），但 `n = 0` 时半径 `Q/(q·0) = 0`、
  `q = 0` 分支、以及 `by_cases` 造的"条件不成立则空集"要逐个 `split_ifs` 处理，是一块独立工作量。
  **这是 S3 的 `o(n)` 所缺的那一条，我未完成，未声称完成。**
- 没有其它缺口：S1–S4 的每一条都编译通过（不是 `sorry`，不是 `axiom`，不是"应该能证"）。

## 这些引理如何拼成 S1–S4（交给 lead 的组装说明）

目标：`∃ N, ∀ n ≥ N, Even n → (∃ k, n = 6k+4) → −n/288 ≤ (Jminor n (high n) (high n)).re`。

- **S1（弧集可测）** ← `arcs_measurable`（行 48）。可测性是后面一切 `indicator` 积分有意义的前提
  （`Jminor_eq_full_sub_arc` 的可积性子弹就用到它）。
- **S2（主项/弧项分离）** ← `Jminor_eq_full_sub_arc`（行 173）+ `integral_S_mul_S`（行 209）：
  `Jminor = (全圆积分) − (弧内积分)`，其中全圆积分完全算清成
  `Σ_{a+b=n} u a · v b` 的形状（`if` 保留）。这一步是确定性的，无估计。
- **S3（算术主项 + 误差控制）** ← `Jminor_eq_Rhigh_sub_arc`（行 272）是 S3 的**精确恒等式**：
  `Jminor n (high n) (high n) = Rhigh n − (弧项)`。于是目标等价于
  `(Rhigh n).re − (弧项).re ≥ −n/288`，而 `Rhigh n = Σ_{a+b=n} high n a · high n b` 就是要用
  圆法/大筛估计的算术主项（`high` 只留 `k^3 > n` 的素数权重）。剩下两条估计分别需要：
  (i) 主项下界（不是本拆分负责的），(ii) **弧项上界** —— 需要 `S_high_split`（行 286，把
  `high = w − low` 拆开）+ `S_low_bound`（行 329）+ `sum_low_le_cuberoot`（行 379，`low` 部分只贡献
  `O(n^{1/3} log n) = o(n)`）+ 任务第 7 条那个**尚缺**的 `arcs_measure_bound`（弧集的测度 `o(1)`）。
- **S4（收尾）** ← 上述恒等式 + (i)(ii)。`Jminor_eq_Rhigh_sub_arc` 已把 `Jminor` 变成
  "算术计数 − 可估误差"，故 S4 = 主项下界（`−n/288` 的来源，非本拆分）与误差 `o(n)` 的合并；
  本文件提供的就是其中**全部无估计的代数组件**（S1、S2、S3 的正交性、S4 的恒等式）以及
  `low` 部分的显式 `o(n)` 界。

## 复用来源

- 弧集可测：`official/lean/Conjectures/Goldbach/FrontierType2B1B1WidearcsMeasurable.lean`（H→Q 特化）。
- `E`/`S`/`Q`/`arcs`/`intervalIntegrable`/`S_continuous` 的写法：`official/lean/Conjectures/Goldbach/VaughanHighExactSplit.lean`
  （它的 `arcs` 定义与本题冻结命题**逐字相同**）。
- `integral_E_int`：`work/b1b1/A/Reduce.lean`（逐字照搬）。
- `Complex.ofReal_sum`：`Mathlib/Basic/Complex/BigOperators.lean`（`@[simp, norm_cast]`）。
