# cut56 / split-a2 — L1（对角/非对角分解）+ L2（近/远位移拆分）形式化笔记

任务：`L-goldbach-cut-56fe4d3c93ba2d0b10e28a6b` 的本地拆解子代理 **cut-a2**（lead = 父代理）。
交付文件：`work/cut56/a2/Split.lean`（**744 行**，namespace `SplitCut`，`noncomputable section`）。
起点：把 `work/cut56/a/Split.lean`（443 行）整份复制过来之后**在同一 namespace 里继续加**，原件未改动。

## 编译状态（实测）

```
$env:PATH = "E:\development\fuck-around\goldbach-tools\elan;" + $env:PATH
$env:ELAN_HOME = "E:\development\fuck-around\goldbach-tools\elanhome"
cd E:\development\fuck-around\goldbach\official\lean
lake env lean E:\development\fuck-around\goldbach\work\cut56\a2\Split.lean
[exit 0]
```

- **exit 0，全部真证**：文件内无 `sorry` / `admit` / `axiom` / `native_decide` / `bv_decide`（0 处）。
- 用 `#print axioms` 逐条核过 7 个主结论（把同内容复制成临时文件、尾部加 `#print axioms`，实测输出）：
  ```
  'SplitCut.Jminor_eq_sum_pairs'        depends on axioms: [propext, Classical.choice, Quot.sound]
  'SplitCut.Jminor_eq_sum_Kc'           depends on axioms: [propext, Classical.choice, Quot.sound]
  'SplitCut.Kc_zero'                    depends on axioms: [propext, Classical.choice, Quot.sound]
  'SplitCut.Tcoef_zero'                 depends on axioms: [propext, Classical.choice, Quot.sound]
  'SplitCut.Jminor_eq_diag_add_off'     depends on axioms: [propext, Classical.choice, Quot.sound]
  'SplitCut.offdiag_eq_near_add_far'    depends on axioms: [propext, Classical.choice, Quot.sound]
  'SplitCut.target_reduce'              depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
  即只有 Lean 标准公理，**没有 `sorryAx`**。
- 守卫自检（脚本核）：无双引号（0）、无 `%`（0）、无 `@[`/`attribute`（0）、`set_option` 6 处且全是
  `set_option maxHeartbeats N in` 形式（行 208/271/486/507/544/665）、`import` 只有文件头一行 `import Mathlib`、
  无 CR（LF 行尾）、744 行 29 KB。
- 剩余输出只有 deprecation / linter warning（`Set.mem_setOf_eq`、`if_pos`、`if_neg`、一处 `simpa` 提示），
  不影响 exit code；这些是原 443 行文件就有的同一批警告，未逐个改写以免引入风险。

## 与冻结命题的对应（定义逐字一致）

| 冻结命题 | Split.lean | 行 |
|---|---|---|
| `arcVol n = (volume (arcs n ∩ Ioc 0 1)).toReal` | `arcVol` | 444 |
| `Kc n d = ∫ x in 0..1, (arcs n)ᶜ.indicator (fun y => E (d y)) x` | `Kc` | 447 |
| `Tcoef n d = Σ_{a≤n}Σ_{b≤n} if a+b−n = d then high a·high b else 0` | `Tcoef` | 451 |

`Tcoef` 的 `if` 条件按任务给的写法写成 `(a:ℤ)+(b:ℤ)-(n:ℤ) = d`（= `ph n a b = d`，`ph` 是可展开定义，
所以 `ofReal_Tcoef_eq` 里 `simp only [Tcoef, ph]` 就能把两边对齐）。

## L1 已证引理（陈述 + 行号 + 证明要点）

1. `arcVol_eq_measureReal (n) : arcVol n = volume.real (arcs n ∩ Set.Ioc 0 1)` — **行 456**。
   `MeasureTheory.measureReal_def`（`μ.real s = (μ s).toReal`）的对称形式。后面和 `measureReal` 的
   测度算术对接全靠它。

2. `Ssq_expand`（private，**行 461**）：`S_high t · S_high t · E(−n t) = Σ_aΣ_b (high a·high b) E(ph·t)`。
   与文件里 `integral_S_mul_S`（行 209）内部用的 `hpt` 同构：`unfold S` + `Finset.sum_mul_sum` 拉开乘积，
   `simp only [Finset.sum_mul]` 把 `·E(−nt)` 推进两层和，逐项 `E_three`（行 100）+ `ring`。抽成独立引理是为了
   **点态**用在 indicator 的里外两侧。

3. `intervalIntegrable_indicator_phase (n) (m) : IntervalIntegrable (fun t => (arcs n)ᶜ.indicator (fun y => E(m y)) t) volume 0 1`
   — **行 480**。关键技巧：Mathlib 里**没有** `IntervalIntegrable.indicator`（Probe 实测 unknown），
   但 `IntervalIntegrable` 是**两个 `IntegrableOn` 字段的结构**，所以直接
   `⟨(intervalIntegrable_phase m).1.indicator (arcs_measurable n).compl, (…).2.indicator …⟩` 造出来
   （和本文件行 183–184 的既有写法同构）。

4. `indicator_integrand_expand (n) (t)` — **行 488**（`set_option maxHeartbeats 800000 in`）：
   ```
   (arcs n)ᶜ.indicator (S_high · S_high · E(−n·)) t
     = Σ_aΣ_b ((high a·high b : ℝ):ℂ) * (arcs n)ᶜ.indicator (fun y => E(ph n a b · y)) t
   ```
   **核心技巧**：按 `t ∈ (arcs n)ᶜ` 分两支。`t ∈` 支用 `Set.indicator_of_mem` 把两侧 indicator 消掉，
   归到 `Ssq_expand` + `push_cast; ring`（`(↑x * ↑y)` 与 `↑(x*y)`）。`t ∉` 支两侧**同时**为 0：
   `Set.indicator_of_notMem`（注意 Mathlib 已改名成 `notMem` camelCase，`_not_mem` 是 unknown），
   RHS 用 `have hz : ∀ d, (arcs n)ᶜ.indicator (fun y => E(d y)) t = 0` + `simp [hz]` 归零。
   这一步的意义：indicator **不用**从乘积里提出来，也**不用** `Set.indicator_mul` 之类的引理。

5. `Jminor_eq_sum_pairs (n)` — **行 509**（`maxHeartbeats 1600000`）：
   ```
   Jminor n (high n) (high n) = Σ_aΣ_b ((high a·high b : ℝ):ℂ) * Kc n (ph n a b)
   ```
   `unfold Jminor` → `intervalIntegral.integral_congr` 套第 4 条 → 两层
   `intervalIntegral.integral_finsetSum`（内层用 `intervalIntegrable_sum_range`，行 132）→ 每项
   `intervalIntegral.integral_const_mul`，剩下 `∫ x in 0..1, indicator … = Kc n (ph a b)` 是 **`rfl`**
   （`Kc` 的定义就是这个积分，delta 展开即等）。

6. `ph_mem_Icc (n) (a) (b) (ha : a ≤ n) (hb : b ≤ n) : ph n a b ∈ Finset.Icc (−n) n` — **行 531**。
   `unfold ph` + `omega`（`omega` 直接吃 `ℕ → ℤ` 的 cast）。

7. `ofReal_Tcoef_eq (n) (d)` — **行 537**：把 `↑(Tcoef n d)` 拆成逐对 `↑(if ph = d then … else 0)`。
   `simp only [Tcoef, ph, Complex.ofReal_sum]` + `rfl`（两边只差 binder 名与 `ph` 的 delta 展开）。

8. `sum_pairs_eq_sum_Tcoef_mul_Kc (n)` — **行 546**（`maxHeartbeats 1600000`）：**L1 的换序核心**。
   ```
   Σ_aΣ_b (…) * Kc (ph a b) = Σ_{d∈Icc(−n,n)} (Tcoef n d : ℂ) * Kc n d
   ```
   证明是一条 5 段 `calc`：
   - `hA`：把每个 `Kc n (ph a b)` 用 `Finset.sum_ite_eq` 展开成 `Σ_{d∈Icc} if ph a b = d then … * Kc d else 0`
     —— 之所以能补出 `Σ_d`，是因为 `ph a b ∈ Icc(−n,n)` 恒成立（第 6 条，`hmem`）。
   - 第 2 段：固定 `a`，把 `Σ_b Σ_d` 换成 `Σ_d Σ_b`（`Finset.sum_comm`）。
   - 第 3 段：再把最外层 `Σ_a Σ_d` 换成 `Σ_d Σ_a`（`Finset.sum_comm`）。
   - 第 4 段：`Finset.sum_mul`（**正向**，`(Σ) * K → Σ (·*K)`）两层，把 `Kc n d` 从 `if` 里抽到和号外面，
     每项 `by_cases h : ph n a b = d <;> simp [h]` 处理 `if` 与 `c * 0 = 0`。
   - 第 5 段：用第 7 条 `hcast` 把 `Σ_aΣ_b ↑(if …)` 认回 `↑(Tcoef n d)`。
   注意 `Tcoef` **保留 `if` 形式**（任务要求），这里没有用 `Finset.sum_filter`/`sum_fiberwise`。

9. `Jminor_eq_sum_Kc (n)` — **行 611**：第 5 条 ∘ 第 8 条（`.trans`）。
   即任务要求的 **L1 主结论 1**。

10. `Tcoef_zero (n) : Tcoef n 0 = Rhigh n` — **行 617**。`unfold Tcoef Rhigh` + 两层 `sum_congr`，
    逐对用 `ph_eq_zero`（行 188，`ph = 0 ↔ a+b = n`）把 `if` 换成 `Rhigh` 的 `if`（`by_cases` + `if_pos/if_neg`）。

11. `Kc_zero (n) : Kc n 0 = (1 - arcVol n : ℂ)` — **行 629**。即任务要求的 **L1 主结论 2**。
    链路：`simp only [Kc, hE]`（`E(0·y) = E 0 = 1`）→ `∫_{0..1}` 变 `∫_{Ioc 0 1}`
    （`intervalIntegral.integral_of_le`）→ `MeasureTheory.setIntegral_indicator (arcs_measurable n).compl`
    （把 indicator 折进积分域：`∫_{s} t.indicator f = ∫_{s∩t} f`）→ `MeasureTheory.setIntegral_const`
    + `Complex.real_smul, mul_one` 得 `↑(volume.real (Ioc 0 1 ∩ arcsᶜ))`。
    剩下是**纯测度算术**：`hone : volume.real (Ioc 0 1) = 1`（`Measure.real_def` + `Real.volume_Ioc` + `norm_num`），
    再用 `MeasureTheory.measureReal_inter_add_sdiff`（`μ.real (s∩t) + μ.real (s\t) = μ.real s`，要**显式喂**
    `htop : volume (Ioc 0 1) ≠ ⊤`，因为它的 autoParam `by finiteness` 对 `volume (Ioc 0 1)` 失败）
    + `Set.sdiff_eq_compl_inter`（注意：`Set.diff_eq_compl_inter` 已 deprecated 改名）
    得 `volume.real (Ioc 0 1 ∩ arcsᶜ) = 1 − volume.real (arcs n ∩ Ioc 0 1)`，最后
    `arcVol_eq_measureReal` + `push_cast; ring`。
    **为什么必须用 `arcs n ∩ Ioc 0 1` 而不是 `arcs n`**：`arcs n` 只保证落在各 `Icc(a/q−r, a/q+r)` 里，
    会伸出 `[0,1]`（甚至无界），所以补集测度只能在 `[0,1]` 内算；`Kc 0` 的积分域恰好是 `(0,1]`，
    两者共用 `Ioc 0 1` 才对得上。

12. `Jminor_eq_diag_add_off (n)` — **行 667**（`maxHeartbeats 1600000`）。即任务要求的 **L1 主结论 3**：
    ```
    Jminor n (high n) (high n)
      = ((1 - arcVol n) * Rhigh n : ℂ) + Σ_{d ∈ Icc(−n,n), d≠0} (Tcoef n d : ℂ) * Kc n d
    ```
    `Finset.sum_filter_add_sum_filter_not`（`p := fun d => d = 0`）把 `Icc` 的整和拆成 `filter(=0)` +
    `filter(≠0)` 两段；`filter(=0) = {0}`（ext + `omega`，注意 `−n ≤ 0 ≤ n` 对 `n : ℕ` 恒成立），
    单点项用第 10、11 条算成 `((1-arcVol) * Rhigh)`（`ring` 收尾，`↑x * ↑y = ↑(x*y)`）；
    剩下的 `filter(¬ d = 0)` 与 `near/offdiag` 用的 `filter(d ≠ 0)` **定义上就是同一个**（`≠` 是 `¬ =` 的记号），
    所以最后一步 `rw` 之后 `rfl` 级收尾。

## L2 已证引理

13. `offdiag (n) : ℂ` — **行 692**；`near (n H)` — **行 697**；`far (n H)` — **行 702**。
    三个都是把 `Icc(−n,n)` 上按 `d ≠ 0` / `d ≠ 0 ∧ |d| ≤ H` / `H < |d|` 过滤后的
    `(Tcoef n d : ℂ) * Kc n d` 求和（`|d|` 是 `ℤ` 上的 `abs`，和 `(H:ℤ)` 比较）。

14. `offdiag_eq_near_add_far (n H) : offdiag n = near n H + far n H` — **行 707**。即 **L2 主结论**。
    `Finset.sum_filter_add_sum_filter_not`（对 `s := Icc.filter (d ≠ 0)` 用 `p := fun d => |d| ≤ H`）
    把 `offdiag` 拆成 `filter(≤H)` + `filter(¬ ≤H)`；再用两条 filter 恒等式对齐定义：
    - `hnear`：`Icc.filter (d≠0 ∧ |d|≤H) = (Icc.filter (d≠0)).filter (|d|≤H)`（`Finset.filter_filter`，一步）。
    - `hfar`：`Icc.filter (H < |d|) = (Icc.filter (d≠0)).filter (¬ |d| ≤ H)`。`Finset.filter_filter` 之后
      **需要补 `d ≠ 0`**：若 `d = 0` 则 `|d| = 0 ≤ H`（`Int.natCast_nonneg`），与 `H < |d|` 矛盾（`omega`）。
    `offdiag`/`near`/`far` 都 `unfold` 成显式和再 `rw`，最后两侧同一个和，`rfl` 收尾。

15. `target_reduce (n H)` — **行 735**：
    ```
    Jminor n (high n) (high n) = ((1 - arcVol n) * Rhigh n : ℂ) + near n H + far n H
    ```
    即"把目标化开"的那一条：`Jminor_eq_diag_add_off`（第 12 条）把 `Jminor` 写成 `diag + offdiag`，
    再用 `offdiag_eq_near_add_far`（第 14 条）替换，`ring` 收括号。
    **注意**：这条只做归约，右侧仍是 `near + far`，没有给 `Re Jminor ≥ −n/288`。

## 诚实清单（与任务要求的差距）

- 任务要求的 6 项（3 条 L1 结论 + 3 个 L2 定义 + `offdiag_eq_near_add_far` + `target_reduce`）**全部真证**，
  **`sorry` 为零**，没有 `axiom`、没有 `native_decide`；`#print axioms` 实测只有标准公理（见上）。
- **没有**尝试 `−n/288 ≤ Re Jminor`（任务明确说那是开放核心，不属于本拆解）：`target_reduce` 只是把
  它改写成 `Re((1−arcVol)·Rhigh) + Re near + Re far ≥ −n/288`，右侧三项都还没有估计。
- 没有任何一条只用 `rfl`/`decide` 蒙过去的假引理；每一步都是 `lake env lean` 单文件编译 exit 0 的结果。
- 一处风格说明：`Tcoef` 的 `if` 条件用任务给的 `(a:ℤ)+(b:ℤ)−(n:ℤ) = d` 写法（等价于 `ph n a b = d`），
  这样定义与任务逐字一致；`ph` 版本的对齐在 `ofReal_Tcoef_eq` 里用 `simp only [ph]` 完成。

## 这些结论如何接回主目标（交给 lead 的组装说明）

目标：`∃ N, ∀ n ≥ N, n 偶数 → n ≡ 4 (mod 6) → −n/288 ≤ (Jminor n (high n) (high n)).re`。

- 先用 `target_reduce n H`（行 735）把它化成
  `−n/288 ≤ Re((1−arcVol n)·Rhigh n) + Re(near n H) + Re(far n H)`（`H` 任取，例如 `⌊n^(1/4)⌋`）。
- 对角项 `(1−arcVol)·Rhigh`：`arcVol` 有显式界（`arcs` 是 `⋃_{q≤Q}⋃_{a≤q}` 的区间，测度 `≲ Q³/n = o(1)`，
  这一条 **本轮没做**，是 `work/cut56/a/NOTES.md` 里标出的第 7 项缺口），`Rhigh` 是要做下界的
  `Σ_{p+q=n, p,q>n^{1/3}} log p log q`。
- `near n H` 交给 L3（`Conjectures.Goldbach.BulkNearShiftBound` 的常数账，cut-b2）。
- `far n H` 交给 L5/L6：`Kc` 逐弧积分界 `|∫_{arcs}E(dt)| ≤ min(2/(π|d|), 2Q/(qn))` 型估计（L4）
  + 四阶矩/Cauchy–Schwarz（L5，lead 已判定该路线差 `n^{3/8}`）或主弧上界（L6 = 开放核心）。
- 也就是说：本文件把 **L1+L2 的代数部分彻底消掉**（`Jminor` 不再含 indicator，只剩
  `Tcoef`/`Kc`/`Rhigh`/`arcVol` 这些数论对象），剩下的全是分析/数论估计。

## 目录里的文件

| 文件 | 说明 |
|---|---|
| `Split.lean` | **交付物**。744 行，443 行原样复制 + L1/L2 新加 301 行，`lake env lean` exit 0。 |
| `NOTES.md` | 本文件。 |

（本轮为查 Mathlib 精确签名临时建过的 `Probe.lean` / `Probe2.lean`（`#check` 批测）和
`Axioms.lean`（`#print axioms` 副本）已删除，避免和交付物混淆；复现方法见上面两段命令。）
