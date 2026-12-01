# cut-b2 / L3 交付笔记：平台 `BulkNearShiftBound` 接入 + 常数账

任务：`L-goldbach-cut-56fe4d3c93ba2d0b10e28a6b`，子代理 `cut-b2`。
文件：`work/cut56/b2/Near.lean`（`lake env lean` 退出码 0），本笔记。

## 1. 平台模块签名（实测）

模块：`Conjectures.Goldbach.BulkNearShiftBound`
（源码 `official/lean/Conjectures/Goldbach/BulkNearShiftBound.lean`，只读未改）。
`Near.lean` 里放了 `#check @Conjectures.Goldbach.BulkNearShiftBound`，编译输出（逐字）：

```
Conjectures.Goldbach.BulkNearShiftBound : have w := fun k => if Nat.Prime k then Real.log ↑k else 0;
have E := fun x => Complex.exp (↑(2 * Real.pi * x) * Complex.I);
have Q := fun n => Nat.log 2 (n + 2) ^ 2;
have arcs := fun n => {t | ∃ q a, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ a.Coprime q ∧ |t - ↑a / ↑q| ≤ ↑(Q n) / (↑q * ↑n)};
have low := fun n k => if k ^ 3 ≤ n then w k else 0;
have high := fun n k => w k - low n k;
have K := fun n d => ∫ (t : ℝ) in 0..1, (arcs n)ᶜ.indicator (fun u => E (↑d * u)) t;
have T := fun n H =>
  ∑ p ∈ Finset.range (n + 1),
    ∑ r ∈ Finset.range (n + 1),
      have d := ↑p + ↑r - ↑n;
      if d ≠ 0 ∧ |d| ≤ ↑H then ↑(high n p) * ↑(high n r) * K n d else 0;
have C := Real.log 4;
∀ (n H : ℕ),
  2 ≤ n →
    2 * Q n ^ 2 < n →
      1 ≤ H →
        H ≤ n →
          ‖T n H‖ ≤ 4 * C * ↑H * ↑(Q n) * (1 + Real.log ↑(Q n)) ^ 2 *
            (C + 1 + Real.log (↑n / ↑H) + 2 * Real.log ↑(Q n))
```

结论：顶层陈述与冻结命题**逐字一致**：`Q n = (Nat.log 2 (n+2))^2`，
`arcs`/`K`/`T`/`low`/`high`/`w`/`C` 的位置和形状都对上。差别只有两个（都不影响）：

- 模块内部 `cutoff n := (Nat.log 2 (n+2))^2`、`center q a := a/q`、`width n q := Q/(q*n)`、
  `phase x := exp(2πix)`、`minorKernel n d := ∫_0^1 (arcs n)ᶜ.indicator (freq d)`、
  `highPrimeLog n p := primeLog p - if p^3 ≤ n then primeLog p else 0`；
  顶层陈述已把这些全部内联展开，且 `highPrimeLog` 与冻结的 `high = w - low` 是同一个表达式
  （`primeLog` 就是 `w`），所以 `T` 与冻结命题里的 `T` 定义逐字同形。
- 因此 `simpa only [Tnear, Knear, E, arcs, high, low, W, Q] using
  (Conjectures.Goldbach.BulkNearShiftBound n H h2 hQ h1 hH)` 直接过，不需要任何桥接引理。

## 2. 本文件的具名定义与包装定理

`namespace CutB2`：

| 名字 | 内容 |
| --- | --- |
| `W` | `if k.Prime then Real.log k else 0`（= 模块 `primeLog`） |
| `E` | `exp (2πix)` |
| `Q` | `(Nat.log 2 (n+2))^2` |
| `arcs` | 冻结的弧集 |
| `low` / `high` | 冻结的低/高部分 |
| `Knear` | 冻结的 `K`（`∫_0^1 (arcs n)ᶜ.indicator (E (d·u))`） |
| `Tnear` | 冻结的 `T` |
| **`near_bound`** | `(n H : ℕ) (h2 : 2 ≤ n) (hQ : 2*(Q n)^2 < n) (h1 : 1 ≤ H) (hH : H ≤ n) : ‖Tnear n H‖ ≤ 4*Real.log 4*H*Q n*(1+Real.log (Q n))^2*(Real.log 4+1+Real.log (n/H)+2*Real.log (Q n))` |

`near_bound` 的完整类型（`#check` 实测）：

```
CutB2.near_bound : ∀ (n H : ℕ),
  2 ≤ n → 2 * CutB2.Q n ^ 2 < n → 1 ≤ H → H ≤ n →
    ‖CutB2.Tnear n H‖ ≤
      4 * Real.log 4 * ↑H * ↑(CutB2.Q n) * (1 + Real.log ↑(CutB2.Q n)) ^ 2 *
        (Real.log 4 + 1 + Real.log (↑n / ↑H) + 2 * Real.log ↑(CutB2.Q n))
```

同一声明另有一个匿名 `example`（也编译过），证明方式完全相同。

## 3. 常数账

**`CutB2.choose_H_eventually`**（`#check` 实测）：

```
CutB2.choose_H_eventually : ∃ N,
  ∀ n ≥ N,
    4 * Real.log 4 * ↑n ^ (1 / 4) * CutB2.Qr n * (1 + Real.log (CutB2.Qr n)) ^ 2 *
        (Real.log 4 + 1 + Real.log (↑n / ↑n ^ (1 / 4)) + 2 * Real.log (CutB2.Qr n)) ≤
      ↑n / 1152
```

其中 `Qr n = (Real.log (n+2) / Real.log 2)^2`（`def Qr (n : ℕ) : ℝ`）。
证明路线（全部纯实分析，不 import 任何平台模块的结论）：

1. 对 `x ≥ 16` 逐因子放缩（`LHSR_le_poly`）：
   `QrR x ≤ 16 (log x)^2`（用 `log(x+2) ≤ log 2 + log x ≤ 2 log x`、`log 2 > 1/2`）；
   `1 + log QrR ≤ 6 log log x`（用 `log QrR ≤ log(16 (log x)^2) = log 16 + 2 log log x ≤ 3 + 2 log log x`）；
   `log 4 + 1 + log(x/x^(1/4)) + 2 log QrR ≤ 14 log x`
   （用 `log(x/x^(1/4)) = (3/4) log x`、`log log x ≤ log x`、`log 4 < 2`）。
   得到 `LHSR x ≤ 4·log 4·16·36·14 · x^(1/4) (log x)^3 (log log x)^2`。
2. 渐近（`isLittleO_fourth_root_poly`）：
   `(log x)^3 = o(x^(3/8))`、`(log log x)^2 = o(x^(3/8))`（后者由
   `isLittleO_log_rpow_rpow_atTop` 复合 `tendsto_log_atTop` 再传一次），
   相乘 `= o(x^(3/4))`，再乘 `x^(1/4)` 得
   `x^(1/4)(log x)^3(log log x)^2 = o(x)`；用 `isLittleO_iff` 取 `c = 1/1152`，
   与 `x ≥ 16` 合并得到实变量的 eventually 不等式 `LHSR x ≤ x/1152`。
3. 用 `Nat.cast : ℕ → ℝ` 的 `Tendsto atTop atTop` 把实变量 eventually 拉回自然数，
   `Filter.eventually_atTop` 取出 `N`。

**常数**：显式常数只出现在第 1 步：`K = 4·log 4·16·36·14 ≈ 4.47·10^4`。
阈值 `N`：证明是 `filter` 存在性的，**不显式给出数值**；按上述常数估算，
需要 `n^(3/4) ≳ 5.2·10^7 (log n)^3 (log log n)^2`，即 `n` 约在 `10^18` 量级
（`10^16`–`10^20` 都能容纳误差）。下游只需存在性，不需要具体值。

**附带**：`CutB2.Q_le_Qr : ∀ n : ℕ, (Q n : ℝ) ≤ Qr n`
（由 `Nat.pow_log_le_self` + `Real.log_le_log` 得到 `Nat.log 2 (n+2) ≤ log(n+2)/log 2` 再平方）。
下游把 `near_bound` 里的 `Q` 换成 `Qr` 时用它 + `Real.log` 单调性即可。

**加强版（直接对接 `near_bound`）**：`CutB2.frozen_bound_eventually`

```
CutB2.frozen_bound_eventually : ∃ N,
  ∀ n ≥ N,
    4 * Real.log 4 * ↑n ^ (1 / 4) * ↑(CutB2.Q n) * (1 + Real.log ↑(CutB2.Q n)) ^ 2 *
        (Real.log 4 + 1 + Real.log (↑n / ↑n ^ (1 / 4)) + 2 * Real.log ↑(CutB2.Q n)) ≤
      ↑n / 1152
```

这就是冻结右端取 `H = n^(1/4)`、`Q` 仍为整数版本时最终 ≤ `n/1152` 的结论：
用 `Q_le_Qr`（`(Q n : ℝ) ≤ Qr n`）+ `Real.log` 单调性把 `choose_H_eventually` 里的
`Qr` 换回 `Q`（`Q n ≥ 1` 由 `Nat.le_log_of_pow_le` 得，`gcongr` 逐因子比较），
阈值取 `max N₁ 2`。下游可以直接 `near_bound` + 这条用，不必再管 `Qr`。

## 4. 注意（记号坑）

在 Lean 里 `((n:ℝ)^(1/4))` 不写类型标注时，`1/4` 会被默认成 **ℕ** 除法
（`1/4 = 0`），于是 `n^(1/4)` 实际是 `n^0 = 1`（实测 `example (n : ℝ) : n ^ (1/4) = (1:ℝ) := by rfl` 可过）。
本文件全部写成 `(1/4 : ℝ)`，才是真正的四次根。谁要复述这条定理，务必保留 `: ℝ` 标注。

## 5. 守卫与复现

守卫：文件无 `"`、无 `%`、无 `sorry`/`axiom`/`native_decide`、无 `attribute`、
无 `set_option`、纯 LF（CR=0，425 行）。

复现命令（在 `official/lean` 下）：

```
$env:PATH = "E:\development\fuck-around\goldbach-tools\elan;" + $env:PATH
$env:ELAN_HOME = "E:\development\fuck-around\goldbach-tools\elanhome"
lake env lean E:\development\fuck-around\goldbach\work\cut56\b2\Near.lean
```

结果：退出码 0（无 warning），只打印 #check 输出（BulkNearShiftBound、
near_bound、Q_le_Qr、choose_H_eventually、frozen_bound_eventually）。
未 claim/submit/push，未改动 `official`（只读 import）。
