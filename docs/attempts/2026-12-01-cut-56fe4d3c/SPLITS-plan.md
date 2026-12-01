# 本地拆分：`L-goldbach-cut-56fe4d3c93ba2d0b10e28a6b`

> 领取于 2026-12-01 20:5x（1245 分，`minor-truncation`，#3 premise of `L-goldbach-bulk-fixed-288`）
> 目标：**本地拆分 13 次**；13 次无果或完成证明后，再做提交/汇总。

## 0. 冻结命题（解码）

- `w k = log k`（素数）或 0；
- `S n u t = Σ_{k≤n} u k · e(k t)`；
- `Q n = (log₂(n+2))²`；`arcs n = {t : ∃ q a, 1≤q≤Q n, a≤q, (a,q)=1, |t−a/q| ≤ Q n/(q n)}`（经典主弧，分母 ≤ log²）；
- `low n k = if k³ ≤ n then w k else 0`；`high n k = w k − low n k`（素数 > n^(1/3)）；
- `Jminor n u v = ∫₀¹ 1_{(arcs n)ᶜ} (S n u t · S n v t · e(−n t)) dt`；
- **命题**：`∃ N, ∀ n ≥ N, Even n → (∃ k, n = 6k+4) → −n/288 ≤ Re Jminor n (high n) (high n)`。

即：`n ≡ 4 (mod 6)` 的偶数，**高带素数**在**次弧**上的带符号贡献不小于 `−n/288`。

## 1. 拆分树（13 刀）

| # | 拆分 | 归约到 | 状态 |
| :-- | :--- | :--- | :--- |
| S1 | 补集恒等式 `∫_{Aᶜ} = ∫₀¹ − ∫_A` | `Re Jminor = R_high(n) − Re Jarc_high` | 待做 |
| S2 | 正交性/Parseval | `R_high(n) = Σ_{p,q>n^(1/3), p+q=n} log p log q` | 待做 |
| S3 | 高=全−低：`S_high = S_Λ − S_low` | `∫_arcs |S_high² − S_Λ²| = o(n)`（用 `sup|S_low| ≤ n^(1/3)`、`|arcs| ≈ Q³/n`） | 待做 |
| S4 | 化到全 Mangoldt | 只需 `Re Jarc_Λ ≤ R_Λ(n) + n/288 + o(n)` | 待做 |
| S5 | 算术主项 | `R_Λ(n) = 𝔖(n)·n·(1+o(1))`（n≡4 mod 6 时 𝔖 显式） | 待做 |
| S6 | 主弧主项 | `Jarc_Λ = 𝔖(n)·n·(1+o(1))`（Ramanujan 展开） | 待做 |
| S7 | 显式误差 | `|Jarc_Λ − R_Λ(n)| ≤ n/288`（Siegel–Walfisz 型，q ≤ log²） | 待做 |
| S8 | 展开成 q-层 | 用 `MajorArcRamanujanExpansion`：`Jarc = Σ_{q≤Q} ∫ ramModel` | 待做 |
| S9 | 模型替换 | 用 `MajorArcModelTransfer`：`ramModel ≈ cR q n · M β² e(−nβ)` | 待做 |
| S10 | 剩余类部分和界 | `Sres` 的显式估计（Siegel–Walfisz，q ≤ log²） | 待做 |
| S11 | 单弧积分 | `∫_{|β|≤Q/(qn)}` 显式计算 | 待做 |
| S12 | q-求和 | `Σ_{q≤Q}` 显式误差账 | 待做 |
| S13 | 组装 | S1–S12 + `n ≡ 4 mod 6` | 待做 |

## 2. 关键判断（lead）

- 与 B1B1 不同，这里的 `arcs` 是**经典窄主弧**（分母 ≤ log²，宽度 `Q/(qn)`），主弧展开是经典结果，平台已有 `MajorArc*` 系列模块；所以这条 cut 有可能是**真的可证**的（母题是猜想，但这个 premise 落在可证的一侧）。
- **母题对照（重要）**：`L-goldbach-bulk-fixed-288` 的陈述是 `∃ N, ∀ n ≥ N, Even n → −n/288 ≤ Re I(n, high, high)`，**没有 mod 6 限制**；本 cut 多了一个 `n = 6k+4` 的条件，即它是母题的**特例**（更弱）。同一母题还切出了 `n≡2 mod 6` 的下界（`cut-b3621b01`，已释放）与 `mangoldt-resonant-energy` 的上界（`cut-30afb4b4`，已释放）。
- **对角/非对角分解（本 cut 的真正入口）**：设 `K n d = ∫_{(arcs n)ᶜ} E(d t) dt`，则
  ```
  I n = Σ_{p,r} high p high r · K n (p+r−n)
      = (1 − |arcs n|) · R_high(n)  +  Σ_{d ≠ 0} T(d) · K n d
  ```
  其中 `R_high(n) = Σ_{p+r=n, p,r > n^(1/3)} log p log r ≥ 0`（对角项），`T(d) = Σ_{p+r=n+d} high p high r`。
  由于 `1 − |arcs n| ≥ 0` 且 `R_high ≥ 0`，**对角项非负**；要证 `Re I ≥ −n/288`，只需证**非对角项的模 ≤ n/288**。
- 平台已有 `Conjectures.Goldbach.BulkNearShiftBound`（**已证**）正好卡非对角项的小位移段：
  `|Σ_{0<|d|≤H} T(d)K(d)| ≤ 4C·H·Q·(1+log Q)²·(C+1+log(n/H)+2log Q)`（`C = log 4`）。
  所以 13 刀里的 S7 可以精确化为「**大位移段** `Σ_{H<|d|≤n} T(d)K(d)` 的界」，而小位移段有现成定理可用。
- 三处真正的数学：S3 的 `o(n)` 误差（很松）、**非对角大位移段**（唯一硬骨头）、S6/S9 的主项一致性（若不需要主项，S5/S6 可整段跳过——对角项非负使主项不需要精确计算！）。

## 2.1 修正后的拆分（优先这条）

| # | 拆分 | 归约到 | 状态 |
| :-- | :--- | :--- | :--- |
| T1 | 对角/非对角分解 `I = (1−|arcs|)R_high + Σ_{d≠0}T(d)K(d)` | 对角非负 ⇒ 只需非对角 ≤ n/288 | 待做 |
| T2 | 小位移段 `0<|d|≤H` | 直接引用已证 `BulkNearShiftBound`（选 `H` 使右端 ≤ n/1152） | 待做 |
| T3 | 大位移段 `H<|d|≤n` | 用 `|K(d)| ≤ Σ_q φ(q)·min(Q/(qn), 2/(π|d|))` 与 `T(d)` 的均值，取 `H = n^α` 配平 | 待做 |
| T4 | 高带→全 Mangoldt 的替换 | `S_high = S_Λ − S_low`，`∫|S_high²−S_Λ²| = o(n)`（`sup|S_low| ≤ n^(1/3)`、`|arcs| ≈ Q³/n`） | 待做 |
| T5 | 组装（n≡4 mod 6 分支） | T1–T4 | 待做 |

## 3. 分工

- `split-a`：Lean 形式化 S1–S4（补集恒等式、`R_high`/`R_Λ` 定义、高低比较的 `o(n)` 界）。
- `split-b`：审计 `MajorArc*` / `ExplicitMajor*` / `ArcMajorFloor` 等模块，回答 S5–S7 是否已有着落、能拿到多强的显式误差。
