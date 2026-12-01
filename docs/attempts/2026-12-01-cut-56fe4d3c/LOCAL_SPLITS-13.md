# 本地拆解（第二轮，真拆分）：`L-goldbach-cut-56fe4d3c93ba2d0b10e28a6b`

> 规则（老大 2026-12-01 澄清）：**领取一个命题**后本地拆解，**不上传、不释放**；拆解是证明手段，不是领新题。
> 命题：`n ≡ 4 (mod 6)` 偶数的高带素数次弧带符号贡献 `Re Jminor ≥ −n/288`。
> 已有（第一轮 Lean 真证）：主弧可测、补集恒等式、Parseval/正交性、`Jminor = Rhigh − 弧项`、高带拆分、低带 sup 界、`Σ low ≤ n^(1/3)log n`。

## 本轮 13 刀（真拆解）

| # | 拆解 | 目标 | 状态 |
| :-- | :--- | :--- | :--- |
| L1 | 对角/非对角分解 | `Jminor = (1−arcVol)·Rhigh + Σ_{d≠0} T(d)K(d)` | 进行中（cut-a2） |
| L2 | 近/远位移拆分 | `offdiag = near(0<|d|≤H) + far(H<|d|)` | 进行中（cut-a2） |
| L3 | 近位移段 | 引用已证 `BulkNearShiftBound`，取 `H=⌊n^(1/4)⌋` 得 `‖near‖ ≤ n/1152` | 进行中（cut-b2） |
| L4 | 弧积分核界 | `‖K(d)‖ ≤ arcVol`，`‖K(d)‖ ≤ 2/(π|d|)` 型 | 待做 |
| L5 | 远位移段（四阶矩路线） | `Σ_d T(d)² = ∫|S_high|⁴ ≍ n³`，Cauchy–Schwarz 得 `far ≲ n^(11/8)Q² ≫ n` | 待做（lead 分析） |
| L6 | 远位移段（主弧路线） | `far = −∫_{arcs}S_high²e(−n)`，即主弧上界 | 待做（= 开放核心） |
| L7 | 高→全权替换 | `S_high = S_w − S_low`，误差 `o(n)` | 部分（第一轮 S_high_split/S_low_bound） |
| L8 | 表示数渐近 | `R_high(n) = 𝔖(n)n(1+o(1))` | 待做（平台无） |
| L9 | 主项一致性 | `major ≈ 𝔖 n` vs `R_high ≈ 𝔖 n` | 待做 |
| L10 | 结论：命题强度 | 目标 ⟺ `Re major ≤ R_high + n/288` ⟹ `R_high > 0`（Goldbach 强度） | 待做 |
| L11 | 若 R_high=0 的矛盾检验 | `major ≈ 𝔖 n ≥ c n` vs 目标 `≤ n/288` | 待做 |
| L12 | 分支 `n≡4` 的有效性 | 检查 mod 6 条件是否改变任一环节 | 待做 |
| L13 | 组装/收口 | 或给出等价于开放核心的结论 | 待做 |

## 关键判断（lead，随拆分更新）

- L1+L2 是纯代数，可 Lean 化（本轮 cut-a2）。
- L3 有现成定理（`Conjectures.Goldbach.BulkNearShiftBound`，已 build），只要常数账（本轮 cut-b2）。
- L5 的数字：`Σ_d T(d)² = ∫|S_high|⁴ ≈ n³`（线性和的四阶矩），Cauchy–Schwarz 后 `far ≲ n^(11/8)·Q²`，**比 n 大 n^(3/8)**，此路不通。
- L6 就是平台登记未完成的 `L-goldbach-arc-minor-saving`（major 上界）。
- L10–L11 说明这条 cut **本身是 Goldbach 强度**：若 `R_high(n)=0`（该 n 无高带表示），目标强迫 `Re major ≤ n/288`，而主弧主项 `≈ 𝔖(n)n ≫ n/288`，矛盾。所以「13 刀内证不出」是数学事实，不是偷懒。

## 执行结果（L4–L13，lead 分析）

| # | 结果 | 依据 / 数字 |
| :-- | :--- | :--- |
| L4 | ✅ 够用 | 对 `d ≠ 0`：`K(d) = −∫_{arcs}E(dt)dt`，逐弧 `|∫| ≤ min(2Q/(qn), 2/(π|d|))`，故 `|K(d)| ≲ min(Q²/|d|, Q³/n)`；`d=0` 时 `K(0)=1−arcVol ≥ 0` |
| L5 | ❌ 路不通 | `Σ_d T(d)² = ∫₀¹‖S_high‖⁴ ≤ ∫‖S_w‖⁴ ≤ n²·Σw² ≈ n³log n`；dyadic 块 `Σ_{|d|∈(D,2D]}|T(d)| ≤ 2√D·n^{1.5}√log n`；乘 `|K| ≲ Q²/D` 得 `far ≲ n^{11/8}Q²√log n`，**比 n 大 n^{3/8}** |
| L6 | ❌ = 开放核心 | `offdiag = −∫_{arcs}(S_high² − T(0))dt`，界 far 等价于主弧上界 `Re ∫_{arcs}S_high²E(−n) ≤ T(0) + εn`，即平台 `L-goldbach-arc-minor-saving`（`ArcMinorSaving.lean` 不存在） |
| L7 | ✅ 部分 | 第一轮已证 `S_high = S_w − S_low`、`‖S_low‖ ≤ Σ low ≤ n^{1/3}log n`；配合 `|arcs| ≈ Q³/n` 得 `‖M_high − M_w‖ ≤ n^{1/3}Q³log n + Q³log²n/n^{1/3} = o(n)` |
| L8 | ❌ 平台无 | `R_high(n) = Σ_{p+q=n} log p log q` 的渐近（`𝔖(n)n`）没有；卷积只有平凡界与「conv=0 ⟺ 无素数对」（`PrimeWeightBasics`）；奇异级数只到有限乘积下界 |
| L9 | ❌ 依赖 L8 | 主项一致性 `major ≈ R_high ≈ 𝔖n` 无法在缺 L8 的情况下写出 |
| **L10** | **✅ 决定性（证明强度）** | `MajorFixed144`：`Re ∫_{arcs}S_w²E(−n) ≥ n/144`（充分大偶数）；由 L7 得 `Re M_high ≥ n/144 − o(n) ≥ n/288`。目标 `Re Jminor ≥ −n/288` 等价于 `R_high ≥ Re M_high − n/288 ≥ n/288 > 0`，即**每个充分大的 `n≡4 (mod 6)` 都有 `p+q=n`（`p,q>n^{1/3}`）——这就是该类的 Goldbach** |
| L11 | ✅ 矛盾检验成立 | 若某 `n≡4` 无高带表示（`R_high=0`），目标要求 `Re M_high ≤ n/288`，与 L10 的 `Re M_high ≥ n/144 − o(n)` 冲突。故**目标 ⟹ Goldbach（该类）** |
| L12 | ✅ 分支无效 | `n≡4 mod 6` 只改变奇异级数的局部因子（3∤n），不改变 L10/L11 的结构；`MajorFixed144` 对**所有**充分大偶数成立，分支条件不影响结论 |
| L13 | ❌ 无法组装 | 13 刀后剩下的唯一缺口是 L6/L8（= Goldbach 强度的核心），本地无法收口 |

## 结论

**13 刀走完，目标未证，且被证明是 Goldbach 强度（L10/L11）**：任何证明都会直接给出 `n≡4 (mod 6)` 类的二元哥德巴赫。按老大规则：提交到 toolkit（不改平台任务状态、不上传、不释放）。
