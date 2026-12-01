# leader 分析：L-goldbach-frontier-type2-b1-b1（Type-II 格点 (1,1)）

> 写于 2026-12-01 20:45 +08，供 lab-a / lab-b 与最终 PR 文档引用。所有“已证”都指 `official` 仓库 main 上的模块，不含本轮草稿。

## 1. 冻结命题在说什么

- `U n = ⌊n^(1/16)⌋`，`B₁ n = ⌊n^(1/4)⌋`；
- `τ₁ n m = Σ_{a | m, U < a ≤ B₁, U < m/a} (Σ_{d | a, d > U} μ d) · Λ(m/a)`；
- `S n u t = Σ_{k ≤ n} u k · e(k t)`；
- `wideArcs n`：所有分母 `q ≤ Q₁ n = ⌊n^(1/3)⌋`、宽度 `H n/(q n)`（`H n = 256·Q₁ n·Q n`，`Q n = (log₂(n+2))²`）的有理弧之并；
- 目标：`‖Jdeep n (τ₁ n) (τ₁ n)‖ ≤ ε n`，其中 `Jdeep n u v = ∫_{(wideArcs n)ᶜ} S n u t · S n v t · e(−n t) dt`。

即：**Vaughan 分解里“两个因子都落在 (n^(1/16), n^(1/4)] 这一格”的深次弧贡献是 o(n)**。

## 2. 现在已经有什么（main 上已证）

| 模块 | 内容 |
| :--- | :--- |
| `FrontierType2B1B1TauSupport` | `m ≤ (U n)²` 时 `τ₁ n m = 0`（支撑从 n^(1/8) 起） |
| `FrontierType2B1B1WidearcsMeasurable` | `wideArcs n` 可测 |
| `FrontierType2B1B1BilinearExpansion` | `S n (τ₁ n) t = Σ_{a ∈ (U,B₁]} c n a · Σ_{r ∈ (U, n/a]} Λ r · e(a r t)`，其中 `c n a = Σ_{d | a, d > U} μ d` |
| `FrontierType2B1B1PhaseQuadrupleExpansion` | `S(τ₁)² · e(−n t) = Σ_{a,b ∈ (U,B₁]} c a c b Σ_{r ≤ n/a} Σ_{s ≤ n/b} Λ r Λ s · e((a r + b s − n) t)` |
| `DeepArcSecondMomentFloor` | **下界**：`∃ c > 0, c·n·log n ≤ ∫_{(wideArcs n)ᶜ} ‖S n w t‖² dt`（`w = log·1_prime`） |
| `ArcBudgetTransfer` | 主弧线性下界 + 次弧单侧下界 ⟹ 强哥猜（对充分大偶数） |

## 3. 归约链（代数的部分已经打通）

由 `PhaseQuadrupleExpansion` 与 `∫_0^1 e(h t) dt = 1_{h=0}`：

```
Jdeep n = R n − W n

R n   = Σ_{a,b,r,s, a r + b s = n} c a c b Λ r Λ s          （全圆积分，主项量级 n·log^c n）
W n   = Σ_{a,b ∈ (U,B₁]} c a c b Σ_{r,s} Λ r Λ s · ∫_{wideArcs n} e((a r + b s − n) t) dt
```

所以任务 = 证明**宽弧项 W n 是全圆项 R n 的 o(n)-逼近**（相对误差 o(1)）。
注意 `R n ≈ n · (Σ_{a} c a / a) · (Σ_{r ≤ n/a} Λ r / ...)` 是正量级 `n·polylog`；`o(n)` 是要把 `W n − R n` 压到 `n` 以下，等价于“宽弧上的奇异级数近似 + 深次弧残余”两件事一起做。

## 4. 为什么不能靠现成的不等式收口（已核对）

1. **L² 路线直接死**：`DeepArcSecondMomentFloor` 已证深次弧上 `∫‖S_w‖² ≥ c n log n`（对素数权 `w`）。对 `τ₁` 同理不会有 `o(n)` 的 L² 上界——目标里 `o(n)` 是**带符号积分**的界，必须靠相位相消，不能靠范数控制。
2. **逐点 sup 代入死**：把 `‖Jdeep‖ ≤ sup_{Wᶜ}‖S(τ₁)‖ · ∫_{Wᶜ}‖S(τ₁)‖` 代入单变量界 `n^(15/16+o(1))`（任务 brief 给的）与 `∫_{Wᶜ}‖S‖ ≤ (|Wᶜ|)^{1/2}(∫‖S‖²)^{1/2}`，得到 `n^(15/16) · n^(1/2) = n^(23/16)`，远大于 `n`。
3. **测度估计不顶用**：`|wideArcs n| ≈ 1.216·H·Q₁/n ≈ 647·n^(-1/3)·(ln n)²` 很小，所以 `Wᶜ` 几乎全长；目标等于说“几乎全测度上的积分 = o(n)”，即主项全部集中在极薄的宽弧上。这正是需要奇异级数/大筛精细结构的陈述。
4. **宽弧内不能把相位当常数**：弧半宽 `H/(q n) = 256 Q₁ Q/(q n)`；对 q=1 已达 `256 n^(-2/3) log²`，`M = a r + b s − n` 乘以弧宽可以到 `n^(1/3) log²`，e(M t) 在弧上剧烈振荡。因此 `∫_{arc} e(M t) dt` 必须用 `min(弧长, 2/(π|M|))` 型核去数格子，不能近似成“弧长 × e(M a/q)”。

## 5. 因此缺的那块数学是什么

需要证明：对 `M = a r + b s − n`（`a,b ∈ (n^(1/16), n^(1/4)]`，`r ≤ n/a`，`s ≤ n/b`，权重 `c a c b Λ r Λ s`），
```
Σ_{a,b,r,s} c a c b Λ r Λ s · Σ_{q ≤ Q₁} Σ_{(a_q,q)=1} ∫_{|u| ≤ H/(q n)} e(M (a_q/q + u)) du  ≈  R n + O(ε n)
```
两条子路：
- (i) **奇异级数主项**：对固定 q 对 `a_q` 求和给出 Ramanujan 和 `c_q(M)`，再对 q 求和给出奇异级数；需要 `c_q` 的乘性与显式界（工具包 `CongruenceVarianceCircleKit` 有 `ramanujanSum_coprime_eq_moebius`、`ramanujanSum_eq_moebius_mul_totient_div`、`ramanujanSum_norm_div_totient_le`，可直接抄进提交文件）。
- (ii) **误差项**：`Σ_{q} Σ_{a_q}` 的误差需要按 `M` 分层（`|M|` 小/中/大），配合 `min(弧长, 1/|M|)` 核与 `Λ r` 的 Type-I 均值——这就是 (1,1) 格点真正的工作量。

## 6. 判断（lead 的判断，非结论）

- 这道题**不是一两小时能收口**的：兄弟格点 B1B4/B2B4/B3B4/B4B4 的已合并证明分别是 423 KB / 423 KB / 530 KB / 126 KB Lean，本格点即便更简单，量级也在 10^4 行上下。
- 但归约部分（第 3 节）是干净、可编译、可复用的：本轮子代理的产出如果能把 `Jdeep = R n − W n` 与 `R n` 的显式形式写死，就是给后来者的直接跳板。
- 若本轮收不了口，按用户约定：把归约 + 缺口分析 + 失败报错汇总，提交 toolkit（`docs/attempts/`），并发 PR。
