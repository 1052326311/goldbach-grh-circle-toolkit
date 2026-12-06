# Small values of the Riemann zeta-function near the critical line (`bui-florea-heycock-2026-small-values-zeta`)

## 1. 元信息与适用定位

- **规范 ID**：`bui-florea-heycock-2026-small-values-zeta`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Hung M. Bui, Alexandra Florea, André Heycock，`arXiv:2610.27591v1`（2026-10-20）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（RH 下负矩大偏差核心前沿预印本；属未评审 v1，临界端点 $k=1/2$ 与非整数阶 Hankel 截断仍留有改进空间）
- **核心假设**：Riemann Hypothesis（`rh`）
- **关联障碍 / 模块**：`B09-grh-pointwise-single-log-gap`；`GRH_EXPLICIT_BOUNDS`

## 2. 核心问题与一页导读

本文在 RH 下研究临界线右侧偏移 $\eta$ 处 $\zeta(1/2+\eta+it)$ 的小值分布与负矩 $I_{-k}(\eta,T)$，引入大偏差分层与短指数多项式技巧，在 $0 < k < 1/2$ 处把负矩上界推进到固定 $\eta \log T$ 的猜想量级，并应用于广义莫比乌斯函数 $\mu_r(n)$ 的求和函数估计。

## 3. 可复用定理与引理清单

- **Theorem 1.1（$0 < k < 1/2$ 尖锐负矩上界）**：RH 下对固定 $\eta \log T$ 范围导出预期上界 $I_{-k}(\eta, T) \ll \eta^{-k^2}$。
- **Theorem 1.3 & 1.9**：分别处理 $k > 1/2$ 的超临界偏移尺度与几乎所有中心处的极短区间。
- **Section 7（大偏差分析）**：短素数和与剩余素数块分层截断技术，是后续临界端点二分停止树的直接技术先驱。

## 4. 核心证明思路与形式化切入点

1. 借助 RH 下的显式公式把 $-\log|\zeta(1/2+\eta+it)|$ 控制为短素数多项式加导子项；
2. 对大偏差事件按尺度切块并配以高阶矩 Markov 不等式；
3. 形式化时若追求临界端点 $k=1/2$ 或 Mertens 函数的 $\sqrt{\log x}/\log\log x$ 指数，需结合 `visio-vanitas-2026-neg-moments-grh` 的二分停止树保指数权 $|P_i|^2$ 与单位归一化 Guinand–Weil 核。

## 5. 已知勘误、边界局限与排雷警示

- **临界端点缺口（Theorem 1.2）**：在 $k = 1/2$ 处未在 $c/\log T \le \eta \le 1/4$ 上闭合精确同阶 $\eta^{-1/4}$。
- **Mertens 指数对数因子（Theorem 1.4 & 8.1）**：整数阶 $r$ 给出指数 $O_r((X/\log X)^{r/(r+1)})$（在 $r=1$ 时比 $\sqrt{X}/\log X$ 弱一个 $\sqrt{\log X}$ 因子），非整数阶在 Theorem 8.1 含额外 Taylor 误差。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-06` · `Visio-Vanitas` + Antigravity（arXiv API `2610.27591v1` 核实 + 与单线负矩/Mertens 指数对比）
- **核查要点**：核对 $r=1$ 时 $(X/\log X)^{1/2}$ 与 $X^{1/2}/\log X$ 之间相差精确因子 $(\log X)^{1/2}$，一般 $r>0$ 相差 $(\log X)^{1/(r+1)}$；核实 Theorem 1.1/1.2/1.3/1.4/8.1 定位与条件假设一致。
- **8 项必检结论**：`quantifiers_uniformity=PASS`、`log_and_boundary_terms=CAVEAT`、`sign_and_parity=PASS`、`effectiveness_clarity=CAVEAT`、`circularity_hidden_assumptions=PASS`、`scaling_edge_cases=CAVEAT`、`citation_and_errata=CAVEAT`、`empirical_or_formal_check=PASS`。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id bui-florea-heycock-2026-small-values-zeta
```
- arXiv 摘要页：`https://arxiv.org/abs/2610.27591`
