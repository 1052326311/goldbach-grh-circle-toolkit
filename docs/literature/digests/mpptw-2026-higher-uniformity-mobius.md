# Higher order uniformity of the primes and cancellation of the Möbius function in shorter intervals (`mpptw-2026-higher-uniformity-mobius`)

## 1. 元信息与适用定位

- **规范 ID**：`mpptw-2026-higher-uniformity-mobius`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Kaisa Matomäki, Mayank Pandey, Javier Pliego, Joni Teräväinen, Mengdi Wang，`arXiv:2610.09567v1`（2026-10-07）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（2026.10 无条件短区间高阶一致性前沿预印本；未评审 v1，常数非显式）
- **核心假设**：无条件（`unconditional`）
- **关联障碍**：`B12-green-tao-and-moments`

## 2. 核心问题与一页导读

本文推进无条件短区间内素数的高阶（Gowers / 幂零序列）一致性与莫比乌斯函数抵消，特别是对逐个起点 $x$、长度 $x^{3/5+\varepsilon} \le y \le x^{1-\varepsilon}$ 给出任意对数幂次省项（Corollary 1.3），大幅强于此前 $x^{3/5+\varepsilon}$ 处的 $(\log x)^{1/3-\varepsilon}$ 省项。

## 3. 可复用定理与引理清单

- **Corollary 1.3**：无条件地在 $x^{3/5+\varepsilon} \le y \le x^{1-\varepsilon}$ 上给出任意起点、全频率的一致任意对数省项 $O_A(y / (\log x)^A)$。
- **高阶一致性引擎**：为短区间内的双线性 Type-II 分解与幂零序列相关性提供无条件基线。

## 4. 核心证明思路与形式化切入点

1. 结合短区间零点密度估计、Type-I/II 分解与幂零轨道双线性方法；
2. 对照组定位：用于区分无条件逐起点短区间阈值（$x^{3/5+\varepsilon}$）与 GRH 下短区间阈值（$\sqrt{x}\exp(A\sqrt{\log x}/\log\log x)$）及 Matomäki–Radziwiłł–Tao 起点平均结果。

## 5. 已知勘误、边界局限与排雷警示

- **比较口径警示**：本文为**无条件、逐起点**结果；不要与“起点平均”（MRT，允许 $y \ge x^\varepsilon$）或 GRH 条件结果混为一谈。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-06` · `Visio-Vanitas` + Antigravity（arXiv API `2610.09567v1` 核实 + 短区间指数演变链校对）
- **核查要点**：核对无条件逐起点演进链 Zhan (1991, $2/3 \to 5/8$) $\to$ Matomäki–Teräväinen ($3/5$, 省 $(\log x)^{1/3-\varepsilon}$) $\to$ MPPTW (2026.10, $3/5$, 任意对数省项) $\to$ Pliego–Wang (2026.10, $0.58$, 省 $(\log x)^{1/3-\varepsilon}$)。
- **8 项必检结论**：`quantifiers_uniformity=PASS`、`log_and_boundary_terms=PASS`、`sign_and_parity=PASS`、`effectiveness_clarity=CAVEAT`、`circularity_hidden_assumptions=PASS`、`scaling_edge_cases=PASS`、`citation_and_errata=CAVEAT`、`empirical_or_formal_check=CAVEAT`。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id mpptw-2026-higher-uniformity-mobius
```
- arXiv 摘要页：`https://arxiv.org/abs/2610.09567`
