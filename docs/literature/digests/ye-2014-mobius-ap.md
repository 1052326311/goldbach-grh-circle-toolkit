# Bounding sums of the Möbius function over arithmetic progressions (`ye-2014-mobius-ap`)

## 1. 元信息与适用定位

- **规范 ID**：`ye-2014-mobius-ap`
- **轨道 / 类型**：`classic` / `preprint`
- **作者与出处**：Lynnelle Ye，`arXiv:1406.7326v1`（2014-06-27）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（GRH 下任意模数 AP 莫比乌斯和的经典基准预印本；属未评审预印本，常数非显式）
- **核心假设**：Dirichlet GRH（`grh`）
- **关联模块**：`GRH_EXPLICIT_BOUNDS`

## 2. 核心问题与一页导读

将 Soundararajan (2009) 与 Balazard–De Roton (2008) 的 RH Mertens 方法推广到任意模数 $q$ 与任意剩余类 $a \bmod q$ 的莫比乌斯部分和 $S_\mu(x; q, a)$，去除了 Halupczok–Suger (2013) 的模数上限限制。

## 3. 可复用定理与引理清单

- **Theorem 1.1**：在 Dirichlet GRH 下，令 $h = (a, q)$、$z = x/h$，对充分大的 $z$ 有 $|S_\mu(x; q, a)| \ll_\varepsilon \sqrt{z}\exp((\log z)^{1/2}(\log\log z)^{3+\varepsilon})$。
- **非互素归约**：把 $h = (a, q) > 1$ 通过莫比乌斯乘性归约到互素模 $q/h$（附额外因子约束 $(m, h) = 1$）。

## 4. 核心证明思路与形式化切入点

1. 用特征正交把 $S_\mu(x; q, a)$ 写成 $\varphi(q)^{-1}\sum_{\psi \bmod q}\overline{\psi}(a) M_\mu(x; \psi)$；
2. 把非本原特征归约到诱导本原特征并处理缺失的 Euler 因子；
3. 对每个 $L(s, \chi)^{-1}$ 应用 GRH 大值频域估计。

## 5. 已知勘误、边界局限与排雷警示

- **大模数收益缺失**：对 $q \ge x^\delta$ 未能利用单模数本原族的无密度损失混合负矩，因此误差停留在次指数 $\exp((\log z)^{1/2}(\log\log z)^{3+\varepsilon})$ 而非多项式对数 $\sqrt{x}(\log x)^{5/4}$。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-06` · `Visio-Vanitas` + Antigravity（arXiv API `1406.7326v1` 校验 + 与 Halupczok–Suger 2013 及 `neg-moments-grh` 定理 1.5 对比）
- **核查要点**：确认 Theorem 1.1 的标度变量 $z = x/(a,q)$ 与次指数形式 $(\log z)^{1/2}(\log\log z)^{3+\varepsilon}$，以及当 $q > \sqrt{x}$ 时由平凡计数 $1 + x/q$ 接管的衔接边界。
- **8 项必检结论**：`quantifiers_uniformity=PASS`、`log_and_boundary_terms=PASS`、`sign_and_parity=PASS`、`effectiveness_clarity=CAVEAT`、`circularity_hidden_assumptions=PASS`、`scaling_edge_cases=PASS`、`citation_and_errata=CAVEAT`、`empirical_or_formal_check=PASS`。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id ye-2014-mobius-ap
```
- arXiv 摘要页：`https://arxiv.org/abs/1406.7326`
