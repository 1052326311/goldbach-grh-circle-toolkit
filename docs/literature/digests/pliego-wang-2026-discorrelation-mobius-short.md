# Discorrelation of the Möbius function with linear phases in short intervals (`pliego-wang-2026-discorrelation-mobius-short`)

## 1. 元信息与适用定位

- **规范 ID**：`pliego-wang-2026-discorrelation-mobius-short`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Javier Pliego, Mengdi Wang，`arXiv:2610.11487v2`（2026-10-08，v2 更新 2026-10-22）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（刷新无条件逐起点短区间莫比乌斯线性相位抵消长度纪录至 $x^{0.58+\varepsilon}$；未评审 v2）
- **核心假设**：无条件（`unconditional`）
- **关联障碍**：`B12-green-tao-and-moments`

## 2. 核心问题与一页导读

本文在无条件设定下突破短区间莫比乌斯线性相位指数和的 $x^{3/5+\varepsilon}$ 长度壁垒，对任意起点 $x$ 与长度 $y \ge x^{0.58+\varepsilon}$ 证得全频率一致非平凡省项 $(\log x)^{1/3-\varepsilon}$。

## 3. 可复用定理与引理清单

- **Theorem 1.1**：无条件下对 $y \ge x^{0.58+\varepsilon}$ 有 $\sup_{\alpha\in\mathbb{R}} |\sum_{x < n \le x+y} \mu(n) e(n\alpha)| \ll_\varepsilon y / (\log x)^{1/3-\varepsilon}$。

## 4. 核心证明思路与形式化切入点

1. 结合改进的短区间零点密度/大值估计与双线性分解，将传统 $3/5 = 0.60$ 阈值进一步推进至 $0.58$；
2. 与 `mpptw-2026-higher-uniformity-mobius` 互补：后者在 $0.60$ 以上给任意对数省项，本文在 $[0.58, 0.60]$ 区间给出首个无条件逐起点非平凡抵消。

## 5. 已知勘误、边界局限与排雷警示

- **版本追踪**：arXiv 已更新至 `v2`（2026-10-22），引用具体常数/引理编号时须锚定 `v2`。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-06` · `Visio-Vanitas` + Antigravity（arXiv API `2610.11487v2` 核实 + 短区间长度-省项权衡对比）
- **核查要点**：核实 `v1`（2026-10-08）与 `v2`（2026-10-22）时间线、长度指数 $0.58 < 3/5$ 与省项指数 $1/3-\varepsilon$ 的准确对应。
- **8 项必检结论**：`quantifiers_uniformity=PASS`、`log_and_boundary_terms=PASS`、`sign_and_parity=PASS`、`effectiveness_clarity=CAVEAT`、`circularity_hidden_assumptions=PASS`、`scaling_edge_cases=PASS`、`citation_and_errata=CAVEAT`、`empirical_or_formal_check=CAVEAT`。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id pliego-wang-2026-discorrelation-mobius-short
```
- arXiv 摘要页：`https://arxiv.org/abs/2610.11487`
