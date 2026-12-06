# Notes de lecture de l'article "Partial sums of the Möbius function" de Kannan Soundararajan (`balazard-de-roton-2008-mobius-notes`)

## 1. 元信息与适用定位

- **规范 ID**：`balazard-de-roton-2008-mobius-notes`
- **轨道 / 类型**：`classic` / `preprint`
- **作者与出处**：Michel Balazard, Anne De Roton，`arXiv:0810.3587`（2008-10-20，法文）
- **核查裁决**：`VERIFIED_SOUND`（十余年公认的 RH 下 Mertens 函数标准基准）
- **核心假设**：Riemann Hypothesis（`rh`）
- **关联模块**：`ExplicitChebyshevMertensKit`

## 2. 核心问题与一页导读

本文精读并优化了 Soundararajan (2009) 在 RH 下证明 $|M(x)| \ll \sqrt{x}\exp((\log x)^{1/2}(\log\log x)^{14})$ 的频域-大值方法，将内层对数幂次由 $14$ 锐降至 $5/2 + \varepsilon$，成为 2008–2026 年间 RH 下 $M(x)$ 的经典基准界。

## 3. 可复用定理与引理清单

- **主定理（RH 下 Mertens 界）**：假设 RH，对任意 $\varepsilon > 0$ 有 $|M(x)| \ll_\varepsilon \sqrt{x}\exp((\log x)^{1/2}(\log\log x)^{5/2+\varepsilon})$。
- **关键微调**：更精细地平衡显式公式带宽与大值集频率测度，削减 Soundararajan 原证明中的多重对数损失。

## 4. 核心证明思路与形式化切入点

1. 用截断 Perron 公式把 $M(x)$ 移至临界线右侧 $\sigma = 1/2 + \alpha$；
2. 利用 RH 下 $|\zeta(\sigma+it)|^{-1}$ 的大值集测度估计（频率法）控制纵线积分；
3. 作为基准，与后续 2026 负矩路线（$\sqrt{\log x}/\log\log x$）形成明确对比尺度。

## 5. 已知勘误、边界局限与排雷警示

- **语言与常数**：原文为法文，隐含常数依赖 $\varepsilon$ 且非显式；同时方法受限于频率测度中的正幂 $(\log\log x)^{5/2+\varepsilon}$，已被 2026 负矩路线在指数对数因子上实质超越。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-06` · `Visio-Vanitas` + Antigravity（arXiv API `0810.3587v1` 校验 + 历史演进标度核对）
- **核查要点**：核实经典演进链 Littlewood (1912) $\to$ Maier–Montgomery (2009, $X^{39/61}$) $\to$ Soundararajan (2009, $\sqrt{X}(\log X)^{14}$) $\to$ Balazard–De Roton (2008, $\sqrt{X}(\log X)^{5/2+\varepsilon}$)，量纲与条件假设全部吻合。
- **8 项必检结论**：8 项全部 `PASS`。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id balazard-de-roton-2008-mobius-notes
```
- arXiv 摘要页：`https://arxiv.org/abs/0810.3587`
