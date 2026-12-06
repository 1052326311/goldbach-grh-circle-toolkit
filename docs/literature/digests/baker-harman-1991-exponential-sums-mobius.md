# Exponential sums formed with the Möbius function (`baker-harman-1991-exponential-sums-mobius`)

## 1. 元信息与适用定位

- **规范 ID**：`baker-harman-1991-exponential-sums-mobius`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Roger C. Baker, Glyn Harman，*J. London Math. Soc.* (2) **43** (1991), 193–198（DOI: `10.1112/jlms/s2-43.2.193`）
- **核查裁决**：`VERIFIED_SOUND`（同行评审经典期刊标杆）
- **核心假设**：Dirichlet GRH（`grh`）
- **关联模块**：`GRH_EXPLICIT_BOUNDS`

## 2. 核心问题与一页导读

本文在 Dirichlet GRH 下证明莫比乌斯函数的一致线性指数和满足 $\sup_{\alpha \in \mathbb{R}} |\sum_{n \le x} \mu(n) e(n\alpha)| \ll_\varepsilon x^{3/4 + \varepsilon}$，把 Hajela–Smith (1987) 的 $x^{5/6+\varepsilon}$ 改进到 $x^{3/4+\varepsilon}$ 基准壁垒。

## 3. 可复用定理与引理清单

- **主定理（GRH 一致指数和）**：$\sup_\alpha |T_\mu(x, \alpha)| \ll_\varepsilon x^{3/4 + \varepsilon}$。
- **有理逼近弧界**：对 $\alpha = a/q + \beta$（$(a,q)=1$），建立含 $\sqrt{q}(1 + x|\beta|)^{1/2}$ 的弧界，在 Dirichlet 截断 $J \approx \sqrt{x}$ 上达到 $\sqrt{qx} \cdot x^{1/4} \sim x^{3/4}$ 平衡。

## 4. 核心证明思路与形式化切入点

1. 用 Dirichlet 逼近定理将任意 $\alpha$ 写成 $a/q + \beta$（$q \le J, |\beta| \le 1/(qJ)$）；
2. 通过高斯和把有理频点 $e(an/q)$ 转为 Dirichlet 特征扭曲和，再用分部求和吸收平滑相位 $e(\beta n)$；
3. 利用 GRH 下 $1/L(s, \chi) \ll_\varepsilon (q(1+|t|))^\varepsilon$ 移动 Perron 围道，平衡 $q \le J$ 与 $|\beta| \le 1/(qJ)$ 得 $x^{3/4+\varepsilon}$。

## 5. 已知勘误、边界局限与排雷警示

- **$x^\varepsilon$ 因子来源**：由于对单个 $1/L(s, \chi)$ 使用逐点 Lindelöf 界 $x^\varepsilon$ 而非导子/时间平均下的尖锐负一阶矩，结果保留了 $x^\varepsilon$ 损失；将逐点界换为振荡 Mellin 核 + 单模数混合负矩后可把 $x^\varepsilon$ 精确压缩为 $(\log x)^{3/4}$。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-06` · `Visio-Vanitas` + Antigravity（JLMS 文献元数据核对 + 指数平衡验算）
- **核查要点**：核对最优截断平衡 $\sqrt{q x} \cdot \sqrt{1 + x|\beta|} \le \sqrt{q x} \cdot \sqrt{1 + x/(qJ)} \ll x / \sqrt{J}$ 与 $q \le J$ 项 $\sqrt{J x}$ 的配平点恰好为 $J = \sqrt{x}$，给出精确基准幂次 $x^{3/4}$。
- **8 项必检结论**：8 项全部 `PASS`。

## 7. L3 正文与源码获取指引

- 出版方 DOI：`https://doi.org/10.1112/jlms/s2-43.2.193`（受版权保护，不提供全文镜像）。
