# Landau's problems through ratios of L-functions (`gou-wang-xu-2026-landau-ratios`)

## 1. 元信息与适用定位

- **规范 ID**：`gou-wang-xu-2026-landau-ratios`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Haozhe Gou, Victor Y. Wang, Max Wenqiang Xu，`arXiv:2611.18825v1`（2026-11-13）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（条件推导清晰，但依赖极强未证 Ratios Conjecture，且存在两处已实测的 Lean 4 / Mathlib 字面形式化陷阱）
- **核心假设**：Dirichlet GRH + Ratios Conjecture（`grh`, `conditional-other`）
- **关联障碍**：`B09-grh-pointwise-single-log-gap`、`B11-beyond-grh-zero-conjectures`

## 2. 核心问题与一页导读

本文展示若同时假设 GRH 与 $L$-函数的 2/2 比值猜想（`RC_D` 对本原 Dirichlet $L$-函数、`RC_Z` 对 $\zeta(s)$），则可导出朗道问题与逐偶数强哥德巴赫猜想的带幂次省项渐近公式。对协作平台而言，其核心价值在于给出一条清晰的条件性归约接口，但直接照搬原公式写入 Lean 4 冻结命题时必须显式规避极点正则化与空导子集两处陷阱。

## 3. 可复用定理与引理清单

- **Theorem 1.1（条件性逐点哥德巴赫）**：在 GRH + 含合数导子的 `RC_D(omega_D)` 下，导出 $\sum_{p+q=N}\log p\log q = N\mathfrak{S}(N) + O(N^{1/2}\log N + N^{1-\omega_D+\varepsilon})$。
- **Theorem 1.2（条件性固定偏移素数对）**：在 RH + `RC_Z(omega_Z)` 下导出固定偏移 $h$ 的素数对渐近。
- **Proposition 2.1（本原导子投影恒等式）**：按 $q \mid N$ 的本原特征导子分解素数卷积，需注意仅在 $\varphi^*(q) > 0$（即 $q \not\equiv 2 \pmod 4$）时非空。

## 4. 核心证明思路与形式化切入点

1. 利用 Mellin / 显式公式把素数对卷积写成 $L'/L$ 与 $L$ 的比值积分；
2. 用 `RC_D` 替换比值平均后，主项合并出奇异级数 $\mathfrak{S}(N)$，余项给出幂次省项；
3. 在 Lean 4 中若形式化该归约，必须：（a）对 $a+b=1$ 处显式写出已消去极点的正则化主项或限制 $\operatorname{Re}(a+b) \ne 1$；（b）在涉及单模本原特征平均时显式限定 `q % 4 ≠ 2`（保证 `prim(q) ≠ ∅`）。

## 5. 已知勘误、边界局限与排雷警示

- **陷阱 1（Mathlib `riemannZeta 1` 垃圾值）**：在 $\operatorname{Re}(a) = \operatorname{Re}(b) = 1/2$ 对角线处 $a + b = 1$ 撞上 $\zeta_q(1)$ 极点；论文通过解析延拓使留数相互抵消，但在 Mathlib 中 `riemannZeta 1` 取有限负值，字面照写主项会让等式在 $a+b=1$ 处直接失真。
- **陷阱 2（$q \equiv 2 \pmod 4$ 前提真空）**：对任何 $q \equiv 2 \pmod 4$（$q = 2, 6, 10, \dots$），模 $q$ 不存在任何本原 Dirichlet 特征（$\varphi^*(q) = 0$）。在 `goldbach-proofs` Issue `#7379` 中已独立证实，若假设写为 `∀ q > 1` 的本原特征和而不排除 $q \equiv 2 \pmod 4$，前提在 $q=2$ 处空真，结论退化为无条件强哥德巴赫猜想。
- **屏障定位**：Ratios Conjecture 本身强于单凭零点位置（GRH）可推导的范围，属于 `B11-beyond-grh-zero-conjectures` 范畴。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-06` · `Visio-Vanitas` + Antigravity（arXiv API `2611.18825v1` 元数据核对 + `goldbach-proofs` Issue `#7379` 与提交 `180f134f` / `d6beca99` 交叉复核）
- **核查要点**：
  1. 确认 `q = 2, 6, 10` 时 $\varphi^*(q) = \sum_{d \mid q} \mu(q/d)\varphi(d) = 0$：对 $q = 2m$（$m$ 奇），$d$ 与 $2d$ 成对出现且 $\varphi(2d) = \varphi(d)$、$\mu(2m/(2d)) = -\mu(2m/d)$，故逐对精确抵消为 `0`；
  2. 确认 Mathlib 中 `riemannZeta 1` 为有限常量，照字面公式在 $a+b=1$ 处无法触发解析留数抵消；
  3. 8 项必检结论：`quantifiers_uniformity=CAVEAT`、`log_and_boundary_terms=CAVEAT`、`sign_and_parity=PASS`、`effectiveness_clarity=CAVEAT`、`circularity_hidden_assumptions=PASS`、`scaling_edge_cases=CAVEAT`、`citation_and_errata=CAVEAT`、`empirical_or_formal_check=PASS`。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id gou-wang-xu-2026-landau-ratios
```
- arXiv 摘要页：`https://arxiv.org/abs/2611.18825`
