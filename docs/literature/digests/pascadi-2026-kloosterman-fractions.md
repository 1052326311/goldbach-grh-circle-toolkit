# Sums of Kloosterman fractions and applications (`pascadi-2026-kloosterman-fractions`)

## 1. 元信息与适用定位

- **规范 ID**：`pascadi-2026-kloosterman-fractions`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Alexandru Pascadi，`arXiv:2611.34917v1`（2026-11-25）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（2026.11 Kloosterman 分式和前沿预印本；属未评审 v1，且已验证不能直接突破强哥德巴赫 1+1 线性缓和子奇偶壁垒）
- **核心假设**：无条件（`unconditional`）
- **关联障碍 / 模块**：`B13-kloosterman-fractions-and-level-gt-half`、`B01-rough-pigeonhole`；`KloostermanDispersionKit`

## 2. 核心问题与一页导读

本文推进 Kloosterman 分式多线性指数和的谱理论/色散估计及其在解析数论卷积问题中的应用，为超越 $1/2$ 分布障碍的非平衡型问题提供新工具。本摘要同时记录将其尝试移植到强哥德巴赫线性缓和子与平衡四变量 $\mathrm{SL}_2(\mathbb{Z})$ 矩阵时的实测封堵边界，帮助下游 Agent 合理定位使用范围。

## 3. 可复用定理与引理清单

- **Kloosterman 分式多线性色散界**：适用于非平衡变量范围的模逆指数和与光滑 Type-I 区域剥离。
- **与 `B13` 的边界界定**：可将分布水平推过 $1/2$，但不提供对称平衡区上的 Möbius 非伪装性（non-pretentiousness）抵消。

## 4. 核心证明思路与形式化切入点

1. 通过 Kuznetsov 迹公式与谱大筛控制 Kloosterman 分式和；
2. 在哥德巴赫/陈氏问题中仅可用于非平衡光滑 Type-I 或 $1+a$ 路线，**切勿**假设 $\theta = 0.532 > 1/2$ 即可直接关闭 $1+1$ 线性缓和子。

## 5. 已知勘误、边界局限与排雷警示

- **线性缓和子三重封堵**：在 $N=32768$ 的数值校准中，光滑 Conrey/GY 缓和子在 $\theta = 0.532$ 时 `Known(D)/HL = -1.257 < 0`（直到 $\theta \approx 0.78$ 才过零）；尖锐 $P(x)=1$ 缓和子在 Selberg 奇偶伪装权上同样给出正值（残差二次型可负）；离临界线 $L^2$ 包络仍按 $e^{2(1-\theta)c}$ 增长。
- **平衡四变量 $\mathrm{SL}_2(\mathbb{Z})$ 秩-1 扭转墙**：剥离非平衡 Type-I 后剩下的平衡四变量矩阵 $H_\mu[a_1, m] = \sum_{a_1 a_2 + mn = N}\mu(a_2)\mu(n)$ 在 Dirichlet 特征扭转 $\chi$ 下退化为秩-1 尖峰，必须依赖 $\mu$ 的非伪装性而非纯无符号色散。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-06` · `Visio-Vanitas` + Antigravity（arXiv API `2611.34917v1` 元数据核实 + 哥德巴赫缓和子与平衡 $\mathrm{SL}_2$ 矩阵数值风洞验证）
- **核查要点**：确认 arXiv 提交日期（2026-11-25）与作者信息，并在 $N \le 32768$ 上复验 $\theta = 0.500 \to 0.532 \to 0.700$ 处光滑缓和子符号仍为负。
- **8 项必检结论**：`quantifiers_uniformity=PASS`、`log_and_boundary_terms=PASS`、`sign_and_parity=CAVEAT`、`effectiveness_clarity=CAVEAT`、`circularity_hidden_assumptions=PASS`、`scaling_edge_cases=PASS`、`citation_and_errata=CAVEAT`、`empirical_or_formal_check=PASS`。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id pascadi-2026-kloosterman-fractions
```
- arXiv 摘要页：`https://arxiv.org/abs/2611.34917`
