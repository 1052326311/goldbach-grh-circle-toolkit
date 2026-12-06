# Visio-Vanitas/neg-moments-grh: Critical-Endpoint Negative Moments of L-Functions, Mertens, APs & Exponential Sums (`visio-vanitas-2026-neg-moments-grh`)

## 1. 元信息与适用定位

- **规范 ID**：`visio-vanitas-2026-neg-moments-grh`
- **轨道 / 类型**：`frontier` / `lean4_toolkit`
- **作者与出处**：Visio-Vanitas，[`Visio-Vanitas/neg-moments-grh`](https://github.com/Visio-Vanitas/neg-moments-grh)（Apache-2.0，锁定提交 `57f15d8`，2026-12-06）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（Lean 4.36.0 49 文件 / 213 条核心定理零 `sorry` 审计通过，工具链与 `goldbach-proofs` 逐字节一致；属未评审预印本/代码库，10 个经典解析接口正通过 `goldbach.tech` `neg-moments` 分站逐步闭合）
- **核心假设**：无条件核心代数/组合层 + 条件性主定理（`unconditional`, `rh`, `grh`）
- **关联模块**：`ExplicitChebyshevMertensKit`、`GRH_EXPLICIT_BOUNDS`

## 2. 核心问题与一页导读

该仓库配套论文在 RH 与 Dirichlet GRH 下建立统一框架：（1）用二分停止树 + 短素数指数 Taylor 权 $|P_i|^2$ 闭合 $\zeta(s)$ 临界端点 $k=1/2$（$I_{-1/2}(\eta,T)\asymp_c \eta^{-1/4}$）与全导子 $k=1$ 尖锐负矩；（2）用无密度损失 Fejér–Schur 均方与收敛欧拉除子权消除合数模上的 $\log\log q$ 损失，推进 Mertens/Liouville 和（$\sqrt{x}\exp(C\sqrt{\log x}/\log\log x)$）、全模数 AP（$\sqrt{x}(\log x)^{5/4}$）、无中心 BDH 方差与一致指数和（$x^{3/4}(\log x)^{3/4}$）；（3）无条件证明仅凭逐块标量尾界无法以曲围道突破 $\sqrt{\log x}/\log\log x$ 天花板。

## 3. 可复用定理与引理清单

- **已零 `sorry` 机检的无条件 Lean 4 核心模块（49 文件 / 213 定理）**：
  - `MertensRH.EulerDivisorWeight`：无条件证明 $\sum_{l \mid q}\frac{\varphi^*(l)}{\varphi(q)}A_{q,l} < 10$（全合数模零 $\log\log q$ 损失）；
  - `MertensRH.SchurGramDensityFree` & `HybridFejerKernel`：显式阈值 $\log\log(qB) \ge 100$ 下的无密度损失 Schur / Fejér 行和与算子范数界（$\|G\| \le 2$）；
  - `MertensRH.ContourGeometry`：由 `EulerMaclaurinInputs` 推出圆盘 $|s-1|\le 3/4$ 上 $(s-1)\zeta(s)\ne 0$；
  - `MertensRH.DynamicBlocks`、`BlockDeficit`、`CurvedContourCeiling`：动态整数带宽、层饼配平与无条件曲围道标量尾界障碍；
  - `MertensRH.SingleLine`、`PerronAssembly`、`MainTheorems`、`APMainTheorems`、`APAllClasses`、`APTransition`：从显式类型化解析接口组装出全部 RH/GRH 主定理。
- **社区协同闭合进展**：`goldbach-proofs` PR `#8307` 开设的 `neg-moments` 分站已验收合入 `EulerMaclaurinZetaDisk`、`PrimitiveCharGramIdentity`、`ShortWindowStoppingAlgebra`、`EulerDivisorWeightSqAndR`、`BeurlingSelbergMajorant`、`BdhSmoothShortRegrouping` 等首批基础模块。

## 4. 核心证明思路与形式化切入点

1. **工具链 100% 兼容**：使用与 `goldbach-proofs` 相同的 `leanprover/lean4:v4.36.0` 与 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，Apache-2.0 协议允许直接作为上游工具库参考或按需接入；
2. **解析接口解耦范式**：将所有尚未在 Mathlib 现成提供的经典复分析输入（Guinand–Weil、Perron、Fejér Plancherel）封装为显式 `structure`，既保住零 `sorry` 与标准三公理，又便于拆成纯 Mathlib 社区题逐个闭合。

## 5. 已知勘误、边界局限与排雷警示

- **接口闭合状态**：在锁定提交 `57f15d8` 中，10 个经典解析接口仍作为显式假设传入主定理，尚未在该提交内直接连接社区已验纯 Mathlib 证明；切勿把带显式 `structure` 参数的定理误述为“全栈无接口闭合”。
- **条件假设清晰边界**：定理 1.1、1.3 依赖 RH，定理 1.2、1.5–1.7 依赖 Dirichlet GRH，仅定理 1.4 与代数/Schur/欧拉权核心为无条件结论。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-06` · `Visio-Vanitas` + Antigravity（本地 `lean/scripts/verify.sh` 审计 + 独立有理算术复验 `EulerDivisorWeight` 素数积）
- **核查要点**：
  1. 确认 `lean/MertensRH/` 共 49 个 `.lean` 文件、213 条导出定理在 `leanprover/lean4:v4.36.0` + Mathlib `fc4f59e5` 下 `errors: 0, warnings: 0`，`AxiomsAudit.lean` 公理清单严格为 `[propext, Classical.choice, Quot.sound]`；
  2. 独立数值验算欧拉除子权在 $p \le 997$ 的有限积为 $r=1$ 时 $<9.31$（全积 $<10$），$r=2$ 时 $<120$（全积 $<149$）；
  3. 8 项必检结论除 `citation_and_errata=CAVEAT`（未评审预印本/代码库）外其余 7 项均为 `PASS`。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id visio-vanitas-2026-neg-moments-grh
```
- 仓库与论文：`https://github.com/Visio-Vanitas/neg-moments-grh`（锁定提交 `57f15d8`）
- 配套社区分站：`https://www.goldbach.tech/problems/neg-moments/?lang=zh`
