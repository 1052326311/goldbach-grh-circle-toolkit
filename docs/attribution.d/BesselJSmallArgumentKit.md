# BesselJSmallArgumentKit

[Lean 模块](../../lean/GoldbachCircleToolkit/BesselJSmallArgumentKit.lean) · [示例](../../lean/Examples/BesselJSmallArgumentKitDemo.lean) · [许可证](../../LICENSE)

本模块为独立形式化，复用 Mathlib 的 `Complex.besselJ`、正则化超几何级数和解析函数 Taylor 估计。级数见 [NIST DLMF 10.2.2](https://dlmf.nist.gov/10.2.E2)。

对每个固定复阶 `ν`，提出主值幂 `(z/2)^ν` 后，剩余因子在整个复平面解析。取级数前 `N` 项，剩余误差在零点为 `O(z^(2*N))`。在正实轴上恢复主值幂后，误差范数有界于 `(x/2)^Re(ν) * x^(2*N)` 的常数倍。Gamma 倒数沿用 Mathlib 正则化约定。余项常数允许依赖于阶数和截断项数。

生成工具为 Codex，模型为 GPT-6.2-Sol。人工复核有待上游审阅。
