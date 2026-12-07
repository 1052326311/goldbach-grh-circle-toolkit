# BesselJLargeArgumentKit

[Lean 模块](../../lean/GoldbachCircleToolkit/BesselJLargeArgumentKit.lean) · [示例](../../lean/Examples/BesselJLargeArgumentKitDemo.lean) · [许可证](../../LICENSE)

本模块为独立形式化，复用本库已有的 Bessel 方程。将 `J_{it}(x)` 乘以 `√x` 得到函数 `u`，其满足 `u'' + q u = 0`，其中 `q(x) = 1 + (1/4 + t²)/x²`。能量 `|u'|² + q|u|²` 的导数为 `q'|u|² ≤ 0`。这给出每个固定实数 `t` 对应的估计 `|J_{it}(x)| ≤ C(t)/√x`，对所有 `x ≥ 1` 成立。

生成工具为 Codex，模型为 GPT-6.2-Sol。人工复核有待上游审阅。
