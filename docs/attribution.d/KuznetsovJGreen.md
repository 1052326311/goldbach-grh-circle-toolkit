# KuznetsovJGreen

[Lean 模块](../../lean/GoldbachCircleToolkit/KuznetsovJGreen.lean) · [示例](../../lean/Examples/KuznetsovJGreenDemo.lean) · [许可证](../../LICENSE)

本模块形式化正轴 Bessel 微分算子在 Maass `J` 变换中的 Green 转移。边界值为零时，算子转移给出精确特征值 `-4 r²`，并可迭代得到任意阶的显式谱参数衰减。定量界调用 `KuznetsovJDecayKit` 的已验证紧窗口估计。

分析恒等式使用 Mathlib 的复阶 Bessel 方程、分部积分、支撑与光滑性引理。对于支撑严格位于正窗口内部的光滑测试函数，窗口变换等于 [Deshouillers–Iwaniec (1.22)](https://eudml.org/doc/142975) 的正轴变换，显式谱衰减适用于 `|r| ≥ 1`。

生成工具为 Codex，模型为 GPT-6.2-Sol。人工复核有待上游审阅。
