# KuznetsovJDecayKit

[Lean 模块](../../lean/GoldbachCircleToolkit/KuznetsovJDecayKit.lean) · [示例](../../lean/Examples/KuznetsovJDecayKitDemo.lean) · [许可证](../../LICENSE)

本模块为独立形式化，使用 Mathlib 的 Gamma 反射公式和正则化 Bessel 级数。双曲归一化沿用本库的 Maass `J` 变换定义，参见 [Deshouillers–Iwaniec (1.22)](https://eudml.org/doc/142975)。

通过逐项控制虚阶 Bessel 级数、计算 Gamma 模平方并处理两项 Bessel 差，在任意固定正紧区间上证明 Maass `J` 窗口变换随正实谱参数 `r ≥ 1` 至少按 `r^(-1/2)` 衰减。右端给出区间端点和测试函数积分的显式因子。

生成工具为 Codex，模型为 GPT-6.2-Sol。人工复核有待上游审阅。
