# DICuspStationaryPhaseKit

[Lean 模块](../../lean/GoldbachCircleToolkit/DICuspStationaryPhaseKit.lean) · [示例](../../lean/Examples/DICuspStationaryPhaseKitDemo.lean) · [许可证](../../LICENSE)

Lean 证明使用 Mathlib 及本库已有的 cusp 有限和定义。文献背景见 Deshouillers 与 Iwaniec 的 [*Kloosterman sums and Fourier coefficients of cusp forms*](https://eudml.org/doc/142975) 第 2 节。

- 局部模数 `d ∣ P.modulusOne` 时，局部 admissibility 与 `δ * x = 1` 联合推出第二条行列式同余。由此将有限 cusp 和重写为按 admissibility 筛选的单位和。
- 对平方模数 `a * a`，限制条件通过模 `a` 的投影拉回，且要求该类的最小非负代表元在模 `a * a` 下可逆。线性化逆元相位后，非驻点的整条平移轨道相消，驻点轨道贡献为 `a` 乘基点的相位。驻点方程为 `n * r ^ 2 = m`，其中两频率均先约化到模 `a`。

DI 局部 Weil 界还需要核对具体 admissibility 条件的周期，并控制素数幂上的驻点数。

生成工具为 Codex，整合模型为 GPT‑6.2‑Sol。人工复核有待上游审阅。
