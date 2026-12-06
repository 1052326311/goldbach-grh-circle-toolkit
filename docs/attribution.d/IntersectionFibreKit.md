# IntersectionFibreKit

**性质**：本 PR 独立编写的纯 Mathlib Lean 4.36.0 模块（不复制任何第三方源码、不改编上游代码），按 Apache-2.0 发布（见 [LICENSE](../../LICENSE)）。
**校验状态**：锁定 Mathlib（`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）下编译通过，`exit 0`；本模块与示例共 11 条声明（含辅助声明）的纯内核公理足迹均为 `[propext, Classical.choice, Quot.sound]`。

[模块](../../lean/GoldbachCircleToolkit/IntersectionFibreKit.lean) · [示例](../../lean/Examples/IntersectionFibreKitDemo.lean) · [目录条目](../catalog.d/IntersectionFibreKit.json) · [许可证](../../LICENSE)

## 一、内容

对有限集 `s`、子集 `A ⊆ s` 与 `t ≤ k`，层 `s.powersetCard k` 中满足 `#(A ∩ B) = t` 的 `B` 的个数为

  `C(#A, t) * C(#s - #A, k - t)`。

按源码声明顺序：

1. `card_filter_powersetCard_inter_eq`：主定理。证明用显式双射
   `B ↦ (A ∩ B, B \ A)`，逆映射 `(S, C) ↦ S ∪ C`，把过滤后的层等同于
   `A.powersetCard t ×ˢ (s \ A).powersetCard (k - t)`；两边取基数即得。
2. `card_filter_powersetCard_inter_eq_univ`：全空间形式。`α` 有限、`A : Finset α` 时，
   全宇宙 `k` 元子集中与 `A` 恰交 `t` 点的个数为
   `C(#A, t) * C(Fintype.card α - #A, k - t)`。

**用途**：把"固定交集大小的子集计数"从 `S ⊆ B` 的超集计数推进到 `#(A ∩ B) = t`
的精确纤维；可用于层内平均值、交集分布与随机子集模型的逐项比较。

## 二、Mathlib 已有引理清单（先利用，不重复发明）

| 引理 | 用途 |
| :--- | :--- |
| `Finset.card_filter_powersetCard_subset` | 超集计数 `#((s.powersetCard k).filter (S ⊆ ·)) = C(#s − #S, k − #S)`；与本模块的精确交集计数不同 |
| `Finset.card_powersetCard` | `#(s.powersetCard n) = C(#s, n)` |
| `Finset.card_sdiff` | `#(t \ s) = #t − #(s ∩ t)` |
| `Finset.inter_eq_left` | `s ∩ t = s ↔ s ⊆ t`（用于把 `#(s \ A)` 化为 `#s − #A`） |
| `Finset.card_product` | `#(s ×ˢ t) = #s * #t` |
| `Finset.card_bij` | 用显式双射证明基数相等 |
| `Finset.card_union_of_disjoint` | `#(S ∪ C) = #S + #C`（`S`、`C` 不交） |
| `Finset.mem_powersetCard`、`Finset.mem_product`、`Finset.mem_sdiff`、`Finset.disjoint_left`、`Finset.sdiff_subset` | 成员与不交性拆解 |

**Mathlib 中没有的（本 Kit 的增量）**：精确交集纤维计数
`#((s.powersetCard k).filter (fun B => #(A ∩ B) = t))` 的闭式。Mathlib 只有
`S ⊆ B` 的超集计数；两者是不同的计数事件（超集计数固定包含关系，本模块固定交集大小）。

## 三、复用与去重

在干净 `main`（`6648f26b77440b288c39fcfc1733196f695a556d`）上：

- `python scripts/lemma_index.py build . --out main-index.json.gz` → `indexed 234 modules ..., 3085 public ... theorems ... at 6648f26b...`；
- `python scripts/lemma_index.py related main-index.json.gz --file lean/GoldbachCircleToolkit/IntersectionFibreKit.lean` → 两条草稿声明的最高分分别为 **0.61 / 0.49**，命中
  `GoldbachCircleToolkit.BinomialDescFactorialRatio.card_filter_powersetCard_mul_pow_le`
  （超集计数的乘法不等式）。共享记号仅为 `powersetCard`、`filter`、`choose`、`card`，
  陈述不同：该引理计数 `s ⊆ u` 并给出乘积上界，本模块计数 `#(A ∩ B) = t` 并给出精确等式。
- 降低门槛到 `--min-score 0` 后，其余命中为 `FiniteQuadraticFibersKit` 的平方纤维计数、
  `DirichletCharacterCountingKit` 的奇偶特征计数等，均为不同的计数对象；**未发现同陈述重复**。

## 四、生成与复核声明

```
生成模型: DeepSeek V4.1 Flash Free
Harness: OhMyOpenCode
```

- **人工复核范围**（提交方执行）：逐条核对 2 条定理的陈述与证明脚本；核对 `main` 上的去重检索（`lemma_index.py related`）；核对模块与示例的编译退出码、严格 LF、公理审计输出。**证明正文的逐行数学复核留给代码评审。**
- 示例文件 `lean/Examples/IntersectionFibreKitDemo.lean` 端到端调用主定理与全空间形式：
  `{0,…,5}` 的 4 元子集中与 `{0,1,2}` 恰交 2 点的有 `C(3,2) * C(3,2) = 9` 个。

## 五、边界声明

- 本模块只给出**有限组合计数恒等式**，不声称解决任何开放问题，也不涉及任何公开任务题面、评分或未验收内容。
- 主定理要求 `A ⊆ s` 与 `t ≤ k`；去掉任一前提命题不成立（前者会让 `#A` 计入 `s` 外的点，后者会让右侧多算）。全空间形式自动满足 `A ⊆ univ`。
- 本模块不引用任何文献结论，不使用任何外部公理；常量只来自 Mathlib。
