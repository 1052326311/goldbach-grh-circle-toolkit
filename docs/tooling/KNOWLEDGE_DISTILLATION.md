# 知识二次蒸馏、四层分类与上游高频引理挖掘工具 (`distill_knowledge.py`)

本工具面向 `goldbach-proofs-resources/goldbach-grh-circle-toolkit` 提供三项**纯确定性、零大模型推理**的知识治理与扫库能力：

1. **四层架构 × 六大领域分类引导（`L0–L3 × 6 Domains`）**：
   - 将仓库全部形式化模块划分为 `L0_HYGIENE_GUARD`（退化值与守卫）、`L1_GENERAL_MATHLIB`（**零哥猜耦合、全 Lean 4 社区通用的分析/谱论/凸优化/组合引理**）、`L2_NUMBER_THEORY_CIRCLE_SIEVE`（解析数论、圆法与筛法）与 `L3_CONDITIONAL_GRH_FRONTIER`（GRH 条件显式界）；
   - 自动结合真实上游引用数、模块入度、无界全称量化占比与退化值卫生分，给出 `0–100` 综合价值分与一句话调用指引，生成总表 [`TOOLKIT_TAXONOMY_AND_DISTILLATION.md`](../TOOLKIT_TAXONOMY_AND_DISTILLATION.md) 与机器可读索引 [`knowledge_distillation_index.json`](../knowledge_distillation_index.json)。

2. **内部探索记录二次蒸馏与低信噪比淘汰（「去彩笔化」）**：
   - 自动扫描 `docs/attempts/*.md` 与 `research_handoff/reports/*.md` 及其配套子目录中的 `.lean` / `.py` 复现文件；
   - 按四项客观证据打分（无 `sorry` 形式化归约产物 `0–35`、定量常数赤字/壁垒测算 `0–30`、与任务编号及工具模块的明确关联 `0–20`、结构化结论紧密度与 `sorry` 惩罚 `0–15`），划分为 `GOLD`、`SILVER`、`BRONZE` 与 `ELIMINATE_LOW_SIGNAL`（低信噪比淘汰候选），提炼为单行可检索障碍卡。

3. **上游 `goldbach-proofs` 高频重复造轮子引理挖掘（`mine-upstream`）**：
   - 离线扫描上游 `Conjectures/**/*.lean` 全量文件，剔除冻结切题主定理、局部 `def` 耦合引理、有界常数玩具命题与空洞重言式；
   - 基于 `ci_pr_gate.alpha_canonical_type` 对约束变量做 $\alpha$-归一化聚类，自动排除已收录于本仓的定理，按跨文件独立重复手证次数排序输出最值得沉淀为新工具模块的高频纯 Mathlib 引理榜。

---

## 常用命令

```bash
# 生成四层分类导览总表与内部探索二次蒸馏索引
python scripts/distill_knowledge.py distill \
  --root . \
  --upstream /path/to/goldbach-proofs \
  --json-out docs/knowledge_distillation_index.json \
  --md-out docs/TOOLKIT_TAXONOMY_AND_DISTILLATION.md

# 离线挖掘上游跨 >= 5 个文件重复手证的纯 Mathlib 引理簇
python scripts/distill_knowledge.py mine-upstream \
  --root . \
  --upstream /path/to/goldbach-proofs \
  --min-files 5 \
  --top 25
```
