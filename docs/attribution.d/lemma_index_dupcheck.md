# Attribution Shard: `lemma_index_dupcheck`

- **组件路径**：[`scripts/lemma_index.py`](../../scripts/lemma_index.py) 中的指纹（`fingerprints` 及 `_fp_*` 辅助函数、`Related` 里的 `FP_RARE`/`FP_SHARE`/`FP_FULL_SIZE` 加分）、PR 查重（`duplicate_check`、`changed_theorems`、`changed_toolkit_files`、`confirmation_pairs`、`lean_confirmation_source`、`parse_confirmation`、`render_duplicate_markdown`）与 `dupcheck` 子命令；[`scripts/ci_pr_gate.py`](../../scripts/ci_pr_gate.py) 中 G4 的相关结果报告、G5 的 `_confirm_related_pairs` 与摘要卡片的相关结果表；[`docs/tooling/RELATED_DUPLICATE_CHECK.md`](../tooling/RELATED_DUPLICATE_CHECK.md)；[`tests/test_lemma_index.py`](../../tests/test_lemma_index.py) 的 `FingerprintTests`、`DuplicateCheckTests` 与 [`tests/test_ci_pr_gate.py`](../../tests/test_ci_pr_gate.py) 的 `RelatedResultsGateTest`
- **性质与许可**：`@JasperHuwww` 独立原创的标准库 Python 实现，Apache-2.0 许可；扩展本仓已合入的 `lemma_index.py related`（#197）与 `ci_pr_gate.py`（G4/G5 由 @YiMing-N8S 编写），复用其声明解析与 G5 的构建目录。
- **动机与数据**：#294（已合入）重述了主线的 `missing_zero_class_fourier_peak_nat` 与 `dyadicQuadDiag_card`，文本查重与 `related` 均未标出；#291、#296、#299 也在评审中被指出重述主线结果。校准用这些 PR 的首个提交和 #179、#180、#182 作正例，#178、#184、#185 作反例。
- **方法**：加权 Jaccard 与逆文档频率是信息检索的标准做法；把名称抽象掉的结论指纹、按稀有度与长度计分的加分方式，以及用 `type_of%` 加若干廉价策略做 Lean 确认，为本工具的设计。
- **模型与工具声明**：代码、测试与文档由 Claude Opus 5.5（Claude Code）在 `@JasperHuwww` 指导下生成；校准数字在主线 fe0e5ac 与 5489cb9 上测得，Lean 确认在本地沙箱（无网络）中按 CI 的 Lean 4.36.0 与 Mathlib 版本运行。
