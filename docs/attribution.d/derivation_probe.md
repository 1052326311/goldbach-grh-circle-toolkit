# Attribution Shard: `derivation_probe`

- **组件路径**：[`scripts/derivation_probe.py`](../../scripts/derivation_probe.py)（`prepare` / `build` / `run` / `verify` 子命令）；[`docs/tooling/DERIVATION_PROBE.md`](../tooling/DERIVATION_PROBE.md)；[`tests/test_derivation_probe.py`](../../tests/test_derivation_probe.py)
- **性质与许可**：`@JasperHuwww` 独立原创的标准库 Python 实现，Apache-2.0 许可。复用本仓已合入的 `lemma_index.duplicate_check`（#313、#360）做概念排名，`decentralized_verifier.VerifierSandbox` 做离线沙箱，`lean_project` 解析 Lean 环境，`.github/scripts/main_guard.py` 的禁用词表做静态检查。
- **动机与数据**：#353 与 #357 的重叠在相关结果检查中分别排在第 8 名和第 236 名或更后，由评审台人工找到。2026-12-06 的可行性测试中，便宜的 Lean 策略（含 `grind`）一条也证不出，三个盲测 agent 用合并候选表推出全部 5 条重叠，#178 的两条对照均未推出。
- **方法**：把任务不允许使用的 PR 定理证明换成 `sorry`、再用 `#print axioms` 查出 `sorryAx`，以及合并概念与文档注释两路候选的做法，为本工具的设计；TF-IDF 文档相似度是信息检索的标准方法。
- **模型与工具声明**：代码、测试与文档由 Claude Opus 5.5（Claude Code）在 `@JasperHuwww` 指导下生成；测量在本地沙箱（无网络）中按 CI 的 Lean 4.36.0 与 Mathlib 版本运行。
