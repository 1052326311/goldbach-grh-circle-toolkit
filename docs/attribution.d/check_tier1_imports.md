# Attribution Shard: `check_tier1_imports`

- **组件路径**：`scripts/check_tier1_imports.py` 与 `tests/test_check_tier1_imports.py`。
- **性质与许可**：@CCCAUCHY 独立编写的纯标准库离线检查器，按 Apache-2.0 发布。
- **内容**：扫描 `lean/GoldbachCircleToolkit/*.lean` 的 import 头，只允许 `Mathlib`、`Mathlib.*` 与 `GoldbachCircleToolkit.*`；发现 `Conjectures.*`、`Main`、`New.*` 等外来导入时逐条报告并返回 1。Tier 2（`lean/TwistedPrimeSumGRH/`）不在范围内。
- **复用**：import 解析复用 `scripts/check_tool_catalog.py` 的 `parse_lean_imports`，与目录校验共享同一套注释/字符串剥离逻辑，避免两份解析器漂移。
- **生成与复核声明**：生成模型：deepseek-v4.1-flash。Harness：DeepSeek Harness，版本 unknown。人工复核范围：核对允许前缀、注释忽略、Tier 2 排除与 CLI 退出码；本地 9 项测试通过。
