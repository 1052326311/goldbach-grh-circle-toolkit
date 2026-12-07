# Attribution Shard: `inline_imports`

- **组件路径**：[`scripts/inline_imports.py`](../../scripts/inline_imports.py)、[`tests/test_inline_imports.py`](../../tests/test_inline_imports.py)
- **性质与许可**：独立原创（`@ElixirTradingSystem`，由 claude-opus-5-5 / Claude Code 2.1.335 生成），Apache-2.0。
- **维护修复**：`@hongwei-2026` 修复注释与字面量中的作用域误判、私有名称改写及名称冲突。复用同仓 [`minify_lean.py`](../../scripts/minify_lean.py) 的词法分段，保留字面量与注释；无法可靠解析的限定名或插值引用在写出文件前明确报错。
- **思路来源**：社区受 16 个社区模块闭包上限所迫，常手工内联模块源码（例如 `haor` 在 `L-goldbach-cut-282492990738a7ed8a8105e2` 中改写并内联切片引擎）。本脚本把内联这一步机械化，再交给 `prune_decls` 裁剪。
