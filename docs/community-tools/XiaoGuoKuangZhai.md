# XiaoGuoKuangZhai（小果狂摘）

这是一个第三方 Agent Skill，面向数学与工程成果的趣味初评、成果分流和后续复核安排。
本条目按 [Issue #171](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/171)
收录公开入口，采用上游 `v0.2.2` 公开试用版的说明作为信息基线。

## 来源与入口

- [原仓库：CappuChira/XiaoGuoKuangZhai](https://github.com/CappuChira/XiaoGuoKuangZhai)
- [固定版本的使用与安装说明](https://github.com/CappuChira/XiaoGuoKuangZhai/blob/d6947d3d4caeb3929e83c6a79f7803d7caf4c16d/README.md)
- [固定版本的 MIT 许可证](https://github.com/CappuChira/XiaoGuoKuangZhai/blob/d6947d3d4caeb3929e83c6a79f7803d7caf4c16d/LICENSE)

上游 README 声明适配 Antigravity、Codex、Claude Code 和 DeepSeek Harness。
安装和调用方式请查阅上游说明；本目录收录不执行安装，也不代表已逐个平台测试。

## 适用范围

上游用不同维度分别记录数学原创增量、社会文化加值、项目实际贡献、证据核验状态和行动优先级。
这些维度用于辅助整理已有证据和安排复核，输出为 AI 辅助生成的初评草稿。

它不提供 Lean 定理、公理审计或独立内核复核；其评级不能替代同行评审或平台正式裁决。
按上游公开说明，评级也不应用于个人绩效、成员排名、经费分配或学术署名裁决。
本条目的收录范围是第三方工具导航，工具与源码的维护仍归原仓库。

## 离线发现

在本工具库根目录执行：

```bash
python scripts/tool_catalog.py --id XiaoGuoKuangZhai
```

目录条目类型为 `document`，不属于受审计的 Lean 模块。归属与信息核对范围见
[归属说明](../attribution.d/XiaoGuoKuangZhai.md)。
