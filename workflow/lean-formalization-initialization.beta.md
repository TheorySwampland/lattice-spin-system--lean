# Lean Formalization Initialization (Beta)

在 `unit_root` = `research/<unit>/` 中准备 Lean 形式化任务的入口与必要材料。

**根据 `## Principle` 反复迭代 `## Process`，直到满足 `## Completion`。遇到阻塞时向人类提问，解除阻塞后继续迭代。**

## Process

1. 明确形式化目标、原文版本和可复用的源码；接续任务说明已有实现与剩余缺口。

2. 在 `unit_root/input/` 中整理输入，保持单元独立。

3. 以 [Lean 入口模板](../template/ENTRY.lean.beta.zh.md) 创建 `unit_root/ENTRY.md`，按 `## Placeholder` 填写占位符，通用章节与模板保持一致。

## Completion

入口与材料足以启动任务，只需给出下述提示词：

> /goal Start or continue the Lean formalization task for research unit `unit_root`. Read `ENTRY.md` in full and delegate to subagents with the models it specifies. Commit in natural batches with concurrent tasks in mind. When conflict-free, sync with the remote without stashing or resetting uncommitted changes.

## Principle

* 每个文档应有独立职责，避免重复。

* 每个文档应保持轻量和干净，避免无关说明和历史痕迹。

* 不擅自添加指令或研究内容，例如兼容要求、权限限制和检查流程；可以先与人类讨论，同意的部分再加入。

## Placeholder

替换模板中的占位符：`<...>` 必填，`[...]` 选填；删去不需要或不适用的条目。

* `<goal>`：形式化目标及范围，链接到完整陈述和采用的原文版本；原样保留完整要求，不擅自缩小。题面由其它仓库给定时，链接到其固定提交，写明完整声明名与核验方式，并注明不改动题面。
* `[material]`：已有工程、可复用的结果与参考资料；接续时说明从何处接续。
* `<routine-model>` 与 `<hard-model>`：日常与困难子代理的模型标识和推理档位，例如 `gpt-6.2-sol` 与 `gpt-6.2-astra`，均为 `xhigh`。主会话的模型由启动配置设定。
* `[local-machine]`：计算资源，例如 CPU、内存和硬盘；计算工具参照 `$HOME/Project/Research/MATH-TOOL.md` 评估，只列名称，并注明不限于所列工具。
* `<file-access>`：默认允许本单元和临时目录；其它可访问的文件另行列出，例如题面仓库与参考工程。
* `<internet-access>`：默认允许。
