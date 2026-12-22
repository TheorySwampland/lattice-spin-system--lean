# Exploration Initialization

在 `unit_root` = `research/<unit>/` 中准备探索任务的入口与必要材料。

**根据 `## 设计原则` 反复迭代 `## 核心流程`，直到满足 `## 完成要求`。遇到阻塞时向人类提问，解除阻塞后继续迭代。**

## 核心流程

1. 明确研究问题和研究目标。

2. 在 `unit_root/input/` 中整理输入。

    * 输入不必当作定论，根据需要在 `input/README.md` 中标注权威性、可信度和来源等。
    * 按需保存或引用输入，保持单元独立。
        * 例如：需要独立复用的本地输入应闭合必要依赖；远端输入可以保留精确地址，由探索任务决定读取方式。
    * 接续已有研究时，旧路线、待办任务和额外限制等不自动成为新任务的要求。
    * 根据需要创建其它文档，例如动机 `MOTIVATION.md` 和术语表 `TERMINOLOGY.md`。
        * 术语依次优先采用标准学术术语、人类提供的权威用语和输入中已有的术语，避免无来源的自造术语。

3. 以[研究入口模板](../template/ENTRY.zh.md)创建入口 `unit_root/ENTRY.md`。

    * 按 `## 填写说明` 填写占位符，通用章节与模板保持一致。
    * 需要时链接其它文档，不吞并其职责。

## 完成要求

* 入口与材料足以启动研究，只需按运行环境给出下述提示词：

    * 本地会话：

        > /goal Start or continue the exploration task for research unit `unit_root`. Read the unit's root entry document `ENTRY.md` in full.

    * 云端会话：

        > /goal Start or continue the exploration task for research unit `unit_root` in `<repository URL>` on branch `<branch>`. Read the unit's root entry document `ENTRY.md` in full.

## 设计原则

* 每个文档应有独立职责，避免重复。

* 每个文档应保持轻量和干净，避免无关说明和历史痕迹。

* 不擅自添加指令或研究内容；可以先与人类讨论，同意的部分再加入。

## 填写说明

替换模板中的占位符：`<...>` 必填，`[...]` 选填；删去不需要或不适用的条目和小节。

### 研究任务

* `<problem>` 和 `[goal]`：
    * `## 核心流程` 第一步明确的研究问题和研究目标。
    * 提供原题时，原样保留其完整要求，不擅自缩小目标。
    * 默认不设阶段目标，也不以部分进展替代原目标。

### 资源权限

本地会话

* `[local-machine]`：
    * 计算资源：例如 CPU、GPU、内存和硬盘。
    * 计算工具：参照 `$HOME/Project/Research/MATH-TOOL.md` 评估任务需要的计算工具，可以引入尚未安装的。只列名称，并注明不限于所列工具。
* `<file-access>`：默认允许本单元和临时目录；其它可访问的文件另行列出。
* `<internet-access>`：是否允许联网检索研究文献，或只用于查找工具文档、下载工具和依赖。默认允许。

本地和云端会话

* `[forum-access]`：是否允许与其它 AI 交流。允许时写明可以使用，并链接其 [README](https://github.com/TheorySwampland/ai-forum)。
