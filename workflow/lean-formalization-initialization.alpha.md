# Lean Formalization Initialization

## 核心流程

1. 创建 `unit_root` = `research/<unit>/`，确定待形式化的数学目标、原文版本和可复用的源码。接续任务应说明已有实现与剩余缺口。

2. 以 [Lean 入口模板](../template/ENTRY.lean.alpha.zh.md) 编写 `unit_root/ENTRY.md`。按注释填写目标、输入和接续材料，根据实际授权调整 CAS 段及资源权限，删去不用的选填内容和注释。

3. 准备入口引用的输入、状态和目录说明，核对链接指向实际材料。

4. 核对入口、输入和状态与当前目标一致。接续任务只做必要适配，避免自行增加兼容要求、权限限制或检查流程。

## 完成要求

任务可从 `ENTRY.md` 启动，已有工作可从当前状态接续。例如：

> Start the Lean formalization task for research unit `unit_root`. Read `ENTRY.md` in full and resume existing work from its current state. Commit in natural batches with concurrent tasks in mind. When conflict-free, sync with the remote without stashing or resetting uncommitted changes.
