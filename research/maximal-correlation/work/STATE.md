# 进度

[主声明](../output/MaximalCorrelation/Bound.lean) · [实空间证明](Proof.md) · [原生核查](Check.lean) · [题面定义](../output/QFTInfra/LatticeMaximalCorrelation/Definition.lean)

## 结论

本地提交 `37a935687c1660adabcbb9296654e78050e244ec` 给出 `QFTInfra.LatticeMaximalCorrelation.maximal_correlation_bound` 的完整证明。显式常数由初版 $3\,932\,160\,000$ 降至 **$300$**。可直接调用同一命名空间下的 `maximal_correlation_bound_explicit`。未证明常数最优。量词覆盖任意单点可测空间、题面规定的概率态、任意两块及一般实平方可积局部观测。保留坐标整面、半整面和面对角面反射正性及 $D\ge4(1+\max(r,s))$ 的原始条件。

## 核查

* 证明工程使用 Lean `v4.37.0-rc1` 和 mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`。题面定义 SHA-256 为 `a4eee6968875dbbde6119f169426bb50767c4efd7f25e79a4f92dcf6690e2723`。
* 现版主声明类型与已核对的初版逐字一致。初版经题面端独立核对的声明指纹为 `56a979087bed0004`，`usesStatements=[]`。
* 正式工程仅使用 Lean 基础库、mathlib、题面定义和本工程已证模块。主定理和显式版本的公理均为 `propext`、`Classical.choice`、`Quot.sound`。
* 全工程按警告视为错误的设置构建通过。Lean 内核逐模块重放了全部 57 个本地模块。独立核查文件验证了完整类型、声明来源及主定理导入链上 55 个本地模块的导入和 833 个声明的公理依赖。
* 证明与核查均留在本地。未运行 Comparator，未推送或公开。

## 复核

从本单元的 `output/` 目录运行。已配置共享依赖的本机使用忽略目录下的 Lake 覆盖文件，清单固定的版本不依赖本机路径。

```sh
export LEAN_NUM_THREADS=1
lake --wfail build
lake env lean ../work/Check.lean
lake env leanchecker --verbose MaximalCorrelation QFTInfra.LatticeMaximalCorrelation.Definition
```

在其他 Lean 文件中使用结论时，导入 `MaximalCorrelation.Bound` 即可。

## 证明节点

| 提交 | 结果 |
| --- | --- |
| `8f82e69` | 中心化反射 Cauchy–Schwarz、镜面距离、凸数列差分估计 |
| `d917baa` | 坐标与面对角法向，异半径到等半径的归约 |
| `6811527` | 法向单步平移误差 |
| `0bce6ec` | 三维方向分解、混合与任意位移误差 |
| `ca4b2ad` | 滞后求和与倍增方差损失 |
| `d96a10e` | 双块平均误差与反射奇部估计 |
| `5f402cb` | 任意切向位移下的单方向梯度估计 |
| `36c2bed` | 边长 $N$ 的三维平均方差至多为原方差的 $393216/N$ |
| `b380c1d` | 五倍距离尺度归纳，闭合等半径界 |
| `572ace4` | 原题式 (1) |
| `1ed072c` | 可复跑的声明、导入与公理核查 |
| `f922105` | 用反射二阶差分和整数距离归纳降至 $7680$ |
| `942abb8` | 沿主轴用奇偶分解与长方体平均降至 $876$ |
| `37a9356` | 八步对称化与末步滞后抵消给出 $300$，保留题面完整类型 |
