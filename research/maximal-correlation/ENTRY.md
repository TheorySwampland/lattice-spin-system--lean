# 三维格点上任意两块的最大相关界

[原稿式 (1)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/f2492d69563df19afb9c43625b67bb0295f7961f/research/ising-to-o-n/work/continuity/maximal.md) · [输入](input/README.md) · [进度](work/STATE.md)

## 目标

在 $\mathbb Z^3$ 上考虑平移混合、具有空间立方对称的自旋态。假设它对坐标整面、坐标半整面和面对角面反射正。证明存在绝对常数 $C>0$，使任意两立方块上的实平方可积观测 $F,H$ 都满足

$$
|\operatorname{Cov}(F,H)|\le C\frac{\sqrt{(1+r)(1+s)}}{D}
\sqrt{\operatorname{Var}(F)\operatorname{Var}(H)},
\qquad D\ge 4(1+\max(r,s)).
$$

$r,s$ 是两块半径，$D$ 是中心的最大范数距离。常数与单点空间、状态、观测和尺度无关。

## 证明

用 Lean 证明题面完整类型。正式工程放在 `output/`，未完成的推导放在 `draft/`。从已有形式化中复用合适的引理，按依赖增量编译。只导入题面定义和已证结果。交付时核对声明、导入和公理。

在本单元内工作，参考工程可读。按可独立核对的结果分批本地提交。
