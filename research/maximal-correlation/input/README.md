# 输入

数学原稿取自三维 $O(N)$ 研究的同一版本。

* [任意局部观测的最大相关界](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/f2492d69563df19afb9c43625b67bb0295f7961f/research/ising-to-o-n/work/continuity/maximal.md)的式 (1) 是本题。
* [局部标量的滑动红外估计](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/f2492d69563df19afb9c43625b67bb0295f7961f/research/ising-to-o-n/work/continuity/block.md)解释如何跳过零层。
* [一维条件谱](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/f2492d69563df19afb9c43625b67bb0295f7961f/research/ising-to-o-n/work/infrared/sharpness/extension.md)给出从反射正性到谱比较的推导。

已有 Lean 中的 [Hausdorff 矩表示](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/198567091670602162341731e448cc351b0c6dcd/research/nonzero-qft/output/NonzeroQFT/HankelSpectrum.lean)和 [Hankel 正性](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/198567091670602162341731e448cc351b0c6dcd/research/nonzero-qft/output/NonGaussianQFT/Fourier/HankelPoisson.lean)只要求相应数列的性质。用于局部观测时，反射奇偶性与零时刻的项需分别处理。
