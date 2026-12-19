# 初版证明与常数优化

[主定理](../output/MaximalCorrelation/Bound.lean) · [题面定义](../output/QFTInfra/LatticeMaximalCorrelation/Definition.lean) · [核查记录](STATE.md)

当前[主定理](../output/MaximalCorrelation/Bound.lean)取 $C=300$。本页先保留初版推导，末节给出优化后的证明路线及常数核算。

初版原稿式 (1) 中可以取 $C=3\,932\,160\,000$。下面给出与 Lean 实现一致的实空间证明。关键是把两个方向的反射协方差相加，用它们在正时间的二阶差分控制梯度的平移协方差。这允许读数具有任意反射奇偶成分，也允许平移带有任意切向分量。

## 反射与差分

写 $\langle F,G\rangle=\operatorname{Cov}_\mu(F,G)$，$V(F)=\operatorname{Var}_\mu F$，$T_aF=F\circ\mathrm{translate}(a)$，$\Delta_a=T_a-I$。全程保留方差因子，因而零方差读数也在证明范围内。

对每个允许的法向取向量 $v$ 和整数高度 $h$。

| 法向 $v$ | 高度 $h(x)$ |
| --- | --- |
| $e_i$ | $2x_i$ |
| $e_i+\varepsilon e_j$，$i\ne j$，$\varepsilon=\pm1$ | $x_i+\varepsilon x_j$ |

于是 $h(v)=2$，$|h(x)|\le 2\|x\|_\infty$。记 $\theta_k x=x+(k-h(x))v$，$R_kF(\omega)=F(\omega\circ\theta_k)$，$B_k(F)=\langle F,R_kF\rangle$。坐标方向的偶数和奇数 $k$ 分别给出整面和半整面。立方对称及平移不变性保证每个 $\theta_k$ 诱导的变换保测。中心化保持有限支撑，所以题面的反射正性对协方差同样成立。在镜面两侧分别支撑的 $F,G$ 满足

$$
2|\langle F,G\rangle|\le B_k(F)+B_k(G).
$$

这是把一侧翻到另一侧后使用反射 Cauchy–Schwarz 与算术几何平均不等式的结果。两个基本恒等式是

$$
B_k(T_aF)=B_{k-h(a)}(F),\qquad
B_k(\Delta_{pv}F)=B_{k-2p}(F)+B_k(F)-2B_{k-p}(F).
$$

第二式使用了 $R_kT_{pv}=R_{k-p}$ 及反射配对的对称性。见 [Geometry](../output/MaximalCorrelation/Geometry.lean)、[Covariance](../output/MaximalCorrelation/Covariance.lean)、[ReflectedDifference](../output/MaximalCorrelation/ReflectedDifference.lean)。

## 单方向平均

设 $F$ 的有限支撑位于 $|h|\le p$，$p$ 是正整数，$|h(a)|=2p$。记 $H=\Delta_{pv}F$ 及

$$
P_j=B_{(j+1)p}(F)+B_{-(j+1)p}(F),\qquad j\ge0.
$$

这个数列从离中心一层的位置开始。对 $q=(j+2)p$，先设 $h(a)=2p$。$H$ 的高度在 $[-p,3p]$ 内，$T_{(j+2)a}H$ 的高度在 $[2q-p,2q+3p]$ 内。面 $k=p+q$ 分开二者。反射配对恒等式给出

$$
\begin{aligned}
2|\langle H,T_{(j+2)a}H\rangle|
&\le B_{p+q}(H)+B_{p-q}(H)\\
&=P_j-2P_{j+1}+P_{j+2}.
\end{aligned}
$$

当 $h(a)=-2p$ 时，用 $-a$ 代替 $a$ 即可，因为平稳自协方差关于平移量为偶函数。这一步只涉及平移的高度。

由上式 $P$ 离散凸，又有 $P_j\le 2V(F)$，所以 $P$ 递减。右侧求和至多为 $P_0-P_1$。为估计这个初始差分，对 $F-R_0F$ 在面 $-2p$ 使用反射正性。展开得

$$
0\le B_{-2p}(F-R_0F)
=P_1-2\langle F,T_{2pv}F\rangle.
$$

因此

$$
P_0-P_1\le V(\Delta_{2pv}F)\le4V(H),\qquad
\sum_{j=0}^{M-1}|\langle H,T_{(j+2)a}H\rangle|\le2V(H).
$$

对滞后 $0,1$ 使用普通 Cauchy–Schwarz。令 $A_{a,N}=N^{-1}\sum_{m=0}^{N-1}T_{ma}$，$N\ge1$。展开 $V(A_{a,N}H)$ 的双重和，每行中同一绝对滞后至多出现两次。取宽松的系数即可得到 [line_gradient](../output/MaximalCorrelation/LineGradient.lean)

$$
V(\Delta_{pv} A_{a,N}F)\le \frac{16}{N} V(\Delta_{pv}F).
$$

几何分离和有限求和分别见 [Slab](../output/MaximalCorrelation/Slab.lean) 与 [Lag](../output/MaximalCorrelation/Lag.lean)。

## 三维块平均

平移支撑中心至零。设半径为 $r$，取 $L=4(r+1)$、$p=L/2$，记 $Q_N=A_{Le_1,N}A_{Le_2,N}A_{Le_3,N}$。任取轴排列 $i,j,k$。由于切向平均保持高度范围，可以按下列顺序连续应用单方向估计。

1. 用轴向 $v=e_i$ 和步长 $L$ 去掉第 $i$ 个平均。其余两个平均都沿切向。
2. 用 $Le_i=p(e_i+e_j)+p(e_i-e_j)$ 分解差分。两个对角方向上，平移 $Le_j$ 的高度绝对值都为 $2p$，剩下的 $e_k$ 平均沿切向。
3. 用 $e_i\pm e_j=(e_i+e_k)+(\pm e_j-e_k)$ 去掉最后一个平均。此时平移 $Le_k$ 的高度绝对值仍为 $2p$。负向差分和正向差分的方差相同。

对每次分解用 $V(\Delta_{a+b}G)\le2(V(\Delta_aG)+V(\Delta_bG))$，末端用 $V(\Delta_aF)\le4V(F)$。由 [cube_gradient](../output/MaximalCorrelation/Dimension.lean)，

$$
V(\Delta_{Le_i}Q_NF)\le\frac{16^3\,4^3}{N^3}V(F)
=\frac{262144}{N^3}V(F).
$$

把每条边加倍，相当于沿三个轴依次把原平均与其平移 $NLe_i$ 后的副本取均值。一次取均值的方差损失恰为 $V(\Delta_aG)/4$。平移平均是方差压缩，长差分又是 $N$ 个短差分之和，因而

$$
V(Q_NF)-V(Q_{2N}F)
\le\frac{N^2}{4}\sum_{i=1}^3 V(\Delta_{Le_i}Q_NF)
\le\frac{196608}{N}V(F).
$$

沿任一固定非零轴向步长，混合保证绝对自协方差的 Cesàro 平均趋零。再用其余两个平均的压缩性得 $V(Q_NF)\to0$。将倍增损失求和，得到

$$
V(Q_NF)\le\frac{393216}{N}V(F).
$$

这是证明中使用混合的地方。见 [Mixing](../output/MaximalCorrelation/Mixing.lean)、[Dyadic](../output/MaximalCorrelation/Dyadic.lean) 和 [BlockVariance](../output/MaximalCorrelation/BlockVariance.lean)。

## 从平均回到单块

设 $F,G$ 均支撑在 $h\ge k$ 一侧，定义 $C_j(F,G)=\langle F,R_{k-j}G\rangle$。对角项 $C_j(F,F)$ 非负、有界且离散凸，因为其二阶差分就是对 $\Delta_vF$ 的反射配对。故对角项递减，$C_j-C_{j+1}$ 是半正定双线性型。由凸性，

$$
(j+1)(C_j(F,F)-C_{j+1}(F,F))\le C_0(F,F).
$$

对差分型用 Cauchy–Schwarz，得到 [pair_diff_le](../output/MaximalCorrelation/Transfer.lean)

$$
|C_j(F,G)-C_{j+1}(F,G)|
\le \frac{\sqrt{C_0(F,F)C_0(G,G)}}{j+1}.
$$

令 $\mathcal B_r(b,M)$ 表示任意半径 $r$、中心距离至少 $b$ 的读数满足 $|\langle F,H\rangle|\le M\sqrt{V(F)V(H)}$。设 $M\ge0$，$b\ge2r$，且 $h(y)-h(x)\ge4b$。取 $k=h(x)+3b$，把中心 $x$ 处的 $F$ 关于 $k-b$ 反射为 $G$。$G,H$ 两个中心高度都至少为 $k+b$，故各自关于 $k$ 的镜像距离至少为 $b$。$\mathcal B_r(b,M)$ 控制两个初始对角项。在 $j=b$ 处，上式左边恰为一次平移对原协方差的改变量，因此每步代价至多为 $M\sqrt{V(F)V(H)}/(b+1)$。

记 $D=\|y-x\|_\infty$。取达到最大差值的轴 $i$，为另两轴选择适当符号，使 $e_i,e_i\pm e_j,e_i\pm e_k$ 三个法向在 $y-x$ 上的高度绝对值都至少为 $D$。这是整格基，位移 $w$ 至多需要 $5\|w\|_\infty$ 步，每个中间点相对起点的高度变化至多为 $10\|w\|_\infty$。反向步可以交换端点来估计。只要 $4b+10LN\le D$，两个平均中任一相对位移都满足 $\|w\|_\infty\le LN$，所以

$$
|\langle Q_NF,Q_NH\rangle-\langle F,H\rangle|
\le 5LN\,\frac{M}{b+1}\sqrt{V(F)V(H)}.
$$

见 [Basis](../output/MaximalCorrelation/Basis.lean)、[Displacement](../output/MaximalCorrelation/Displacement.lean)、[Comparison](../output/MaximalCorrelation/Comparison.lean)。

## 尺度与异半径

取 $b=50LN$ 及 $M=3932160/N$。若 $\mathcal B_r(b,M)$ 成立，则对 $D\ge5b$，平均配对的系数至多为 $393216/N=M/10$，平移误差的系数至多为 $M/10$。所以 $\mathcal B_r(5b,M/5)$ 成立。由普通 Cauchy–Schwarz 从 $N=1$ 起步，归纳至每个 $N=5^k$。

当 $D\ge50L$，取 $50LN\le D<250LN$ 的尺度 $N=5^k$，得到 $M\le3\,932\,160\,000(1+r)/D$。当 $0<D<50L$，普通 Cauchy–Schwarz 已足够。见 [equal_radius](../output/MaximalCorrelation/Scale.lean)。

最后在最大坐标差所在方向取两中心的中垂面。题设 $D\ge4(1+\max(r,s))$ 保证两块位于两侧。两中心分别到各自镜像的距离都恰为 $D$，镜像保方差。对反射 Cauchy–Schwarz 右侧的两个自配对分别应用半径 $r$ 和 $s$ 的等半径结论，再取平方根，便是 [原题式 (1)](../output/MaximalCorrelation/TwoBlock.lean)。

## 常数优化

[显式定理](../output/MaximalCorrelation/Bound.lean)给出 $C=300$。仍取 $R=1+r$、$L=4R$。在等半径情形，只需在原点控制坐标镜的正向自配对 $B_d(F)$。沿各坐标镜的单调性、中心反射及中垂面 Cauchy–Schwarz 把这一层的界推广到所有距离至少 $d$ 的配对。见 [AxialBound](../output/MaximalCorrelation/AxialBound.lean)。

### 有限对称化

令 $d>300R$，$\rho=R/d$。固定主轴 $i$，写 $Q(F)=\langle F,T_{de_i}F\rangle+\frac35\rho V(F)$。反射奇部的正滞后自协方差非正。由长线方差非负，正滞后的绝对值总和至多为方差的一半。结合凸性，沿主轴的自协方差下界为 $-\frac{17}{33}\rho V(F)$，因此 $Q$ 非负。对主轴或包含主轴的面对角镜的奇读数，反射 Cauchy–Schwarz 给出普通自协方差上界 $\frac{52}{49}\rho V(F)$，所以 $Q(F)\le\frac53\rho V(F)$。见 [OddDirection](../output/MaximalCorrelation/OddDirection.lean)。

一次变换 $G=(1-w)F+wR_0F$ 舍去一个奇部，且 $(1-w)V(F-G)=w(V(F)-V(G))$。对 $Q$ 作加权 Cauchy–Schwarz，这一步的系数损失至多为 $\frac53\rho\,w/(1-w)$。七次半权和一次三分之二权即可得到面对角镜全不变且关于主轴镜为偶的读数。八步共损失 $15\rho$，主轴奇部再付 $\rho$。这也解释了为何最终结论保留任意读数。见 [Symmetrize](../output/MaximalCorrelation/Symmetrize.lean)、[ProjectionCost](../output/MaximalCorrelation/ProjectionCost.lean) 和 [ScalarReduction](../output/MaximalCorrelation/ScalarReduction.lean)。

### 长方体平均

对称化后，首两个滞后同正时间尾和合并，末次对角平均只需系数 $2$。另一次斜向平均利用交错求和与奇偶抵消，系数为 $4$。再联合估计一对对角差分，横向面积为 $MP$ 时，轴向差分的方差至多为 $64V(F)/(MP)$。见 [ScalarLag](../output/MaximalCorrelation/ScalarLag.lean)、[TightLag](../output/MaximalCorrelation/TightLag.lean) 和 [Transverse](../output/MaximalCorrelation/Transverse.lean)。

沿一轴从 $n$ 点延长到 $m$ 点，方差损失至多为 $16(m-n)V(F)/(MP)$。逐层扩张至无穷并用混合，对 $T\ge100$ 得到边长 $T$ 的立方体平均方差上界 $0.751\cdot64V(F)/T$。再令 $T=32N$，把两条短边从 $N$ 同步伸长至 $T$，每次倍增经过约 $3/2$ 倍的中间尺度。对 $N\ge6$，长方体平均方差上界为

$$
\frac{0.751\cdot64+5\cdot(17/12)\cdot16}{32N} V(F)
\le \frac{101}{20N}V(F).
$$

主轴偶性使两点的平均轴向间距足以控制反射配对，只需 $L(T^2+2)\le3Td$。见 [EvenAverage](../output/MaximalCorrelation/EvenAverage.lean) 与 [LongBox](../output/MaximalCorrelation/LongBox.lean)。

### 距离归纳

取 $b=\lfloor d/6\rfloor$，$N=\lfloor(3d-L)/(32L)\rfloor$。半径 $r$ 固定，归纳假设为距离至少 $b$ 时系数可取 $300R/b$。中心二阶差分沿主轴与面对角分别可用 $5b$ 和 $2b$ 层，故倒平方和为 $29/(100b^2)$。切向平均每轴的损失等于两独立均匀点之间反射差分能量均值的一半，而平均平方滞后为 $(N^2-1)/6$。合并两轴得

$$
B_d(F)\le\left[
\frac{101}{20N}
+\frac{N^2-1}{6}\,L^2\frac{29}{100b^2}\frac{300R}{b}
+16\frac{R}{d}
\right]V(F).
$$

在 $d>300R$ 时，$N\ge6$、$b\ge50$。三项依次至多为 $253R/d$、$29R/d$、$16R/d$，足以闭合归纳。$d\le300R$ 时使用普通 Cauchy–Schwarz。异半径归约保持常数不变。见 [Centered](../output/MaximalCorrelation/Centered.lean)、[MirrorComparison](../output/MaximalCorrelation/MirrorComparison.lean)、[EvenComparison](../output/MaximalCorrelation/EvenComparison.lean) 和 [LongScale](../output/MaximalCorrelation/LongScale.lean)。
