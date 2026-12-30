# IBMS 与普通 BMS 的秩比较

**IBMS 的定义来自 Phyrion。** 本文采用 [0-Y Assistant](https://0y.googology.top/) 的[第三档「无提升(1,4,9,13,9提升)」](https://github.com/Phyrion1343/0-Y_Assistant/blob/88c4508f9dfb010c0ba290eda988352a9b022b6c/index.html#L141-L142)。见 Phyrion 的[坏根直连版定义](https://github.com/Phyrion1343/0Y-Well-Ordering-Lean/blob/0d73014c976efbb5522f9531016cd9d0c85d106c/formalization/NoLift.md)和[该档的展开与选择源码](https://github.com/Phyrion1343/0-Y_Assistant/blob/88c4508f9dfb010c0ba290eda988352a9b022b6c/index.html#L685-L1007)。本仓库把这一确定选择规则写成 Lean 数学定义，并证明它与普通 BMS 的秩比较。

## 共同标准矩阵的秩

**每个共同标准矩阵 x 都满足 ρ<sub>I</sub>(x) ≤ ρ<sub>B</sub>(x)。**

I 和 B 分别是由 IBMS 和普通 BMS 从种子经有限次展开生成的标准矩阵域。矩阵 x 属于两域的交集时，称它为共同标准矩阵。秩取各自域中严格初段的序型。

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/rank-dark.svg">
    <img alt="ρ_D(x) = otp { y ∈ D ∣ y &lt; x }，D ∈ {I, B}" src="equations/rank-light.svg">
  </picture>
</p>

两域均为良序。比较点 x 要求共同标准，计算秩时则计入各自域中所有严格小于 x 的矩阵。见 [`first_question`](Proof/R5IBOrderFinal.lean#L87)。

还有更强的[秩间隔定理](Proof/R5IBAscentDistance.lean#L55-L64)。若两侧秩不同，则 **ρ<sub>I</sub>(x) + ω ≤ ρ<sub>B</sub>(x)**。因此在任何严格比较成立的点，普通秩都至少达到从 IBMS 秩出发作有限次后继所得序数的上确界。[证明](DEFINITIONS.md#严格比较中的秩间隔)同时适用于合法串的展开秩。

## 不同矩阵之间的比较

取 IBMS 标准矩阵 A 和普通 BMS 标准矩阵 D。把 A 的列按原顺序映入 D，可以跳过一些列。若 A 中每条父边都映成 D 中同一行上的非空父链，则

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/embedding-dark.svg">
    <img alt="ρ_I(A) ≤ ρ_B(D)." src="equations/embedding-light.svg">
  </picture>
</p>

[`native`](Proof/R5IBBranch.lean#L105-L110) 只要求 A 在 IBMS 中标准、D 在普通 BMS 中标准。当两矩阵相同且取恒等映射时，就得到上节的结论。[证明导读](DEFINITIONS.md#保持祖先关系的列映射)说明如何在展开时延续这个映射。

[普通路径的提升定理](DEFINITIONS.md#普通下降路径的提升)给出一种保留可达关系的构造。对两个普通标准串做相同的提升并接在同一个合适的底串之后，它们之间存在非空普通下降路径，当且仅当原串之间存在同方向的非空普通下降路径。每条这样的路径在提升后都跨过至少 ω 个秩位。

## n ≥ 3 的严格区间

令 P = (1,n + 1,n + 3,n + 1)，它编码矩阵 (0)(1<sup>n</sup>)(2,1)(1<sup>n</sup>)。在 P 的 0-Y 串末尾添加下表所列的数字，得到右端 H。每行都给出一个完整闭区间。

| 参数 | 添加的数字 | Lean 定理 |
| --- | --- | --- |
| n = 3 | 5 | [`native_three`](Proof/R5IBMoreNative.lean#L84) |
| n ≥ 4 | 4, 8 | [`native_four_eight`](Proof/R5IBSevenDeepInterval.lean#L31) |
| n ≥ 4 | 4, 7, 8 | [`native_four_seven_eight`](Proof/R5IBSevenLayersInterval.lean#L51) |
| n ≥ 4 | 4, 7, 5 | [`native_four_seven_five`](Proof/R5IBSevenLimit.lean#L51) |
| n ≥ 4 | 4, 7 | [`native_four_seven`](Proof/R5IBSevenInterval.lean#L37) |
| n ≥ 4 | 4, 6, 7 | [`native_four_six_seven`](Proof/R5IBNextRowsInterval.lean#L51) |
| n ≥ 4 | 4, 6, 5 | [`native_four_six_five`](Proof/R5IBNextInterval.lean#L51) |
| n ≥ 3 | 任意正数个 4 | [`native_repeat`](Proof/R5IBMoreNative.lean#L70) |

**P 和 H 都是共同标准矩阵，且 H 的 IBMS 秩严格小于 P 的普通 BMS 秩。** 因此，对 [P,H] 内每个共同标准矩阵 x，都有

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/strict-dark.svg">
    <img alt="ρ_I(x) ≤ ρ_I(H) &lt; ρ_B(P) ≤ ρ_B(x)" src="equations/strict-light.svg">
  </picture>
</p>

前两行还给出[跨端点的秩间隔](Proof/R5IBSevenDeepInterval.lean#L31-L53)。对其中每个共同标准矩阵 x，均有 ρ<sub>I</sub>(x) + ω ≤ ρ<sub>I</sub>(H) + ω ≤ ρ<sub>B</sub>(P) ≤ ρ<sub>B</sub>(x)。新右端的证明见[从等差链得到附加 4 和 8 的闭区间](DEFINITIONS.md#从等差链得到附加-4-和-8-的闭区间)。另见[两种含 7 的重复后缀](DEFINITIONS.md#两种含-7-的重复后缀)。前一步见[从附加 4 和 7 得到的闭区间](DEFINITIONS.md#从附加-4-和-7-得到的闭区间)。其余各族见[两类重复与共同的普通上界](DEFINITIONS.md#两类重复与共同的普通上界)和[重复添加 4 的情形](DEFINITIONS.md#重复添加-4-与新的右端)。

另有一族[带参数的严格区间](Proof/R5IBPriceFive.lean#L91)。对所有 2 ≤ d ≤ k − 2，左端取 (1,k,k + d,k)，右端在它的末尾依次添加 3 和 5。两端共同标准，且右端的 IBMS 秩严格小于左端的普通 BMS 秩。

## 半开区间上的严格性判据

取上述 P 和 Q = (0)(1<sup>n</sup>)(2<sup>n</sup>)。Q 对应的 0-Y 串是 (1,n + 1,(n + 1)(n + 2)/2)。[矩阵编码](Proof/R5IBThresholdCap.lean#L96)和[标准性](Proof/R5IBThresholdCap.lean#L22-L29)由种子的第 2 项给出。[`native_test`](Proof/R5IBThresholdNative.lean#L22) 给出等价判据。

[P,Q) 内每个共同标准矩阵都满足严格秩比较，<strong>当且仅当</strong>对这段内每个有活动位置的共同标准串 x，都能选定一个普通子项，使它的普通秩严格大于 x 的所有 IBMS 子项的 IBMS 秩。

由上面的闭区间定理，[`remaining_deep`](Proof/R5IBSevenDeepInterval.lean#L65) 证明只需检验前两行右端 H 之后的活动点。普通下标只需在同一个 x 的子项间保持不变。[判据证明](DEFINITIONS.md#半开区间上的严格性判据)还说明了为何可以略去没有活动位置的串。

## 第 2 行坏根的冻结公式

设合法串的末列在第 1、2 行都有同一个父列 <i>y</i>。若第 1 行的值从父列的 <i>d</i> 增至末列的 <i>d</i> + 2，则**每次正参数展开都恰好冻结以下边**。在父列与末列之间，取第 1 行父列为 <i>y</i>、值为 <i>d</i> + 1 的所有列，保留它们指向 <i>y</i> 的边。

由此可以一次构造一个[普通来源串](DEFINITIONS.md#第-2-行坏根的冻结公式)。IBMS 取参数 <i>n</i> + 1 的结果，恰等于该来源串取参数 <i>n</i> 的普通展开。这个[公式](Proof/R5IBFreeze.lean#L31-L43)适用于任意位置的坏根。

若第 2 行的值都不超过 2，且每条第 2 行父边也是第 1 行的直接父边，这两个条件在普通展开和 IBMS 展开下都[保持不变](DEFINITIONS.md#第-1-行与第-2-行同父的封闭类)。特别地，(1,4,9) 的所有 IBMS 真后裔都满足这两个条件。

末列也可以在第 1 行指向底行父列、在第 2 行指向底行祖父列。对于[满足局部条件的这一族](DEFINITIONS.md#第-1-行与第-2-行异父的冻结公式)，Lean 证明了同样的冻结集公式，给出了[普通来源与秩界](Proof/R5IBDeepChoice.lean#L77-L110)及[每个复制块的数值](Proof/R5IBDeep.lean#L150-L179)。

## 规则与证明

IBMS 使用精确整数及无预算限制的搜索。[规则与网页的对应](DEFINITIONS.md#规则版本)说明了形式化的范围。普通 BMS 采用 [BM4 的完整坏部展开](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean/blob/bae7e3d741f24a56d80da9b99c1345562cd10c2d/YesMetaZFC/BMS/Reference.lean#L254-L276)，两种表示的转换沿用 Phyrion 的[《0-Y 与 BM4 的等价及 0-Y 良序性》](https://github.com/Phyrion1343/0Y-Well-Ordering-Lean/blob/0d73014c976efbb5522f9531016cd9d0c85d106c/0Y-BMS-equivalence-proof.md)。

[定义与证明导读](DEFINITIONS.md) · [源码与版本](SOURCES.md) · [构建与核验](BUILD.md) · [Lean 证明](Proof/)
