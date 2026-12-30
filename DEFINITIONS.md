# 定义与证明导读

## 规则版本

Phyrion 的 IBMS 指 [0-Y Assistant](https://0y.googology.top/) [第三档 `direct-i-mode`](https://github.com/Phyrion1343/0-Y_Assistant/blob/88c4508f9dfb010c0ba290eda988352a9b022b6c/index.html#L141-L142)。网页[把此档接到 `core-source`](https://github.com/Phyrion1343/0-Y_Assistant/blob/88c4508f9dfb010c0ba290eda988352a9b022b6c/index.html#L1911)，使用 [`AncestralY.search`](https://github.com/Phyrion1343/0-Y_Assistant/blob/88c4508f9dfb010c0ba290eda988352a9b022b6c/index.html#L1004-L1011)，版本 `0.4.1-direct-bad-root-freeze`。第二档 `i-mode` 允许的冻结范围更广。本文所据完整 HTML 的 SHA-256 为 `af55f59d81b110a449dc284ee96346f57566e563a733e66c13724eb3a03cda18`。

Phyrion 的[冻结展开与下降证书](https://github.com/Phyrion1343/0Y-Well-Ordering-Lean/blob/0d73014c976efbb5522f9531016cd9d0c85d106c/formalization/NoLift.md)给出了坏根直连条件及两种证书，[后代集的字典序良序证明](https://github.com/Phyrion1343/0Y-Well-Ordering-Lean/blob/0d73014c976efbb5522f9531016cd9d0c85d106c/formalization/NoLiftLexicographic.md)给出了前缀限制。本仓库按上面指定的程序，在每个输入和参数下选出一个输出，再用这些输出定义生成域。

数学定义用精确自然数，穷尽有限候选，不设时间、工作量、行列数、试验次数或下降步数上限。网页超限时的 `unknown` 只表示计算未完成。下文按函数名说明对应关系。Lean 验证数学定义及其推论，未形式化 JavaScript 实现与定义的等价性，也未验证浏览器的数值运算或资源限制。

## 0-Y 串和 BM4 矩阵

合法串为空串，或以 1 开头的有限正整数串。[`mountain`](https://github.com/Phyrion1343/0-Y_Assistant/blob/88c4508f9dfb010c0ba290eda988352a9b022b6c/index.html#L648-L684) 以原串为第 0 行，列从 0 起编号。底行每项以左侧最近的严格较小项为父。下一行取本项与父项的差，无父时保留原值 1。新行只沿上一行的严格祖先链找最近的严格较小项为父。全行无父时停止。

`encode` 把各行各列的父链长度写入矩阵。每对圆括号表示一列，列尾按零补齐，零列保留。`MatrixLt` 从左到右比列，列内从第 0 行起比，真前缀较小。故 `(0)` 和 `(0,0)` 表示同一列。`decode` 从全 1 行沿父边逐层向下累加。编码保序且可逆，但可逆性本身不足以判定标准性。

普通侧用 BM4 原生的 [`YesMetaZFC.BMS.Generated`](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean/blob/bae7e3d741f24a56d80da9b99c1345562cd10c2d/YesMetaZFC/BMS/Generation.lean#L41-L46)，见[版本锁定文件](scripts/upstream-lock.json)中的 `YesMetaZFC`。用 E(s,m) 表示普通展开在 0-Y 串上的写法 `expandY`。上游 [WO-PTO-Lean 版本 b4dc246](https://github.com/Phyrion1343/WO-PTO-Lean/tree/b4dc2463930f30eea58652e6055ad94e9380e1be/ZeroY) 的 [`encode_expandY`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/ZeroY/Expansion/Conjugacy.lean#L42)、[`encode_lt_iff`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/ZeroY/OrderEmbedding.lean#L213) 和 [`generated_encode_iff`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/ZeroY/Dynamics/Equivalence.lean#L54) 分别给出展开交换、保序与标准性对应。

## 第三档如何确定一次展开

令 m 为复制次数。空串保持为空，m = 0 或末列底行无父时删尾。其余情况按以下规则处理。

1. [`prepare`](https://github.com/Phyrion1343/0-Y_Assistant/blob/88c4508f9dfb010c0ba290eda988352a9b022b6c/index.html#L685-L711) 记末列为 x，从下往上找末列与父项之差首次为 1 的行 h，记该父列为坏根 y，块长为 b = x − y。第 h 行也是末列有父的最高行，见 [`site_first`](Proof/R5IBCoreSite.lean)。只有 0 &lt; r &lt; h、y &lt; c &lt; x、第 r 行第 c 列的**原父恰为 y**，且 c 不在第 r − 1 行末列的严格祖先链上，才可冻结这条边。
2. [`expand`](https://github.com/Phyrion1343/0-Y_Assistant/blob/88c4508f9dfb010c0ba290eda988352a9b022b6c/index.html#L712-L749) 对候选边集的每个子集 F 构造试展开 C<sub>F</sub>(s,m)。第 h 行删去末列，追加 m 份完整的列段 [y,x)。低行按复制后的父边向下求和。每块首列沿用原末列的父边，原父在 y 左侧的边保持不动，冻结的边仍指向 y，其余父边随副本平移。空集给出普通展开 E(s,m)，总是合格。见 [`Candidate`、`frozenParent`、`frozen_empty`](Proof/R5IBCoreBase.lean)。
3. 每个非空 F 都须通过 [`verifySource`](https://github.com/Phyrion1343/0-Y_Assistant/blob/88c4508f9dfb010c0ba290eda988352a9b022b6c/index.html#L750-L803)。从 C<sub>F</sub>(s,3) 取前 x + b + 1 项，末项加 1 得来源串 t。要求 t 的坏根为 x，最高活动行和块长不变。将 E(t,2) 与三块试展开的构造过程比较，要求各行值相同，且所有 r &lt; h 行的父指针相同。
4. 还须有当前参数的下降证书。`mountain` 从 C<sub>F</sub>(s,m) 和 E(s,m) 的底行分别重建完整山脉。[`verify`](https://github.com/Phyrion1343/0-Y_Assistant/blob/88c4508f9dfb010c0ba290eda988352a9b022b6c/index.html#L848-L889) 要求前者每条父边都指向后者同行同列的严格祖先。若不通过，则 [`ordinarySourcePath`](https://github.com/Phyrion1343/0-Y_Assistant/blob/88c4508f9dfb010c0ba290eda988352a9b022b6c/index.html#L804-L847) 必须从 s 经至少一步普通展开到达 t，每步从严格大于 t 的串出发，取使结果不小于 t 的最小参数，最后再核对 E(t,m − 1) = C<sub>F</sub>(s,m)。见 [`Accepted`](Proof/R5IBCoreRule.lean)。
5. [`run`](https://github.com/Phyrion1343/0-Y_Assistant/blob/88c4508f9dfb010c0ba290eda988352a9b022b6c/index.html#L890-L1003) 中的 [`better`](https://github.com/Phyrion1343/0-Y_Assistant/blob/88c4508f9dfb010c0ba290eda988352a9b022b6c/index.html#L957-L976) 先比合格输出的底行字典序，同值再比冻结数和按行、列排序的坐标表，取最小者。只有该输出是 [`I s m`](Proof/R5IBCore.lean) 的值。允许任选合格方案会改变生成规则。

例如 `(1,4,9,13,9)` 有 h = 2、y = 0，没有可冻结的边。复制一次得到 `(1,4,9,13,8,14,22,29)`，见 [`probe_ordinary` 和 `probe_one`](Proof/R5IBCoreExample.lean)。

## 第 2 行坏根的冻结公式

令 <i>x</i> 为末列，<i>y</i> 为末列在第 1、2 行共同的父列，<i>d</i> 为第 1 行在 <i>y</i> 处的值。若第 1 行在 <i>x</i> 处的值为 <i>d</i> + 2，则[活动行恰为 2](Proof/R5IBFreezeBase.lean#L31-L41)。只要输入是合法串即可。列号、行号都从 0 开始。

在开区间 (<i>y</i>, <i>x</i>) 中，选择第 1 行父列为 <i>y</i> 且本行值等于 <i>d</i> + 1 的列，记这些列的第 1 行父边组成的集合为 [<i>M</i>](Proof/R5IBFreezeBase.lean#L106-L114)。对所有正参数，第三档都选择 <i>M</i>。证明先核对[来源](Proof/R5IBFreezeSource.lean#L148-L165)和[祖先证书](Proof/R5IBFreezeGraph.lean#L164-L174)，再证[每个合格方案在参数 1 时都是它的子集](Proof/R5IBFreezeChoice.lean#L41)，最后用[逐点比较和最小性](Proof/R5IBFreezeChoice.lean#L95-L150)确定唯一输出。

### 从底行父树写出来源串

记末列的底行父列为 <i>b</i>。按原列号递增次序，对 <i>y</i> 至 <i>x</i> − 1 各列计算新值 <i>W</i>。所需的[底行父列都在此段内](Proof/R5IBFreezeBase.lean#L43-L58)，首列单独处理。

1. <i>W</i>(<i>y</i>) 等于第 <i>b</i> 列的原底值加 <i>d</i> + 1。
2. 此后若 <i>i</i> 的底行父列为 <i>j</i>，就把第 <i>i</i> 列的第 1 行值加到 <i>W</i>(<i>j</i>) 上。沿底行父链从 <i>i</i> 到 <i>y</i>，若所经各列（含 <i>i</i>，不含 <i>y</i>）的第 1 行值都至少为 <i>d</i> + 2，就再加 1。所得即 <i>W</i>(<i>i</i>)。
3. 将原串删尾，依次附上这段新值，再附上 <i>W</i>(<i>b</i>) + <i>d</i> + 3，即得[来源串 <i>T</i>](Proof/R5IBFreezeBlock.lean#L9-L35)。

[展开公式和秩界](Proof/R5IBFreeze.lean#L9-L43)给出 I(<i>X</i>, <i>n</i> + 1) = E(<i>T</i>, <i>n</i>)。因此 <i>X</i> 的 IBMS 展开秩至多是 <i>T</i> 的普通展开秩。这里比较合法串的展开秩，换算成原生矩阵秩时还要核对相应的标准性。

例如，取 `X = (1,4,6,10,13,10)`，有 <i>x</i> = 5、<i>y</i> = <i>b</i> = 2、<i>d</i> = 2。仅冻结第 1 行第 4 列的边，新块为 `(9,14,17)`，故 `T = (1,4,6,10,13,9,14,17,14)`。[实例定理](Proof/R5IBFreezeExample.lean#L11-L19)同时覆盖所有正参数。

## 第 1 行与第 2 行同父的封闭类

考虑满足以下两条条件的合法串。

1. 第 2 行的每个值至多为 2。
2. 第 2 行的每条直接父边也是第 1 行的直接父边。

[`Closed.C`](Proof/R5IBClosed.lean#L8-L10) 定义了这个类。它也有[只看父边的判据](Proof/R5IBClosed.lean#L14-L51)。在第 2 行的每条边上，起点和终点的值分别为 2 和 1。若第 2 行是活动行，末列的第 1 行值恰好比坏根大 2，故可使用上面的同父冻结公式。

普通展开保持此类。对于 IBMS，活动行为 2 时的正参数展开可分成构造普通来源串和一次普通展开。[`C.source`](Proof/R5IBClosed.lean#L145) 把新添的末列也计入检查，由此得到[全部参数及所有有限步的封闭性](Proof/R5IBClosed.lean#L187-L207)。

(1,4,9) 的末列在两行的父列不同，但它的每个子项都在这个类内。因此 [从 (1,4,9) 经任意非空 IBMS 路径到达的串](Proof/R5IBClosedNine.lean#L17-L34)都满足这两条条件。

## 第 1 行与第 2 行异父的冻结公式

记底行父列为 p₀(i)，第 1 行父列为 p₁(i)，第 1 行和第 2 行值分别为 a(i)、c(i)。设末列 x 的底行父列为 b，b 的底行父列为 y，且

**a(y) = d，c(y) = 1，a(b) = d + 2，a(x) = d + 4。**

由[父边计算](Proof/R5IBDeepBase.lean#L9-L49)，末列在第 1 行指向 b，在第 2 行指向 y，活动行为 2。下面两条[附加条件](Proof/R5IBDeepOnly.lean#L12-L15)只约束末列位置和 y 下方的两层。

- x 紧跟在 b 之后。对每个 j &lt; b，若 p₀(j) = y，则 a(j) = d + 2。
- 对上述每个 j 及其底行孩子 i，要么 a(i) ≤ d + 1，要么 a(i) &gt; d + 2 且 i 没有底行孩子。第一种情形允许 i 的子树内有任意大的值。

在这些条件下，[全部正参数的冻结集](Proof/R5IBDeepChoice.lean#L77-L94)仍恰为满足 y &lt; i &lt; x、p₁(i) = y、a(i) = d + 1 的边 (1,i)。证明的关键是[排除较早的同父列](Proof/R5IBDeepExclude.lean#L163-L184)。末列的底行父 b 不能冻结，所以它在首个复制块中的第 1 行值为 d + 5。同一底行父列的孩子从左到右，第 1 行值不增。若较早的 j 保留原值 d + 2，就与这条次序相矛盾，因而无法通过来源检查。

[普通来源与秩界](Proof/R5IBDeepChoice.lean#L92-L110)对每个参数 n ≥ 0 给出 I(X,n + 1) = E(D,n) 和 R<sub>I</sub>(X) ≤ R<sub>B</sub>(D)。这里 D 为由 X 构造的普通来源串，秩为合法串的展开秩。原块从第 0 块算起。第 k 块的块首和末列在第 1 行分别取值 d + 3k 和 d + 2 + 3k。对原块中第 1 行值至多为 d + 1 的任意列 j &gt; y，j 及其底行子树内的第 1 行值在复制时均保持不变。见[逐块公式](Proof/R5IBDeep.lean#L150-L179)。

例如，[对 X = (1,4,9,6,4,9)](Proof/R5IBDeepExample.lean#L34-L54)，边 (1,1) 是候选，但任何包含该边的候选集都不能通过来源检查。实际冻结集为 {(1,3)}，来源串为 (1,4,9,6,4,8,14,22,16,14,22)。这里列号从 0 开始。

## 有限检查能推出什么

来源检查只比较三块与两块。[`VerifySource.identity`](Proof/R5IBCoreSource.lean) 由此证明对每个 m &gt; 0 都有 C<sub>F</sub>(s,m) = E(t,m − 1)。祖先检查针对当前参数。合格性和最优选择对所有正参数一致，分别由 [`accepted_iff_first`](Proof/R5IBCoreGraph.lean) 和 [`selected_eq`](Proof/R5IBCoreStable.lean) 证明，无须额外假设。

[`greedy_iff_bounded` 和 `subgraph_bounded`](Proof/R5IBCoreSearch.lean) 给出贪心单步搜索和祖先检查的有限界。[`greedyStep_wf`](Proof/R5IBCoreRule.lean) 排除无限贪心下降。Lean 用命题描述这些检查，用 `noncomputable` 定义最优选择，未提供网页搜索程序的可执行替代品。

## 从生成域到秩

两侧都从种子 (1,d + 1) 即 (0)(1<sup>d</sup>) 出发，d ≥ 1。允许有限次展开，每步参数任选自然数，也允许零步。Lean 还列出高度零种子 (1,1)，两边都能从 (1,2) 取参数 1 得到它。普通域 B 由 BM4 生成，IBMS 域 I 是按确定选择生成的 `IGenerated` 串的编码像。网页 `checkStandard` 调用 `ExpansionProcess` 时把第三个参数固定为 `false`，无法认证第三档的生成性。

普通展开的良基性来自 [TBMS-1Y-Lean 版本 be6ab82](https://github.com/Phyrion1343/TBMS-1Y-Lean/blob/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/formalization/Normalization/ZeroYNormalization/Rank.lean) 的 `ZeroY.Normalization.step_wellFounded`。[`simulate_I`](Proof/R5IBOrderIBMS.lean) 用非空普通展开路径模拟一步 IBMS，保持父边到祖先的包含关系，由此证明 [`rank_le`](Proof/R5IBOrderIBMS.lean) 给出的展开秩上界。[`generated_typein` 与 `ordinary_typein`](Proof/R5IBOrderGenerated.lean) 把展开秩转成各自生成域中的位置。[`first_question`](Proof/R5IBOrderFinal.lean) 只要求同一矩阵在两边都标准，分别比较两域全部严格前驱的序型，无须假设生成域包含关系。

当 n = 2 时，原区间的两端对应 L = (1,3,5,3) 和 U = (1,3,6)。两边从 (1,4) 取参数 2 到达 U，再按 `2,1,0,0,1,1,0,0,1,0` 到达 L。[`same_domain`](Proof/R5IBStrictDirect.lean) 证明直到 U 的两域都恰好由从 U 经过有限次普通展开可达的串给出。[`closed_domain_eq` 与 `same_rank`](Proof/R5IBStrict.lean) 因而给出整个闭初段的域相等和逐点同秩。这里 `Strict.iRank` 带有不超过 U 的证明参数，所取的仍是整个 IBMS 域内的严格初段。

## 保持祖先关系的列映射

设 A、D 是两张矩阵。列号从 0 开始。在 A 的全部列上取一个严格递增的映射 e，值落在 D 的列号范围内。每当 A 的第 r 行有父边 i → j，就要求从 D 的第 r 行第 e(i) 列沿父边走至少一步，能够到达 e(j)。这正是 [`Graph`](Proof/R5IBBranchMap.lean#L8-L21) 的条件。[`embeds_iff`](Proof/R5IBBranchMap.lean#L23) 将它与两个 0-Y 串的父图条件互化。

**普通展开的模拟。** 对于任意两个满足上述条件的合法串，左侧每一步普通展开，都能在右侧用一段非空的普通展开路径模拟，得到的两个串仍满足同一类条件。见 [`simulate` 与 `simulate_path`](Proof/R5IBBranch.lean#L54-L85)。关键是两边选中的复制段可能不同。

1. 先把右串截到左串末列的像。若左侧删尾，右侧也删去这一列。需要复制时，右侧活动行至少与左侧一样高，因为左侧的父边在右侧仍有对应的祖先链。
2. 若活动行或坏根还未对齐，[`Graph.adjust`](Proof/R5IBBranchCopy.lean#L67) 让右侧用参数 1 展开并截回原宽度。这是一次严格下降。反复修正必定终止，因为普通展开良基。
3. 对齐后，两边按同一下标复制。把左侧第 j 份中的每一列送到右侧第 j 份中的对应列。[`Graph.copied_columns`](Proof/R5IBBranchMap.lean#L119) 保证列号仍然严格递增，[`Graph.aligned`](Proof/R5IBBranchCopy.lean#L9) 核对复制后的父边。此处允许复制块宽度不同。

对右侧普通展开秩作归纳，[`ordinary_rank_le` 与 `ranks`](Proof/R5IBBranch.lean#L88-L102) 因而给出合法串的展开秩比较。记两串为 a、d，用 R 表示展开秩，则

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/branch-ranks-dark.svg">
    <img alt="R_I(a) ≤ R_B(a) ≤ R_B(d)." src="equations/branch-ranks-light.svg">
  </picture>
</p>

左串在 IBMS 中标准，右串在普通 BMS 中标准时，首尾两项可分别换成矩阵所在生成域的严格初段序型，得到 [`native`](Proof/R5IBBranch.lean#L105-L110)。

**加上相同前缀。** 对每个合法串 a，令 L(a) 的第 j 项等于原值加上该列的底行父链深度再加 2。取非空的合法串 s，要求首项之后每项至少为 3。[`lift_parent` 和 `lift_ancestor`](Proof/R5IBBranchLift.lean#L201-L210) 确定 s ⌢ L(a) 中的父边和祖先链。对 s 的列取恒等映射，对后续各列沿用 e 并平移列号，[`Embeds.lift`](Proof/R5IBBranchLift.lean#L238) 就把原映射延长到 s ⌢ L(a) 与 s ⌢ L(d) 上。因此 [`lifted_ranks`](Proof/R5IBBranchLift.lean#L272-L275) 给出添加前缀后的同样三项秩比较。

## 普通下降路径的提升

仍取上节的 s 和 L，记 F(a) = s ⌢ L(a)。假如从 a 沿非空的普通展开路径到达 d，那么从 F(a) 沿非空的普通展开路径也能到达 F(d)。这里 a、d 只需是合法串。[`simulate` 和 `strict`](Proof/R5IBAscent.lean#L37-L60) 逐步构造路径。

- 删去末列与提升可交换。活动行大于零时，旧父图在后段平移，活动行和复制块宽度都保持不变，故[同一下标的一步展开](Proof/R5IBAscentStep.lean#L28-L39)就能到达目标。
- 活动行为零时，先经普通下降把末值调到比底行父值大 1，保留其余各列，再按原下标展开。[`bottom`](Proof/R5IBAscentStep.lean#L72) 证明整个过程可用非空路径实现。

原串 a、d 都是普通标准式时，[`path_iff`](Proof/R5IBAscentRank.lean#L93) 给出双向等价。证明只需要原串在普通展开次序下可比。若二者同为某个合法串的普通后裔，[`reflect`](Proof/R5IBAscentRank.lean#L78) 还可直接由提升后的严格秩不等式反推原路径。两条结论都不要求先证明 F(a)、F(d) 标准。

非空串提升后必有活动位置。因此任一非空路径都给出 R<sub>B</sub>(F(d)) + ω ≤ R<sub>B</sub>(F(a))。沿原展开树归纳，得到[统一下界](Proof/R5IBAscentRank.lean#L50-L76)

**R<sub>B</sub>(s) + ω · R<sub>B</sub>(a) ≤ R<sub>B</sub>(F(a))。**

## 严格比较中的秩间隔

取任意合法串 x。若存在活动位置，普通基本列的每一项都是下一项的真前缀，所以其展开秩严格递增。于是对任意 α &lt; R<sub>B</sub>(x)，都能在 α 与 R<sub>B</sub>(x) 之间再取一个序数。对所有有限 n 归纳得到 α + n &lt; R<sub>B</sub>(x)，再取上确界得到 [α + ω ≤ R<sub>B</sub>(x)](Proof/R5IBAscentRank.lean#L22-L48)。

若 x 非空而没有活动位置，两侧的每个子项都等于删尾所得的串，故两侧秩各为相应删尾秩的后继。严格不等式传到删尾串，归纳后用 (α + 1) + ω = α + ω 即可。空串两侧秩均为零。这就证明了[展开秩的二分结论](Proof/R5IBAscentDistance.lean#L33-L50)。对共同标准矩阵，[`native` 与 `strict_iff`](Proof/R5IBAscentDistance.lean#L55-L64) 把结论转回两个生成域中严格初段的序型。

## 半开区间上的严格性判据

取 n ≥ 3，记 k = n + 1。左端 P 的串为 (1,k,k + 2,k)，右端 Q 的串为 (1,k,k(k + 1)/2)。[`start_raw`、`right_raw`](Proof/R5IBThresholdNative.lean#L13-L20) 给出补零后的矩阵

- P = (0)(1<sup>n</sup>)(2,1)(1<sup>n</sup>)
- Q = (0)(1<sup>n</sup>)(2<sup>n</sup>)

右端是种子 (1,k + 1) 的第 2 项。它[在两域均标准](Proof/R5IBThresholdCap.lean#L22-L29)。由底行向上，在第 r 行，后两列分别取值 k − r 和 (k − r)(k − r + 1)/2，直到 r = k − 2。因此两列的父链深度始终分别为 1 和 2，[矩阵高度](Proof/R5IBThresholdCap.lean#L68)为 k − 1。

称串 x 有活动位置，是指展开时存在活动行和坏根，活动行可以为 0。记 I(x,m)、E(x,j) 为两种展开的子项，R 表示合法串的展开秩。对 [P,Q) 内的每个有活动位置的共同标准串 x，考虑下式

**存在 j，使所有 m 都满足 R<sub>I</sub>(I(x,m)) &lt; R<sub>B</sub>(E(x,j))。**

这里 j 可以随 x 变化。定理 [`native_test`](Proof/R5IBThresholdNative.lean#L22) 证明，此条件对所列各点成立，当且仅当整个 [P,Q) 中的所有共同标准矩阵都满足严格秩比较。

判据由三步得到。

1. [固定下标](Proof/R5IBThresholdGap.lean#L11-L22)。有活动位置时，普通子项的秩严格递增且共尾。如果 R<sub>I</sub>(x) &lt; R<sub>B</sub>(x)，就能找出一个普通子项，其秩超过 R<sub>I</sub>(x)。反过来，统一的普通子项上界控制所有 IBMS 子项的后继秩，因而也控制它们的上确界。这个上界本身严格小于普通母项的秩。
2. [删去没有活动位置的末列](Proof/R5IBThresholdCriterion.lean#L50-L67)。这时两侧的秩在删尾后都各减去最后一个后继步。左端 P 有活动位置，普通秩是极限序数，所以删尾不会从区间内越过左端。重复此过程即可把严格比较归结到有活动位置的点。
3. [返回矩阵](Proof/R5IBThresholdCriterion.lean#L69)。两端在普通域内标准，因此可用普通秩的区间判定成员资格。对共同标准点，两侧展开秩分别等于相应矩阵的严格初段序型。

还可用[两列相互共尾](Proof/R5IBThresholdCriterion.lean#L18-L23)判等。在有活动位置的点上，两秩相等当且仅当对每个普通下标 j，都存在 IBMS 下标 m，使 R<sub>B</sub>(E(x,j)) ≤ R<sub>I</sub>(I(x,m))。

### 两个不同端点之间的比较

把普通端点改成 a，IBMS 端点改成 b。若 a 有活动位置且 b 非空，[`varying_index`](Proof/R5IBThresholdGap.lean#L26-L42) 证明 R<sub>I</sub>(b) ≤ R<sub>B</sub>(a) 等价于对每个 m 存在 j，使 R<sub>I</sub>(I(b,m)) &lt; R<sub>B</sub>(E(a,j))。此处 j 可随 m 变化。当 a &lt; b 且二者共同标准时，这个非严格交叉界就能推出[闭区间内每个共同标准式的严格比较](Proof/R5IBThresholdGap.lean#L46-L62)。在左端用 IBMS 秩的严格递增性，在右端用普通秩的严格递增性。

取 n = 3。从 Q = (1,4,10) 取下标 2 得到 (1,4,9,16)，把末项降至 8 后取下标 1 得到 b = (1,4,9,7,12)。两侧都能沿这条路径下降，且在 b 上两种展开对每个参数都相同。[`fourth` 和 `fifth`](Proof/R5IBThresholdHigh.lean#L18-L58) 还给出末项分别在 1 到 16 和 1 到 12 之间的两族共同标准串。令 a = (1,4,9)。[`tip_criterion` 和 `tip_interval`](Proof/R5IBThresholdGap.lean#L73) 给出这个具体区间上逐项比较的等价式及其推论，后者以逐项界为前提。

## 从左端点得到一般严格界

令 2 ≤ d ≤ k − 2，在 0-Y 中取

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/general-dark.svg">
    <img alt="A = (1,k,k+d,k)，b = k(k−1)/2 + 1，S = (1,k,k+d,k−1,b,b+d,b)" src="equations/general-light.svg">
  </picture>
</p>

[`StrictPath.common`](Proof/R5IBPath.lean) 证明两种规则都能生成 A，并给出了从 A 到 S 的普通严格下降。对任意合法串，[`greedy_iff_strict`](Proof/R5IBPathBase.lean) 把来源筛查中的贪心路径与普通的非空有限展开路径联系起来。

[`choice` 与 `unique`](Proof/R5IBGap.lean#L14-L24) 确定正参数下选出的冻结集。按 [`identity`](Proof/R5IBGap.lean#L25)，所有 m ≥ 0 都有 I(A,m + 1) = E(S,m)。这里 I 表示指定 IBMS 操作，E 表示普通 BMS 操作。再用零号子项与正参数子项的前缀关系，得到

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/source-dark.svg">
    <img alt="ρ_I(A) ≤ ρ_B(S) &lt; ρ_B(A)" src="equations/source-light.svg">
  </picture>
</p>

[`native`](Proof/R5IBGapMatrix.lean#L95) 给出补零矩阵的原生形式。四列依次为 k − 1 个零、k − 1 个一、一个二接 d − 1 个一并补足零、k − 1 个一。取 k = n + 1、d = 2 就得到 [`native_endpoint`](Proof/R5IBGapMatrix.lean#L104)。

## 严格性延伸到一个闭区间

沿用 2 ≤ d ≤ k − 2 和 A = (1,k,k + d,k)。记 H = A ⌢ (3)，这里的 3 是在 0-Y 串末尾添加的一项。端点用 [`encodeRaw`](Proof/R5IBPriceNative.lean#L30-L31) 转为矩阵。两端在两套规则下都标准，并且

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/three-dark.svg">
    <img alt="ρ_I(H) &lt; ρ_B(A)" src="equations/three-light.svg">
  </picture>
</p>

证明先用 [`right_path`](Proof/R5IBPricePath.lean#L105) 找到一个串 s，满足 ρ<sub>I</sub>(A) ≤ ρ<sub>B</sub>(s)。从 A 作非空的普通展开可以到达 s ⌢ (3,k + 3,k + d + 3,k + 3,7)。截去尾部保留 s ⌢ (3)，仍严格低于 A。

接下来比较两边同时添一项 3 后的秩。[`put_I`](Proof/R5IBTreeChoice.lean#L68) 核对局部平移后冻结、来源查验与最小选择在拼接处的行为。[`three_compare`](Proof/R5IBPriceThree.lean#L99) 对展开下标归纳，得到 ρ<sub>I</sub>(H) ≤ ρ<sub>B</sub>(s ⌢ (3))。连同前面的严格路径就得到所需的端点不等式。

对共同标准矩阵 x，若 A ≤ x ≤ H，两侧分别利用本域内的单调性即得 ρ<sub>I</sub>(x) &lt; ρ<sub>B</sub>(x)。见 [`sandwich_matrix`](Proof/R5IBPriceRank.lean#L73) 和 [`native_three`](Proof/R5IBPriceNative.lean#L30)。取 d = 2、k = n + 1，就得到原问题中每个 n ≥ 3 的左端点及这一段闭区间。

## 再延伸至末尾为 3 和 5 的点

令 H<sub>5</sub> = A ⌢ (3,5)。从 A ⌢ (4) 出发，[`five_common`](Proof/R5IBPriceFive.lean#L61) 分别给出到 H<sub>5</sub> 的两套生成路径。前面普通路径的终点有前缀 s ⌢ (3,k + 3)。沿普通展开把最后一项降到 5，就得到 s ⌢ (3,5)，仍严格低于 A。

在拼接处用 [`root_compare`](Proof/R5IBPriceRoot.lean#L78) 和 [`five_compare`](Proof/R5IBPriceRoot.lean#L155) 比较两种展开，得到

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/five-dark.svg">
    <img alt="ρ_I(H₅) ≤ ρ_B(s ⌢ (3,5)) &lt; ρ_B(A)" src="equations/five-light.svg">
  </picture>
</p>

由此，[`native_five`](Proof/R5IBPriceFive.lean#L91) 证明两个端点均共同标准，闭区间 [A,H<sub>5</sub>] 中每个共同标准矩阵都满足严格秩不等式。

## 末尾添加 4 的严格区间

先考虑只添一个 4 的情形。图中 P 和 H 在下文分别记为 A 和 H₄。

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/endpoints-dark.svg">
    <img alt="P = (1, n+1, n+3, n+1)，H = P ⌢ (4)" src="equations/endpoints-light.svg">
  </picture>
</p>

取 d = 2、k ≥ 4，令 A = (1,k,k + 2,k)，H₄ = A ⌢ (4)。证明的关键是找到一个普通标准式，它的秩同时控制 H₄ 的所有 IBMS 子项，并且严格小于 A 的普通秩。

**确定冻结后的展开。** 记 Z = (3,k + 3,k + 5,k + 3,7)。[`left_path`](Proof/R5IBPriceSource.lean#L209) 证明从 H₄ 经普通展开可达 A ⌢ Z。[`choice`](Proof/R5IBPriceChoice.lean#L75) 确定参数 1 时选中的冻结集恰为 {(1,2)}。由 [`identity`](Proof/R5IBPriceChoice.lean#L91-L93)，对所有 m ≥ 0 都有

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/four-source-dark.svg">
    <img alt="I(H₄,m + 1) = E(A ⌢ Z,m)." src="equations/four-source-light.svg">
  </picture>
</p>

**换掉前缀。** 由 [`right_path`](Proof/R5IBPricePath.lean#L105-L107) 选择 s，使 ρ<sub>I</sub>(A) ≤ ρ<sub>B</sub>(s)，而 A 经非空的普通展开路径到达 s ⌢ Z。要在上式中把 A 换成 s，必须控制后来每一次复制的父边和每个标签的位置。

- [`finite_embedding`](Proof/R5IBLiftEmbedding.lean#L121-L126) 给有限多个标签同时赋予严格保序的序数值，并保留指定界以下的标准秩。[`source_path`](Proof/R5IBLift.lean#L132) 用这些值传递普通展开的来源路径。
- [`ready_child`](Proof/R5IBFour.lean#L15-L25) 在实际选择的子项上核对低行和标签。[`rebuild_body`](Proof/R5IBTreeRebuild.lean#L150) 重建复制出的子树。[`parallel_front`](Proof/R5IBFour.lean#L47-L59) 保留原有兄弟子树，把末叶值减一，再沿祖先链逐层接回去。
- [`rebuild`](Proof/R5IBFour.lean#L61-L66) 合并这两部分。[`rebuild_copies`](Proof/R5IBPriceAlign.lean#L250-L259) 同时给出普通复制与选中冻结集后复制所需的性质。于是 [`replace`](Proof/R5IBPriceInduction.lean#L82) 可以按右侧普通展开秩归纳，比较每个正参数的子项。

**取共同上界。** 零号子项是正参数子项的前缀。[`common_bound`](Proof/R5IBPriceRank.lean#L57-L61) 和 [`four_bound`](Proof/R5IBPriceFour.lean#L37-L41) 因而给出

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/four-dark.svg">
    <img alt="ρ_I(H₄) ≤ ρ_B(s ⌢ Z) &lt; ρ_B(A)." src="equations/four-light.svg">
  </picture>
</p>

最后的严格号来自 A 到 s ⌢ Z 的非空普通路径。取 k = n + 1，[`native_four`](Proof/R5IBFour.lean#L93-L97) 把结论写成原生矩阵上的 [`StrictInterval`](Proof/R5IBPriceNative.lean#L11-L14)。它包含两个端点的共同标准性，以及区间内每个共同标准矩阵的严格秩不等式。

## 重复添加 4 与新的右端

令 k = n + 1，P = (1,k,k + 2,k)。用 P(4)<sup>m</sup> 表示在 P 的末尾连续添加 m 个 4。下文的秩先在合法串上比较，最后才用两域的生成证明转回矩阵秩。

**一个上界控制所有重复次数。** [取普通串 s](Proof/R5IBMorePath.lean#L33)，使 P 的 IBMS 秩不超过 s 的普通秩，并且 P 经非空普通路径到达 y = s ⌢ (3,k + 3,k + 6)。令 C = (3,k + 3,k + 5,k + 3)。

- 对 T = P(4)<sup>m</sup>，T 后再添一个 4 的所有正参数 IBMS 子项，都来自[同一个普通来源串](Proof/R5IBMoreSource.lean#L59)。它是在 T 后接 C 和 m + 1 个 7 得到的。
- 从 y 可经[普通路径](Proof/R5IBMorePath.lean#L102)得到 s 后接任意多份相同的块，每块由 C 后接指定数目的 7 组成。用这些块[逐次比较](Proof/R5IBMoreRank.lean#L55-L91)，得到所有已生成的 P(4)<sup>m</sup> 的 IBMS 秩都不超过 y 的普通秩。
- 取 n = 3 时的 P(5)，或 n ≥ 4 时的 P(4,5)。它的[两侧第 m 个子项](Proof/R5IBMoreNative.lean#L12-L17)分别为 P(4)<sup>m</sup> 或 P(4)<sup>m+1</sup>。每一项都严格小于下一项，故各项的后继秩也受 y 的普通秩控制。严格号来自 P 到 y 的非空普通路径。

**为什么 n = 3 要分开写。** 此时 P(4,t) 在 t ≥ 5 时比 P(5) 的每个子项都大，却比 P(5) 小。若它在任一侧标准，这就与该侧的秩递推矛盾。[`three_not_generated`](Proof/R5IBMoreWindow.lean#L10) 在两侧分别证明了这一点。

**再从 5 推到 6。** 当 n ≥ 4 时，P(4,6) 也是[共同标准串](Proof/R5IBMoreSixPath.lean#L72)。普通侧取 s 后接 C 和 (8,5)，这是从 y [普通可达](Proof/R5IBMoreSixPath.lean#L79)的串。用[成对的块](Proof/R5IBMoreBlocks.lean#L15-L21)记下两侧的前缀、末端标签和普通路径。非空标签每次展开后，[`Blocks.paid`](Proof/R5IBMoreLabels.lean#L9) 都能重新给出一对块，并使右侧普通秩严格下降。标签为空时，退回前一对，再由[普通路径](Proof/R5IBMorePlan.lean)容纳末块。这给出[按右侧秩的归纳](Proof/R5IBMoreLabels.lean#L47)和[端点比较](Proof/R5IBMoreSix.lean#L23-L59)。

[`native_closed`](Proof/R5IBMoreSix.lean#L77-L81) 把两种端点统一写成 H。在原生矩阵上有 ρ<sub>I</sub>(H) + ω ≤ ρ<sub>B</sub>(P)。结合半开区间判据，[`remaining`](Proof/R5IBMoreWindow.lean#L53) 把待证的统一上界条件限制到 H 之后的活动点。

## 两类重复与共同的普通上界

设 k = n + 1 ≥ 5，P = (1,k,k + 2,k)。记 P 后接数字串 w 为 P ⌢ w。下表列出的两个端点均在两侧实际生成，且两种展开给出同一串。括号外的幂表示重复次数。

| 端点 | 下标 i 的子项 | 普通上界的证明 |
| --- | --- | --- |
| [P ⌢ (4,6,5)](Proof/R5IBNextInterval.lean#L10-L27) | P ⌢ (4,6)<sup>i+1</sup> | [`uniform_pairs`](Proof/R5IBNextCompare.lean#L96) |
| [P ⌢ (4,6,7)](Proof/R5IBNextRowsInterval.lean#L10-L28) | P ⌢ (4) ⌢ (6)<sup>i+1</sup> | [`uniform_rows`](Proof/R5IBNextRowsCompare.lean#L66) |

在第一行，[每添一对 (4,6)](Proof/R5IBNextCompare.lean)，就在普通侧沿一段可达路径构造对应的块。在第二行，根 4 可以带任意多个叶 6。[`Rows`](Proof/R5IBNextRows.lean#L9-L20) 记录各个根的叶数和附带的标签。相邻两组的叶数只能减少或保持不变。叶数相等时，后一个普通标签须能从前一个标签下降得到。[对标签及末叶的比较](Proof/R5IBNextRowsPay.lean)和[普通路径的构造](Proof/R5IBNextRowsCompare.lean)将整个比较归结为普通秩的下降归纳。

在每一行中，都有一个从 P 经非空普通路径到达的 z，使所有子项的 IBMS 秩不超过 z 的普通秩。第 i 个子项是第 i + 1 个子项的真前缀，因此各子项的 IBMS 秩都严格小于这个固定上界。对各子项的后继秩取上确界，得到端点的 IBMS 秩**不超过** z 的普通秩，后者严格小于 P 的普通秩。详见 [`first_cost`](Proof/R5IBNextInterval.lean#L28) 和 [`rows_cost`](Proof/R5IBNextRowsInterval.lean#L29)。

另有一个[共同标准性定理](Proof/R5IBNextEnds.lean#L101)。当 1 ≤ t ≤ k + 5 时，P ⌢ (4,t) 在两侧都标准。对 t = 7，[`origin_seven`](Proof/R5IBNextOrigin.lean#L42-L45) 给出确定的冻结方案及逐项公式。其下标 m + 1 的 IBMS 子项，恰是 P ⌢ (4,6,k + 6,k + 8,k + 6,10,14) 的下标 m 的普通子项。从该来源出发，还可以证明更大的闭段。

## 从附加 4 和 7 得到的闭区间

令 k = n + 1 ≥ 5，P = (1,k,k + 2,k)，H = P ⌢ (4,7)。在上面的普通来源公式中，来源串本身延长了 P。要把 H 的 IBMS 秩压到 P 的普通秩之下，关键是找到另一个普通串 Z，使所有正参数都能用它比较。

取[底串 s](Proof/R5IBMorePath.lean#L33)，令 C = (3,k + 3,k + 5,k + 3)，并取

```
Z = s ⌢ C ⌢ (7,9,k+9,k+11,k+9,13,17)
```

[上界的构造](Proof/R5IBSevenTag.lean#L220)同时给出 ρ<sub>I</sub>(P) ≤ ρ<sub>B</sub>(s) 和 ρ<sub>B</sub>(Z) &lt; ρ<sub>B</sub>(P)。这里对中间合法串使用展开秩。由[子项公式](Proof/R5IBSevenInitial.lean)，对任意 m ≥ 0，H 的第 m + 1 个 IBMS 子项在 P 后以 4 开头。Z 的第 m 个普通子项在 s ⌢ C 后以 7 开头，接下来的各数也对应增加 3。

[归纳命题](Proof/R5IBSevenCompare.lean#L54)允许左侧后缀包含任意多个[以 4 开始的块](Proof/R5IBSevenChunks.lean#L9)。每块中 4 后面的数都大于 4，若有第一个数，它至多是 6。右侧允许部分子树由已配对的标签代表。每一步都降低右侧普通展开秩，分别处理[块首的 4](Proof/R5IBSevenGrove.lean#L180)、[末标签](Proof/R5IBSevenRenew.lean#L55)、[差为 2 的可见位置](Proof/R5IBSevenFront.lean#L56)及[更大的差](Proof/R5IBSevenWide.lean#L32)。

于是每个正参数子项的 IBMS 秩都不超过对应普通子项的秩。[`cost`](Proof/R5IBSevenInterval.lean#L10) 对全部参数使用同一个 Z，所以 ρ<sub>I</sub>(H) ≤ ρ<sub>B</sub>(Z) &lt; ρ<sub>B</sub>(P)。[转回原生矩阵](Proof/R5IBSevenInterval.lean#L37)后，结合活动位置的秩间隔，得到 ρ<sub>I</sub>(H) + ω ≤ ρ<sub>B</sub>(P)。

## 两种含 7 的重复后缀

取 n ≥ 4，k = n + 1。下标 i 从 0 开始。两个右端的每个 IBMS 子项都与同下标的普通子项相同，后缀的重复方式有所区别。

| 在 P 后添加 | 第 i 个子项在 P 后的部分 | 对所有重复次数都有效的上界 |
| --- | --- | --- |
| 4, 7, 5 | [重复 i + 1 次 (4,7)](Proof/R5IBSevenLimit.lean#L21-L26) | [`uniform_pairs`](Proof/R5IBSevenBanks.lean#L37) |
| 4, 7, 8 | [一个 4 后接 i + 1 个 7](Proof/R5IBSevenLayersInterval.lean#L23-L27) | [`uniform`](Proof/R5IBSevenLayersUniform.lean#L47) |

每行都存在 P 的一个普通真后裔 Z，所有这些子项的 IBMS 秩都不超过 Z 的普通秩。第一行通过[任意多块的比较](Proof/R5IBSevenBanks.lean#L9)处理。第二行中，重复的 7 有同一个父点。用[带指定挂点的比较](Proof/R5IBSevenLayersCompare.lean)，可以把一个 4 和 i 个 7 对应到普通侧的一个 7 和 i 个 11，前面保留固定的底串和上文的 C。再由[普通路径和保祖先的跳列比较](Proof/R5IBSevenLayersUniform.lean#L17-L31)把所有 i 放在同一上界下。[重新挂接的秩界](Proof/R5IBSevenShift.lean#L45)处理指定挂点已经在树内的情形。

每个子项都是下一项的真前缀。因此，每项的 IBMS 秩都严格小于下一项的 IBMS 秩，后者至多为 Z 的普通秩。取各项后继秩的上确界得到 ρ<sub>I</sub>(H) ≤ ρ<sub>B</sub>(Z)。再用 Z 是 P 的普通真后裔，才有 ρ<sub>I</sub>(H) &lt; ρ<sub>B</sub>(P)。[转回矩阵并应用秩间隔](Proof/R5IBSevenLayersInterval.lean#L51-L73)，即得整个闭段的结论。

## 从等差链得到附加 4 和 8 的闭区间

设 n ≥ 4，令 H = P ⌢ (4,8)。[第 i 个 IBMS 子项](Proof/R5IBSevenDeepUniform.lean#L64)恰在 P 后接等差链 4, 7, 10, …, 4 + 3i。与重复一个固定块相比，这族子项中的父子链长度没有共同的有限上界。

为同时比较所有长度，证明引入一对[递归定义的森林](Proof/R5IBSevenDeep.lean#L9-L15)。左侧从 1 起，沿每条高分支的边加 3。右侧从 3 起，对应的边加 4。每个节点都可以有多个这样的孩子，之后还可以接一个满足 `Low` 的后缀。左侧使用实际的 IBMS 展开，在非根叶处按[来源公式](Proof/R5IBSevenDeepSource.lean#L61)处理。[秩比较归纳](Proof/R5IBSevenDeepCompare.lean#L82)允许任意有限深度。

对上面的单链，右侧在固定的 s ⌢ C 后接 7, 11, 15, …, 7 + 4i。[普通路径和跳列比较](Proof/R5IBSevenDeepUniform.lean#L29-L62)给出 P 的同一个普通真后裔 Z，所有长度的 IBMS 秩都不超过 Z 的普通秩。每项又严格低于下一项，所以各项的后继秩也都不超过 Z 的普通秩。于是 ρ<sub>I</sub>(H) ≤ ρ<sub>B</sub>(Z) &lt; ρ<sub>B</sub>(P)。[闭区间定理](Proof/R5IBSevenDeepInterval.lean#L31-L53)还给出跨端点至少为 ω 的间隔。

## 三列矩阵和共同下降路径

对 <i>k</i> ≥ 4，若 1 ≤ <i>t</i> ≤ <i>k</i>(<i>k</i> + 1)/2，则 (1,<i>k</i>,<i>t</i>) [在两域都标准](Proof/R5IBThreshold.lean#L10-L26)。取 <i>k</i> = 4 时，<i>t</i> 依次取 7、8、9、10，得到的矩阵末列依次为 `(2,1,1)`、`(2,2)`、`(2,2,1)`、`(2,2,2)`，省略列末的零。这四个点的两种[单步展开](Proof/R5IBThreeColumns.lean#L22-L47)在每个参数下相同。

从这四个点中的前两个可以沿两种规则到达下列共同标准串。每条路径都含至少一步普通展开，因而终点的普通秩严格较小。

- 从 (1,4,7) 出发，取参数 2 后降低末值，得到 [<i>t</i> 从 1 至 18 的全部 (1,4,6,10,13,<i>t</i>)](Proof/R5IBSupportPath.lean#L39-L49)。
- 从 (1,4,8) 出发，先取参数 2 得 (1,4,7,10)，再取参数 2，截尾并降低末值，得到 [<i>t</i> 从 1 至 25 的全部 (1,4,7,9,13,17,20,<i>t</i>)](Proof/R5IBSupportPath.lean#L51-L61)。
