# IBMS 与普通 BMS 的秩比较

Phyrion 的 IBMS 取 [0-Y Assistant](https://0y.googology.top/) 第三档「无提升(1,4,9,13,9提升)」`direct-i-mode`，用精确整数，搜索不设时间或资源上限。普通 BMS 采用 BM4 的完整坏部展开。

## 共同标准矩阵的秩

**同一矩阵 $`x`$ 若在两边都能从种子经有限次展开生成，则 $`\rho_I(x)\leq\rho_B(x)`$。** 这是 Lean 定理 [`ZeroY.IBMS.first_question`](Proof/R5IBOrderFinal.lean)。

记两套规则各自生成的矩阵域为 $`I`$ 和 $`B`$。秩是严格初段的序型

```math
\rho_D(x)=\operatorname{otp}\{y\in D\mid y<x\},\qquad D\in\{I,B\}.
```

只有比较点要求共同标准。每边都计入本域内严格小于 $`x`$ 的全部标准矩阵。

## 半开区间内是否处处严格

对正整数 $`n`$，考虑半开区间

```math
[(0)(1^n)(2,1)(1^n),\ (0)(1^n)(2^n)).
```

每对圆括号表示一列，$`1^n`$、$`2^n`$ 表示列内重复 $`n`$ 次。若要求其中每个共同标准点都满足 $`\rho_I(x)<\rho_B(x)`$，**$`n=2`$ 的左端点就是反例。** 这时两端分别为

```math
L=(0)(1,1)(2,1)(1,1),\qquad U=(0)(1,1)(2,2).
```

两端都共同标准，$`L<U`$ 且 $`\rho_I(L)=\rho_B(L)`$。实际上，在以 $`U`$ 为上界的整个闭初段中，两域逐点相同。见 [`Strict.n2_counterexample` 与 `Strict.n2_not_strict`](Proof/R5IBStrict.lean)。

**对每个 $`n\ge 3`$，左端点均共同标准且满足严格不等式。** 见 [`Gap.native_endpoint`](Proof/R5IBGapMatrix.lean#L104)。[一般定理](DEFINITIONS.md#从左端点得到一般严格界)同时覆盖了第三列为一个二接多个一的情形。限制到 $`n\ge3`$ 后，整个半开区间的严格性仍待判定。

[定义与证明导读](DEFINITIONS.md) · [来源与版本](SOURCES.md) · [构建与核验](BUILD.md) · [Lean 证明](Proof/)
