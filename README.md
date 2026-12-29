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

**对每个 $`n\ge 3`$，从左端点到其 0-Y 串后添一个 3 的闭区间内，所有共同标准矩阵都满足严格不等式。** 记这两个端点的 0-Y 串为

```math
P=(1,n+1,n+3,n+1),\qquad H=P\frown(3).
```

两个端点均共同标准，且上端点的 IBMS 秩严格低于下端点的普通 BMS 秩。由此对每个共同标准的 $`P\le x\le H`$ 都有

```math
\rho_I(x)\le\rho_I(H)<\rho_B(P)\le\rho_B(x).
```

[`Price.native_n`](Proof/R5IBPriceNative.lean#L41) 直接给出矩阵结论。[一般定理](DEFINITIONS.md#严格性延伸到一个闭区间)还允许第三列为一个二接多个一。对 $`n\ge3`$ 的整个原半开区间，严格性仍待判定。

[定义与证明导读](DEFINITIONS.md) · [来源与版本](SOURCES.md) · [构建与核验](BUILD.md) · [Lean 证明](Proof/)
