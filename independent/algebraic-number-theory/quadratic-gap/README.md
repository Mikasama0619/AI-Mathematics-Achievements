# 虚二次整环中的加法表示 · Additive representations in imaginary quadratic orders

[首页](../../../README.md) / [独立研究](../../README.md) / 代数数论 · Algebraic number theory

在 $R_d=\mathbb Z[\sqrt{-d}]$ 中，哪些元素能写成两个不可约元之和，却不能写成两个素元之和？记这些元素的集合为 $G_d$。以 $N(a+b\sqrt{-d})=a^2+db^2$ 为范数，$G_d(X)$ 统计范数不超过 $X$ 的不同元素，每个元素仅计一次。

*We count elements that are sums of two irreducibles but not sums of two prime elements. The order need not be maximal, and d need not be squarefree.*

## 五项定理 · Five theorems

后四行均假设 $d\ge3$。$\pi(n)$ 计数不超过 $n$ 的有理素数。

| Lean | 主题 / Topic | 结论 / Result | 范围 / Range |
|:--|:--|:--|:--|
| [`classification`](QuadraticGap.lean#L342) | 无限性分类 · Classification | $G_d \text{ infinite} \iff d\ge3$ | 正整数 $d$ |
| [`finiteBound`](QuadraticGap.lean#L186) | 统一计数 · Uniform count | $G_d((n+2)^2)\ge\pi(n)-1$ | 自然数 $n$ |
| [`quantitative`](QuadraticGap.lean#L217) | 显式下界 · Explicit estimate | $G_d((n+2)^2)\ge n\log 2 / \log n-1$ | $n\ge4$ |
| [`realBound`](QuadraticGap.lean#L235) | 实数阈值 · Real cutoff | $G_d(X)\ge \sqrt X\log 2/(4\log X)$ | $X\ge36$ |
| [`linearBound`](QuadraticGap.lean#L666) | 固定参数加强界 · Fixed-order bound | $G_d(X)\ge C_d X/\log X$ | 固定 $d$，充分大的 $X$，$C_d>0$ |

## 证明路线 · Proof outline

当 $d=1,2$ 时，范数除法保证不可约元都是素元。当 $d\ge3$ 时，2 不可约，所有素元的范数均为奇数。把 2 加到一个奇范数不可约元上，就得到一个无法写成两素元之和的元素。

统一下界从每个奇素数构造一个元素。加强版用等差数列素数定理选取素数，再由二次互反律、格点抽屉原理和范数下降构造互异元素。最后一行允许常数和阈值随 $d$ 改变，第四行则对所有 $d\ge3$ 使用同一常数和阈值。

*The uniform bound uses every odd prime. The stronger fixed-order estimate uses primes in an arithmetic progression, a short lattice vector and descent on odd norms.*

## 核验 · Verification

[单文件源码](QuadraticGap.lean) · [核验摘录](audit.txt) · [Actions](https://github.com/Mikasama0619/AI-Mathematics-Achievements/actions/workflows/quadratic-gap.yml)

在本目录执行以下命令。Lean 4.36.0 和 Mathlib 版本均已固定。文件末尾及各定理后的公理检查覆盖全部五项。

```sh
lake update
lake exe cache get
lake env lean -o QuadraticGap.olean QuadraticGap.lean
```

独立研究项目，按一项收录。核验范围为 Lean 编译和公理依赖检查，不代表平台官方验收、独立内核重放或首创性认证。
