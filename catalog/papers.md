# 从论文到 Lean · Papers and formal statements

[首页 / Home](../README.md) · [数学主题 / Subjects](topics.md) · [核验说明 / Verification](README.md)

## 逐项溯源 · Source register

每项都可以打开 **Lean 源码** 和 **研究台题面**。按研究台和主题分组，表内注明实际证明的范围。查找人名请使用下方作者索引。

| 按题面与源码查阅 / Index | 记录 / Entries |
|:--|--:|
| [素数表示与分析工具 · Prime representations](sources/representations.md) | 15 |
| [整数环与多项式 · Rings and polynomials](sources/rings.md) | 18 |
| [筛法与组合估计 · Sieves and combinatorics](sources/estimates.md) | 26 |
| [经典界与推论 · Estimates and implications](sources/comparison.md) | 26 |
| [单点零点分析 · Triangle Log Saving](sources/triangle.md) | 24 |
| [函数域反例 · Twin Primes](sources/twin.md) | 2 |
| [EH 矩 · EH moments](sources/eh.md) | 9 |

**如何阅读**　33 项有研究台指定论文，另 68 项补充了相关文献、讲义或项目材料。还有 2 项仅追到平台讨论，17 项仅确认题面，尚未找到可核对的单独论文。相关资料可能只提供研究背景、数值输入或证明工具。反例仅针对链接中的冻结命题。

*The register covers 120 tasks. It distinguishes assigned references, related literature, project notes and unresolved attributions. A source link does not imply that the whole paper was formalized. Task publishers and paper authors are listed separately.*

[前沿项目 · 4 题 5 版](../goldbach/frontier-proofs/) · [独立研究 · 5 项定理](#independent) · [核验状态](README.md)

<details>
<summary>作者与资料索引 · Authors and sources</summary>

**[素数表示与分析工具 · Prime representations](sources/representations.md)**　David J. Platt / Alessandro Languasco、Alessandro Zaccagnini / Niels Henrik Abel / G. H. Hardy、J. E. Littlewood / Angel V. Kumchev、J. Y. Liu / John O. Kiltinen、Peter B. Young / Émile Lemoine / Andrew Granville / Tomás Oliveira e Silva、Siegfried Herzog、Silvio Pardi / Mizuki Akeno / James Maynard / Yıldırım Akbal、Ahmet M. Güloğlu / Hongze Li / D. Tolev

**[整数环与多项式 · Rings and polynomials](sources/rings.md)**　Eckford Cohen / Hans Rademacher / Abílio Lemos、Anderson Luís Albuquerque de Araujo / Paul Pollack / Abílio Lemos、A. L. A. de Araujo / Oliver Knill / Takayoshi MITSUI / Otto Körner / G. J. Rieger / Jim Coykendall、Chris Spicer / P. Pollack、L. Troupe

**[筛法与组合估计 · Sieves and combinatorics](sources/estimates.md)**　Ilya D. Shkredov / Václav Chvátal / Niels Henrik Abel / Tiberiu Popoviciu / Hugh L. Montgomery、Robert C. Vaughan / Paul Erdős、Wolfgang H. J. Fuchs / A. Page / Nicolaas G. de Bruijn / Tikao Tatuzawa / Alexander A. Buchstab / August Ferdinand Möbius / Alan Baker / Pál Turán / G. H. Hardy、J. E. Littlewood / Imre Z. Ruzsa / Wacław Sierpiński / Paul Erdős、Mark Kac / Jean Bourgain、Nets Hawk Katz、Terence Tao / Enrico Bombieri / J. A. Dias da Silva、Y. O. Hamidoune / Erhard Schmidt

**[经典界与推论 · Estimates and implications](sources/comparison.md)**　R. E. A. C. Paley / K. F. Roth / Wolfgang M. Schmidt / Pál Turán / Tom Barnet-Lamb、David Geraghty、Michael Harris、Richard Taylor / Jean-Marc Deshouillers、Henryk Iwaniec / Hugh L. Montgomery / Jean Bourgain、Ciprian Demeter、Larry Guth / Hugh L. Montgomery、Robert C. Vaughan / G. H. Hardy、J. E. Littlewood / Trevor D. Wooley / D. A. Burgess / B. M. Wilson / Gregory A. Freiman / Gábor Halász / Andrew Granville、Kannan Soundararajan / Henry H. Kim、Peter Sarnak（附录二） / Martin Kneser / Jared Duker Lichtman、Alexandru Pascadi / Dorian Goldfeld / Jitsuro Nagura / Srinivasa Ramanujan / Misha Rudnev、Sophie Stevens

**[单点零点分析 · Triangle Log Saving](sources/triangle.md)**　Ofir Gorodetsky, Kaisa Matomäki, Maksym Radziwiłł, Brad Rodgers / ShueiTsuki / André Weil

**[函数域反例 · Twin Primes](sources/twin.md)**　nap / Zhengwang Luo、Changlong Du、HY Wang

**[EH 矩 · EH moments](sources/eh.md)**　hanx（笔记） / D. H. J. Polymath（背景）

</details>

## 重点论文与项目 · Selected papers and projects

| 作者 / Authors | 形式化范围 / Scope | 核验 / Verification |
|:--|:--|:--|
| Abílio Lemos & Anderson Luís Albuquerque de Araujo | [首一多项式分拆 · Monic polynomials](#lemos) | 竞态结束 · Superseded |
| Yilin Liu | [陈氏定理显式下界 · Explicit Chen bound](#chen) | 条件性结果 · GRH |
| James Maynard | [固定非零余类与方便因子 · Fixed residue classes](#maynard) | 本地研究快照 · Local snapshot |
| Paul Pollack | [等次不可约多项式之和 · Polynomial Goldbach](#pollack) | 官方验收 · Accepted |
| Bjorn Poonen, Edward F. Schaefer, Michael Stoll | [指数 (2,3,7) 的显式上界 · Explicit bound](#pss) | 官方验收 · Accepted |
| Michael Stoll | [指数 (5,5,17) 的非平凡本原解 · Primitive solutions](#stoll) | 预检与公理审计 · Preflight and axiom audit |

<a id="lemos"></a>

### Abílio Lemos & Anderson Luís Albuquerque de Araujo

[An asymptotic formula for Goldbach’s conjecture with monic polynomials in ℤ&#91;θ&#93;&#91;x&#93;](https://doi.org/10.4064/cm6948-7-2016) · [预印本 Theorem 6](https://arxiv.org/pdf/1312.7295#page=8)

半整数基虚二次整数环上的首一多项式，次数至少为 2 时，可以分解为两个首一不可约多项式之和。这里验证的是存在性，原文还给出表示数的渐近式。

*The Lean proof treats existence in the half-integral basis case. The asymptotic count is outside its scope.*

[Lean · 存在性](../goldbach/lean/Conjectures/Goldbach/AntOkpolyLemosAraujoHalfIntegerMonic.lean) · [竞态记录 / Superseded](superseded.md)

<a id="chen"></a>

### Yilin Liu

[Chen’s theorem for every even integer under GRH](https://hexagonmath.org/pdf/2612.00047v1#page=1) · Theorem 1.1

仅对应定理的大范围定量部分。在 `PrimitiveZeroLine` 前提下，对偶数 $N ≥ 4 × 10^{18}$，有 $R_2(N) ≥ N/(1000 \log^2 N)$。沿用的模块名包含 Alpoge，论文 v1 署名为 Yilin Liu。

*This local archive covers the large-range inequality under GRH. The paper also treats smaller even integers.*

[题面 / Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-alpoge-liu-chen-explicit-large-range) · [源码与核验包 / Source and audit](../goldbach/frontier-proofs/L-goldbach-alpoge-liu-chen-explicit-large-range/)

<a id="maynard"></a>

### James Maynard

[Primes in arithmetic progressions to large moduli I: Fixed residue classes](https://arxiv.org/abs/2006.06572)

[研究台题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-maynard-2025-fixed-residue-11over21-convenient-divisors)引用推论 1.2 与 1.3。第一项均值估计的模数指数为 $1/2+δ$，其中 $0<δ<1/42$，还需满足因子区间条件。第二项例外集估计使用 $0<δ<1/55$。本版本保留本地检查记录，平台收录的是另一位贡献者的版本。

*The first estimate approaches 11/21 from below for moduli with a suitable divisor. The exceptional-set estimate has a separate range. The platform accepted a different submission.*

[Lean · 两项命题](../goldbach/frontier-proofs/L-goldbach-maynard-2025-fixed-residue-11over21-convenient-divisors/lean/Conjectures/Goldbach/Maynard2025FixedResidue11over21ConvenientDivisors.lean) · [研究快照 / Snapshot](../goldbach/frontier-proofs/L-goldbach-maynard-2025-fixed-residue-11over21-convenient-divisors/)

<a id="pollack"></a>

### Paul Pollack

[On polynomial rings with a Goldbach property](https://doi.org/10.4169/amer.math.monthly.118.01.071) · Theorem 1

取数域的整数环为系数环。每个非常数多项式都能写成两个与它同次数的不可约多项式之和。

*This specialization to rings of integers of number fields preserves the degree of both irreducible summands.*

[Lean · 数域特例](../goldbach/lean/Conjectures/Goldbach/AntOkpolyPollackEqualDegreeTwoIrreducibles.lean) · [验收目录 / Accepted](accepted.md)

<a id="pss"></a>

### Bjorn Poonen, Edward F. Schaefer & Michael Stoll

[Twists of X(7) and primitive solutions to x² + y³ = z⁷](https://math.mit.edu/~poonen/papers/pss.pdf)

[研究台题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-fct-cube7)把这篇论文列为背景，显式上界为平台设定的目标。若 $x,y,z$ 两两互素且均为大于 1 的自然数，三个幂中有一项等于另两项之和，则三者均不超过 **902,576,261,010,649**。这里证明显式上界，论文给出了完整分类。

*For pairwise coprime bases greater than one, the bound covers all three additive arrangements. The accepted archive records compilation and independent replay of 128 modules.*

[Lean · 显式上界](../goldbach/frontier-proofs/L-goldbach-fct-cube7/lean/Conjectures/Goldbach/FctCube7.lean) · [官方验收版 / Accepted](../goldbach/frontier-proofs/L-goldbach-fct-cube7/) · [独立版本 / Local version](../goldbach/frontier-proofs/L-goldbach-fct-cube7-dot/)

<a id="stoll"></a>

### Michael Stoll

[Chabauty without the Mordell-Weil group](https://arxiv.org/abs/1506.04286) · Theorem 8.8

[题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-anon16-fermat5p17)直接引用匿名手稿 [Uniform residual images, length-two Witt vectors and generalized Fermat equations](https://github.com/OurGoldbachProofs/beal-darmon-witt2-closures/blob/ce9656e2019f5da7479730cead8636c173e23d87/paper/main.tex#L143-L154)，手稿再引 Stoll 定理 8.8。取指数 17，对应结论为 $x^5+y^5=z^{17}$ 无非平凡本原整数解。入口文件还列出 Dahmen 与 Siksek 的工作及复用的社区模块。

*The Lean result covers the generalized Fermat consequence for exponent 17. The archive includes a local preflight report and an axiom audit.*

[Lean · 指数 17](../goldbach/frontier-proofs/L-goldbach-anon16-fermat5p17/lean/Conjectures/Goldbach/Anon16Fermat5p17.lean) · [预检 / Preflight](../goldbach/frontier-proofs/L-goldbach-anon16-fermat5p17/verification/preflight.json) · [公理审计 / Audit](../goldbach/frontier-proofs/L-goldbach-anon16-fermat5p17/verification/audit.log)

<a id="independent"></a>

## 独立研究 · Imaginary quadratic orders

[虚二次整环中的加法表示](../independent/algebraic-number-theory/quadratic-gap/) · [文献与优先权分析](../original-theorems/linearBound-priority.md#references)

以下五项为 Mikasama0619 与 AI 协作的同一研究项目，目前未确认逐条对应的外部原定理。王世强、武涛、T. Mitsui、P. Pollack 与 L. Troupe 的研究提供背景。第五项的数量级另可对照 D. A. Cox 与 A. Zaman 关于二次型表示素数的文献。

*These are project results. The literature review discusses related work and leaves mathematical priority open.*

| Lean | 范围 / Scope |
|:--|:--|
| [`classification`](../independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L342) | 无限性分类 · Classification |
| [`finiteBound`](../independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L186) | 统一计数 · Uniform count |
| [`quantitative`](../independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L217) | 显式下界 · Explicit estimate |
| [`realBound`](../independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L235) | 实数阈值 · Real cutoff |
| [`linearBound`](../independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L666) | 固定参数加强界 · Fixed-order bound |
