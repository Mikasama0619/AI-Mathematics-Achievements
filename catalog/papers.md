# 从论文到 Lean · Papers and formal statements

[首页 / Home](../README.md) · [数学主题 / Subjects](topics.md) · [核验说明 / Verification](README.md)

按作者姓氏查找。每条链接指向具体的 Lean 命题。论文中的其他结论、完整证明路线和优先权需分别核对。

*Browse by author. Each link opens a specific Lean statement. Verification applies to the archived version and scope shown here.*

| 作者 / Authors | 形式化范围 / Scope | 核验 / Verification |
|:--|:--|:--|
| James Maynard | [固定非零余类与方便因子 · Fixed residue classes](#maynard) | 本地研究快照 · Local snapshot |
| Paul Pollack | [等次不可约多项式之和 · Polynomial Goldbach](#pollack) | 官方验收 · Accepted |
| Bjorn Poonen, Edward F. Schaefer, Michael Stoll | [指数 (2,3,7) 的显式上界 · Explicit bound](#pss) | 官方验收 · Accepted |
| Michael Stoll | [指数 (5,5,17) 的非平凡本原解 · Primitive solutions](#stoll) | 预检与公理审计 · Preflight and axiom audit |

<a id="maynard"></a>

## James Maynard

[Primes in arithmetic progressions to large moduli I: Fixed residue classes](https://arxiv.org/abs/2006.06572)

第一项均值估计的模数指数为 $1/2+δ$，其中 $0<δ<1/42$，还需满足因子区间条件。第二项例外集估计使用 $0<δ<1/55$。本版本保留本地检查记录，平台收录的是另一位贡献者的版本。

*The first estimate approaches 11/21 from below for moduli with a suitable divisor. The exceptional-set estimate has a separate range. The platform accepted a different submission.*

[Lean · 两项命题](../goldbach/frontier-proofs/L-goldbach-maynard-2025-fixed-residue-11over21-convenient-divisors/lean/Conjectures/Goldbach/Maynard2025FixedResidue11over21ConvenientDivisors.lean) · [研究快照 / Snapshot](../goldbach/frontier-proofs/L-goldbach-maynard-2025-fixed-residue-11over21-convenient-divisors/)

<a id="pollack"></a>

## Paul Pollack

*On polynomial rings with a Goldbach property* · Theorem 1

取数域的整数环为系数环。每个非常数多项式都能写成两个与它同次数的不可约多项式之和。

*This specialization to rings of integers of number fields preserves the degree of both irreducible summands.*

[Lean · 数域特例](../goldbach/lean/Conjectures/Goldbach/AntOkpolyPollackEqualDegreeTwoIrreducibles.lean) · [验收目录 / Accepted](accepted.md)

<a id="pss"></a>

## Bjorn Poonen, Edward F. Schaefer & Michael Stoll

[Twists of X(7) and primitive solutions to x² + y³ = z⁷](https://math.mit.edu/~poonen/papers/pss.pdf)

若 $x,y,z$ 两两互素且均为大于 1 的自然数，三个幂中有一项等于另两项之和，则三者均不超过 **902,576,261,010,649**。这里证明显式上界，论文给出了完整分类。

*For pairwise coprime bases greater than one, the bound covers all three additive arrangements. The accepted archive records compilation and independent replay of 128 modules.*

[Lean · 显式上界](../goldbach/frontier-proofs/L-goldbach-fct-cube7/lean/Conjectures/Goldbach/FctCube7.lean) · [官方验收版 / Accepted](../goldbach/frontier-proofs/L-goldbach-fct-cube7/) · [独立版本 / Local version](../goldbach/frontier-proofs/L-goldbach-fct-cube7-dot/)

<a id="stoll"></a>

## Michael Stoll

[Chabauty without the Mordell-Weil group](https://arxiv.org/abs/1506.04286) · Theorem 8.8

取指数 17，对应结论为 $x^5+y^5=z^{17}$ 无非平凡本原整数解。入口文件还列出 Dahmen 与 Siksek 的工作及复用的社区模块。

*The Lean result covers the generalized Fermat consequence for exponent 17. The archive includes a local preflight report and an axiom audit.*

[Lean · 指数 17](../goldbach/frontier-proofs/L-goldbach-anon16-fermat5p17/lean/Conjectures/Goldbach/Anon16Fermat5p17.lean) · [预检 / Preflight](../goldbach/frontier-proofs/L-goldbach-anon16-fermat5p17/verification/preflight.json) · [公理审计 / Audit](../goldbach/frontier-proofs/L-goldbach-anon16-fermat5p17/verification/audit.log)
