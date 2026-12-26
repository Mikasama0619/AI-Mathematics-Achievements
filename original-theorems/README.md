# 原创定理 · Original theorems

[首页](../README.md) / [分类目录](../catalog/) / [独立研究](../independent/)

这里记录由 Mikasama0619 与 AI 协作完成的定理。数学命题的首次提出、首次 Lean 形式化与证明核验分别记录。公开时间以仓库提交为据。

## 全球首创候选 · Priority under review

### 01　[虚二次整环中的加法表示](../independent/algebraic-number-theory/quadratic-gap/)

**代数数论**　·　2026-12-27　·　Lean 4.36.0　·　[五项核验通过](https://github.com/Mikasama0619/AI-Mathematics-Achievements/actions/runs/51985148416)

在 $\mathbb Z[\sqrt{-d}]$ 中，考虑能写成两个不可约元之和、却不能写成两个素元之和的元素。记范数不超过 $X$ 的这类元素数为 $G_d(X)$。

| 定理 | 贡献 | 角色 |
|:--|:--|:--|
| [classification](../independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L342) | 对全部正整数 $d$，这类元素有无穷多个当且仅当 $d\ge3$ | 分类主定理 |
| [finiteBound](../independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L186) | $G_d((n+2)^2)\ge\pi(n)-1$ | 统一计数主定理 |
| [linearBound](../independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L666) | 固定 $d$ 时，充分大的 $X$ 满足 $G_d(X)\ge C_d X/\log X$，其中 $C_d>0$ | 加强定理 |
| [quantitative](../independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L217) | 从 $n\ge4$ 起给出显式对数下界 | 计数推论 |
| [realBound](../independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L235) | 从 $X\ge36$ 起给出常数与 $d$ 无关的下界 | 实数范围推论 |

四项计数结论均假设 $d\ge3$。全组按一个项目归档。

**优先权记录**　[本仓库首次公开提交](https://github.com/Mikasama0619/AI-Mathematics-Achievements/commit/970fe21c9510c3de7d231b250d1f3357a6170a30) · [公理依赖摘录](../independent/algebraic-number-theory/quadratic-gap/audit.txt)

数学首创与首次 Lean 形式化均待进一步查证。核验确认五项陈述在所列环境下通过，不对全球优先权作出认定。

*The five results are verified in Lean. Priority for the mathematical statements and for their formalization remains under review.*
