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

#### 第五项 · [文献检索与首次 Lean 形式化声明](linearBound-priority.md)

据我们所知，`linearBound` 是首个公开的 Lean 4 完整证明，对每个固定整数 $d\ge3$，无条件地证明上述 $G_d(X)\gg_d X/\log X$。截至 2026-12-27，所查公开资料中未发现更早的等价 Lean 证明。经典二次型素数计数结合奇偶性引理即可推出该下界，数学命题的首次提出仍待查证。

#### [Literature review and first Lean formalization statement](linearBound-priority.md#english)

To the best of our knowledge, `linearBound` is the first publicly available complete Lean 4 proof that, for each fixed integer $d\ge3$, the count of elements of $\mathbb Z[\sqrt{-d}]$ of norm at most $X$ that are sums of two irreducibles but not sums of two prime elements is unconditionally $\gg_d X/\log X$. Our review through 2026-12-27 found no earlier equivalent Lean proof. Classical prime counts for quadratic forms and a parity argument yield the bound. Mathematical priority remains open.

[检索范围与参考文献 · Sources and scope](linearBound-priority.md#references) · [第五项源码 · Source](../independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L666)

以上声明只涉及第五项。其余四项的优先权另行评估。  
This statement applies only to the fifth theorem. Priority for the other four remains under review.
