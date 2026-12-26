# 第五项定理的文献与优先权 · Literature and priority for linearBound

[原创定理专栏](README.md) · [Lean 源码 / Source](https://github.com/Mikasama0619/AI-Mathematics-Achievements/blob/970fe21c9510c3de7d231b250d1f3357a6170a30/independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L666) · [Actions](https://github.com/Mikasama0619/AI-Mathematics-Achievements/actions/runs/51985148416) · [English](#english) · [参考文献 / References](#references)

**检索截止 / Search cutoff**　2026-12-27　·　**Lean** 4.36.0　·　**Mathlib** [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)

## 中文

### 首次 Lean 形式化声明

> 据我们所知，这是首个公开的 Lean 4 完整证明，对每个固定整数 $d\ge3$，无条件地给出下述分离集合的 $X/\log X$ 量级下界。

令 $R_d=\mathbb Z[\sqrt{-d}]$，$N(a+b\sqrt{-d})=a^2+db^2$。记 $G_d(X)$ 为满足下列条件的**不同元素** $z\in R_d$ 的个数：$N(z)\le X$，且 $z$ 可以写成两个不可约元之和，却无法写成两个素元之和。每个元素只计一次。定理覆盖非极大整环，也允许 $d$ 含平方因子。

$$
\forall d\in\mathbb Z_{\ge 3}\quad \exists C_d>0,\ X_d>1\quad
\forall X\in\mathbb R,\quad X\ge X_d\implies G_d(X)\ge C_d\frac{X}{\log X}.
$$

Lean 用有限集合给出下界见证。常数和起始阈值均可依赖 $d$。定理没有断言渐近等价或匹配的上界。

### 原创性评价

**数学命题。** 在本次可查的中外资料中，未找到更早明确陈述这一差集下界且覆盖全部上述整环的文献。经典理论已能很快推出该下界，因此保留具体命题的优先权问题，不主张首先发现这一增长量级。

**经典推导。** 令 $\pi_f(Y)$ 统计由 $f(a,b)=a^2+db^2$ 表示且不超过 $Y$ 的有理素数。该型本原、正定，判别式为 $-4d$。固定 $d$ 时，经典计数给出 $\pi_f(Y)\sim c_fY/\log Y$，其中 $c_f>0$ [4, 5]。对每个被表示的奇素数 $p$ 选取一个范数为 $p$ 的元素 $\alpha_p$，它必不可约。由本项目的奇偶性引理，2 不可约，所有素元的范数为奇数，两个素元之和的范数为偶数。因此 $2+\alpha_p$ 属于所求差集。不同 $p$ 给出不同元素，且 $\sqrt{N(2+\alpha_p)}\le 2+\sqrt p$。于是对 $X\ge4$，

$$
G_d(X)\ge\pi_f\big((\sqrt X-2)^2\big)-1.
$$

这说明经典结果与分离引理相结合已经足够。上式是本次文献评估中的数学推导，并非另行核验的 Lean 定理。

**实际形式化。** [等差数列素数计数](https://github.com/Mikasama0619/AI-Mathematics-Achievements/blob/970fe21c9510c3de7d231b250d1f3357a6170a30/independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L560)给出足够多的大素数 $p\equiv1\pmod{4d}$。[模平方根](https://github.com/Mikasama0619/AI-Mathematics-Achievements/blob/970fe21c9510c3de7d231b250d1f3357a6170a30/independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L356)与[短格点](https://github.com/Mikasama0619/AI-Mathematics-Achievements/blob/970fe21c9510c3de7d231b250d1f3357a6170a30/independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L392)构造产生范数被 $p$ 整除的小元素。[取整与范数下降](https://github.com/Mikasama0619/AI-Mathematics-Achievements/blob/970fe21c9510c3de7d231b250d1f3357a6170a30/independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L457)进一步提取奇范数不可约元 $u_p$，满足 $p\mid N(u_p)$ 且 $N(u_p)\le(1+d)^2p$。[去重](https://github.com/Mikasama0619/AI-Mathematics-Achievements/blob/970fe21c9510c3de7d231b250d1f3357a6170a30/independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L379)和[有限计数](https://github.com/Mikasama0619/AI-Mathematics-Achievements/blob/970fe21c9510c3de7d231b250d1f3357a6170a30/independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L618)把这些见证转成不同的 $2+u_p$。这一证明直接使用 Mathlib 的等差数列素数定理 [6]，无需把二次型素数渐近当作假设。未查到相同的完整 Lean 证明，具体方法的数学首创性尚未确定。

### 文献范围与局限

- 国内资料 [1] 涉及二次整数环的扩环及 Goldbach 性质。查阅了校方书目和作者自述，部分早期论文未核到全文。
- Mitsui [2] 研究数域中的素元和及局部偶性。Pollack 与 Troupe [3] 统计数域整数环中给定同余类的不可约元。两者与本题的差集计数有区别。
- 检索了公开可索引的 GitHub、Mathlib、LeanSearch 与 Tau Ceti 资料 [6, 7]，同时按数学内容和符号检索。未覆盖私库、未索引代码及所有付费全文。若发现更早的等价结果，欢迎提供论文页码、定理名或带日期的代码提交。

## English

### First Lean formalization statement

> To the best of our knowledge, this is the first publicly available complete Lean 4 proof of the unconditional $X/\log X$ lower bound for the separation set defined here, for every fixed integer $d\ge3$.

For $R_d=\mathbb Z[\sqrt{-d}]$ with norm $N(a+b\sqrt{-d})=a^2+db^2$, let $G_d(X)$ count distinct elements of norm at most $X$ expressible as a sum of two irreducibles but not as a sum of two prime elements. Multiple representations count once. The result includes nonmaximal orders and allows nonsquarefree $d$.

For each fixed $d\ge3$ there exist $C_d>0$ and $X_d>1$ such that $G_d(X)\ge C_d X/\log X$ for every real $X\ge X_d$. Lean constructs a finite witness set. Both constants may depend on $d$. No matching upper bound or asymptotic equivalence is asserted.

### Assessment of originality

**Mathematical priority remains open.** We found no earlier explicit statement for this separation set over the full family of orders. We make no priority claim for the growth rate itself, since a short deduction from classical results is available.

**Classical deduction.** For fixed $d$, the primitive positive definite form $f(a,b)=a^2+db^2$ has discriminant $-4d$. The number of rational primes it represents up to $Y$ satisfies $\pi_f(Y)\sim c_fY/\log Y$ for some $c_f>0$ [4, 5]. Choose one element $\alpha_p$ of norm $p$ for each represented odd prime. Prime norm implies irreducibility. The project's parity lemmas show that 2 is irreducible and sums of two prime elements have even norm. Thus $2+\alpha_p$ has odd norm and belongs to the separation set. Translation is injective and $\sqrt{N(2+\alpha_p)}\le2+\sqrt p$. Hence $G_d(X)\ge\pi_f((\sqrt X-2)^2)-1$ for $X\ge4$. This argument explains the connection to prior work. It has not been checked separately in Lean.

**Proof in the repository.** The [progression estimate](https://github.com/Mikasama0619/AI-Mathematics-Achievements/blob/970fe21c9510c3de7d231b250d1f3357a6170a30/independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L560) supplies sufficiently many large primes congruent to 1 modulo $4d$. A [modular square root](https://github.com/Mikasama0619/AI-Mathematics-Achievements/blob/970fe21c9510c3de7d231b250d1f3357a6170a30/independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L356) yields a [short lattice vector](https://github.com/Mikasama0619/AI-Mathematics-Achievements/blob/970fe21c9510c3de7d231b250d1f3357a6170a30/independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L392). [Rounding and norm descent](https://github.com/Mikasama0619/AI-Mathematics-Achievements/blob/970fe21c9510c3de7d231b250d1f3357a6170a30/independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L457) produce an irreducible $u_p$ of odd norm divisible by $p$ with $N(u_p)\le(1+d)^2p$. [Injectivity](https://github.com/Mikasama0619/AI-Mathematics-Achievements/blob/970fe21c9510c3de7d231b250d1f3357a6170a30/independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L379) and [finite counting](https://github.com/Mikasama0619/AI-Mathematics-Achievements/blob/970fe21c9510c3de7d231b250d1f3357a6170a30/independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean#L618) then give distinct witnesses $2+u_p$. The proof uses Mathlib's prime number theorem in arithmetic progressions [6] and assumes no asymptotic for primes represented by quadratic forms. Priority for the proof method itself remains open.

### Search coverage and limitations

- Chinese sources [1] discuss extensions of quadratic integer rings and Goldbach properties. We checked institutional bibliographies and the author's account. Full texts of some early papers were unavailable.
- Mitsui [2] studies sums of prime elements and local parity. Pollack and Troupe [3] count irreducibles in arithmetic progressions in rings of integers of number fields. Neither source was found to state the separation bound above.
- The review covered publicly indexed GitHub, Mathlib, LeanSearch and Tau Ceti material [6, 7]. Private or unindexed code and some subscription literature remain outside its scope. Earlier equivalent statements or formalizations are welcome, ideally with a page, theorem identifier or dated commit.

## References

1. 王世强，《一类具有Goldbach性质的可换环》；王世强、武涛，《二次数环的不具有Goldbach性质的扩环》（1982）。[北京师范大学书目 / BNU bibliography, 1982064–65](https://math.bnu.edu.cn/kxyj/xzlw/205358.htm) · [作者自述 / Author’s account](https://math.bnu.edu.cn/jgzj/xygsk/bsdsxdxsm/249800.htm)
2. T. Mitsui (1960). [On the Goldbach problem in an algebraic number field I](https://www.jstage.jst.go.jp/article/jmath1948/12/3/12_3_290/_pdf), §1, pp. 291–292.
3. P. Pollack & L. Troupe (2017). [Two problems concerning irreducible elements in rings of integers of number fields](https://arxiv.org/abs/1610.08410), Theorems 1.2 and 5.1.
4. D. A. Cox. [Primes of the Form x² + ny²](https://www.math.utoronto.ca/~ila/Cox-Primes_of_the_form_x2%2Bny2.pdf), §9, Theorems 9.4 and 9.12.
5. A. Zaman (2018). [Primes represented by positive definite binary quadratic forms](https://arxiv.org/pdf/1710.08914#page=2), §1.1, equation (1.1). [DOI](https://doi.org/10.1093/qmath/hay028)
6. Mathlib. [WeakPNT.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/WeakPNT.lean) · [Nat.tendsto_card_prime_modEq_mul_log_div_atTop](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/WeakPNT.html#Nat.tendsto_card_prime_modEq_mul_log_div_atTop)
7. [LeanSearch](https://leansearch.net/) · [Tau Ceti, Frobenius prime counting](https://github.com/TauCetiProject/TauCeti/blob/cd41bffcb343151b3e58c89392e206b11fe78c1c/TauCeti/NumberTheory/Chebotarev/PrimeCounting/FrobeniusPrimeCount.lean)

**可复查检索词 / Sample search terms**　虚二次整环、不可约元之和、素元之和、二次型表示素数、Goldbach property, quadratic orders, sums of two irreducibles, prime elements, Zsqrtd, IsSquare, linearBound.

**公开记录 / Public record**　[2026-12-27 01:49:13 UTC+8 · commit 970fe21](https://github.com/Mikasama0619/AI-Mathematics-Achievements/commit/970fe21c9510c3de7d231b250d1f3357a6170a30) · [公理依赖 / Axiom report](../independent/algebraic-number-theory/quadratic-gap/audit.txt)

提交时间记录本仓库的版本历史。Lean 核验检查证明及其公理依赖，无法裁定全球优先权。

The commit dates this repository version. Lean checks the proof and its axiom dependencies. It cannot establish worldwide priority.
