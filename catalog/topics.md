# 数学主题 · Browse by subject

[首页 / Home](../README.md) · [核验状态 / Status](README.md) · [论文与证明 / Papers](papers.md)

**120 项 · 9 个主题**　点击标题打开 Lean 源码。用浏览器查找题号或英文关键词。

Each entry links to its Lean source. Refutations concern the stated lemma only.

| 主题 / Subject | 证明 / Proof | 反驳 / Refutation | 合计 / Total |
|:--|--:|--:|--:|
| [素数表示与稀疏集合 · Prime representations and sparse sets](#representations) | 13 | 0 | 13 |
| [代数整数环与多项式 · Rings of integers and polynomials](#rings) | 19 | 0 | 19 |
| [筛法与素数分布 · Sieves and prime distribution](#sieve) | 18 | 0 | 18 |
| [零点、特征和与谱估计 · Zeros, character sums and spectral estimates](#zeros) | 12 | 0 | 12 |
| [加性组合与极值问题 · Additive combinatorics and extremal problems](#additive) | 9 | 0 | 9 |
| [分析估计、矩与丢番图逼近 · Estimates, moments and Diophantine approximation](#bounds) | 14 | 0 | 14 |
| [短窗、核与零点分析 · Short windows, kernels and zeros](#windows) | 19 | 5 | 24 |
| [函数域反例 · Function field counterexamples](#function-fields) | 0 | 2 | 2 |
| [EH 矩与窗口不等式 · EH moments and window inequalities](#moments) | 9 | 0 | 9 |

<a id="representations"></a>

## 素数表示与稀疏集合 · Prime representations and sparse sets

| 源码 / Source | 类型 / Type | 归档 / Status |
|:--|:--|:--|
| [立方目标 k³ = p + m³ 素性等价判据 · Cubic Target k³ = p + m³ Primality Equivalence Criterion](../goldbach/lean/Conjectures/Goldbach/AnfHlpowerCubeTargetCriterion.lean)<br>`L-goldbach-anf-hlpower-cube-target-criterion` | 证明 | [官方验收 · Accepted](accepted.md) |
| [Hardy-Littlewood p + q² 模 6 偶平方无穷反例族 · Hardy-Littlewood p + q² Mod-6 Even-Square Obstruction](../goldbach/lean/Conjectures/Goldbach/AnfHlpowerPrimePlusPrimeSqEvenSqLock.lean)<br>`L-goldbach-anf-hlpower-prime-plus-prime-sq-even-sq-lock` | 证明 | [官方验收 · Accepted](accepted.md) |
| [p + q² 在 6k+4 同余类的模 3 坍缩判别 · Mod-3 Collapse Criterion for p + q² on 6k+4](../goldbach/lean/Conjectures/Goldbach/AnfHlpowerPrimePlusPrimeSqMod3Collapse.lean)<br>`L-goldbach-anf-hlpower-prime-plus-prime-sq-mod3-collapse` | 证明 | [本地验证 · Local](local.md) |
| [平方目标 k² = p + m² 素性等价判据 · Square Target k² = p + m² Primality Equivalence Criterion](../goldbach/lean/Conjectures/Goldbach/AnfHlpowerSquareTargetCriterion.lean)<br>`L-goldbach-anf-hlpower-square-target-criterion` | 证明 | [本地验证 · Local](local.md) |
| [Lemoine 猜想偶目标 2k = p + 2q 奇偶锁死定理 · Lemoine Even-Target 2k = p + 2q Parity Lock Criterion](../goldbach/lean/Conjectures/Goldbach/AnfLemoineEvenTargetLock.lean)<br>`L-goldbach-anf-lemoine-even-target-lock` | 证明 | [本地验证 · Local](local.md) |
| [线性型 p + 3q 模 6 同余锁死判别定理 · Linear Form p + 3q Mod-6 Congruence Lock Criterion](../goldbach/lean/Conjectures/Goldbach/AnfLinearPPlus3qMod6Lock.lean)<br>`L-goldbach-anf-linear-p-plus-3q-mod6-lock` | 证明 | [本地验证 · Local](local.md) |
| [最小哥德巴赫素加数覆盖数双计数上界 · Double-Counting Coverage Bound for Least Goldbach Prime](../goldbach/lean/Conjectures/Goldbach/AnfMinpDoubleCountingCoverageBound.lean)<br>`L-goldbach-anf-minp-double-counting-coverage-bound` | 证明 | [官方验收 · Accepted](accepted.md) |
| [最小哥德巴赫素加数首次跃升 19 基准定理 · Least Goldbach Prime First-Jump-to-19 Benchmark](../goldbach/lean/Conjectures/Goldbach/AnfMinpFirstJumpNineteenBenchmark.lean)<br>`L-goldbach-anf-minp-first-jump-nineteen-benchmark` | 证明 | [本地验证 · Local](local.md) |
| [哥德巴赫素数模 6 间距 6 倍数定理 · Goldbach Prime Mod-6 Gap-Six Divisibility Theorem](../goldbach/lean/Conjectures/Goldbach/AnfMinpGoldbachPrimeMod6GapSix.lean)<br>`L-goldbach-anf-minp-goldbach-prime-mod6-gap-six` | 证明 | [本地验证 · Local](local.md) |
| [最小哥德巴赫素加数阶乘无界定理 · Unboundedness of Least Goldbach Prime via Factorial Construction](../goldbach/lean/Conjectures/Goldbach/AnfMinpUnboundedFactorialTheorem.lean)<br>`L-goldbach-anf-minp-unbounded-factorial-theorem` | 证明 | [官方验收 · Accepted](accepted.md) |
| [缺数字 1 稀疏素数最高位进位锁死障碍 · Missing-Digit-1 Sparse Prime Carry Obstruction](../goldbach/lean/Conjectures/Goldbach/AnfSparseMissingDigit1CarryObstruction.lean)<br>`L-goldbach-anf-sparse-missing-digit1-carry-obstruction` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [二元 Piatetski-Shapiro 素数和次临界零密度障碍 · Binary Piatetski-Shapiro Subcritical Zero-Density Obstruction](../goldbach/lean/Conjectures/Goldbach/AnfSparsePsBinarySubcriticalObstruction.lean)<br>`L-goldbach-anf-sparse-ps-binary-subcritical-obstruction` | 证明 | [本地验证 · Local](local.md) |
| [Tolev 丢番图不等式整数指数格点障碍 · Tolev Diophantine Inequality Integer-Exponent Obstruction](../goldbach/lean/Conjectures/Goldbach/AnfSparseTolevIntegerExponentObstruction.lean)<br>`L-goldbach-anf-sparse-tolev-integer-exponent-obstruction` | 证明 | [官方验收 · Accepted](accepted.md) |

[↑ 主题导航 / Subjects](#top)

<a id="rings"></a>

## 代数整数环与多项式 · Rings of integers and polynomials

| 源码 / Source | 类型 / Type | 归档 / Status |
|:--|:--|:--|
| [数域整数环素元幂和单位化等价定理 · Prime-Power Unit-Sum Equivalence in Algebraic Integer Rings O_K](../goldbach/lean/Conjectures/Goldbach/AntOkPrimePowerUnitSumIff.lean)<br>`L-goldbach-ant-ok-prime-power-unit-sum-iff` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [数域整数环单位放缩下的二元素元和定理 · Unit-Scaling Binary Prime Sum in Algebraic Integer Rings O_K](../goldbach/lean/Conjectures/Goldbach/AntOkUnitScalingBinaryPrimeSum.lean)<br>`L-goldbach-ant-ok-unit-scaling-binary-prime-sum` | 证明 | [官方验收 · Accepted](accepted.md) |
| [Eisenstein 判别法首一 n 次多项式双不可约拆分 · Eisenstein Monic Degree-n Binary Irreducible Split in O_K[X]](../goldbach/lean/Conjectures/Goldbach/AntOkpolyEisensteinMonicDegreeNSplit.lean)<br>`L-goldbach-ant-okpoly-eisenstein-monic-degree-n-split` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [Lemos–de Araújo 半整数虚二次域首一多项式哥德巴赫主定理 · Lemos–de Araújo Half-Integer Imaginary Quadratic Monic Polynomial Goldbach Theorem](../goldbach/lean/Conjectures/Goldbach/AntOkpolyLemosAraujoHalfIntegerMonic.lean)<br>`L-goldbach-ant-okpoly-lemos-araujo-half-integer-monic` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [Pollack 等次双不可约多项式和定理 · Pollack Equal-Degree Two-Irreducibles Sum Theorem in O_K[X]](../goldbach/lean/Conjectures/Goldbach/AntOkpolyPollackEqualDegreeTwoIrreducibles.lean)<br>`L-goldbach-ant-okpoly-pollack-equal-degree-two-irreducibles` | 证明 | [官方验收 · Accepted](accepted.md) |
| [O_ℚ(√-11) 边界线模 3 哥德巴赫障碍定理 · Boundary-Line Mod-3 Goldbach Obstruction in O_ℚ(√-11)](../goldbach/lean/Conjectures/Goldbach/AntQneg11BoundaryLineModThreeObstruction.lean)<br>`L-goldbach-ant-qneg11-boundary-line-mod-three-obstruction` | 证明 | [官方验收 · Accepted](accepted.md) |
| [虚二次整环 ℤ[(1+√-11)/2] 范数正定性与单位群 · Norm Positive-Definiteness & Unit Group in O_ℚ(√-11)](../goldbach/lean/Conjectures/Goldbach/AntQneg11NormPosdefAndUnits.lean)<br>`L-goldbach-ant-qneg11-norm-posdef-and-units` | 证明 | [官方验收 · Accepted](accepted.md) |
| [O_ℚ(√-11) 全非零奇偶类素元存在性定理 · Existence of Primes in All Nonzero Parity Classes in O_ℚ(√-11)](../goldbach/lean/Conjectures/Goldbach/AntQneg11PrimesInAllNonzeroParities.lean)<br>`L-goldbach-ant-qneg11-primes-in-all-nonzero-parities` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [O_ℚ(√-11) 第一象限 (19, 42) 二元哥德巴赫反例 · First-Quadrant Binary Goldbach Counterexample (19, 42) in O_ℚ(√-11)](../goldbach/lean/Conjectures/Goldbach/AntQneg11QuadrantBinaryCounterexample1942.lean)<br>`L-goldbach-ant-qneg11-quadrant-binary-counterexample-19-42` | 证明 | [官方验收 · Accepted](accepted.md) |
| [O_ℚ(√-11) 三元哥德巴赫边界线模 3 障碍 · Ternary Goldbach Boundary-Line Mod-3 Obstruction in O_ℚ(√-11)](../goldbach/lean/Conjectures/Goldbach/AntQneg11TernaryBoundaryLinesModThree.lean)<br>`L-goldbach-ant-qneg11-ternary-boundary-lines-mod-three` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [O_ℚ(√-7) 偶范数无穷不可表素元和族定理 · Infinite Even-Norm Non-Representable Family in O_ℚ(√-7)](../goldbach/lean/Conjectures/Goldbach/AntQneg7EvenNormInfiniteNonrepresentable.lean)<br>`L-goldbach-ant-qneg7-even-norm-infinite-nonrepresentable` | 证明 | [本地验证 · Local](local.md) |
| [O_ℚ(√-7) 混合奇偶二元哥德巴赫四移位归约 · Mixed-Parity Four-Shift Binary Goldbach Reduction in O_ℚ(√-7)](../goldbach/lean/Conjectures/Goldbach/AntQneg7MixedParityFourShiftReduction.lean)<br>`L-goldbach-ant-qneg7-mixed-parity-four-shift-reduction` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [虚二次整环 ℤ[(1+√-7)/2] 范数正定性与单位群 · Norm Positive-Definiteness & Unit Group in O_ℚ(√-7)](../goldbach/lean/Conjectures/Goldbach/AntQneg7NormPosdefAndUnits.lean)<br>`L-goldbach-ant-qneg7-norm-posdef-and-units` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [O_ℚ(√-7) 三素元平方和 Waring 模 8 障碍 · Waring Prime-Squares Mod-8 Obstruction in O_ℚ(√-7)](../goldbach/lean/Conjectures/Goldbach/AntWaringQneg7KPrimeSquaresObstruction.lean)<br>`L-goldbach-ant-waring-qneg7-k-prime-squares-obstruction` | 证明 | [本地验证 · Local](local.md) |
| [ℤ[√-2] 实部奇数二元哥德巴赫归约定理 · Odd-Real-Part Binary Goldbach Reduction in ℤ[√-2]](../goldbach/lean/Conjectures/Goldbach/AntZneg2OddReBinaryReduction.lean)<br>`L-goldbach-ant-zneg2-odd-re-binary-reduction` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [ℤ[√-5] 奇范数无穷不可约元和反例族定理 · Infinite Odd-Norm Irreducible-Sum Non-Prime Family in ℤ[√-5]](../goldbach/lean/Conjectures/Goldbach/AntZneg5OddClassInfiniteIrreducibleSums.lean)<br>`L-goldbach-ant-zneg5-odd-class-infinite-irreducible-sums` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [虚二次整环 ℤ[√-5] 中 2 与 3 不可约而非素元 · Irreducibility Without Primality of 2 and 3 in ℤ[√-5]](../goldbach/lean/Conjectures/Goldbach/AntZneg5TwoThreeIrreducibleNotPrime.lean)<br>`L-goldbach-ant-zneg5-two-three-irreducible-not-prime` | 证明 | [官方验收 · Accepted](accepted.md) |
| [实二次整环 ℤ[√3] 无范数 -1 元与基本单位定理 · Absence of Norm -1 Elements & Fundamental Unit in ℤ[√3]](../goldbach/lean/Conjectures/Goldbach/AntZsqrt3NoNormNegOneAndFundUnit.lean)<br>`L-goldbach-ant-zsqrt3-no-norm-neg-one-and-fund-unit` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [O_ℚ(√-11) 正高度分拆模 6 局部可容许性完整分类定理 · Mod-6 Local Admissibility Classification for Positive-Height Splits in O_ℚ(√-11)](../goldbach/lean/Conjectures/Goldbach/QnegElevenPositiveHeightLocalClasses.lean)<br>`L-goldbach-qneg-eleven-positive-height-local-classes` | 证明 | [官方验收 · Accepted](accepted.md) |

[↑ 主题导航 / Subjects](#top)

<a id="sieve"></a>

## 筛法与素数分布 · Sieves and prime distribution

| 源码 / Source | 类型 / Type | 归档 / Status |
|:--|:--|:--|
| [互素剩余类均值鸽巢极值与逆 Markov 定理 · Coprime Residue Average Pigeonhole & Converse Markov Bound](../goldbach/lean/Conjectures/Goldbach/ExploreB53CoprimeResidueAveragePigeonholeMaxMin.lean)<br>`L-goldbach-explore-b53-coprime-residue-average-pigeonhole-max-min` | 证明 | [本地验证 · Local](local.md) |
| [Möbius 筛法奇偶劈分与带符号权重反演 · Möbius Sieve Parity Signed-Weight Split Identity](../goldbach/lean/Conjectures/Goldbach/ExploreB53MobiusSieveParitySignedWeightSplit.lean)<br>`L-goldbach-explore-b53-mobius-sieve-parity-signed-weight-split` | 证明 | [本地验证 · Local](local.md) |
| [Brun-Titchmarsh 模族求和与欧拉函数倒数转换 · Brun-Titchmarsh Sum over Moduli & Reciprocal Totient Transfer](../goldbach/lean/Conjectures/Goldbach/ExploreBrunTitchmarshSumOverModuliReciprocalTotient.lean)<br>`L-goldbach-explore-brun-titchmarsh-sum-over-moduli-reciprocal-totient` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [光滑数与粗糙数 Dickman 互补基数守恒 · Smooth-Rough Dickman Complement Cardinality Conservation](../goldbach/lean/Conjectures/Goldbach/ExploreSmoothRoughDickmanComplementConservation.lean)<br>`L-goldbach-explore-smooth-rough-dickman-complement-conservation` | 证明 | [本地验证 · Local](local.md) |
| [粗糙数莫比乌斯和的严格最小素因子递归恒等式 · Strict Least-Prime-Factor Decomposition of Rough-Number Möbius Sums](../goldbach/lean/Conjectures/Goldbach/Red2RoughMobiusLeastFactorStrict.lean)<br>`L-goldbach-red2-rough-mobius-least-factor-strict` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [粗糙素数和有限 Möbius 选择子反演恒等式 · Finite Rough-Prime Möbius Selector Inversion Identity](../goldbach/lean/Conjectures/Goldbach/Red2RoughSelectorMobiusInversion.lean)<br>`L-goldbach-red2-rough-selector-mobius-inversion` | 证明 | [本地验证 · Local](local.md) |
| [无平方因子数粗糙选择子计数与 Möbius 抽屉引理 · Squarefree Rough Selector Divisor Count & Möbius Pigeonhole Lemma](../goldbach/lean/Conjectures/Goldbach/Red2RoughSelectorPigeonhole.lean)<br>`L-goldbach-red2-rough-selector-pigeonhole` | 证明 | [官方验收 · Accepted](accepted.md) |
| [Erdős-Kac 窗口 Chebyshev 集中性定理 · Erdős-Kac Window Chebyshev Concentration Bound](../goldbach/lean/Conjectures/Goldbach/SynthB47ErdosKacWindowChebyshevConcentration.lean)<br>`L-goldbach-synth-b47-erdos-kac-window-chebyshev-concentration` | 证明 | [本地验证 · Local](local.md) |
| [Gegenbauer 无平方因子与 Erdős-Kac 交集密度下界 · Squarefree Density & Erdős-Kac Center-Band Intersection Floor](../goldbach/lean/Conjectures/Goldbach/SynthB47SquarefreeErdosKacIntersectionFloor.lean)<br>`L-goldbach-synth-b47-squarefree-erdos-kac-intersection-floor` | 证明 | [本地验证 · Local](local.md) |
| [Bombieri 乘性大筛法与大值计数上界 · Bombieri Multiplicative Large Sieve & Large-Values Ceiling](../goldbach/lean/Conjectures/Goldbach/SynthB48BombieriLargeSieveLargeValuesCeiling.lean)<br>`L-goldbach-synth-b48-bombieri-large-sieve-large-values-ceiling` | 证明 | [本地验证 · Local](local.md) |
| [Landau-Schmidt 素数计数 ψ 振荡放大定理 · Landau-Schmidt Prime Counting ψ-Oscillation Amplification](../goldbach/lean/Conjectures/Goldbach/SynthB50LandauSchmidtPsiOscillationAmplification.lean)<br>`L-goldbach-synth-b50-landau-schmidt-psi-oscillation-amplification` | 证明 | [本地验证 · Local](local.md) |
| [Bombieri-Vinogradov 与 Elliott-Halberstam 富集剩余类门槛 · Brun-Titchmarsh BV/EH Rich-Residue-Class Gate](../goldbach/lean/Conjectures/Goldbach/SynthB53BrunTitchmarshBvEhRichClassGate.lean)<br>`L-goldbach-synth-b53-brun-titchmarsh-bv-eh-rich-class-gate` | 证明 | [本地验证 · Local](local.md) |
| [Brun-Titchmarsh 因子 2 与算术级数素数定理比值 · Brun-Titchmarsh Factor-2 vs. Prime Number Theorem in AP](../goldbach/lean/Conjectures/Goldbach/SynthB53BrunTitchmarshFactor2VsPrimeNumberTheorem.lean)<br>`L-goldbach-synth-b53-brun-titchmarsh-factor-2-vs-prime-number-theorem` | 证明 | [本地验证 · Local](local.md) |
| [Hardy-Littlewood 奇异级数素因子放大界 · Hardy-Littlewood Singular Series Prime-Factor Amplification](../goldbach/lean/Conjectures/Goldbach/SynthB53HardyLittlewoodSingularSeriesFactorAmplification.lean)<br>`L-goldbach-synth-b53-hardy-littlewood-singular-series-factor-amplification` | 证明 | [本地验证 · Local](local.md) |
| [Selberg 筛法 2/log 节省与平凡欧拉函数界阈值 · Selberg Sieve 2/log vs. Trivial Totient-Saving Threshold](../goldbach/lean/Conjectures/Goldbach/SynthB53SelbergSieve2OverLogVsTrivialTotientSaving.lean)<br>`L-goldbach-synth-b53-selberg-sieve-2-over-log-vs-trivial-totient-saving` | 证明 | [本地验证 · Local](local.md) |
| [Motohashi 与 Montgomery-Vaughan Brun-Titchmarsh 严格改进 · Motohashi vs. Montgomery-Vaughan Brun-Titchmarsh Strict Improvement](../goldbach/lean/Conjectures/Goldbach/SynthMotohashiVsMvBrunTitchmarshStrictImprovement.lean)<br>`L-goldbach-synth-motohashi-vs-mv-brun-titchmarsh-strict-improvement` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [Nagura 短区间素数定理向 Ramanujan 二进壳层转移 · Nagura Short-Interval Prime Theorem to Ramanujan Dyadic Shell Transfer](../goldbach/lean/Conjectures/Goldbach/SynthNaguraToRamanujanPrimeDyadicShellTransfer.lean)<br>`L-goldbach-synth-nagura-to-ramanujan-prime-dyadic-shell-transfer` | 证明 | [本地验证 · Local](local.md) |
| [Ramanujan 三角和与哥德巴赫奇异级数欧拉乘积分解 · Ramanujan Sum & Goldbach Singular Series Euler Product Decomposition](../goldbach/lean/Conjectures/Goldbach/SynthRamanujanSumEulerProductSingularSeries.lean)<br>`L-goldbach-synth-ramanujan-sum-euler-product-singular-series` | 证明 | [官方验收 · Accepted](accepted.md) |

[↑ 主题导航 / Subjects](#top)

<a id="zeros"></a>

## 零点、特征和与谱估计 · Zeros, character sums and spectral estimates

| 源码 / Source | 类型 / Type | 归档 / Status |
|:--|:--|:--|
| [单调权有限 Abel 分部求和特征和上界 · Finite Abel Partial Summation Character-Sum Ceiling](../goldbach/lean/Conjectures/Goldbach/ExploreB50AbelPartialSummationCharacterCeiling.lean)<br>`L-goldbach-explore-b50-abel-partial-summation-character-ceiling` | 证明 | [本地验证 · Local](local.md) |
| [Page Siegel 零点排斥与禁区对数幂节省 · Page Siegel-Zero Repulsion & Exclusion Interval Log-Power Saving](../goldbach/lean/Conjectures/Goldbach/ExplorePageSiegelZeroRepulsionExclusionInterval.lean)<br>`L-goldbach-explore-page-siegel-zero-repulsion-exclusion-interval` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [Tatuzawa 有效 Siegel 零点二分与至多一例外模 · Tatuzawa Effective Siegel Dichotomy & Single-Exception Modulus](../goldbach/lean/Conjectures/Goldbach/ExploreTatuzawaEffectiveSiegelDichotomyException.lean)<br>`L-goldbach-explore-tatuzawa-effective-siegel-dichotomy-exception` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [Landau 双特征 Siegel 零点排斥与第二零点间隙 · Landau Siegel-Zero Repulsion & Second-Zero Gap](../goldbach/lean/Conjectures/Goldbach/SynthB48LandauRepulsionSecondZeroGap.lean)<br>`L-goldbach-synth-b48-landau-repulsion-second-zero-gap` | 证明 | [本地验证 · Local](local.md) |
| [Paley 特征和下振荡与 Pólya-Vinogradov 对数间隔 · Paley Character-Sum Oscillation vs. Pólya-Vinogradov Log Gap](../goldbach/lean/Conjectures/Goldbach/SynthB50PaleyVsPolyaVinogradovLogGap.lean)<br>`L-goldbach-synth-b50-paley-vs-polya-vinogradov-log-gap` | 证明 | [本地验证 · Local](local.md) |
| [Weil Kloosterman 界与 Deshouillers-Iwaniec 双线性相消 · Weil Kloosterman Bound vs. Deshouillers-Iwaniec Bilinear Saving](../goldbach/lean/Conjectures/Goldbach/SynthB51WeilKloostermanVsDeshouillersIwaniecBilinearSaving.lean)<br>`L-goldbach-synth-b51-weil-kloosterman-vs-deshouillers-iwaniec-bilinear-saving` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [Montgomery GUE 零点排斥核与短尺度二次消失界 · Montgomery GUE Pair-Correlation Repulsion & Quadratic Vanishing Gap](../goldbach/lean/Conjectures/Goldbach/SynthB52MontgomeryGueSincRepulsionGap.lean)<br>`L-goldbach-synth-b52-montgomery-gue-sinc-repulsion-gap` | 证明 | [本地验证 · Local](local.md) |
| [Burgess 界与 Pólya-Vinogradov 短特征和交叉窗口 · Burgess vs. Pólya-Vinogradov Short Character Sum Crossover](../goldbach/lean/Conjectures/Goldbach/SynthBurgessVsPolyaVinogradovShortSumCrossover.lean)<br>`L-goldbach-synth-burgess-vs-polya-vinogradov-short-sum-crossover` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [Halász-Montgomery 大值法对偶交叉界 · Halász-Montgomery Large-Values Duality Crossover](../goldbach/lean/Conjectures/Goldbach/SynthHalaszMontgomeryLargeValuesDualityCrossover.lean)<br>`L-goldbach-synth-halasz-montgomery-large-values-duality-crossover` | 证明 | [本地验证 · Local](local.md) |
| [Halász–Granville–Soundararajan 伪装距离三角不等式 · Halász–Granville–Soundararajan Pretentious Distance Triangle Inequality](../goldbach/lean/Conjectures/Goldbach/SynthHalaszPretentiousDistanceTriangleInequality.lean)<br>`L-goldbach-synth-halasz-pretentious-distance-triangle-inequality` | 证明 | [官方验收 · Accepted](accepted.md) |
| [Kim-Sarnak 7/64 界与 Selberg 例外特征值间隙 · Kim-Sarnak 7/64 Bound to Selberg Exceptional Eigenvalue Gap](../goldbach/lean/Conjectures/Goldbach/SynthKimSarnak7over64ToSelbergExceptionalGap.lean)<br>`L-goldbach-synth-kim-sarnak-7over64-to-selberg-exceptional-gap` | 证明 | [本地验证 · Local](local.md) |
| [Lichtman-Pascadi GL(n) 谱密度与例外特征值预算 · Lichtman-Pascadi GL(n) Spectral Density & Exceptional Budget](../goldbach/lean/Conjectures/Goldbach/SynthLichtmanPascadiGlnDensityExceptionalBudget.lean)<br>`L-goldbach-synth-lichtman-pascadi-gln-density-exceptional-budget` | 证明 | [官方验收 · Accepted](accepted.md) |

[↑ 主题导航 / Subjects](#top)

<a id="additive"></a>

## 加性组合与极值问题 · Additive combinatorics and extremal problems

| 源码 / Source | 类型 / Type | 归档 / Status |
|:--|:--|:--|
| [加性能量与表法数 L² Cauchy-Schwarz 下界 · Additive Energy & Representation L² Cauchy-Schwarz Lower Bound](../goldbach/lean/Conjectures/Goldbach/ExploreAdditiveEnergyRepresentationL2CauchyLower.lean)<br>`L-goldbach-explore-additive-energy-representation-l2-cauchy-lower` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [Erdős-Fuchs 表法数方差倍增恒等式与 Popoviciu 界 · Erdős-Fuchs Representation Variance Doubling & Popoviciu Bound](../goldbach/lean/Conjectures/Goldbach/ExploreErdosFuchsRepresentationVarianceDoubling.lean)<br>`L-goldbach-explore-erdos-fuchs-representation-variance-doubling` | 证明 | [官方验收 · Accepted](accepted.md) |
| [Ruzsa 距离对称性与三角不等式 · Ruzsa Distance Symmetry & Triangle Inequality](../goldbach/lean/Conjectures/Goldbach/SynthB47RuzsaDistanceSymmetryAndTriangle.lean)<br>`L-goldbach-synth-b47-ruzsa-distance-symmetry-and-triangle` | 证明 | [官方验收 · Accepted](accepted.md) |
| [Bourgain-Katz-Tao 有限域和积二分定理 · Bourgain-Katz-Tao Finite-Field Sum-Product Dichotomy](../goldbach/lean/Conjectures/Goldbach/SynthB48BktFiniteFieldSumProductDichotomy.lean)<br>`L-goldbach-synth-b48-bkt-finite-field-sum-product-dichotomy` | 证明 | [本地验证 · Local](local.md) |
| [Erdős-Heilbronn 互异和集下界定理 · Erdős-Heilbronn Distinct Sumset Floor Theorem](../goldbach/lean/Conjectures/Goldbach/SynthB49ErdosHeilbronnDistinctSumsetFloor.lean)<br>`L-goldbach-synth-b49-erdos-heilbronn-distinct-sumset-floor` | 证明 | [官方验收 · Accepted](accepted.md) |
| [Turán 极值度强迫与 Mantel 团阈值定理 · Turán Degree-Forcing & Mantel Clique Threshold Theorem](../goldbach/lean/Conjectures/Goldbach/SynthB50TuranDegreeForcingAndMantelThreshold.lean)<br>`L-goldbach-synth-b50-turan-degree-forcing-and-mantel-threshold` | 证明 | [本地验证 · Local](local.md) |
| [Freiman 3k-4 定理与加性能量二分律 · Freiman 3k-4 Threshold vs. Additive Energy Dichotomy](../goldbach/lean/Conjectures/Goldbach/SynthFreiman3k4VsAdditiveEnergyDichotomy.lean)<br>`L-goldbach-synth-freiman-3k4-vs-additive-energy-dichotomy` | 证明 | [官方验收 · Accepted](accepted.md) |
| [Kneser 稳定子群例外余集三明治界 · Kneser Stabilizer Subgroup Exceptional-Set Sandwich Bound](../goldbach/lean/Conjectures/Goldbach/SynthKneserStabilizerExceptionalSetSandwich.lean)<br>`L-goldbach-synth-kneser-stabilizer-exceptional-set-sandwich` | 证明 | [本地验证 · Local](local.md) |
| [Elekes–Solymosi–Rudnev 和积指数阶梯 · Elekes–Solymosi–Rudnev Sum-Product Exponent Hierarchy](../goldbach/lean/Conjectures/Goldbach/SynthSumProductExponentHierarchyElekesSolymosiRudnev.lean)<br>`L-goldbach-synth-sum-product-exponent-hierarchy-elekes-solymosi-rudnev` | 证明 | [竞态结束 · Superseded](superseded.md) |

[↑ 主题导航 / Subjects](#top)

<a id="bounds"></a>

## 分析估计、矩与丢番图逼近 · Estimates, moments and Diophantine approximation

| 源码 / Source | 类型 / Type | 归档 / Status |
|:--|:--|:--|
| [Alpoge 奇数中心配对平方根级数与积分实尾界 · Alpoge Odd-Center Square-Root Series & Integral Real-Tail Bound](../goldbach/lean/Conjectures/Goldbach/AlpogeOddCenterRealTail.lean)<br>`L-goldbach-alpoge-odd-center-real-tail` | 证明 | [官方验收 · Accepted](accepted.md) |
| [一阶 Cesàro 平滑均值离散 Abel 分部求和桥接 · First-Order Cesàro Mean Discrete Abel Summation Bridge](../goldbach/lean/Conjectures/Goldbach/AnfCesaroOrder1AbelBridge.lean)<br>`L-goldbach-anf-cesaro-order1-abel-bridge` | 证明 | [本地验证 · Local](local.md) |
| [调和级数部分和对数积分双边夹逼定理 · Harmonic Series Partial-Sum Logarithmic Integral Sandwich](../goldbach/lean/Conjectures/Goldbach/ExploreB49HarmonicSeriesIntegralSandwich.lean)<br>`L-goldbach-explore-b49-harmonic-series-integral-sandwich` | 证明 | [官方验收 · Accepted](accepted.md) |
| [Weyl 示性函数 Bernoulli 方差恒等式与 Popoviciu 界 · Weyl Indicator Bernoulli Variance Identity & Popoviciu Bound](../goldbach/lean/Conjectures/Goldbach/ExploreB50WeylIndicatorBernoulliVarianceIdentity.lean)<br>`L-goldbach-explore-b50-weyl-indicator-bernoulli-variance-identity` | 证明 | [官方验收 · Accepted](accepted.md) |
| [Baker 对数线性型至幂间隙下界转移定理 · Baker Linear Forms in Logarithms to Power-Gap Transfer](../goldbach/lean/Conjectures/Goldbach/SynthB47BakerLogFormPowerGapTransfer.lean)<br>`L-goldbach-synth-b47-baker-log-form-power-gap-transfer` | 证明 | [本地验证 · Local](local.md) |
| [Farey 主弧互斥性与 Euler 测度上界 · Farey Major-Arc Disjointness & Euler Measure Bound](../goldbach/lean/Conjectures/Goldbach/SynthB47FareyMajorArcDisjointnessAndMeasure.lean)<br>`L-goldbach-synth-b47-farey-major-arc-disjointness-and-measure` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [Sierpiński Gauss 圆格点短圆环阈值定理 · Sierpiński Gauss Circle Problem Annulus Threshold](../goldbach/lean/Conjectures/Goldbach/SynthB47SierpinskiGaussCircleAnnulusThreshold.lean)<br>`L-goldbach-synth-b47-sierpinski-gauss-circle-annulus-threshold` | 证明 | [本地验证 · Local](local.md) |
| [Roth L² 偏差至星偏差与 Koksma 求积壁垒 · Roth L²-to-Star Discrepancy & Koksma Quadrature Barrier](../goldbach/lean/Conjectures/Goldbach/SynthB50RothL2ToStarDiscrepancyQuadratureBarrier.lean)<br>`L-goldbach-synth-b50-roth-l2-to-star-discrepancy-quadrature-barrier` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [Schmidt 一维与 Roth 二维偏差下界交叉定理 · Schmidt 1D vs. Roth 2D Discrepancy Lower-Bound Crossover](../goldbach/lean/Conjectures/Goldbach/SynthB50Schmidt1dVsRoth2dDiscrepancyCrossover.lean)<br>`L-goldbach-synth-b50-schmidt-1d-vs-roth-2d-discrepancy-crossover` | 证明 | [官方验收 · Accepted](accepted.md) |
| [Sato-Tate Catalan 偶阶矩递推与比值定理 · Sato-Tate Catalan Moment Recurrence & Uniform-Ratio Bound](../goldbach/lean/Conjectures/Goldbach/SynthB51SatoTateCatalanMomentRecurrenceAndRatio.lean)<br>`L-goldbach-synth-b51-sato-tate-catalan-moment-recurrence-and-ratio` | 证明 | [竞态结束 · Superseded](superseded.md) |
| [Bourgain-Demeter-Guth 临界指数与华罗庚 2^k 交叉 · Bourgain-Demeter-Guth k(k+1) vs. Hua 2^k Crossover](../goldbach/lean/Conjectures/Goldbach/SynthB53BdgVinogradovKKplus1VsHua2PowKCrossover.lean)<br>`L-goldbach-synth-b53-bdg-vinogradov-k-kplus1-vs-hua-2-pow-k-crossover` | 证明 | [本地验证 · Local](local.md) |
| [Waring 问题 Wooley、BDG 与华罗庚三层变量界 · Waring Problem Wooley < BDG < Classical 2^k Hierarchy](../goldbach/lean/Conjectures/Goldbach/SynthB53WaringWooleyLogVsClassical2PowKGap.lean)<br>`L-goldbach-synth-b53-waring-wooley-log-vs-classical-2-pow-k-gap` | 证明 | [本地验证 · Local](local.md) |
| [Daboussi 双线性 Cauchy-Schwarz 相消预算 · Daboussi Bilinear Cauchy-Schwarz Cancellation Budget](../goldbach/lean/Conjectures/Goldbach/SynthDaboussiCauchyBilinearCancellationBudget.lean)<br>`L-goldbach-synth-daboussi-cauchy-bilinear-cancellation-budget` | 证明 | [官方验收 · Accepted](accepted.md) |
| [Ramanujan-Wilson 除数平方和至移位卷积 Cauchy 上界 · Ramanujan-Wilson Divisor Square Sum to Shifted Convolution Cauchy Ceiling](../goldbach/lean/Conjectures/Goldbach/SynthDivisorSquareToShiftedConvolutionCauchyCeiling.lean)<br>`L-goldbach-synth-divisor-square-to-shifted-convolution-cauchy-ceiling` | 证明 | [竞态结束 · Superseded](superseded.md) |

[↑ 主题导航 / Subjects](#top)

<a id="windows"></a>

## 短窗、核与零点分析 · Short windows, kernels and zeros

| 源码 / Source | 类型 / Type | 归档 / Status |
|:--|:--|:--|
| [固定有限前缀的计数界与卷积超额见证 · Counting Bound and Convolution-Excess Witnesses for a Fixed Finite Prefix](../triangle-log-saving/lean/Conjectures/TriangleLogSaving/B067.lean)<br>`L-triangle-log-saving-b06-7` | 证明 | [官方验收 · Accepted](accepted.md) |
| [二进频段远距相关和的一致界反例 · Counterexample to a Uniform Far-Gap Correlation Bound in Dyadic Bands](../triangle-log-saving/lean/Conjectures/Cuts/Refute28a282e03ef1867e0236a777.lean)<br>`L-triangle-log-saving-d06-4` | 反驳 | [本地验证 · Local](local.md) |
| [平方自由数短窗方差的尺度变换 · Rescaling the Short-Window Variance for Squarefree Counts](../triangle-log-saving/lean/Conjectures/TriangleLogSaving/F063.lean)<br>`L-triangle-log-saving-f06-3` | 证明 | [官方验收 · Accepted](accepted.md) |
| [小于单位长度的平方自由数短窗均方根界 · Root-Mean-Square Bound for Subunit Squarefree Windows](../triangle-log-saving/lean/Conjectures/TriangleLogSaving/F064.lean)<br>`L-triangle-log-saving-f06-4` | 证明 | [官方验收 · Accepted](accepted.md) |
| [有限点过程中线性统计量的方差恒等式 · Variance Identities for Linear Statistics of a Finite Point Process](../triangle-log-saving/lean/Conjectures/TriangleLogSaving/K021.lean)<br>`L-triangle-log-saving-k02-1` | 证明 | [官方验收 · Accepted](accepted.md) |
| [核误差一致上界的调和级数反例 · Harmonic-Series Counterexample to the Uniform Kernel Error Bound](../triangle-log-saving/lean/Conjectures/Cuts/Refute941b2b7f3604b513b488c663.lean)<br>`L-triangle-log-saving-k07-1` | 反驳 | [官方验收 · Accepted](accepted.md) |
| [四阶核误差统一小量界的调和级数反例 · Harmonic-Series Counterexample to the Uniform Fourth-Order Kernel Bound](../triangle-log-saving/lean/Conjectures/Cuts/Refuteb379c8398e45794020cd1287.lean)<br>`L-triangle-log-saving-k08-3` | 反驳 | [官方验收 · Accepted](accepted.md) |
| [近端积分的平方根包络界 · Square-Root Envelope Bound Near the Lower Endpoint](../triangle-log-saving/lean/Conjectures/TriangleLogSaving/K091.lean)<br>`L-triangle-log-saving-k09-1` | 证明 | [官方验收 · Accepted](accepted.md) |
| [实根对位移的差商积分 · Divided-Difference Integral for a Real Root Pair](../triangle-log-saving/lean/Conjectures/TriangleLogSaving/M02d1.lean)<br>`L-triangle-log-saving-m02d-1` | 证明 | [本地验证 · Local](local.md) |
| [系数环面到素数环面的拉回导数 · Pullback Derivatives from the Coefficient Torus to the Prime Torus](../triangle-log-saving/lean/Conjectures/TriangleLogSaving/M05a1.lean)<br>`L-triangle-log-saving-m05a-1` | 证明 | [官方验收 · Accepted](accepted.md) |
| [不同时间频率的非零交叉项 · Nonzero Cross Term Between Distinct Time Frequencies](../triangle-log-saving/lean/Conjectures/TriangleLogSaving/M05b1.lean)<br>`L-triangle-log-saving-m05b-1` | 证明 | [本地验证 · Local](local.md) |
| [好平移集合的外测度反例 · Outer-Measure Counterexample to the Common-Shift Condition](../triangle-log-saving/lean/Conjectures/Cuts/Refuteba3e2683fc17588e1a542736.lean)<br>`L-triangle-log-saving-r08d` | 反驳 | [官方验收 · Accepted](accepted.md) |
| [离散闭曲线采样与连续扰动的绕数稳定性 · Winding Stability of a Sampled Loop Under Continuous Perturbation](../triangle-log-saving/lean/Conjectures/TriangleLogSaving/SB2.lean)<br>`L-triangle-log-saving-s-b2` | 证明 | [官方验收 · Accepted](accepted.md) |
| [余弦平方窗中双频模型的质量与反抵消界 · Mass and Cancellation Bounds for a Two-Frequency Model in a Cosine-Squared Window](../triangle-log-saving/lean/Conjectures/TriangleLogSaving/SI4.lean)<br>`L-triangle-log-saving-s-i4` | 证明 | [官方验收 · Accepted](accepted.md) |
| [独立随机相位和的联合特征函数、均值及协方差 · Joint Characteristic Function, Mean, and Covariance of Independent Random Phases](../triangle-log-saving/lean/Conjectures/TriangleLogSaving/SM1.lean)<br>`L-triangle-log-saving-s-m1` | 证明 | [官方验收 · Accepted](accepted.md) |
| [短窗重叠精确核与二次矩 · Exact Short-Window Overlap Kernel and Second Moment](../triangle-log-saving/lean/Conjectures/TriangleLogSaving/T021.lean)<br>`L-triangle-log-saving-t02-1` | 证明 | [官方验收 · Accepted](accepted.md) |
| [调制高斯函数的傅里叶变换 · Fourier Transform of a Modulated Gaussian](../triangle-log-saving/lean/Conjectures/TriangleLogSaving/T031.lean)<br>`L-triangle-log-saving-t03-1` | 证明 | [官方验收 · Accepted](accepted.md) |
| [二次相位和的加权分部求和 · Weighted Partial Summation for a Quadratic Exponential Sum](../triangle-log-saving/lean/Conjectures/TriangleLogSaving/T051.lean)<br>`L-triangle-log-saving-t05-1` | 证明 | [官方验收 · Accepted](accepted.md) |
| [相干二次相位和下界 · Coherent Quadratic-Phase Sum Lower Bound](../triangle-log-saving/lean/Conjectures/TriangleLogSaving/T052.lean)<br>`L-triangle-log-saving-t05-2` | 证明 | [官方验收 · Accepted](accepted.md) |
| [小扰动下实零点的唯一性与定位 · Uniqueness and Localization of Real Zeros Under Small Perturbations](../triangle-log-saving/lean/Conjectures/TriangleLogSaving/T061.lean)<br>`L-triangle-log-saving-t06-1` | 证明 | [官方验收 · Accepted](accepted.md) |
| [双零点间的曲率与间距界 · Curvature and Separation Bounds Between Two Zeros](../triangle-log-saving/lean/Conjectures/TriangleLogSaving/T072.lean)<br>`L-triangle-log-saving-t07-2` | 证明 | [本地验证 · Local](local.md) |
| [有限网格高矩控制最大值的锐界 · Sharp High-Moment Bound for a Maximum on a Finite Grid](../triangle-log-saving/lean/Conjectures/TriangleLogSaving/Y061.lean)<br>`L-triangle-log-saving-y06-1` | 证明 | [本地验证 · Local](local.md) |
| [由双素数筛上界控制短区间 von Mangoldt 卷积 · Short-Interval von Mangoldt Convolution Bound from a Two-Prime Sieve Bound](../triangle-log-saving/lean/Conjectures/TriangleLogSaving/Z082.lean)<br>`L-triangle-log-saving-z08-2` | 证明 | [本地验证 · Local](local.md) |
| [短窗尾部代价零分支的反例 · Counterexample to the Zero Branch of the Short-Window Tail Bound](../triangle-log-saving/lean/Conjectures/Cuts/Refutedd552d31165cb31627e3a8f6.lean)<br>`L-triangle-log-saving-z08-4` | 反驳 | [官方验收 · Accepted](accepted.md) |

[↑ 主题导航 / Subjects](#top)

<a id="function-fields"></a>

## 函数域反例 · Function field counterexamples

| 源码 / Source | 类型 / Type | 归档 / Status |
|:--|:--|:--|
| [特征三函数域中 AP 傅里叶拉回的次数边界反例 · Degree-Boundary Counterexample to the AP Fourier Pullback in Characteristic Three](../twin-primes/lean/Conjectures/Cuts/Refute2d426a03729f03c4c374c45c.lean)<br>`L-twin-primes-fq-char3-conic-ap-pullback-and-axis-density` | 反驳 | [官方验收 · Accepted](accepted.md) |
| [特征 3 函数域中截断欧拉积恒等式的反例 · Counterexample to the Truncated Euler-Product Identity in Characteristic Three](../twin-primes/lean/Conjectures/Cuts/Refuteea9baad9b2c4d4a5cf6cff8e.lean)<br>`L-twin-primes-fq-char3-conic-euler-cancel-and-prime-power-rank` | 反驳 | [官方验收 · Accepted](accepted.md) |

[↑ 主题导航 / Subjects](#top)

<a id="moments"></a>

## EH 矩与窗口不等式 · EH moments and window inequalities

| 源码 / Source | 类型 / Type | 归档 / Status |
|:--|:--|:--|
| [近对角能量界 · Near-diagonal energy bound](../eh-moment-frontier/lean/Conjectures/EhMomentFrontier/EhCloseEnergy.lean)<br>`L-eh-moment-frontier-eh-close-energy` | 证明 | [本地验证 · Local](local.md) |
| [有限上确界的幂矩上界 · Power moment bound for a finite supremum](../eh-moment-frontier/lean/Conjectures/EhMomentFrontier/EhFiniteMaxPower.lean)<br>`L-eh-moment-frontier-eh-finite-max-power` | 证明 | [本地验证 · Local](local.md) |
| [有限和的幂矩估计 · Power moment bound for a finite sum](../eh-moment-frontier/lean/Conjectures/EhMomentFrontier/EhFiniteMomentPower.lean)<br>`L-eh-moment-frontier-eh-finite-moment-power` | 证明 | [本地验证 · Local](local.md) |
| [四阶矩的成对展开公式 · Pairwise decomposition of the fourth moment](../eh-moment-frontier/lean/Conjectures/EhMomentFrontier/EhFourthPairFormula.lean)<br>`L-eh-moment-frontier-eh-fourth-pair-formula` | 证明 | [本地验证 · Local](local.md) |
| [有限集合离差的成对平方恒等式 · Pairwise squared-deviation identity](../eh-moment-frontier/lean/Conjectures/EhMomentFrontier/EhPairSpreadIdentity.lean)<br>`L-eh-moment-frontier-eh-pair-spread-identity` | 证明 | [本地验证 · Local](local.md) |
| [有限壳层的二阶 Cauchy 界 · Second-moment Cauchy bound on a finite shell](../eh-moment-frontier/lean/Conjectures/EhMomentFrontier/EhShellCauchy.lean)<br>`L-eh-moment-frontier-eh-shell-cauchy` | 证明 | [本地验证 · Local](local.md) |
| [壳层最大误差的全类矩上界 · Class-moment bound for shell maximal errors](../eh-moment-frontier/lean/Conjectures/EhMomentFrontier/EhShellMaxMoment.lean)<br>`L-eh-moment-frontier-eh-shell-max-moment` | 证明 | [本地验证 · Local](local.md) |
| [窗口质量乘积上界 · Window mass product bound](../eh-moment-frontier/lean/Conjectures/EhMomentFrontier/EhWindowMass.lean)<br>`L-eh-moment-frontier-eh-window-mass` | 证明 | [本地验证 · Local](local.md) |
| [位移窗口拆分恒等式 · Shift-window partition identity](../eh-moment-frontier/lean/Conjectures/EhMomentFrontier/EhWindowPartition.lean)<br>`L-eh-moment-frontier-eh-window-partition` | 证明 | [本地验证 · Local](local.md) |

[↑ 主题导航 / Subjects](#top)
