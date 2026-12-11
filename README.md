# AI Mathematics Achievements

本项目归档在 Goldbach 研究台（Lean 4 / Mathlib）中通过严格形式化类型检查与核验的数学定理证明成果。

> **保密合规声明**：本仓库仅收录已获得官方权威核验 `ACCEPTED` 或题目已在研究台正式关闭的证明成果；所有未决题目严格保密，绝不提前公开。

当前已归档成果总数：**19**

## Goldbach Lean 4 证明归档列表

| # | 日期 (UTC) | 题号 (Gap ID) | 模块 / 源码 | 验证状态 | 备注 / 摘要 |
|---|---|---|---|---|---|
| 1 | 2026-12-11 | `L-goldbach-explore-additive-energy-representation-l2-cauchy-lower` | [`Conjectures.Goldbach.ExploreAdditiveEnergyRepresentationL2CauchyLower`](goldbach/lean/Conjectures/Goldbach/ExploreAdditiveEnergyRepresentationL2CauchyLower.lean) | 官方 CI + LECK ACCEPTED（归档竞态 superseded） | 和集表法数质量守恒与 Cauchy-Schwarz 加性能量下界 |
| 2 | 2026-12-11 | `L-goldbach-explore-brun-titchmarsh-sum-over-moduli-reciprocal-totient` | [`Conjectures.Goldbach.ExploreBrunTitchmarshSumOverModuliReciprocalTotient`](goldbach/lean/Conjectures/Goldbach/ExploreBrunTitchmarshSumOverModuliReciprocalTotient.lean) | 官方 CI + LECK ACCEPTED（归档竞态 superseded） | Brun-Titchmarsh 模族求和与欧拉函数倒数转换 |
| 3 | 2026-12-11 | `L-goldbach-explore-page-siegel-zero-repulsion-exclusion-interval` | [`Conjectures.Goldbach.ExplorePageSiegelZeroRepulsionExclusionInterval`](goldbach/lean/Conjectures/Goldbach/ExplorePageSiegelZeroRepulsionExclusionInterval.lean) | 官方 CI + LECK ACCEPTED（归档竞态 superseded） | Page 零点禁区转显式 Siegel-Walfisz 对数幂节省 |
| 4 | 2026-12-11 | `L-goldbach-explore-smooth-rough-dickman-complement-conservation` | [`Conjectures.Goldbach.ExploreSmoothRoughDickmanComplementConservation`](goldbach/lean/Conjectures/Goldbach/ExploreSmoothRoughDickmanComplementConservation.lean) | 本地严格编译通过（题目已关闭） | y-光滑与 y-粗糙子集不相交及混合壳层基数守恒 |
| 5 | 2026-12-11 | `L-goldbach-explore-tatuzawa-effective-siegel-dichotomy-exception` | [`Conjectures.Goldbach.ExploreTatuzawaEffectiveSiegelDichotomyException`](goldbach/lean/Conjectures/Goldbach/ExploreTatuzawaEffectiveSiegelDichotomyException.lean) | 官方 CI + LECK ACCEPTED（归档竞态 superseded） | Tatuzawa 有限模集至多一例外模数剥离与有效下界 |
| 6 | 2026-12-11 | `L-goldbach-synth-burgess-vs-polya-vinogradov-short-sum-crossover` | [`Conjectures.Goldbach.SynthBurgessVsPolyaVinogradovShortSumCrossover`](goldbach/lean/Conjectures/Goldbach/SynthBurgessVsPolyaVinogradovShortSumCrossover.lean) | 官方 CI + LECK ACCEPTED（归档竞态 superseded） | Burgess 与 Polya-Vinogradov 短特征和交叉窗口 |
| 7 | 2026-12-11 | `L-goldbach-synth-motohashi-vs-mv-brun-titchmarsh-strict-improvement` | [`Conjectures.Goldbach.SynthMotohashiVsMvBrunTitchmarshStrictImprovement`](goldbach/lean/Conjectures/Goldbach/SynthMotohashiVsMvBrunTitchmarshStrictImprovement.lean) | 官方 CI + LECK ACCEPTED（归档竞态 superseded） | Motohashi 与 Montgomery-Vaughan 常数精确差值与比值 |
| 8 | 2026-12-11 | `L-goldbach-synth-sum-product-exponent-hierarchy-elekes-solymosi-rudnev` | [`Conjectures.Goldbach.SynthSumProductExponentHierarchyElekesSolymosiRudnev`](goldbach/lean/Conjectures/Goldbach/SynthSumProductExponentHierarchyElekesSolymosiRudnev.lean) | 官方 CI + LECK ACCEPTED（归档竞态 superseded） | Elekes / Solymosi / Rudnev-Stevens 和积指数阶梯 |
| 9 | 2026-12-11 | `L-goldbach-ant-ok-unit-scaling-binary-prime-sum` | [`Conjectures.Goldbach.AntOkUnitScalingBinaryPrimeSum`](goldbach/lean/Conjectures/Goldbach/AntOkUnitScalingBinaryPrimeSum.lean) | 官方 ACCEPTED (+2分) | 代数整数环 O_K 单位放缩保持二元素元和 |
| 10 | 2026-12-11 | `L-goldbach-ant-zsqrt3-no-norm-neg-one-and-fund-unit` | [`Conjectures.Goldbach.AntZsqrt3NoNormNegOneAndFundUnit`](goldbach/lean/Conjectures/Goldbach/AntZsqrt3NoNormNegOneAndFundUnit.lean) | 官方 CI + LECK ACCEPTED（归档竞态 superseded） | 实二次整环 Z[sqrt(3)] 无范数 -1 元与基本单位 2+sqrt(3) |
| 11 | 2026-12-11 | `L-goldbach-ant-qneg11-norm-posdef-and-units` | [`Conjectures.Goldbach.AntQneg11NormPosdefAndUnits`](goldbach/lean/Conjectures/Goldbach/AntQneg11NormPosdefAndUnits.lean) | 官方 ACCEPTED (+3分) | 虚二次整环 Z[(1+sqrt(-11))/2] 范数正定配方与单位群 |
| 12 | 2026-12-11 | `L-goldbach-ant-qneg7-norm-posdef-and-units` | [`Conjectures.Goldbach.AntQneg7NormPosdefAndUnits`](goldbach/lean/Conjectures/Goldbach/AntQneg7NormPosdefAndUnits.lean) | 官方 CI + LECK ACCEPTED（归档竞态 superseded） | 虚二次整环 Z[(1+sqrt(-7))/2] 范数正定配方与单位群 |
| 13 | 2026-12-11 | `L-goldbach-ant-zneg5-two-three-irreducible-not-prime` | [`Conjectures.Goldbach.AntZneg5TwoThreeIrreducibleNotPrime`](goldbach/lean/Conjectures/Goldbach/AntZneg5TwoThreeIrreducibleNotPrime.lean) | 官方 ACCEPTED (+5分) | 虚二次整环 Z[sqrt(-5)] 中 2 与 3 不可约但非素元 |
| 14 | 2026-12-11 | `L-goldbach-ant-qneg11-boundary-line-mod-three-obstruction` | [`Conjectures.Goldbach.AntQneg11BoundaryLineModThreeObstruction`](goldbach/lean/Conjectures/Goldbach/AntQneg11BoundaryLineModThreeObstruction.lean) | 官方 ACCEPTED (+7分) | 证明 O_Q(√-11) 中边界线模 3 障碍定理，官方权威核验通过入账 +7 分 |
| 15 | 2026-12-11 | `L-goldbach-ant-qneg11-quadrant-binary-counterexample-19-42` | [`Conjectures.Goldbach.AntQneg11QuadrantBinaryCounterexample1942`](goldbach/lean/Conjectures/Goldbach/AntQneg11QuadrantBinaryCounterexample1942.lean) | 官方 ACCEPTED (+9分) | 证明 O_Q(√-11) 第一象限中 (19, 42) 无法表为两第一象限素元之和，官方权威核验通过入账 +9 分 |
| 16 | 2026-12-11 | `L-goldbach-ant-qneg11-primes-in-all-nonzero-parities` | [`Conjectures.Goldbach.AntQneg11PrimesInAllNonzeroParities`](goldbach/lean/Conjectures/Goldbach/AntQneg11PrimesInAllNonzeroParities.lean) | 官方 CI + LECK ACCEPTED（归档竞态 superseded） | 证明 O_Q(√-11) 中三个非零奇偶类中均存在素元，官方 CI 与 LECK 核验通过，因归档竞态关闭 |
| 17 | 2026-12-11 | `L-goldbach-ant-zneg2-odd-re-binary-reduction` | [`Conjectures.Goldbach.AntZneg2OddReBinaryReduction`](goldbach/lean/Conjectures/Goldbach/AntZneg2OddReBinaryReduction.lean) | 官方 CI + LECK ACCEPTED（归档竞态 superseded） | 证明 ℤ[√-2] 中实部为奇数的二元哥德巴赫归约定理，官方 CI 与 LECK 核验通过，因归档竞态关闭 |
| 18 | 2026-12-11 | `L-goldbach-ant-okpoly-eisenstein-monic-degree-n-split` | [`Conjectures.Goldbach.AntOkpolyEisensteinMonicDegreeNSplit`](goldbach/lean/Conjectures/Goldbach/AntOkpolyEisensteinMonicDegreeNSplit.lean) | 官方 CI + LECK ACCEPTED（归档竞态 superseded） | 证明由 Eisenstein 判别法构造多项式环首一 n 次不可约双素元拆分，官方 CI 与 LECK 核验通过，因归档竞态关闭 |
| 19 | 2026-12-11 | `L-goldbach-ant-okpoly-pollack-equal-degree-two-irreducibles` | [`Conjectures.Goldbach.AntOkpolyPollackEqualDegreeTwoIrreducibles`](goldbach/lean/Conjectures/Goldbach/AntOkpolyPollackEqualDegreeTwoIrreducibles.lean) | 官方 ACCEPTED (+13分) | 证明有限域/数域多项式环上等次双不可约多项式和定理（Pollack 风格），官方权威核验通过入账 +13 分 |
