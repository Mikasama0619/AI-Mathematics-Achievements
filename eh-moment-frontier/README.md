# EH 矩研究台：已关闭题目的独立复证 / Independent proofs for closed EH moment tasks

[← 成果库](../README.md)　·　[本地验证索引](../catalog/local.md)　·　[核验清单](SHA256SUMS)

本目录收录 **9 份**独立编写的 Lean 源码。对应题目在 [EH 矩研究台](https://www.goldbach.tech/problems/eh-moment-frontier) 已标为证明完成并关闭。本目录的版本未向研究台递交，未取得官方验收或积分，不计入官方成果统计。

This directory archives **9** independently authored Lean proofs. Their tasks are marked proved and closed on the research desk. These versions were not submitted, have no official verdict or points, and are excluded from official acceptance totals.

## 核验 / Verification

原字节使用 Lean 4.36.0（611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9）及锁定 [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) 通过编译、双静态守卫、冻结陈述核对、全新 Lean 内核重放及独立 Nanoda Rust 内核复核。传递公理仅限 propext、Classical.choice、Quot.sound。

The exact original bytes passed compilation with the pinned toolchain, both static checks, frozen-statement matching, fresh Lean kernel replay and independent Nanoda Rust kernel replay. The transitive axioms are within the three listed above. Only the source files and verification hashes are archived; no compiled artifacts or raw logs are included.

| 题号 / Task | 结论 / Result | Lean 源码 / Source |
|---|---|---|
| [L-eh-moment-frontier-eh-close-energy](https://www.goldbach.tech/problems/eh-moment-frontier?lang=zh&lemma=L-eh-moment-frontier-eh-close-energy) | 近对角能量界<br>Near-diagonal energy bound | [EhCloseEnergy.lean](lean/Conjectures/EhMomentFrontier/EhCloseEnergy.lean) |
| [L-eh-moment-frontier-eh-window-mass](https://www.goldbach.tech/problems/eh-moment-frontier?lang=zh&lemma=L-eh-moment-frontier-eh-window-mass) | 窗口质量乘积上界<br>Window mass product bound | [EhWindowMass.lean](lean/Conjectures/EhMomentFrontier/EhWindowMass.lean) |
| [L-eh-moment-frontier-eh-window-partition](https://www.goldbach.tech/problems/eh-moment-frontier?lang=zh&lemma=L-eh-moment-frontier-eh-window-partition) | 位移窗口拆分恒等式<br>Shift-window partition identity | [EhWindowPartition.lean](lean/Conjectures/EhMomentFrontier/EhWindowPartition.lean) |
| [L-eh-moment-frontier-eh-pair-spread-identity](https://www.goldbach.tech/problems/eh-moment-frontier?lang=zh&lemma=L-eh-moment-frontier-eh-pair-spread-identity) | 有限集合离差的成对平方恒等式<br>Pairwise squared-deviation identity | [EhPairSpreadIdentity.lean](lean/Conjectures/EhMomentFrontier/EhPairSpreadIdentity.lean) |
| [L-eh-moment-frontier-eh-finite-max-power](https://www.goldbach.tech/problems/eh-moment-frontier?lang=zh&lemma=L-eh-moment-frontier-eh-finite-max-power) | 有限上确界的幂矩上界<br>Power moment bound for a finite supremum | [EhFiniteMaxPower.lean](lean/Conjectures/EhMomentFrontier/EhFiniteMaxPower.lean) |
| [L-eh-moment-frontier-eh-finite-moment-power](https://www.goldbach.tech/problems/eh-moment-frontier?lang=zh&lemma=L-eh-moment-frontier-eh-finite-moment-power) | 有限和的幂矩估计<br>Power moment bound for a finite sum | [EhFiniteMomentPower.lean](lean/Conjectures/EhMomentFrontier/EhFiniteMomentPower.lean) |
| [L-eh-moment-frontier-eh-shell-cauchy](https://www.goldbach.tech/problems/eh-moment-frontier?lang=zh&lemma=L-eh-moment-frontier-eh-shell-cauchy) | 有限壳层的二阶 Cauchy 界<br>Second-moment Cauchy bound on a finite shell | [EhShellCauchy.lean](lean/Conjectures/EhMomentFrontier/EhShellCauchy.lean) |
| [L-eh-moment-frontier-eh-shell-max-moment](https://www.goldbach.tech/problems/eh-moment-frontier?lang=zh&lemma=L-eh-moment-frontier-eh-shell-max-moment) | 壳层最大误差的全类矩上界<br>Class-moment bound for shell maximal errors | [EhShellMaxMoment.lean](lean/Conjectures/EhMomentFrontier/EhShellMaxMoment.lean) |
| [L-eh-moment-frontier-eh-fourth-pair-formula](https://www.goldbach.tech/problems/eh-moment-frontier?lang=zh&lemma=L-eh-moment-frontier-eh-fourth-pair-formula) | 四阶矩的成对展开公式<br>Pairwise decomposition of the fourth moment | [EhFourthPairFormula.lean](lean/Conjectures/EhMomentFrontier/EhFourthPairFormula.lean) |

逐项环境、来源与 SHA-256 摘要见 [records.json](records.json)；可在本目录运行 sha256sum -c SHA256SUMS 检验源码字节。

See [records.json](records.json) for the per-file verification results and source, frozen statement, compiled module, and replay export hashes. Run sha256sum -c SHA256SUMS here to verify the archived source bytes.

## 题源与背景 / Task provenance and background

公开题面注明来源为 hanx 的 EH 研究笔记；研究台列出的数论背景是 D. H. J. Polymath, [New equidistribution estimates of Zhang type](https://arxiv.org/abs/1402.0811)。本目录独立证明的是列出的有限和式与矩估计，不是完整的 Elliott–Halberstam 猜想。

The public tasks credit hanx’s EH research notes and cite the Polymath paper above as background. This archive independently establishes the listed finite-sum and moment statements, not the Elliott–Halberstam conjecture.
