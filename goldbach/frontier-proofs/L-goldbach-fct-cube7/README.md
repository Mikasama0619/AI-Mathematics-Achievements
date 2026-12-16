# Fermat–Catalan (2, 3, 7) · 本原解的显式上界

**Goldbach 官方 ACCEPTED · 1,488 分 · 2026-12-16** | [题目 L-goldbach-fct-cube7](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-fct-cube7#top) · [官方收录提交 `373fea8e`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/373fea8ed2c11a73a04c434af6e2587863399e97) · [Lean 证明入口](lean/Conjectures/Goldbach/FctCube7.lean)

设 `x, y, z` 为两两互素且均大于 1 的自然数。若 `x², y³, z⁷` 中有一项等于另两项之和，则

**max(x², y³, z⁷) ≤ 902,576,261,010,649**。

*For pairwise coprime natural numbers x, y, z greater than 1, if one of x², y³, z⁷ is the sum of the other two, then the maximum of these three powers is at most 902,576,261,010,649.*

## 证明与核验 / Proof and verification

- 定理：`Conjectures.Goldbach.FctCube7`。入口汇合 [C₅ 归约](lean/Conjectures/Goldbach/FctCube7/C5HKAdapter.lean) 与 [C₇](lean/Conjectures/Goldbach/FctCube7/C7Classify.lean)、[C₈](lean/Conjectures/Goldbach/FctCube7/C8Classify.lean)、[C₉](lean/Conjectures/Goldbach/FctCube7/C9Classify.lean)、[C₁₀](lean/Conjectures/Goldbach/FctCube7/C10GridGlueDraft.lean) 的曲线结论。
- V5-S：128 个 Lean 4.36.0 源文件，103,010 行。各文件与官方收录提交逐字节一致；文件名中保留的 `Draft` 是原模块名。
- 官方核验：编译 128/128，LECK 独立内核重放 128/128。所用公理仅 `propext`、`Classical.choice`、`Quot.sound`。
- [源码清单](manifest.json) SHA-256：`3573966fcff5ad32dcc288b48c14e6a6ff12a6f75e07fa0c856c604731eac576`。

*The 128 archived Lean files match the published upstream commit byte for byte. The official build and independent LECK replay both passed for all 128 files.*

## 复核 / Reproduction

在本目录运行 `sha256sum -c SHA256SUMS` 可核对归档。这里保存的是证明源码，不是独立 Lake 工程。构建时可在[官方收录版本](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/373fea8ed2c11a73a04c434af6e2587863399e97)的 `lean/` 目录，使用该版本锁定的依赖执行：

```sh
lake build Conjectures.Goldbach.FctCube7
```

*Check this archive with `sha256sum -c SHA256SUMS`. For a build, use the linked upstream revision, its pinned dependencies and the command above from its `lean/` directory.*

## 来源与许可 / References and license

- B. Poonen, E. F. Schaefer, M. Stoll, [Twists of X(7) and primitive solutions to x² + y³ = z⁷](https://arxiv.org/abs/math/0508174), Duke Mathematical Journal 137 (2007). 参见其中的下降、局部计算与曲线有理点分析。
- Goldbach Proofs：[TorsionCount 及辅助模块](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/373fea8ed2c11a73a04c434af6e2587863399e97/lean/Conjectures/Goldbach/FnsTwistsAtTwo/TorsionCount)；实三次域部分改写自 [Anon16Fermat5p17](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/6b72fc203463f2dc8101e36f771914fc1f8d9803/lean/Conjectures/Goldbach/Anon16Fermat5p17) 的 BField、BClass、BPrimary 与 BConclusion。另参考 Gandhi, *Generalized Fermat’s Last Theorem and Regular Primes* (1970), §2。
- [ReductionField](lean/Conjectures/Goldbach/FctCube7/ReductionField.lean) 中的 Hermite 论证改写自 Xavier Roblot 在 [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) 的工作。原文件保留各处来源说明。
- 本目录的 Lean 源码按[上游许可](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/373fea8ed2c11a73a04c434af6e2587863399e97/LICENSE)归档：[Apache License 2.0](LICENSE)。
