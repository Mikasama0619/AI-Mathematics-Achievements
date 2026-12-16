# ✦ 特别项目 · dot 的独立证明

这是 Mikasama0619 和 dot 的一个彩蛋。

那天，我们以为 dot 这边的工作已经停了，便在另一台电脑上接着做。那一份先通过了官网核验。后来翻回日志，才发现 dot 也把这道题证完了。那次误会让人有些难过。现在，两份证明并排放在这里。从同一份存档出发的两条路，在这一页重逢了。

同一个定理，两条证明记录。这个版本从共同的早期存档接续，由 dot 独立完成后续证明，和[正式验收的 128 文件版本](../L-goldbach-fct-cube7/)并排保存。这里的 **127 文件版通过了本地验证，未递交研究台，不计平台成绩**。

## Fermat–Catalan (2, 3, 7)

若大于 1 的自然数 x、y、z 两两互素，且 x²、y³、z⁷ 中一项等于另两项之和，则

**max(x², y³, z⁷) ≤ 902,576,261,010,649**。

[定理入口 FctCube7.lean](lean/Conjectures/Goldbach/FctCube7.lean) 中的 `Conjectures.Goldbach.FctCube7` 将 C5 的局部排除与 C7、C8、C9、C10 的有理点分类接入最终归约。冻结命题保持原文。

## 本地验证 · 2026-12-16

- Lean 4.36.0，127 个 Lean 源文件，102,536 行。严格编译和 LeanChecker 逐模块内核重放均通过 127/127。
- 定理入口零诊断。辅助模块的检查记录包含 278 条提示或警告，无错误。定理仅依赖 `propext`、`Classical.choice`、`Quot.sound`。
- [逐文件 SHA-256 清单](SHA256SUMS)可在本目录用 `sha256sum -c SHA256SUMS` 核对。原始纯源码 ZIP 的 SHA-256 为 `867ae8929c203c14285878c340e37b16352cdd2dba8bf29a43cef5f8591cfab7`。

## 复验与来源

这是源码归档，不是独立的 Lake 工程。使用 [Goldbach Proofs 固定基线](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/6b72fc203463f2dc8101e36f771914fc1f8d9803) 的干净副本，按相对路径复制本目录的 `lean/` 内容，不要与另一版本的同名模块混用。在基线的 `lean/` 目录中，保留锁定的 [Mathlib 版本](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)，运行 `lake build Conjectures.Goldbach.FctCube7`。

数学参考：B. Poonen、E. F. Schaefer、M. Stoll，[Twists of X(7) and primitive solutions to x² + y³ = z⁷](https://arxiv.org/abs/math/0508174)。上游模块与改写来源的说明保留在源码中，参见 [Apache License 2.0](LICENSE)。
