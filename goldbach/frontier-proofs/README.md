# 前沿项目 · Frontier projects

[← 成果库](../../README.md)　/　[Goldbach](../README.md)　/　[按论文作者查找 / Authors](../../catalog/papers.md)　/　[资料与下载](../../catalog/#downloads)

这里有 **4 道题、5 份归档**。Fermat–Catalan 的两个版本共享题号，各自保存源码和校验记录。陈氏定理的源码包与终验包属于同一版本。

*Four problems, five archives. The two Fermat–Catalan versions are listed separately. The Chen archive includes a full source package and a smaller audit package.*

## 项目目录 · Projects

| 项目与版本 / Project | 状态 / Status | Lean 源码 / Sources | 校验 / SHA-256 |
|:--|:--|--:|:--|
| [Fermat–Catalan (2, 3, 7)](L-goldbach-fct-cube7/) | 官方验收 · Accepted | 128 | [清单](L-goldbach-fct-cube7/SHA256SUMS) |
| [Fermat–Catalan · dot](L-goldbach-fct-cube7-dot/) | 本地独立版本 · Local | 127 | [清单](L-goldbach-fct-cube7-dot/SHA256SUMS) |
| [陈氏定理 · Chen](L-goldbach-alpoge-liu-chen-explicit-large-range/) | 本地条件性结论 · GRH assumption | 1,446 (ZIP) | [两份 ZIP 的校验清单](L-goldbach-alpoge-liu-chen-explicit-large-range/packages/SHA256SUMS) |
| [Maynard 11/21](L-goldbach-maynard-2025-fixed-residue-11over21-convenient-divisors/) | 研究快照 · Snapshot | 229 | [清单](L-goldbach-maynard-2025-fixed-residue-11over21-convenient-divisors/SHA256SUMS) |
| [广义 Fermat · x⁵ + y⁵ ≠ z¹⁷](L-goldbach-anon16-fermat5p17/) | 预检与审计 · Preflight | 106 | [清单](L-goldbach-anon16-fermat5p17/SHA256SUMS) |

源码数按各版本的证明模块统计。审计脚本单列，压缩包中重复收录的源码只计一次。

## 项目亮点 / Project Highlights

### 1. Maynard 11/21 · 固定非零余类与方便因子
- **题号 / Gap ID**：[`L-goldbach-maynard-2025-fixed-residue-11over21-convenient-divisors`](https://www.goldbach.tech/?lemma=L-goldbach-maynard-2025-fixed-residue-11over21-convenient-divisors)
- **规模 / Scale**：229 个 Lean 文件，共 114,515 行代码（Lean 4.36.0）
- **核心入口**：[`Maynard2025FixedResidue11over21ConvenientDivisors.lean`](./L-goldbach-maynard-2025-fixed-residue-11over21-convenient-divisors/lean/Conjectures/Goldbach/Maynard2025FixedResidue11over21ConvenientDivisors.lean)
- **说明 / Notes**：个人独立研究版本归档；随附研究快照记录两项冻结结论已通过本地 Lean 4 严格编译与传递公理检查，完整源码已通过 [`SHA256SUMS`](./L-goldbach-maynard-2025-fixed-residue-11over21-convenient-divisors/SHA256SUMS) 逐文件校验。详见 [项目 README](./L-goldbach-maynard-2025-fixed-residue-11over21-convenient-divisors/README.md)。

### 2. 广义 Fermat 方程 `x⁵ + y⁵ ≠ z¹⁷`
- **题号 / Gap ID**：[`L-goldbach-anon16-fermat5p17`](https://www.movan.tech/goldbach/?lang=zh&lemma=L-goldbach-anon16-fermat5p17#top)
- **规模 / Scale**：106 个 Lean 文件，共 63,749 行代码（Lean 4.36.0）
- **核心入口**：[`Anon16Fermat5p17.lean`](./L-goldbach-anon16-fermat5p17/lean/Conjectures/Goldbach/Anon16Fermat5p17.lean)
- **验证附件**：[编译顺序](./L-goldbach-anon16-fermat5p17/verification/order.txt) · [冻结命题](./L-goldbach-anon16-fermat5p17/verification/frozen.statement) · [公理审计记录](./L-goldbach-anon16-fermat5p17/verification/audit.log) · [本地预检结果](./L-goldbach-anon16-fermat5p17/verification/preflight.json) · [`SHA256SUMS`](./L-goldbach-anon16-fermat5p17/SHA256SUMS)
- **说明 / Notes**：对任意非零且整体互素的整数 `x, y, z`，形式化证明 `x⁵ + y⁵ ≠ z¹⁷`；随附原始 ZIP（含 Git bundle）与恢复编译说明。详见 [项目 README](./L-goldbach-anon16-fermat5p17/README.md)。

### 3. Fermat–Catalan (2, 3, 7) · 本原解的显式上界
- **题号 / Gap ID**：[`L-goldbach-fct-cube7`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-fct-cube7#top)
- **规模 / Scale**：128 个 Lean 文件，共 103,010 行代码（Lean 4.36.0）
- **核心入口**：[`FctCube7.lean`](./L-goldbach-fct-cube7/lean/Conjectures/Goldbach/FctCube7.lean)
- **官方验收 / Official verdict**：[ACCEPTED · 1,488 分](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/373fea8ed2c11a73a04c434af6e2587863399e97)，编译与独立内核重放均通过 128/128。[项目说明](./L-goldbach-fct-cube7/README.md) · [`SHA256SUMS`](./L-goldbach-fct-cube7/SHA256SUMS)

---

### 4. Fermat–Catalan · dot 独立版本

[两条证明的故事](L-goldbach-fct-cube7-dot/)记录了同一份早期存档如何形成两个版本。[独立入口](L-goldbach-fct-cube7-dot/lean/Conjectures/Goldbach/FctCube7.lean)汇合 127 个模块，共 102,536 行。本地验证通过，未递交研究台，不重复计分。

### 5. 陈氏定理大范围显式下界 · Chen’s theorem

[陈氏定理的协作记录](L-goldbach-alpoge-liu-chen-explicit-large-range/)保留了广义黎曼猜想前提 `PrimitiveZeroLine`。在此前提下，结论覆盖所有不小于 4 × 10¹⁸ 的偶数。

- [全量源码](L-goldbach-alpoge-liu-chen-explicit-large-range/packages/Chen-Frozen-1446-Sources.zip)含 1,446 份 Lean 源码、环境清单与重放脚本。
- [终验小包](L-goldbach-alpoge-liu-chen-explicit-large-range/packages/Chen-Frozen-Final-Audit.zip)保留 3 份终验源码、编译产物与日志。

## 完整性校验 · Integrity

下载对应版本，在其 `SHA256SUMS` 所在目录运行下列命令。陈氏定理的清单位于 `packages/`。此步骤只比对文件字节，重放证明请参阅相应项目的说明。

```bash
sha256sum -c SHA256SUMS
```
