# 🌟 Frontier Proofs / 前沿难题 Lean 4 证明存档

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg?logo=lean)](https://lean-lang.org/)
[![Projects](https://img.shields.io/badge/Projects-2-blueviolet.svg)](#收录总览--archived-projects)
[![Lean Files](https://img.shields.io/badge/Lean%20Files-335-informational.svg)](#收录总览--archived-projects)
[![Total Lines](https://img.shields.io/badge/Total%20Lines-178%2C264-success.svg)](#收录总览--archived-projects)
[![Integrity](https://img.shields.io/badge/Integrity-SHA--256%20Verified-brightgreen.svg)](#完整性校验--integrity-verification)

> [← 返回主仓库 README](../../README.md) ｜ [📂 Goldbach 目录总览](../README.md) ｜ [📊 常规难度索引](../difficulty/README.md) ｜ [📜 常规 Lean 源码](../lean/README.md)

本目录专门用于归档达到**前沿研究级难度**的大型 Lean 4 形式化验证项目。与常规单文件题库（`goldbach/lean/`）不同，本专区收录的项目通常包含上百个深度耦合的子模块、数万至十余万行形式化代码，并附带完整的 `SHA256SUMS` 校验清单及构建/审计记录。  
*This directory archives **frontier research-level** Lean 4 formalization projects. Unlike the standalone single-file proofs in `goldbach/lean/`, projects here span hundreds of coupled modules and tens to hundreds of thousands of lines of formalized code, accompanied by `SHA256SUMS` manifests and verification records.*

---

## 收录总览 / Archived Projects

| # | 题号 / Gap ID | 定理与核心内容 / Theorem & Topic | 文件数 / Files | 代码行数 / Lines | 环境 / Lean | 归档入口 / Entry |
|---:|---|---|---:|---:|---|---|
| 1 | `L-goldbach-maynard-2025-fixed-residue-11over21-convenient-divisors` | **Maynard 11/21 · 固定非零余类与方便因子**<br>*Maynard 11/21 · Fixed Nonzero Residue Class & Convenient Divisors* | **229** | **114,515** | Lean 4.36.0 | [📂 查看目录](./L-goldbach-maynard-2025-fixed-residue-11over21-convenient-divisors/) |
| 2 | `L-goldbach-anon16-fermat5p17` | **广义 Fermat 方程 `x⁵ + y⁵ ≠ z¹⁷`（非零整体互素整数）**<br>*Generalized Fermat Equation `x⁵ + y⁵ ≠ z¹⁷` (Nonzero Coprime Integers)* | **106** | **63,749** | Lean 4.36.0 | [📂 查看目录](./L-goldbach-anon16-fermat5p17/) |
| | **合计 / Total** | **2 项前沿研究级大型形式化项目** | **335** | **178,264** | Lean 4.36.0 | — |

---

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

---

## 完整性校验 / Integrity Verification

在对应项目子目录内运行以下命令即可校验归档文件完整性：

```bash
sha256sum -c SHA256SUMS
```

---

> [← 返回主仓库 README](../../README.md) ｜ [📂 Goldbach 目录总览](../README.md) ｜ [📊 常规难度索引](../difficulty/README.md)
