# 📊 按难度分类专题索引 / Proofs by Difficulty

[![Total Standard Proofs](https://img.shields.io/badge/Standard%20Proofs-85-orange.svg)](#难度梯度总览--difficulty-tiers)
[![Total Lines](https://img.shields.io/badge/Total%20Lines-7%2C258-blue.svg)](#难度梯度总览--difficulty-tiers)
[![Lean 4 / Mathlib4](https://img.shields.io/badge/Lean%204-Mathlib4-brightgreen.svg)](../lean/README.md)

> [← 返回主仓库 README](../../README.md) ｜ [📂 Goldbach 目录总览](../README.md) ｜ [🌟 前沿难题专区](../frontier-proofs/README.md) ｜ [📜 常规 Lean 源码](../lean/README.md)

本目录按形式化证明的代码体量与数学深度，将 **85** 项常规单文件 Lean 4 证明划分为 5 个难度梯度，便于按专题与复杂度浏览检索。更高体量的多模块大型研究项目请前往 **[🌟 前沿难题专区](../frontier-proofs/README.md)**。  
*This directory organizes the **85** standalone Lean 4 proofs into 5 difficulty tiers by code scale and mathematical depth. For large multi-module research-grade formalizations, see **[Frontier Proofs](../frontier-proofs/README.md)**.*

---

## 难度梯度总览 / Difficulty Tiers

| 等级 / Tier | 题目数 / Count | 占比 / Share | 分布 / Distribution | 代码体量 / Lines | 典型特征 / Characteristics | 专题页 / Page |
|---|---:|---:|---|---|---|---|
| 🟢 **01 · 基础 / Foundational** | 16 | 18.8% | `████░░░░░░` | 1–30 行 | 初等恒等式、模运算锁死、单步阈值与比值不等式、基本单位放缩 | [01-基础.md](./01-基础.md) |
| 🔵 **02 · 简易 / Easy** | 34 | 40.0% | `████████░░` | 31–55 行 | 标准 Cauchy-Schwarz / Abel 分部求和、基本筛法与和集比较、二次整环范数配方与单位群 | [02-简易.md](./02-简易.md) |
| 🟡 **03 · 普通 / Medium** | 21 | 24.7% | `█████░░░░░` | 56–115 行 | 多步引理组合、Freiman/Ruzsa 加性组合、Baker/Erdős-Kac/Farey 主弧、Sato-Tate 递推与模障碍 | [03-普通.md](./03-普通.md) |
| 🟠 **04 · 困难 / Hard** | 10 | 11.8% | `██░░░░░░░░` | 116–250 行 | 长篇构造与精细估计（GUE 排斥核、Halász 伪装距离、Ramanujan 欧拉乘积、显式反例族与四移位归约） | [04-困难.md](./04-困难.md) |
| 🔴 **05 · 极难 / Very Hard** | 4 | 4.7% | `█░░░░░░░░░` | 251+ 行 | 重型主定理与深度分析/代数数论形式化（Lemos–de Araújo、Pollack、Alpoge 实尾界、ℤ[√-5] 无穷反例） | [05-极难.md](./05-极难.md) |
| 🌟 **前沿难题 / Frontier** | **2** | — | *独立专区* | **60k–114k+ 行** | 百模块级大型前沿研究证明（Maynard 11/21、广义 Fermat `x⁵ + y⁵ ≠ z¹⁷`） | [frontier-proofs/](../frontier-proofs/README.md) |
