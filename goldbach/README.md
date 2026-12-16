# 📚 Goldbach 形式化证明归档 / Goldbach Formal Proofs Archive

[![Standard Proofs](https://img.shields.io/badge/Standard%20Proofs-85%20(7%2C258%20lines)-orange.svg)](./difficulty/README.md)
[![Frontier Proofs](https://img.shields.io/badge/Frontier%20Proofs-3%20(281%2C274%20lines)-blueviolet.svg)](./frontier-proofs/README.md)
[![Total Lean Files](https://img.shields.io/badge/Total%20Lean%20Files-548-blue.svg)](./lean/README.md)

> [← 返回主仓库 README](../README.md)

本目录集中存放参与 **知乎 研 Club（AI4S）**「强哥德巴赫猜想协作研究台」期间所完成的所有 Lean 4 / Mathlib4 形式化证明源码、分级索引、元数据与前沿难题归档。  
*This directory houses all Lean 4 / Mathlib4 formalized proof sources, difficulty-tiered indexes, structured metadata, and frontier research-level proof archives.*

---

## 🗂️ 目录结构 / Directory Layout

```text
goldbach/
├── frontier-proofs/   # 🌟 前沿研究级大型多模块证明项目（3 项 · 463 文件 · 281,274 行）
├── difficulty/        # 📊 按难度分级的双语专题索引（01-基础 ~ 05-极难，共 85 题）
├── lean/              # 📜 常规单文件 Lean 4 / Mathlib4 证明源码（85 文件 · 7,258 行）
└── records.json       # 🧾 85 题常规证明的结构化双语元数据
```

---

## 🧭 快速导航 / Quick Navigation

| 模块 / Section | 说明 / Description | 规模 / Scale | 入口 / Link |
|---|---|---|---|
| **🌟 前沿难题专区** | 多模块、十万行级前沿研究难度 Lean 4 项目（Maynard 11/21、广义 Fermat `x⁵ + y⁵ ≠ z¹⁷`、Fermat–Catalan (2, 3, 7)） | 3 项 · 463 文件 · 281,274 行 | [`frontier-proofs/`](./frontier-proofs/README.md) |
| **📊 难度分级索引** | 按代码体量与数学深度划分为 5 个梯度的双语索引文档 | 5 份索引 · 85 题 | [`difficulty/`](./difficulty/README.md) |
| **📜 常规 Lean 源码** | 独立单文件 Lean 4 / Mathlib4 形式化证明源码目录 | 85 文件 · 7,258 行 | [`lean/`](./lean/README.md) |
| **🧾 元数据清单** | 机器可读的 JSON 索引（含题号、模块路径、行数、难度与双语摘要） | 85 条记录 | [`records.json`](./records.json) |
