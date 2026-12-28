# 强哥德巴赫猜想 · Goldbach

[← 成果库](../README.md)　/　[全库分类](../catalog/)　/　[研究台](https://www.goldbach.tech/?lang=zh)

这里按两种规模归档。常规题保留独立的 Lean 文件，前沿项目保留模块树、编译记录或可重放的源码包。

*Browse standalone proofs by source length, or open a research project for its module tree, provenance and verification files.*

## 常规证明 · Standalone proofs

[源码目录](lean/Conjectures/Goldbach/)　·　[双语摘要与行数分组](difficulty/)　·　[结构化记录](records.json)

| 分组 / Group | 题数 | 行数范围 | 示例 |
|:--|--:|--:|:--|
| [第 1 组 · Group 1](difficulty/01-基础.md) | 16 | 1–30 | Turán 极值度、模运算 |
| [第 2 组 · Group 2](difficulty/02-简易.md) | 34 | 31–55 | Cauchy–Schwarz、不等式与二次整环 |
| [第 3 组 · Group 3](difficulty/03-普通.md) | 21 | 56–115 | 加性组合、主弧估计 |
| [第 4 组 · Group 4](difficulty/04-困难.md) | 10 | 116–250 | Halász 伪装距离、显式反例 |
| [第 5 组 · Group 5](difficulty/05-极难.md) | 4 | 251+ | 多项式哥德巴赫定理、实尾界 |

## 前沿项目 · Frontier projects

[项目索引与核验材料](frontier-proofs/)收录四道题的五份归档。Fermat–Catalan 的官方版与 dot 版并列保留，陈氏定理的源码和终验材料以 ZIP 保存。

| 题目 / Problem | 版本 / Versions |
|:--|:--|
| Fermat–Catalan (2, 3, 7) | [官方验收](frontier-proofs/L-goldbach-fct-cube7/) · [dot 独立版本](frontier-proofs/L-goldbach-fct-cube7-dot/) |
| 陈氏定理大范围显式下界 | [条件性结论与重放包](frontier-proofs/L-goldbach-alpoge-liu-chen-explicit-large-range/) |
| Maynard 11/21 | [个人研究快照](frontier-proofs/L-goldbach-maynard-2025-fixed-residue-11over21-convenient-divisors/) |
| 广义 Fermat 方程 x⁵ + y⁵ ≠ z¹⁷ | [源码与审计记录](frontier-proofs/L-goldbach-anon16-fermat5p17/) |
