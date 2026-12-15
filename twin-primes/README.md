# 孪生素数研究台 / Twin Primes Research Desk

[← 返回成果库 / Back to the archive](../README.md) · [官方研究台 / Research desk](https://www.goldbach.tech/problems/twin-primes) · [结构化元数据 / Records](records.json)

本目录归档该研究台上已验收的 Lean 4 结果，保留官方模块路径。下列反驳针对指定的函数域引理，不是孪生素数猜想本身。

This directory archives accepted Lean 4 results from the Twin Primes desk and preserves their official module paths. The refutation below concerns the specified function-field lemma, not the twin prime conjecture itself.

归档 / Archived：**1** ｜ 本人官方 ACCEPTED / Officially accepted：**1**（反驳 / refutation）

如链接指向官方主分支，表示归档时已核对公开源码，尚未确认正式发布提交 SHA。 / An upstream-main link indicates that the public source matched at archive time and its immutable publication SHA was not yet confirmed.

| 日期 / Date (UTC) | 题号 / Gap ID | 定理与理论名称 / Theorem (ZH / EN) | 行数 / Lines | 模块与源码 / Module & Source | 验证状态 / Status | 摘要 / Summary (ZH / EN) |
|---|---|---|---:|---|---|---|
| 2026-12-15 | [L-twin-primes-fq-char3-conic-euler-cancel-and-prime-power-rank](https://www.goldbach.tech/problems/twin-primes?lang=zh&lemma=L-twin-primes-fq-char3-conic-euler-cancel-and-prime-power-rank) | **特征 3 函数域中截断欧拉积恒等式的反例**<br>*Counterexample to the Truncated Euler-Product Identity in Characteristic Three* | 230 | [Conjectures.Cuts.Refuteea9baad9b2c4d4a5cf6cff8e](lean/Conjectures/Cuts/Refuteea9baad9b2c4d4a5cf6cff8e.lean) · [官方主分支源码 / Upstream main](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Cuts/Refuteea9baad9b2c4d4a5cf6cff8e.lean) | 官方 ACCEPTED（反驳，+23 分） / Official ACCEPTED (refutation, +23 pts) | 取 K=𝔽₃、Q=X、截断次数 w=0；所写恒等式左端为 3/2、右端为 1，故反驳该冻结命题。<br>*Take K=𝔽₃, Q=X, and truncation w=0. The stated identity has left side 3/2 and right side 1, refuting the frozen statement.* |
