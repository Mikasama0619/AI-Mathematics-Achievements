# 函数域反例 · Twin Primes

[← 论文与证明 / Papers](../papers.md) · [数学主题 / Subjects](../topics.md) · [核验状态 / Status](../README.md)

题名链接打开 Lean 文件，题号链接打开研究台原始记录。**题面引文**沿用平台指定的来源，**相关文献**用于交代方法或背景。两者都须结合“范围”阅读。

*Open the title for Lean and the ID for the task record. A cited paper may supply background or a hypothesis. The final column specifies the actual scope.*

两条反驳均针对旧题面。题源记为 nap 的 8d2c9e4 版手稿。关联论文中有修订版模块，不能从旧题反例推断论文结论不成立。

| 归档题名与源码 / Lean | 作者与资料 / References | 范围 / Scope |
|:--|:--|:--|
| [特征三函数域中 AP 傅里叶拉回的次数边界反例](../../twin-primes/lean/Conjectures/Cuts/Refute2d426a03729f03c4c374c45c.lean)<br>[L-twin-primes-fq-char3-conic-ap-pullback-and-axis-density](https://www.goldbach.tech/api/v1/tasks/L-twin-primes-fq-char3-conic-ap-pullback-and-axis-density) | 题源 · nap · [手稿 §11](https://github.com/429349613/fq-char3-two-point-chowla/blob/8d2c9e4/paper/main.tex)<br><br>相关文献 · Zhengwang Luo、Changlong Du、HY Wang · [Two Independent Proofs of the Two-Point Chowla Conjecture in Characteristic Three](<https://hexagonmath.org/2612.02389>) | **反驳** · 关联论文第 16 节引理 16.1 的缩短空间傅里叶拉回。Lean 反驳旧冻结表述的次数边界，论文表 5 列有同名 V2 模块。 |
| [特征 3 函数域中截断欧拉积恒等式的反例](../../twin-primes/lean/Conjectures/Cuts/Refuteea9baad9b2c4d4a5cf6cff8e.lean)<br>[L-twin-primes-fq-char3-conic-euler-cancel-and-prime-power-rank](https://www.goldbach.tech/api/v1/tasks/L-twin-primes-fq-char3-conic-euler-cancel-and-prime-power-rank) | 题源 · nap · [手稿 §7](https://github.com/429349613/fq-char3-two-point-chowla/blob/8d2c9e4/paper/main.tex)<br><br>相关文献 · Zhengwang Luo、Changlong Du、HY Wang · [Two Independent Proofs of the Two-Point Chowla Conjecture in Characteristic Three](<https://hexagonmath.org/2612.02389>) | **反驳** · 关联论文第 12 节引理 12.1 的截断欧拉积恒等式。Lean 以 𝔽₃、Q=X、w=0 反驳旧冻结表述，论文表 5 列有同名 V2 模块。 |

[↑ 返回论文与证明 / Papers](../papers.md)
