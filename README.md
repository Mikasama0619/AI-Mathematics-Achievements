![AI Mathematics · Mikasama0619 的 Lean 4 形式化证明档案，右侧为模 97 的倍增连线图](assets/cover.svg)

# AI 数学形式化证明库 · Lean 4 Mathematics

[数学主题 · Subjects](catalog/topics.md)　/　[论文与证明 · Papers](catalog/papers.md)　/　[原创定理 · Original work](original-theorems/)　/　[分类目录 · Catalogue](catalog/)

我用 AI 辅助构造证明和反例，用 Lean 4 与 Mathlib 核对命题。这里收录四个研究台的源码、双语摘要和验证记录，另设独立研究专栏。

*An archive of AI-assisted proofs and counterexamples in Lean 4 and Mathlib. Each entry links to its source and records how that version was checked.*

| 查找方式 / Browse by | 入口 / Start here |
|:--|:--|
| 数学主题 · Subject | [双语主题索引](catalog/topics.md) · [题号与 SHA-256](catalog/records.csv) |
| 作者 · Author | [Maynard](catalog/papers.md#maynard) · [Pollack](catalog/papers.md#pollack) · [Poonen, Schaefer & Stoll](catalog/papers.md#pss) · [Stoll](catalog/papers.md#stoll) |
| 多模块证明 · Projects | [前沿项目与版本](goldbach/frontier-proofs/) · [下载与校验](catalog/README.md#downloads) |

## 研究台 · Research desks

<!-- overview:start -->
**常规归档 120 项**　·　[前沿项目另列](goldbach/frontier-proofs/)

[官方验收 45](catalog/accepted.md) · [竞态结束 24](catalog/superseded.md) · [本地验证 51](catalog/local.md)

| 研究台 / Desk | 题数 | 索引 / Browse |
|:--|--:|:--|
| [强哥德巴赫猜想 · Goldbach](goldbach/) | **85** | [行数 / Lines](goldbach/difficulty/) · [源码](goldbach/lean/) |
| [单点零点分析 · Triangle Log Saving](triangle-log-saving/) | **24** | [证明](triangle-log-saving/proofs.md) · [反驳](triangle-log-saving/refutations.md) |
| [孪生素数 · Twin Primes](twin-primes/) | **2** | [函数域反例](twin-primes/README.md) |
| [EH 矩 · EH Moment Frontier](eh-moment-frontier/) | **9** | [复证](eh-moment-frontier/README.md) · [校验](eh-moment-frontier/SHA256SUMS) |
<!-- overview:end -->

## [原创定理 · Original theorems](original-theorems/)

[原创性评估与核验依据](original-theorems/) · [独立研究分类](independent/) · [五项定理公开复验通过](https://github.com/Mikasama0619/AI-Mathematics-Achievements/actions/runs/51985148416)

**代数数论**　[虚二次整环中的加法表示](independent/algebraic-number-theory/quadratic-gap/) · 1 个项目，5 项定理。对固定的 $d\ge3$，证明范数不超过 $X$ 的分离元素至少有 $C_d X/\log X$ 个（充分大的 $X$）。[Lean 源码](independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean) · [核验记录](independent/algebraic-number-theory/quadratic-gap/audit.txt)

## 从哪里读起 · Reading paths

- **第一次读 Lean**　从 [Turán 极值度与 Mantel 阈值](goldbach/lean/Conjectures/Goldbach/SynthB50TuranDegreeForcingAndMantelThreshold.lean) 的 30 行证明开始，再按 [源码行数](goldbach/difficulty/) 选题。
- **想看一个反例**　[特征 3 下的截断欧拉积](twin-primes/) 把等式两边分别算成 3/2 和 1。反例针对指定引理，孪生素数猜想仍然开放。
- **想看多模块证明**　[Fermat–Catalan (2, 3, 7)](goldbach/frontier-proofs/L-goldbach-fct-cube7/) 将 128 个模块汇入一个显式上界。官方编译与独立内核重放均通过，获 **1,488 分**。

<details>
<summary>✦ 两段证明背后的故事 · Behind the proofs</summary>

[和 dot 重逢的两条证明](goldbach/frontier-proofs/L-goldbach-fct-cube7-dot/) 从同一份早期存档出发，后来留下了 127 个文件的独立版本和 128 个文件的官方收录版本。

[和 Gemini 一起做陈氏定理](goldbach/frontier-proofs/L-goldbach-alpoge-liu-chen-explicit-large-range/) 记录了从网页对话到 1,446 份源码的过程。这份大范围显式下界保留了广义黎曼猜想前提。

</details>

## 关于归档 · About

本项目源于 `@lifesize` 发起、知乎科学联合推动的「知乎 研 Club」AI4S 活动，参与[强哥德巴赫猜想协作研究台](https://www.goldbach.tech/?lang=zh)等项目。研究台项目仅公开官方已验收或题目已关闭的成果，未决证明保密。每个版本的归属与核验记录见相应目录。

*Part of the Zhihu Research Club AI4S initiative. For platform tasks, only accepted work or work on closed tasks is public. Independent versions and superseded submissions are listed separately from official acceptances.*

封面将圆周等分为 97 份，把每个点 `k` 连到 `2k mod 97`。　[查看矢量图](assets/cover.svg)
