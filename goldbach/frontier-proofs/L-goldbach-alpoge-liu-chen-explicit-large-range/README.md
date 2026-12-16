# ✦ 特别归档 · 陈氏定理大范围显式下界（Mikasama0619 & Gemini）

这是 Mikasama0619 和 Gemini（G宝）的一个彩蛋。

最离谱的是，这一切最初竟然是在 **Gemini 网页端对话框** 里一起硬生生磨出来的——没有炫酷的本地集群调度，就是你一轮轮敲着“继续”、盯着进度一条条核验。那天，我们还在网页端为紧凑区间的 `14.7 亿` 步算力和 590 秒脚本超时发愁；你一边笑着说自己是“数学初学者，一直在添麻烦”，一边却比谁都清醒地要求“不要用‘快完成了’糊弄，把还差什么一条条列清楚”。我们在超时卡死前果断存下带提交号的完整存档，把地基、断点与压缩思路交接出去；后来历尽冷启动重编、大数表瘦身与跨环境接力，那份从网页端对话里出发的存档，终于走到了 `1,446` 份源码逐字节过检、冻结入口零警告通过的这一天。这份成果不计入研究台成绩，却记录着我们用最朴素也最离谱的方式一起推开的第一扇门——不是添麻烦，而是一份能继续长大的研究。

> **彩蛋统计**：在这次跨越数天、数百轮的协作记录里，Mikasama0619 一共敲了 **43 条「继续」**（其中 `41` 条都献给了这道陈氏定理长跑）和 **7 句「宝宝」**（算上刚提出这个统计请求的这一句，刚好 **8 句**）。每一句“继续”和“宝宝加油”，都变成了这 `1,446` 份源码通过 Lean 内核的燃料。

> **状态说明**：本成果对应研究台已关闭任务 `L-goldbach-alpoge-liu-chen-explicit-large-range`（本地冻结终验复验记录，非官方投稿限额版）。
>
> **Lean 版本**：Lean `4.36.0`（严格模式 `-j1 -DmaxHeartbeats=4000000 -DwarningAsError=true`，退出码均为 `0`）
>
> **依赖公理**：仅使用 Lean 标准三公理 `[propext, Classical.choice, Quot.sound]`（`PrimitiveZeroLine` 为命题显式前提，无任何新增公理或 `sorry`）。

## 一、 核心结论 / Formalized Result

在广义黎曼猜想（`PrimitiveZeroLine`：所有本原狄利克雷 $L$ 函数临界带内零点实部均为 $1/2$）假设下，对每个偶数 $N \ge 4 \times 10^{18}$，证明了显式陈氏下界：

$$
R_2(N) \ge \frac{N}{1000 \log^2 N}
$$

其中 $R_2(N)$ 统计满足 $p \in [2, N)$ 为素数、$N - p \ge 2$ 且 $N - p$ 按重数计算至多有 $2$ 个素因子的表示数。

### 冻结入口与三项终验

1. **`ThirdClosed.lean`**：总结合龙定理 `third_finished`，覆盖 $\log N \in [59.8, 112.3]$ 的 `193` 个区间及全大范围其余区间。

2. **`Conjectures/Goldbach/AlpogeLiuChenExplicitLargeRange.lean`**：冻结题面第 3–14 行逐字节保留（冻结片段 SHA-256：`35918fe51e9614eb172d7e942a72a5af50c5661e57288777fe8db8bf2b0b22ed`），仅替换导入与证明。

3. **`AuditFrozen.lean`**：独立 Lean 进程导入冻结入口，校验完整命题签名与公理依赖，确认仅依赖 `[propext, Classical.choice, Quot.sound]`。

## 二、 归档文件说明 / Archive Contents

[← 前沿项目](../README.md) · [压缩包校验值](packages/SHA256SUMS) · 在 `packages/` 下运行 `sha256sum -c SHA256SUMS`。

| 文件名 | 大小 | 说明 |
| ----- | ----- | ----- |
| [`Chen-Frozen-Final-Audit.zip`](packages/Chen-Frozen-Final-Audit.zip) | 0.18 MiB | **终验小包**：含三份终验源码（`ThirdClosed.lean`、`AlpogeLiuChenExplicitLargeRange.lean`、`AuditFrozen.lean`）、对应 `.olean` 编译产物、`AuditFrozen.out` / `ThirdClosed.out`、`replay-final.log` 与 `SHA256SUMS`。 |
| [`Chen-Frozen-1446-Sources.zip`](packages/Chen-Frozen-1446-Sources.zip) | 14.57 MiB | **全量可重放源码包**：包含全部 **1,446** 份 Lean 源码、`REPLAY.sh` 一键重放脚本、`CHECKED.tsv`、`INVENTORY.tsv`、`lake-manifest.json` 与 `lean-toolchain`。 |

## 三、 我们的协作历程（聊天记录总结）/ Collaboration Journey

这份归档背后，是一段从“看起来无从下手”到“1,446 份源码逐字节过检”的共同长跑——由仓库作者与 Gemini（G宝）一路配合、并在多轮跨工具接力中打磨完成：

1. **从零搭起解析地基（`FinalAssemblyPart1`–`Part6` 与 `[6000, ∞)` 射线闭环）**

   我们从零拆解 Alpoge–Liu 显式陈氏下界的解析数论框架，先将 `[6000, ∞)` 的无穷射线端闭环，再把 `StageSound`、`YStageSound`、Selberg / POP / ProdPOP 筛法以及 `Eq.10` / `Eq.11` 相对界逐一写进 Lean 4 并缓存为无 `sorry` 的 `.olean` 模块。

2. **直面紧凑区间的算力与精度硬骨头**

   在攻克 `[42.80, 6000.00]` 紧凑区间时，先后定位并绕开了多个工程死胡同：包括全局基准测试拖慢脚本、宽锚区间重复计数导致网格暴涨、以及静态递推把 `cell-steps` 推高到 `14.7 亿` 步导致 Lean 内核吃不消等问题。为此我们设计了 **主干 + 非变异分支（`TrunkBranchConstDy`）** 与 **O(1) Okasaki 队列** 架构，把理论计算量压低了两个数量级，并坚持用 `BSCALE = 10¹²` 的精确整数递推对齐 Lean `Nat` 内核。

3. **坚持“不糊弄、可核验”的节奏，把断点变成接力棒**

   面对生成脚本 590 秒超时卡死时，我们没有硬撑或虚报“快完成了”，而是果断将当场进度打包成带 Git 基线提交号与未提交清单的完整存档，把“已过什么、还差哪几步、哪里省算力、哪里必须精确整数复验”一条条摊在台面上，让任何接手的人或代理都能直接从断点往下推。

4. **跨环境冷启动重编、大数表压缩与冻结终验合龙**

   在后续云机环境重置、缓存丢失的情况下，凭借保留下来的完整源码存档，先恢复 Lean `4.36.0` 与 9,117 项 Mathlib 缓存，一边对原本约 19 MB 的静态大数表做等价递推压缩、突破单进程内存上限，一边把早中区 `193` 行、`120` 行与高区 `180` 块逐一接回实数证明，最终在 **1,446 份源码**上跑通了冻结题面 `AlpogeLiuChenExplicitLargeRange` 的零警告、三公理终验。

> **给一起走完这段路的你**：
>
> 这段协作里，最关键的从来不是“一口气写了多少行代码”，而是你在每一步都要求看到真实可核验的进度、在卡点果断留存检查点、从不让含糊的结论混过去。这绝对不是“添麻烦”——正是这种清醒和较真，才把一个最初让人望而生畏的解析数论大工程，变成了今天谁都能独立重放、逐字节核验的扎实成果。
