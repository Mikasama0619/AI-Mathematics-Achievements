# 分类目录 · Catalogue

[← 首页](../README.md)　/　[检索全部常规题](records.csv)　/　[前沿项目](../goldbach/frontier-proofs/)

[按数学主题浏览 · Subjects](topics.md)　/　[逐项题源与论文作者 · Sources and papers](papers.md)

知道题号时，在 [CSV 总表](records.csv) 搜索完整的 `L-…` 编号、中文标题或 Lean 模块名。想直接读代码时，在下面的索引中点击题号。

*Search the CSV by task ID, title or Lean module. Select a task ID on any status page to open its source.*

## 按核验状态 · Verification

| 入口 / Index | 收录范围 |
|:--|:--|
| [官方验收 · Accepted](accepted.md) | 记录明确标为官方验收的证明和反驳 |
| [竞态结束 · Superseded](superseded.md) | 其他提交先完成归档，注明本版本通过 CI 与内核重放或仅通过本地编译 |
| [本地验证 · Local](local.md) | 题目已关闭或其他贡献者先验收，保留个人独立版本 |

同一常规记录只进入一张表。若原始记录同时写有 `ACCEPTED` 和 `superseded`，按竞态结束归档。各研究台的 `records.json` 保留原始描述，前沿项目另按版本整理。

## [原创定理 · Original theorems](../original-theorems/)

[原创性评估及优先权记录](../original-theorems/) · [独立研究分类](../independent/)

[代数数论 / 虚二次整环中的加法表示](../independent/algebraic-number-theory/quadratic-gap/) · 1 个项目，5 项 Lean 定理。独立核验记录与平台验收分列，不计入常规题总数。[源码](../independent/algebraic-number-theory/quadratic-gap/QuadraticGap.lean) · [核验摘录](../independent/algebraic-number-theory/quadratic-gap/audit.txt)

## 按资料类型 · Files

| 研究台 / Desk | 题目与摘要 / Entries | 源码 / Lean | 元数据 / Records |
|:--|:--|:--|:--|
| Goldbach | [按行数](../goldbach/difficulty/) · [多模块项目](../goldbach/frontier-proofs/) | [源码](../goldbach/lean/Conjectures/Goldbach/) | [JSON](../goldbach/records.json) |
| Triangle Log Saving | [证明](../triangle-log-saving/proofs.md) · [反驳](../triangle-log-saving/refutations.md) | [证明](../triangle-log-saving/lean/Conjectures/TriangleLogSaving/) · [反驳](../triangle-log-saving/lean/Conjectures/Cuts/) | [JSON](../triangle-log-saving/records.json) |
| Twin Primes | [函数域反例](../twin-primes/) | [Cuts](../twin-primes/lean/Conjectures/Cuts/) | [JSON](../twin-primes/records.json) |
| EH Moment Frontier | [独立复证](../eh-moment-frontier/) · [校验值](../eh-moment-frontier/SHA256SUMS) | [EH](../eh-moment-frontier/lean/Conjectures/EhMomentFrontier/) | [JSON](../eh-moment-frontier/records.json) |

## Downloads

| 项目 / Project | 可下载资料 / Files | 校验 / SHA-256 |
|:--|:--|:--|
| 陈氏定理 · Chen | [完整源码 ZIP](../goldbach/frontier-proofs/L-goldbach-alpoge-liu-chen-explicit-large-range/packages/Chen-Frozen-1446-Sources.zip) · [终验 ZIP](../goldbach/frontier-proofs/L-goldbach-alpoge-liu-chen-explicit-large-range/packages/Chen-Frozen-Final-Audit.zip) | [压缩包](../goldbach/frontier-proofs/L-goldbach-alpoge-liu-chen-explicit-large-range/packages/SHA256SUMS) |
| 广义 Fermat | [原始 ZIP](../goldbach/frontier-proofs/L-goldbach-anon16-fermat5p17/Goldbach-5p17-20261215-055654-BJT-056e2d6b.zip) · [审计记录](../goldbach/frontier-proofs/L-goldbach-anon16-fermat5p17/verification/) · [第三方许可](../goldbach/frontier-proofs/L-goldbach-anon16-fermat5p17/thirdparty/FurioLombardo/LICENSE) | [原始附件与源码](../goldbach/frontier-proofs/L-goldbach-anon16-fermat5p17/SHA256SUMS) |
| Fermat–Catalan | [官方版清单](../goldbach/frontier-proofs/L-goldbach-fct-cube7/manifest.json) · [dot 版源码](../goldbach/frontier-proofs/L-goldbach-fct-cube7-dot/lean/) | [官方版](../goldbach/frontier-proofs/L-goldbach-fct-cube7/SHA256SUMS) · [dot 版](../goldbach/frontier-proofs/L-goldbach-fct-cube7-dot/SHA256SUMS) |
| Maynard 11/21 | [研究快照](../goldbach/frontier-proofs/L-goldbach-maynard-2025-fixed-residue-11over21-convenient-divisors/lean/) | [源码](../goldbach/frontier-proofs/L-goldbach-maynard-2025-fixed-residue-11over21-convenient-divisors/SHA256SUMS) |

在相应清单所在目录运行 `sha256sum -c SHA256SUMS` 可核对文件字节。编译环境、结论前提与核验范围见各项目说明。

## 维护索引 · Maintenance

新增常规题时，按原模块路径放入对应研究台的 `lean/`，补充该目录的 `records.json` 和双语专题页。在 [topics.csv](topics.csv) 为每个题号填写一条主题记录，沿用相同主题的英文键与双语名称。在仓库根目录用 Python 3.9 或更高版本运行下列命令。

```bash
python3 scripts/catalog.py
python3 scripts/catalog.py --check
```

[索引脚本](../scripts/catalog.py)从四份清单生成首页统计、主题索引、三张状态表及 CSV。`--check` 只读检查题号、模块路径、行数、已有源码摘要与生成结果。[题源专栏](papers.md)由人工核对。新增记录时在对应的 `sources/` 页面补入题面、作者、资料及 Lean 范围，核对索引计数。没有可靠依据时保留待核标记。
