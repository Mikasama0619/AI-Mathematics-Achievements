"""Build the public indexes from each desk's records.json. Python 3.9+, no dependencies."""

import argparse
import csv
import hashlib
import io
import json
import re
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DESKS = {
    "goldbach": "强哥德巴赫猜想 · Goldbach",
    "triangle-log-saving": "单点零点分析 · Triangle Log Saving",
    "twin-primes": "孪生素数 · Twin Primes",
    "eh-moment-frontier": "EH 矩 · EH Moment Frontier",
}
GROUPS = {
    "accepted": ("官方验收 · Accepted", "仅列出归档记录明确标记官方验收的版本。反驳针对指定引理。"),
    "superseded": ("竞态结束 · Superseded", "其他提交先完成归档。下表区分已通过 CI 与内核重放的版本和只通过本地检查的版本。"),
    "local": ("本地验证 · Local", "题目已关闭或已有其他贡献者先通过验收。这里保留作者的独立版本，单列展示，不计官方积分。"),
}


def classify(status):
    # A superseded run may also contain the word ACCEPTED.
    if "superseded" in status.lower():
        return "superseded"
    if status.startswith("官方 ACCEPTED"):
        return "accepted"
    if "本地" in status:
        return "local"
    raise ValueError(f"Unknown verification status: {status}")


def load_records():
    rows = []
    sources = set()
    gaps = set()
    for desk in DESKS:
        base = ROOT / desk
        records = json.loads((base / "records.json").read_text(encoding="utf-8"))
        for row in sorted(records, key=lambda r: r["gap"]):
            gap = row["gap"]
            source = base / "lean" / (row["module"].replace(".", "/") + ".lean")
            if not gap.startswith(f"L-{desk}-") or source.relative_to(ROOT).as_posix() != row["repo_file"]:
                raise ValueError(f"Desk or module path mismatch: {gap}")
            if gap in gaps or source in sources:
                raise ValueError(f"Repeated task or source: {gap}")
            gaps.add(gap)
            sources.add(source)
            data = source.read_bytes()
            digest = hashlib.sha256(data).hexdigest()
            if row.get("source_sha256", digest) != digest or row["lines"] != len(data.splitlines()):
                raise ValueError(f"Source hash or line count mismatch: {gap}")
            rows.append(dict(row, desk=desk, group=classify(row["status"]),
                             source_sha256=digest, kind=row.get("kind", "prove")))
        missing = set((base / "lean").rglob("*.lean")) - sources
        if missing:
            raise ValueError(f"Unindexed source: {min(missing)}")
    return rows


def overview(rows):
    totals = Counter(r["group"] for r in rows)
    counts = Counter(r["desk"] for r in rows)
    browse = {
        "goldbach": "[行数 / Lines](goldbach/difficulty/) · [源码](goldbach/lean/)",
        "triangle-log-saving": "[证明](triangle-log-saving/proofs.md) · [反驳](triangle-log-saving/refutations.md)",
        "twin-primes": "[函数域反例](twin-primes/README.md)",
        "eh-moment-frontier": "[复证](eh-moment-frontier/README.md) · [校验](eh-moment-frontier/SHA256SUMS)",
    }
    out = [
        f"**常规归档 {len(rows)} 项**　·　[前沿项目另列](goldbach/frontier-proofs/)", "",
        f"[官方验收 {totals['accepted']}](catalog/accepted.md) · "
        f"[竞态结束 {totals['superseded']}](catalog/superseded.md) · "
        f"[本地验证 {totals['local']}](catalog/local.md)", "",
        "| 研究台 / Desk | 题数 | 索引 / Browse |", "|:--|--:|:--|",
    ]
    for desk, name in DESKS.items():
        out.append(f"| [{name}]({desk}/) | **{counts[desk]}** | {browse[desk]} |")
    return "\n".join(out)


def group_page(group, rows):
    title, note = GROUPS[group]
    out = [f"# {title}", "", "[← 分类目录](README.md)　·　[按题号检索](records.csv)　·　[回到首页](../README.md)", "",
           note + "点击题号查看 Lean 源码。", "", "_Select a task ID to open the archived source._"]
    for desk, name in DESKS.items():
        entries = [r for r in rows if r["group"] == group and r["desk"] == desk]
        if not entries:
            continue
        column = "核验" if group == "superseded" else "类型"
        out.extend(["", f"## [{name}](../{desk}/) · {len(entries)}", "",
                    f"| 题号 / ID | 题目 / Result | {column} |", "|:--|:--|:--|"])
        for row in entries:
            label = row["gap"].removeprefix(f"L-{desk}-")
            link = f"[{label}](../{row['repo_file']})"
            title = (row["title_zh"] + "<br><sub>" + row["title_en"] + "</sub>").replace("|", "&#124;")
            if group == "superseded":
                check = "CI + LECK" if "LECK" in row["status"] else "本地编译 · Local"
            else:
                check = "反驳 · Refutation" if row["kind"] == "refute" else "证明 · Proof"
            out.append(f"| {link} | {title} | {check} |")
    return "\n".join(out) + "\n"


def spreadsheet(rows):
    buf = io.StringIO()
    fields = ["gap", "title_zh", "title_en", "group", "kind", "status", "date", "difficulty",
              "lines", "module", "repo_file", "source_sha256"]
    writer = csv.DictWriter(buf, fieldnames=fields, extrasaction="ignore", lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return buf.getvalue()


def topic_page(rows):
    by_gap = {row["gap"]: row for row in rows}
    sections = {}
    names = {}
    with (ROOT / "catalog/topics.csv").open(encoding="utf-8", newline="") as source:
        for item in csv.DictReader(source):
            key = item["key"]
            label = item["topic_zh"] + " · " + item["topic_en"]
            if not re.fullmatch(r"[a-z-]+", key) or names.setdefault(key, label) != label:
                raise ValueError(f"Inconsistent topic: {key}")
            gap = item["gap"]
            if gap not in by_gap:
                raise ValueError(f"Unknown or repeated topic assignment: {gap}")
            sections.setdefault(key, []).append(by_gap.pop(gap))
    if by_gap:
        raise ValueError("Missing topic assignments: " + ", ".join(by_gap))
    out = ["# 数学主题 · Browse by subject", "",
           "[首页 / Home](../README.md) · [核验状态 / Status](README.md) · [论文与证明 / Papers](papers.md)", "",
           f"**{len(rows)} 项 · {len(sections)} 个主题**　点击标题打开 Lean 源码。用浏览器查找题号或英文关键词。", "",
           "Each entry links to its Lean source. Refutations concern the stated lemma only.", "",
           "| 主题 / Subject | 证明 / Proof | 反驳 / Refutation | 合计 / Total |", "|:--|--:|--:|--:|"]
    for key, items in sections.items():
        counts = Counter(row["kind"] for row in items)
        out.append(f"| [{names[key]}](#{key}) | {counts['prove']} | {counts['refute']} | {len(items)} |")
    for key, items in sections.items():
        out.extend(["", f'<a id="{key}"></a>', "", "## " + names[key], "",
                    "| 源码 / Source | 类型 / Type | 归档 / Status |", "|:--|:--|:--|"])
        for row in items:
            title = (row["title_zh"] + " · " + row["title_en"]).replace("|", "&#124;")
            kind = {"prove": "证明", "refute": "反驳"}[row["kind"]]
            group = row["group"]
            out.append(f"| [{title}](../{row['repo_file']})<br>`{row['gap']}` | {kind} | [{GROUPS[group][0]}]({group}.md) |")
        out.extend(["", "[↑ 主题导航 / Subjects](#top)"])
    return "\n".join(out) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Check without writing changes")
    args = parser.parse_args()
    rows = load_records()
    home = (ROOT / "README.md").read_text(encoding="utf-8")
    block = r"(<!-- overview:start -->\n).*?(<!-- overview:end -->)"
    if len(re.findall(block, home, re.DOTALL)) != 1:
        raise ValueError("Expected one overview block in README.md")
    updated = re.sub(block, lambda m: m[1] + overview(rows) + "\n" + m[2], home, flags=re.DOTALL)
    outputs = {"README.md": updated, "catalog/records.csv": spreadsheet(rows)}
    outputs["catalog/topics.md"] = topic_page(rows)
    for group in GROUPS:
        outputs[f"catalog/{group}.md"] = group_page(group, rows)
    changes = []
    for name, contents in outputs.items():
        path = ROOT / name
        if not path.exists() or path.read_bytes() != contents.encode():
            changes.append(name)
            if not args.check:
                path.write_bytes(contents.encode())
    if changes and args.check:
        raise SystemExit("Run python3 scripts/catalog.py to update " + ", ".join(changes))
    print(f"{len(rows)} records across {len(DESKS)} desks. {len(changes)} files updated.")


if __name__ == "__main__":
    main()
