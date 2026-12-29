#!/usr/bin/env python3
"""Build pointers_ch13_ch15_ch17.json and pointers_ch13_ch15_ch17.md from the source file.

Usage (from the repository root):
    python3 -I -B docs/part_ii_statements/pointers/build_pointers.py            # write the two files
    python3 -I -B docs/part_ii_statements/pointers/build_pointers.py --check    # compare with the files on disk

The only hand-written input is pointers_ch13_ch15_ch17.source.txt.  The JSON and the
table are both made from it, so the two cannot disagree; --check fails if either file
on disk differs from what the source gives.  Before anything is written the script checks

  * that ../statements.json is the file the source names (SHA-256);
  * that every item and every item pointed to is an item of statements.json, and that
    every item recorded is a numbered formula of the chapters named in the source;
  * that every numbered formula of those chapters stands either in a record or in the
    `none' list, and in one of the two only;
  * that the ledger rows named exist and lie on the folio of the record;
  * the field values (kind, scope, direction, certainty), and that a record marked
    `確か' points to exactly one item;
  * that `already' is set exactly where the phrase of a record contains the printed
    phrase of a citation or mention that statements.json has for the same item.

Nothing outside this directory is written.  statements.json and the ledgers are only read.
"""
import hashlib
import json
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
STATEMENTS = HERE.parent / "statements.json"
LEDGER = ROOT / "docs" / "全数台帳"
STEM = "pointers_ch13_ch15_ch17"
SOURCE = HERE / (STEM + ".source.txt")
OUT_JSON = HERE / (STEM + ".json")
OUT_MD = HERE / (STEM + ".md")

KINDS = {
    "a": "同じ導出を指す語 (Similarly、In the same way、as before など)",
    "b": "前の式・上の式を指す語 (the above、the preceding、this formula など)",
    "c": "書き換え・一般化・特別な場合であることを言う語 (may be written、i.e.、generalise など) で、番号が書かれていないもの",
    "d": "定義・公理・定理を、番号でなく名や語で呼ぶ語",
    "e": "指す語は無いが、式が、ほかの項目で導入された記法を使っているもの",
}
SCOPES = ("定義 XV〜XIX", "番号つきの式が導入した記法")
WHERES = ("言明", "導出", "言明の前の地の文", "言明のあとの地の文", "導出のあとの地の文", "脚注")
DIRS = ("前", "後")
CERTAIN, READING = "確か", "読みによる"
ALREADY = "既記録"
P_FIELDS = ("item", "folio", "rows", "where", "kind", "scope", "dir", "to", "unnumbered",
            "certainty", "phrase", "note")
N_FIELDS = ("item", "folio", "phrase", "reason")
O_FIELDS = ("folio", "phrase", "note")


def fail(msg):
    sys.exit("build_pointers.py: " + msg)


def parse_source():
    head, blocks, cur = {}, [], None
    for no, line in enumerate(SOURCE.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        if line.startswith("@"):
            key, _, val = line[1:].partition(":")
            head[key.strip()] = val.strip()
        elif line.startswith("=== "):
            cur = {"id": line[4:].strip()}
            blocks.append(cur)
        else:
            key, sep, val = line.partition(":")
            if not sep or cur is None:
                fail("line %d of the source is not a field" % no)
            if key in cur:
                fail("line %d: field %s twice in %s" % (no, key, cur["id"]))
            cur[key] = val.strip()
    ids = [b["id"] for b in blocks]
    if len(ids) != len(set(ids)):
        fail("a block id is used twice")
    for b in blocks:
        allowed = {"p": P_FIELDS, "n": N_FIELDS, "o": O_FIELDS}.get(b["id"][0])
        if allowed is None or not re.fullmatch(r"[pno]\d\d", b["id"]):
            fail("unknown block id " + b["id"])
        extra = set(b) - set(allowed) - {"id"}
        if extra:
            fail("%s: unknown field(s) %s" % (b["id"], ", ".join(sorted(extra))))
    return head, blocks


def ledger_rows(chapters):
    rows = {}
    for ch in chapters:
        for line in (LEDGER / ("ch%02d.md" % ch)).read_text(encoding="utf-8").splitlines():
            if line.startswith("| ch"):
                cells = [c.strip() for c in line.strip().strip("|").split("|")]
                if cells[1].isdigit():
                    rows[cells[0]] = int(cells[1])
    return rows


def squeeze(text):
    return " ".join(text.split())


def split_list(text):
    return [t.strip() for t in text.split(",") if t.strip()]


def build():
    head, blocks = parse_source()
    raw = STATEMENTS.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    if sha != head["statements_sha256"]:
        fail("statements.json is not the file the source names (SHA-256 %s)" % sha)
    st = json.loads(raw)
    by_item = {x["item_id"]: x for x in st["items"]}
    order = {x["item_id"]: i for i, x in enumerate(st["items"])}
    chapters = [int(c) for c in head["chapters"].split()]
    targets = [x for x in st["items"] if x["kind"] == "formula" and x["chapter"] in chapters]
    target_ids = [x["item_id"] for x in targets]
    folios_read = [int(f) for f in head["folios_read"].split()]
    folios_extra = [int(f) for f in head["folios_read_for_targets"].split()]
    rows = ledger_rows(chapters)

    records, seen, outside = [], [], []
    last = (-1, -1)
    for b in blocks:
        tag = b["id"]
        for f in ("folio", "phrase"):
            if not b.get(f):
                fail("%s: no %s" % (tag, f))
        folio = int(b["folio"])
        if folio not in folios_read:
            fail("%s: folio %d is not among the folios read" % (tag, folio))
        if tag[0] == "o":
            outside.append({"id": tag, "folio": folio, "phrase": b["phrase"], "note": b.get("note", "")})
            continue
        item = b.get("item", "")
        if item not in target_ids:
            fail("%s: %r is not a numbered formula of the chapters" % (tag, item))
        if tag[0] == "n":
            if not b.get("reason"):
                fail("%s: no reason" % tag)
            seen.append({"id": tag, "item_id": item, "item_key": by_item[item]["id"], "folio": folio,
                         "phrase": b["phrase"], "reason": b["reason"]})
            continue
        key = (order[item], folio)
        if key < last:
            fail("%s: the records are not in the order of the items and pages" % tag)
        last = key
        kind, scope = b.get("kind", ""), b.get("scope", "")
        if kind not in KINDS:
            fail("%s: kind %r" % (tag, kind))
        if (kind == "e") != bool(scope) or (scope and scope not in SCOPES):
            fail("%s: scope is for kind e only, one of %s" % (tag, " / ".join(SCOPES)))
        if b.get("where") not in WHERES or b.get("dir") not in DIRS:
            fail("%s: where/dir" % tag)
        certainty = b.get("certainty", "")
        if certainty not in (CERTAIN, READING):
            fail("%s: certainty %r" % (tag, certainty))
        to = split_list(b.get("to", ""))
        for t in to:
            if t not in by_item:
                fail("%s: %r is not an item of statements.json" % (tag, t))
            if t == item:
                fail("%s: points to its own item" % tag)
            later = order[t] > order[item]
            if later != (b["dir"] == "後"):
                fail("%s: direction and the place of %s disagree" % (tag, t))
        if len(to) != len(set(to)):
            fail("%s: an item twice in `to'" % tag)
        unnumbered = b.get("unnumbered", "")
        if bool(to) == bool(unnumbered):
            fail("%s: give either `to' or `unnumbered'" % tag)
        if certainty == CERTAIN and len(to) != 1:
            fail("%s: `%s' needs exactly one item" % (tag, CERTAIN))
        if scope == SCOPES[0] and not all(re.fullmatch(r"Def\. X(V|VI|VII|VIII|IX)|Ax\. \(vii\.\)", t) for t in to):
            fail("%s: scope %s but points elsewhere" % (tag, SCOPES[0]))
        if scope == SCOPES[1] and not all(by_item[t]["kind"] == "formula" for t in to):
            fail("%s: scope %s but points to a definition or axiom" % (tag, SCOPES[1]))
        if not b.get("note"):
            fail("%s: no note" % tag)
        rws = b.get("rows", "").split()
        for r in rws:
            if r not in rows:
                fail("%s: ledger row %s does not exist" % (tag, r))
            if rows[r] != folio:
                fail("%s: ledger row %s lies on folio %d, not %d" % (tag, r, rows[r], folio))
        phrase = squeeze(b["phrase"])
        hits = []
        for group in ("citations", "mentions"):
            for c in by_item[item][group]:
                if squeeze(c["phrase"]) in phrase:
                    entry = "%s: 「%s」→ %s" % (group, c["phrase"], c["target_name"])
                    if entry not in hits:
                        hits.append(entry)
        records.append({
            "id": tag,
            "item_id": item,
            "item_key": by_item[item]["id"],
            "chapter": by_item[item]["chapter"],
            "folio": folio,
            "ledger_rows": rws,
            "where": b["where"],
            "phrase": b["phrase"],
            "kind": kind,
            "e_scope": scope,
            "direction": b["dir"],
            "points_to": to,
            "points_to_keys": [by_item[t]["id"] for t in to],
            "unnumbered_target": unnumbered,
            "certainty": certainty,
            "already": ALREADY if hits else "",
            "already_detail": hits,
            "note": b["note"],
        })

    recorded = [i for i in target_ids if any(r["item_id"] == i for r in records)]
    none = head["none"].split()
    if sorted(none + recorded) != sorted(target_ids) or set(none) & set(recorded):
        fail("the records and the `none' list do not cover the formulae exactly once: "
             "missing %s, twice %s" % (sorted(set(target_ids) - set(none) - set(recorded)),
                                       sorted(set(none) & set(recorded))))
    if none != [i for i in target_ids if i in none]:
        fail("the `none' list is not in the order of the items")

    def count(pred):
        return sum(1 for r in records if pred(r))

    counts = {
        "formulae": len(target_ids),
        "formulae_by_chapter": {str(c): sum(1 for x in targets if x["chapter"] == c) for c in chapters},
        "formulae_with_no_citation_in_statements_json": sum(1 for x in targets if not x["citations"]),
        "formulae_with_a_record": len(recorded),
        "formulae_in_none": len(none),
        "records": len(records),
        "records_by_kind": {k: count(lambda r, k=k: r["kind"] == k) for k in KINDS},
        "records_kind_e_by_scope": {s: count(lambda r, s=s: r["e_scope"] == s) for s in SCOPES},
        "records_by_certainty": {c: count(lambda r, c=c: r["certainty"] == c) for c in (CERTAIN, READING)},
        "records_by_chapter": {str(c): count(lambda r, c=c: r["chapter"] == c) for c in chapters},
        "records_pointing_forward": count(lambda r: r["direction"] == "後"),
        "records_pointing_to_no_numbered_item": count(lambda r: not r["points_to"]),
        "records_already_in_statements_json": count(lambda r: r["already"] == ALREADY),
        "formulae_with_no_citation_that_have_a_record": sum(
            1 for x in targets if not x["citations"] and x["item_id"] in recorded),
        "seen_not_picked": len(seen),
        "outside_items": len(outside),
    }
    data = {
        "about": "Places in the derivations of the numbered formulae of chapters XIII, XV and XVII "
                 "of J. M. Keynes, A Treatise on Probability (London: Macmillan, 1921), Part II, "
                 "where the page points to another numbered item, or to its derivation, without "
                 "printing its number.",
        "generated_by": "docs/part_ii_statements/pointers/build_pointers.py",
        "source_file": "docs/part_ii_statements/pointers/" + SOURCE.name,
        "statements": {"file": "docs/part_ii_statements/statements.json",
                       "version": head["statements_version"], "sha256": sha},
        "chapters": chapters,
        "kinds": KINDS,
        "kind_e_scopes": list(SCOPES),
        "certainty_values": [CERTAIN, READING],
        "folios_read": folios_read,
        "folios_read_to_look_up_what_is_pointed_to": folios_extra,
        "counts": counts,
        "records": records,
        "none": none,
        "seen_not_picked": seen,
        "outside_items": outside,
    }
    return data


def cell(text):
    text = text.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
    return text.replace("|", "&#124;").replace("`", "&#96;").replace("*", "&#42;")


def render_md(d):
    c = d["counts"]
    L = []
    A = L.append
    A("# 第 13 章・第 15 章・第 17 章の式の導出にある「番号のない指示」")
    A("")
    A("このファイルは `build_pointers.py` が `%s` から作る。手で直さない。同じ中身のデータは `%s.json`。"
      % (SOURCE.name, STEM))
    A("")
    A("## 対象")
    A("")
    A("J. M. Keynes, *A Treatise on Probability* (London: Macmillan, 1921) 第 II 部の、第 13 章・第 15 章・"
      "第 17 章の番号つきの論理式 %d 個 (第 13 章 %s・第 15 章 %s・第 17 章 %s。folio 139〜143、159〜163、186〜194)。"
      % (c["formulae"], c["formulae_by_chapter"]["13"], c["formulae_by_chapter"]["15"],
         c["formulae_by_chapter"]["17"]))
    A("`docs/part_ii_statements/statements.json` (%s、SHA-256 `%s`) の、`kind` が `formula` で `chapter` が"
      "この 3 章の項目である。このうち `citations` が空のものは %d 個。"
      % (d["statements"]["version"], d["statements"]["sha256"],
         c["formulae_with_no_citation_in_statements_json"]))
    A("")
    A("`statements.json` は、導出が**番号で**挙げた根拠 (`citations`) と、番号が別の目的で出る箇所 (`mentions`) を"
      "記録している。ここに記録するのは、頁が**番号を書かずに**ほかの番号つきの項目、またはその導出を指している語句である。"
      "基準は 1921 年版の頁で、語句は頁の画像から読んだ。")
    A("")
    A("## 拾う種類")
    A("")
    for k, v in d["kinds"].items():
        A("- **(%s)** %s" % (k, v))
    A("")
    A("(e) は 2 つに分けて記録した (`e_scope`)。")
    A("")
    A("- 「%s」: 定義 XV・XVI・XVII・XVIII・XIX で導入された記法 (依頼の線引き)。第 12 章の定義 I〜XIV の記法は、"
      "ほとんどの式が使うので挙げない。" % SCOPES[0])
    A("- 「%s」: 番号つきの**式**の中で導入された記号や文字 ((16.1) の ⊃、(56) の u・y・z、(57) の nᵣ、(57.1) の mᵣ、"
      "(58) の yₙ・t など) を、番号を書かずに使うもの。依頼の (e) の線引きの外にあり、迷うものとして拾った。"
      "この組はすべて「%s」にしてある。" % (SCOPES[1], READING))
    A("")
    A("`certainty` は、「%s」＝語句が頁にあり、指す先が 1 つに決まる／「%s」＝それ以外 (指す先が 1 つに決まらない、"
      "拾うかどうかが決まらない)。指す先が 1 つに決まらないときは候補を並べ、決まらない理由を注に書いた。"
      "候補の挙げ方は作業役によるもので、頁に書いてあるのは語句だけである。" % (CERTAIN, READING))
    A("")
    A("`already` は、同じ項目について `statements.json` の `citations`・`mentions` にある語句を、拾った語句が含むときに"
      "「%s」とする (道具が機械で付ける)。その場合も、ここで拾った指す先が記録にあるとは限らない (注に書いた)。" % ALREADY)
    A("")
    A("語句は `statements.json` の言明と同じ書き方 (LaTeX) で写した。`\\kOmit` は、間の語を略した所。"
      "導出の行は `statements.json` に無いので、頁から写した。")
    A("")
    A("## 拾わないもの")
    A("")
    A("1. 「Hence」「Therefore」「∴」「whence」のように、すぐ前の行を受けるだけの語。")
    A("2. 同じ導出の中の、番号のない行を指す語 (同じ項目の言明や条件を指す「the result」「by hypothesis」も含む)。"
      "ただし、導出の中の「i.e.」が、番号の付いていない書き換えを言う 2 箇所 ((51)・(56)) は、依頼が (c) に「i.e.」を"
      "挙げているので、迷うものとして拾い、「%s」にした。" % READING)
    A("3. 定義 I〜XIV の語 (certain・impossible・inconsistent・group・equivalent など) を、指す語を伴わずに使っている所。"
      "第 13 章の言明と導出のほとんどにあるので、(e) の線引きにならって挙げなかった (作業役の線引き)。"
      "ただし、定義 XIII・XIV の語 (independent・relevant) が出る所と、「define」「we assume」の語がある所は、"
      "数が少ないので (d) として拾い、「%s」にした。" % READING)
    A("4. 番号も、ほかの項目を指す語も無しに使われている手順 (たとえば (21) の「積が 0 なら因子の一方が 0」、"
      "(57.6) の式)。これは語句の記録ではないので、今回は拾っていない。")
    A("5. 章・節・頁・Boole の問題番号を指す語、第 III 部を指す語。")
    A("")
    A("見たうえで拾わなかった語句のうち、紛れやすいものは下の「見たが拾わなかった語句」に理由つきで挙げた (全部ではない)。")
    A("")
    A("## 確かめた範囲と確かめていない範囲")
    A("")
    A("- 読んだ頁: folio %s (%d 頁)。`materials/原典照合1921/img_all/folio_NNN.png` で 1 頁ずつ読み、"
      "folio 139・141・142・162・190 は原寸の画像 (`img_all/hires/`) の切り抜きでも語句を見た。"
      % ("・".join(str(f) for f in d["folios_read"]), len(d["folios_read"])))
    A("- 指す先の語を確かめるために読んだ頁: folio %s (定義 VII、公理 (i.)・(iii.) と §1・§5 の文、定義 XVII〜XIX)。"
      % "・".join(str(f) for f in d["folios_read_to_look_up_what_is_pointed_to"]))
    A("- 読んでいない頁にある指す先: 定義 XIII・XIV (folio 138)、(24.1) (folio 144)、第 XI 章の「real group」"
      "(folio 129・130)。これらの語は `statements.json` の言明と台帳の原文欄によった。")
    A("- 読み手は 1 人で、1 回読んだ。拾いもれが無いことは確かめていない。とくに「拾わないもの」の 3・4 に当たる所は"
      "全部を数えていない。")
    A("- 台帳の行 ID は、語句が式の行にあるものだけ付けた。地の文だけの語句には行が無い (注に近くの行を書いた)。")
    A("- 第 14 章・第 16 章と、第 17 章の folio 195 以降 (番号のふり直しの (1)〜(12) を含む) は対象の外で、見ていない。")
    A("")
    A("## 数")
    A("")
    A("| | 数 |")
    A("|---|---|")
    A("| 対象の論理式 | %d |" % c["formulae"])
    A("| 記録のある式 | %d |" % c["formulae_with_a_record"])
    A("| 何も見つからなかった式 (`none`) | %d |" % c["formulae_in_none"])
    A("| 記録 (1 箇所 1 行。前を指す側と後ろを指す側は別の行) | %d |" % c["records"])
    for k in d["kinds"]:
        A("| 　種類 (%s) | %d |" % (k, c["records_by_kind"][k]))
    for s in d["kind_e_scopes"]:
        A("| 　　(e) のうち「%s」 | %d |" % (s, c["records_kind_e_by_scope"][s]))
    A("| 　「%s」 | %d |" % (CERTAIN, c["records_by_certainty"][CERTAIN]))
    A("| 　「%s」 | %d |" % (READING, c["records_by_certainty"][READING]))
    A("| 　後ろの項目を指すもの | %d |" % c["records_pointing_forward"])
    A("| 　番号つきの項目でない所を指すもの | %d |" % c["records_pointing_to_no_numbered_item"])
    A("| 　`already` が「%s」 | %d |" % (ALREADY, c["records_already_in_statements_json"]))
    A("| `citations` が空の式 %d 個のうち、記録のあるもの | %d |"
      % (c["formulae_with_no_citation_in_statements_json"], c["formulae_with_no_citation_that_have_a_record"]))
    A("")
    A("## 記録 (頁順)")
    A("")
    A("| ID | 式 | folio | 台帳の行 | 所 | 語句 (頁のまま) | 種類 | 指す先 | certainty | already | 注 |")
    A("|---|---|---|---|---|---|---|---|---|---|---|")
    for r in d["records"]:
        kind = "(%s)" % r["kind"] + (" %s" % r["e_scope"] if r["e_scope"] else "")
        to = "、".join(r["points_to"]) if r["points_to"] else "番号つきの項目ではない: " + r["unnumbered_target"]
        if r["direction"] == "後":
            to = "[後ろ] " + to
        already = r["already"] + ("<br>" + "<br>".join(r["already_detail"]) if r["already_detail"] else "")
        A("| %s | %s | %d | %s | %s | %s | %s | %s | %s | %s | %s |" % (
            r["id"], r["item_id"], r["folio"], " ".join(r["ledger_rows"]) or "—", r["where"],
            cell(r["phrase"]), kind, cell(to), r["certainty"], cell(already).replace("&lt;br&gt;", "<br>") or "—",
            cell(r["note"])))
    A("")
    A("## 何も見つからなかった式 (`none`)")
    A("")
    A("言明と導出 (次の番号つきの項目が始まるまで) を頁で読み、上の種類に当たる語句が見つからなかった式。%d 個。"
      % len(d["none"]))
    A("")
    A("、".join(d["none"]))
    A("")
    A("## 見たが拾わなかった語句")
    A("")
    A("| ID | 式 | folio | 語句 (頁のまま) | 拾わなかった理由 |")
    A("|---|---|---|---|---|")
    for s in d["seen_not_picked"]:
        A("| %s | %s | %d | %s | %s |" % (s["id"], s["item_id"], s["folio"], cell(s["phrase"]), cell(s["reason"])))
    A("")
    A("## どの式にも属さない地の文にあった語句")
    A("")
    A("読んだ頁のうち、対象の式の言明・導出に入らない所 (別の節の地の文など) にあった語句。記録の数には入れていない。")
    A("")
    A("| ID | folio | 語句 (頁のまま) | 注 |")
    A("|---|---|---|---|")
    for o in d["outside_items"]:
        A("| %s | %d | %s | %s |" % (o["id"], o["folio"], cell(o["phrase"]), cell(o["note"])))
    A("")
    return "\n".join(L)


def main():
    data = build()
    js = json.dumps(data, ensure_ascii=False, indent=1) + "\n"
    md = render_md(data)
    for path, text in ((OUT_JSON, js), (OUT_MD, md)):
        if str(Path.home()) in text:
            fail("a path into a home directory would be written to " + path.name)
    if "--check" in sys.argv[1:]:
        bad = [p.name for p, t in ((OUT_JSON, js), (OUT_MD, md))
               if not p.exists() or p.read_text(encoding="utf-8") != t]
        if bad:
            fail("differs from the source: " + ", ".join(bad))
        print("check: %s.json and %s.md agree with the source" % (STEM, STEM))
    else:
        OUT_JSON.write_text(js, encoding="utf-8")
        OUT_MD.write_text(md, encoding="utf-8")
        print("wrote %s.json and %s.md" % (STEM, STEM))
    c = data["counts"]
    print("formulae %d: with a record %d, none %d; records %d (%s); %s %d, %s %d" % (
        c["formulae"], c["formulae_with_a_record"], c["formulae_in_none"], c["records"],
        " ".join("%s=%d" % kv for kv in c["records_by_kind"].items()),
        CERTAIN, c["records_by_certainty"][CERTAIN], READING, c["records_by_certainty"][READING]))


if __name__ == "__main__":
    main()
