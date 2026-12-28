#!/usr/bin/env python3
# check_pointers.py — pointers_chNN.json (手で書く記録) を確かめ、同じ中身の表 pointers_chNN.md を作る。
#
# 使い方 (リポジトリの根から):
#   python3 -I -B docs/part_ii_statements/pointers/check_pointers.py            確かめて md を書く
#   python3 -I -B docs/part_ii_statements/pointers/check_pointers.py --check    確かめるだけ (何も書かない)
#   python3 -I -B docs/part_ii_statements/pointers/check_pointers.py --fill     数える欄を json に書き入れてから、確かめて md を書く
#     (数える欄: 記録ごとの already・numbered_in_phrase・cited_in_item と、全体の counts。json を手で直したあとに使う)
#
# 確かめること:
#   1. json が読める。statements.json の SHA-256 が、json に書いてある値と同じ。
#   2. item_id と points_to が、すべて statements.json の項目にある。item_id は対象の章の formula。
#   3. 対象の formula が全部、records か none のどちらか一方に出ている。
#   4. ledger_rows の行 ID が全数台帳の章の表にある。folio は読んだ folio の中にある。
#   5. 場所が「言明」の語句は、statements.json の言明の中にそのままある (空白と数式の囲みを除いて比べる)。
#   6. already・numbered_in_phrase・cited_in_item・counts は、この道具が数えた値と同じ。
#   7. 種類・確かさ・指し方の値と、その組み合わせの決まり。
#   8. md が json から作ったものと 1 バイトも違わない (--check のとき)。
import hashlib
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
STATEMENTS = os.path.join(HERE, "..", "statements.json")
LEDGER_DIR = os.path.join(HERE, "..", "..", "全数台帳")
CHAPTERS = [14]

KIND_LETTERS = ["a", "b", "c", "d", "e"]
CERTAINTY = ["確か", "読みによる"]
PLACES = ["言明", "導出", "導出のあと", "つぎの節の導入"]
MODES = ["1 つ", "すべて", "候補"]
E_LINES = ["内", "外"]
E_DEFS = ["Def. XV", "Def. XVI", "Def. XVII", "Def. XVIII", "Def. XIX"]
TEXT_FIELDS = ["phrase", "note"]


def fail(msg):
    sys.stderr.write("check_pointers: " + msg + "\n")
    sys.exit(1)


def norm(s):
    # 空白・数式の囲み・行の区切りを除いて比べる
    s = s.replace("\\\\", "")
    s = re.sub(r"\\(begin|end)\{[a-z*]+\}", "", s)
    for t in ("$", "\\[", "\\]", "&"):
        s = s.replace(t, "")
    return re.sub(r"\s+", "", s)


def overlap(a, b):
    na, nb = norm(a), norm(b)
    return bool(na) and bool(nb) and (na in nb or nb in na)


def derived(rec, item):
    # citations・mentions と同じ箇所かどうかを機械で決める
    numbered = []
    already = ""
    cited = set()
    for c in item["citations"] + item["mentions"]:
        cited.add(c["target_name"])
        if overlap(c["phrase"], rec["phrase"]):
            if c["printed"] not in numbered:
                numbered.append(c["printed"])
            if c["target_name"] in rec["points_to"]:
                already = "既記録"
    in_item = [p for p in rec["points_to"] if p in cited]
    return already, numbered, in_item


def count(data):
    recs = data["records"]
    by_kind = dict((k, 0) for k in KIND_LETTERS)
    for r in recs:
        for k in r["kind"]:
            by_kind[k] += 1
    return {
        "items": len(set(r["item_id"] for r in recs)) + len(data["none"]),
        "items_with_records": len(set(r["item_id"] for r in recs)),
        "items_none": len(data["none"]),
        "records": len(recs),
        "by_kind": by_kind,
        "records_with_two_kinds": sum(1 for r in recs if len(r["kind"]) == 2),
        "e_inside_line": sum(1 for r in recs if r.get("e_line") == "内"),
        "e_outside_line": sum(1 for r in recs if r.get("e_line") == "外"),
        "by_certainty": dict((c, sum(1 for r in recs if r["certainty"] == c)) for c in CERTAINTY),
        "by_place": dict((p, sum(1 for r in recs if r["place"] == p)) for p in PLACES),
        "already": sum(1 for r in recs if r["already"] == "既記録"),
        "not_taken": len(data["not_taken"]),
    }


def ledger_rows(chapter):
    rows = {}
    path = os.path.join(LEDGER_DIR, "ch%02d.md" % chapter)
    for line in open(path, encoding="utf-8"):
        if line.startswith("| ch%02d-" % chapter):
            c = [x.strip() for x in line.split("|")]
            rows[c[1]] = int(c[2])
    return rows


def validate(data, chapter):
    raw = open(STATEMENTS, "rb").read()
    sha = hashlib.sha256(raw).hexdigest()
    if data["statements"]["sha256"] != sha:
        fail("statements.json の SHA-256 が json の値と違う: " + sha)
    st = json.loads(raw.decode("utf-8"))
    by_id = dict((x["item_id"], x) for x in st["items"])
    target = [x["item_id"] for x in st["items"] if x["kind"] == "formula" and x["chapter"] == chapter]
    if data["scope"]["items"] != len(target):
        fail("対象の数が違う: %d" % len(target))
    empty = sum(1 for x in st["items"] if x["item_id"] in target and not x["citations"])
    if data["scope"]["items_without_citations"] != empty:
        fail("citations が空の項目の数が違う: %d" % empty)
    if (data["scope"]["first"], data["scope"]["last"]) != (target[0], target[-1]):
        fail("対象の最初と最後の番号が違う")
    rows = ledger_rows(chapter)
    read = set(data["folios_read"])
    seen = []
    ids = set()
    last = 0
    for r in data["records"]:
        rid = r.get("id", "?")
        if rid in ids:
            fail("id の重なり: " + rid)
        ids.add(rid)
        if r["item_id"] not in target:
            fail(rid + ": item_id が対象の formula でない: " + r["item_id"])
        if not r["points_to"]:
            fail(rid + ": points_to が空")
        for p in r["points_to"]:
            if p not in by_id:
                fail(rid + ": points_to が statements.json に無い: " + p)
            if p == r["item_id"]:
                fail(rid + ": points_to がその項目自身")
        if r["folio"] not in read:
            fail(rid + ": folio が読んだ頁に無い")
        if r["folio"] < last:
            fail(rid + ": 頁順でない")
        last = r["folio"]
        for row in r["ledger_rows"]:
            if row not in rows:
                fail(rid + ": 台帳に無い行: " + row)
        if not r["kind"] or any(k not in KIND_LETTERS for k in r["kind"]) or len(set(r["kind"])) != len(r["kind"]):
            fail(rid + ": kind")
        if r["certainty"] not in CERTAINTY or r["place"] not in PLACES or r["mode"] not in MODES:
            fail(rid + ": certainty・place・mode の値")
        if (r["mode"] == "1 つ") != (len(r["points_to"]) == 1):
            fail(rid + ": mode と points_to の数")
        if r["certainty"] == "確か" and r["mode"] == "候補":
            fail(rid + ": 候補が並ぶのに「確か」")
        if ("e" in r["kind"]) != ("e_line" in r):
            fail(rid + ": e_line は種類 e の記録にだけ書く")
        if "e_line" in r:
            if r["e_line"] not in E_LINES:
                fail(rid + ": e_line の値")
            inside = all(p in E_DEFS for p in r["points_to"])
            if (r["e_line"] == "内") != inside:
                fail(rid + ": e_line と points_to")
            if r["e_line"] == "外" and r["certainty"] != "読みによる":
                fail(rid + ": 線引きの外の e は「読みによる」")
        for f in TEXT_FIELDS:
            if "|" in r[f] or "\n" in r[f]:
                fail(rid + ": " + f + " に縦線か改行")
        if "`" in r["phrase"] or not r["phrase"].strip():
            fail(rid + ": phrase")
        item = by_id[r["item_id"]]
        if r["place"] == "言明":
            if norm(r["phrase"]) not in norm(item["statement"]):
                fail(rid + ": 語句が statements.json の言明に無い")
            if r["folio"] not in item["folios"]:
                fail(rid + ": 言明の folio が statements.json と違う")
        already, numbered, in_item = derived(r, item)
        if (r["already"], r["numbered_in_phrase"], r["cited_in_item"]) != (already, numbered, in_item):
            fail(rid + ": already・numbered_in_phrase・cited_in_item が数えた値と違う: %r %r %r" % (already, numbered, in_item))
        seen.append(r["item_id"])
    for n in data["none"]:
        if n not in target:
            fail("none に対象でない番号: " + n)
        if n in seen:
            fail("records と none の両方にある: " + n)
    if len(set(data["none"])) != len(data["none"]):
        fail("none に重なり")
    left = [t for t in target if t not in seen and t not in data["none"]]
    if left:
        fail("records にも none にも無い: " + ", ".join(left))
    if [t for t in target if t in data["none"]] != data["none"]:
        fail("none が番号順でない")
    for n in data["not_taken"]:
        if n["item_id"] not in target and n["item_id"] != "—":
            fail("not_taken に対象でない番号: " + n["item_id"])
        if "|" in n["phrase"] + n["reason"] or "`" in n["phrase"]:
            fail("not_taken に縦線か逆引用符")
    if data["counts"] != count(data):
        fail("counts が数えた値と違う: " + json.dumps(count(data), ensure_ascii=False))
    text = json.dumps(data, ensure_ascii=False)
    # 絶対パスの型は実行のときに組み立てる (この道具自身が関門の文字列検査に当たらないように)
    for bad in ("/Use" + "rs/", "/ho" + "me/", "C:" + chr(92)):
        if bad in text:
            fail("絶対パスがある")


def code(s):
    return "`" + s + "`"


def text(s):
    # 注の中の、逆引用符の外にある数式 $…$ を、表示が変わらないように逆引用符で囲む
    parts = s.split("`")
    if len(parts) % 2 == 0:
        fail("逆引用符が対になっていない: " + s)
    for i in range(0, len(parts), 2):
        parts[i] = re.sub(r"\$[^$]+\$", lambda m: "`" + m.group(0) + "`", parts[i])
    out = "`".join(parts)
    if "``" in out:
        fail("逆引用符が隣り合う: " + s)
    return out


def render(data, chapter):
    c = data["counts"]
    o = []
    w = o.append
    w("# 第 %d 章の式の導出にある、番号のない指示 (folio %d〜%d)" % (chapter, data["folios_read"][0], data["folios_read"][-1]))
    w("")
    w("**`docs/part_ii_statements/pointers/check_pointers.py` が `pointers_ch%02d.json` から作る。手で直さない (直すのは json)。**" % chapter)
    w("")
    w("基準は %s の頁。語句は頁の画像から写した。数式の書き方は `statements.json` の言明にそろえた (LaTeX)。" % data["source"])
    w("")
    w("## 1. 対象")
    w("")
    sc = data["scope"]
    w("- 対象は、`statements.json` で `kind` が `%s`、`chapter` が %d の項目 %d 個 (%s〜%s、folio %d〜%d)。うち `citations` が空のものは %d 個。" % (
        sc["kind"], sc["chapter"], sc["items"], sc["first"], sc["last"],
        data["folios_read"][0], data["folios_read"][-1], sc["items_without_citations"]))
    for s in sc["text"]:
        w("- " + text(s))
    w("- `statements.json` の版: %s (SHA-256 `%s`)。" % (data["statements"]["version"], data["statements"]["sha256"]))
    w("")
    w("## 2. 拾う種類")
    w("")
    for k in KIND_LETTERS:
        w("- (%s) %s" % (k, text(data["kinds"][k])))
    w("")
    for s in data["fields"]:
        w("- " + text(s))
    w("")
    w("## 3. 拾わないもの")
    w("")
    for s in data["not_collected"]:
        w("- " + text(s))
    w("")
    w("## 4. 確かめた範囲")
    w("")
    for s in data["checked"]:
        w("- " + text(s))
    w("")
    w("## 5. 確かめていない範囲")
    w("")
    for s in data["not_checked"]:
        w("- " + text(s))
    w("")
    w("## 6. 数")
    w("")
    w("| 事柄 | 数 |")
    w("|---|---|")
    w("| 対象の論理式 | %d |" % c["items"])
    w("| 記録のある論理式 | %d |" % c["items_with_records"])
    w("| 何も見つからなかった論理式 (none) | %d |" % c["items_none"])
    w("| 記録 | %d |" % c["records"])
    for k in KIND_LETTERS:
        w("| 種類 (%s) の付いた記録 | %d |" % (k, c["by_kind"][k]))
    w("| 種類が 2 つ付いた記録 (上の種類ごとの数では両方に数えた) | %d |" % c["records_with_two_kinds"])
    w("| (e) のうち、定義 XV〜XIX の記法 | %d |" % c["e_inside_line"])
    w("| (e) のうち、線引きの外 (ほかの番号つきの式で約束された記号・文字) | %d |" % c["e_outside_line"])
    for k in CERTAINTY:
        w("| 確かさ「%s」 | %d |" % (k, c["by_certainty"][k]))
    for k in PLACES:
        w("| 場所「%s」 | %d |" % (k, c["by_place"][k]))
    w("| `statements.json` の citations・mentions と同じ箇所 (既記録) | %d |" % c["already"])
    w("| 見たが拾わなかった語句 (8 節) | %d |" % c["not_taken"])
    w("")
    w("## 7. 記録 (頁順)")
    w("")
    w("欄「同じ語句の中の番号」は、その語句と重なる citations・mentions の番号 (あれば)。欄「項目の中で番号つき」は、指す先のうち、同じ項目のほかの箇所で番号つきで挙げられているもの。どちらも道具が `statements.json` から数えた。")
    w("")
    w("| 記録 | 式 | folio | 場所 | 台帳の行 | 頁の語句 | 種類 | 指す先 | 指し方 | 確かさ | 既記録 | 同じ語句の中の番号 | 項目の中で番号つき | 注 |")
    w("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    for r in data["records"]:
        kind = "・".join(r["kind"])
        if r.get("e_line") == "外":
            kind += " (線引きの外)"
        w("| %s | %s | %d | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s |" % (
            r["id"], r["item_id"], r["folio"], r["place"],
            "、".join(r["ledger_rows"]) or "—",
            code(r["phrase"]), kind, "、".join(r["points_to"]), r["mode"], r["certainty"],
            r["already"] or "—", "、".join(r["numbered_in_phrase"]) or "—",
            "、".join(r["cited_in_item"]) or "—", text(r["note"]) or "—"))
    w("")
    w("### 確かさが「読みによる」の記録")
    w("")
    w("、".join("%s %s" % (r["id"], r["item_id"]) for r in data["records"] if r["certainty"] == "読みによる"))
    w("")
    w("### 何も見つからなかった論理式 (none)")
    w("")
    w("、".join(data["none"]))
    w("")
    w("## 8. 見たが拾わなかった語句")
    w("")
    w("拾うかどうかを決めた箇所の控え。3 節の決まりのどれにあたるかを書く。網羅ではない (すぐ前の行を受けるだけの語は 1 つずつ挙げていない)。")
    w("")
    w("| 式 | folio | 頁の語句 | 拾わなかった理由 |")
    w("|---|---|---|---|")
    for n in data["not_taken"]:
        w("| %s | %s | %s | %s |" % (n["item_id"], n["folio"], code(n["phrase"]), text(n["reason"])))
    w("")
    return "\n".join(o)


def main():
    check = "--check" in sys.argv[1:]
    for ch in CHAPTERS:
        jpath = os.path.join(HERE, "pointers_ch%02d.json" % ch)
        mpath = os.path.join(HERE, "pointers_ch%02d.md" % ch)
        data = json.load(open(jpath, encoding="utf-8"))
        if "--fill" in sys.argv[1:] and not check:
            st = json.loads(open(STATEMENTS, "rb").read().decode("utf-8"))
            by_id = dict((x["item_id"], x) for x in st["items"])
            for r in data["records"]:
                if r["item_id"] not in by_id:
                    fail(r["id"] + ": item_id が statements.json に無い")
                r["already"], r["numbered_in_phrase"], r["cited_in_item"] = derived(r, by_id[r["item_id"]])
            data["counts"] = count(data)
            open(jpath, "w", encoding="utf-8").write(json.dumps(data, ensure_ascii=False, indent=1) + "\n")
        validate(data, ch)
        md = render(data, ch)
        if check:
            if not os.path.exists(mpath) or open(mpath, encoding="utf-8").read() != md:
                fail("pointers_ch%02d.md が json から作ったものと違う" % ch)
        else:
            open(mpath, "w", encoding="utf-8").write(md)
        c = data["counts"]
        print("ch%02d: 対象 %d (記録あり %d・none %d)、記録 %d、確か %d・読みによる %d、既記録 %d — %s" % (
            ch, c["items"], c["items_with_records"], c["items_none"], c["records"],
            c["by_certainty"]["確か"], c["by_certainty"]["読みによる"], c["already"],
            "一致" if check else "md を書いた"))


if __name__ == "__main__":
    main()
