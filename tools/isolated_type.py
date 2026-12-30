#!/usr/bin/env python3
"""isolated_type — 修士論文 (2012) が「孤立型」とした 20 個 (と定義 IV) について、
印刷の引用 (頁の事実) と Lean の依存 (機械の事実) を並べた表 docs/ISOLATED_TYPE_2012.md を作る (B79)。

使い方 (リポジトリの根で):
  python3 -I -B tools/isolated_type.py dump   <作業dir> [--seconds N] [ファイル …]
  python3 -I -B tools/isolated_type.py render <作業dir> docs/ISOLATED_TYPE_2012.md
  python3 -I -B tools/isolated_type.py check  <作業dir> docs/ISOLATED_TYPE_2012.md
  python3 -I -B tools/isolated_type.py users  <作業dir> <略号/名前>
  python3 -I -B tools/isolated_type.py leftover <作業dir>

dump   phases/*.lean と others/**/*.lean (引数で絞れる) の写しを <作業dir>/src に置き、末尾に断片
       (下の SNIPPET) を足して `lake env lean` にかける。断片は、そのファイルで宣言された定数ごとに、
       種別・宣言の行・型のハッシュ値・型と本体に現れるリポジトリ内の定数・docstring を標準出力に書く。
       対象の名前 (下の want_names) には `collectAxioms` の結果 (`#print axioms` と同じ集合) も書く。
       出力は <作業dir>/dep/*.tsv に置く。元のファイルは読むだけで、書き換えない。
       写しと断片が前回と同じファイルは飛ばす (--force でやり直す)。--seconds N を付けると、N 秒を
       過ぎたら新しいファイルを始めずに終了コード 3 で止まる (同じ命令をもう一度打てば続きから)。
render 台帳 (docs/全数台帳) と dump の出力から、文書 (.md) と全件の一覧 3 本 (文書と同じ場所の
       `<文書の名前>_decls.tsv`・`<文書の名前>_users.tsv`・`<文書の名前>_excluded.tsv`) を作る。
       Lean は回さない。
check  render と同じ内容を作り、置いてある 4 本とバイト単位で比べる (違えば終了コード 1)。
users  1 つの宣言を使う宣言の一覧を全部出す。
leftover  全章の台帳の行について、Lean 欄の括弧の外に、拾った名前のほかに宣言名と一致する語が残る行を出す
       (この道具の読み方と、関門 [4] の道具 tools/check_ledger_refs.py の読み方の両方で)。

入力: (1) 下の表 ITEMS (21 個と、台帳の章・番号の対応、台帳の行が挙げない宣言の扱い)。(2) 台帳の
      該当行の Lean 欄 (名前はここから機械で拾う。規則は tools/check_ledger_refs.py と同じものに、
      「と」で続く 2 本目以降の名前を足した。下の TAIL)。(3) 下の表 PRINT (頁を読んで確かめた引用の語句と
      行 ID)。PRINT の語句は台帳の「照合語」と機械で突き合わせ、合わなければ止まる。(4) 下の表 PAREN_WORDS
      (Lean 欄の括弧の中に出る、宣言名と一致するがその行が挙げる宣言ではない語と理由) と OFF_CARRIER
      (公理も記号も `#print axioms` に出ない定理の区分)。どちらも機械で拾ったものと過不足なく合わなければ止まる。
出力: 文書 1 本と一覧 3 本。同じ入力と同じ Lean ファイルからは、いつ回しても同じバイト列になる
      (日付を書かない)。

項目の宣言の拾い方 (class Item の collect):
  台帳    項目の行の Lean 欄の `略号/名前` (括弧の外) と、それに「・」「,」「;」「、」「と」で続く 2 本目以降の
          名前。拾った名前と略号を除いたあとに、宣言名と一致する語が Lean 欄に残っていれば止まる
          (check_leftover。括弧の中の語は表 PAREN_WORDS と突き合わせる)。
  写し    台帳が指す宣言と、完全名・種別・型のハッシュ値がどれも同じ、別ファイルの宣言。
  名前    末尾の名前がその番号の形 (論理式 `th_<章>_<番号>[_src]`、定義 `def_<ローマ数字>[_…]`、
          公理 `ax_<番号>[_…]`) の、phases/ の宣言。
  docstring  docstring の先頭 (強調の記号を除く) がその番号の見出し (「定義 XVII」「Def. XI」「Ax.(v)」
          「公理 (v.)」など) である宣言。
  判定欄  項目の行の Lean 欄 (括弧の中を含む) に「def 名前」「定理 名前」「公理 名前」と書かれた宣言。
  台帳の記録  その番号の行がある章の台帳の、表の外の記録 (章頭・章末) で、番号を名指す文に名前が出る宣言
          (番号の並びと名前の並びの長さが同じなら位置で対応させる)。
  同名    上のどれかで項目の宣言になったものと、末尾の名前・種類が同じ、phases/ の別ファイルの宣言
          (名前空間や文が違うので写しに数えないもの)。
  モデルの検算  末尾の名前が `m_`・`model_` (`cmodel_` など) にその番号の名前の形を続けた定理か、
          docstring の先頭がその番号の名前の形に `:` を続けたもの (`ax_v: …`、`def_XI: …`) である定理。
          phases/ と others/ の全部から拾う。モデルの中でその番号の文を証明する定理 (モデルの上の検算) で、
          その公理・定義の宣言を仮定として使っていないので、どの項目でも項目の宣言に入れない (exclude に
          書く)。extra・台帳・写しに当たれば止まる。言明・証明・`#print axioms` に項目の宣言が出ても止まる。
  「台帳」「写し」のほかで拾った宣言は、ITEMS の extra (項目の宣言に入れる) か exclude (別の番号の
  ものか、モデルの上の検算なので除く。理由つき) のどちらかに書いてあるものと過不足なく合わなければ止まる。
  除いた宣言の全部 (宣言名・ファイル・行・項目・区分・理由) は `<文書の名前>_excluded.tsv` に書く。

数え方:
  - 「宣言」は、宣言の位置 (declaration range) を持つ定数。位置を持たない定数 (`_proof_1`・`match_1`・
    `rec`・等式補題など Lean が自動で作るもの) は、それを使う宣言に畳む。
  - A が B を「言明で使う」: A の型に B が現れる。「証明で使う」: A の本体 (定理なら証明項、def なら定義の
    本体) に B が現れる。どちらも直接の出現だけ (B を使う C を A が使っても、A は B を使うと数えない)。
  - 「写し」: 台帳が指す宣言と、完全名・種別・型のハッシュ値がどれも同じ、別ファイルの宣言
    (phases/ の各ファイルは自前の公理を置くので、同じ公理・定義がファイルごとにある)。
関門 tools/check_all.sh には入れていない (dump が Lean を全ファイルに回すため)。
"""
import glob
import hashlib
import importlib.util
import os
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True

LEDGER_DIR = "docs/全数台帳"
PART_II = ["ch10", "ch11", "ch12", "ch13", "ch14", "ch15", "ch16", "ch17"]

# ---------------------------------------------------------------------------------------------
# 入力 (1): 21 個。rows は (台帳の章, 番号欄の値)。値の末尾が * なら前方一致。
#   serial は修論の通し番号 (定義 1〜19、公理 1〜9)。台帳の並びから機械で数え直して突き合わせる。
#   extra は、台帳の該当行の Lean 欄には無いが、冒頭の「項目の宣言の拾い方」の規則 (名前・docstring・
#   判定欄・台帳の記録・同名) で拾って、項目の宣言に入れるもの (略号の並び, 名前)。
#   exclude は、同じ規則で拾ったが除くもの (略号の並び, 名前, 理由)。除く理由は二つ: 別の番号のもので
#   あること、モデルの上の検算 (規則「モデルの検算」で拾う定理) であること。後者は全項目で一律に除く。
#   render は、規則で拾った宣言 (台帳が指すものとその写しを除く) が extra + exclude と過不足なく
#   合うことを確かめ、合わなければ止まる (どちらに入れるかは人が決めて、ここに書く)。
#   略号の並びはコンマ区切り。others/ のファイルは `others/…` (拡張子なし) で書く。
# ---------------------------------------------------------------------------------------------
CH10_XI = "第 X 章 folio 120 の一覧の番号 XI (Independence)。第 XII 章の番号では XIII で、定義 XI (除法) ではない"
CH10_XII = "第 X 章 folio 120 の一覧の番号 XII (Irrelevance)。第 XII 章の番号では XIV で、定義 XII (減法) ではない"
USES_I = ("公理 (ii.) の宣言。台帳 ch12 の章頭の同じ文に「公理 (i) の但し書き Cons h・Cons (iand a h) を足す」とあるので拾われる"
          " (但し書きを使う側で、公理 (i.) の宣言ではない)")
WITH_XII = "定義 XII の公理。台帳 ch12 の章頭の同じ文に Def. XII と Ax. (iv. a) が並ぶので拾われる"
CH_VI = "第 VI 章 (推論の重み) の公理。名前の vi は章の番号で、第 XII 章の公理 (vi.) ではない"
# モデルの上の検算 (規則「モデルの検算」で拾う宣言) を除く理由。どの項目でも同じ文を使う。
MODEL_CHECK = ("モデルの上の検算。モデルの中でこの番号の文が成り立つことを証明する定理で、"
               "この番号の公理・定義の宣言を仮定として使っていない")
MODEL_CHECK_CH_VI = ("モデルの上の検算で、文は第 VI 章 (推論の重み) の公理のもの"
                     " (名前の vi は章の番号で、第 XII 章の公理 (vi.) ではない)")
ITEMS = [
    dict(key="(33.1)", kind="論理式", serial=None, rows=[("ch14", "(33.1)")]),
    dict(key="(55)", kind="論理式", serial=None, rows=[("ch15", "(55)*")], extra=[("4", "th_15_55")]),
    dict(key="(56.2)", kind="論理式", serial=None, rows=[("ch17", "(56.2)")]),
    dict(key="(56.3)", kind="論理式", serial=None, rows=[("ch17", "(56.3)")]),
    dict(key="(56.4)", kind="論理式", serial=None, rows=[("ch17", "(56.4)")]),
    dict(key="(56.5)", kind="論理式", serial=None, rows=[("ch17", "(56.5)")]),
    dict(key="(57.5)", kind="論理式", serial=None, rows=[("ch17", "(57.5)")], extra=[("6a", "th_17_57_5")]),
    dict(key="(57.6)", kind="論理式", serial=None, rows=[("ch17", "(57.6)")]),
    dict(key="(58.3)", kind="論理式", serial=None, rows=[("ch17", "(58.3)")], extra=[("5", "th_17_58_3")]),
    dict(key="Ax. (i.)", kind="公理", serial=1, rows=[("ch12", "(i.)")],
         extra=[("13a,15a,19a,10a,10f,10g,9b,19b,14a,16b,16c", "Cons")],
         exclude=[("P2,3a,3b,3c", "ax_ii", USES_I), ("10i", "th_12_r017", USES_I)]),
    dict(key="Ax. (iv. a)", kind="公理", serial=4, rows=[("ch12", "(iv. a)")],
         exclude=[("P2,3a,3b,3c,pilot", "def_XII", WITH_XII),
                  ("7i_model", "m_ax_iva_add", MODEL_CHECK), ("7i_model", "m_ax_iva_mul", MODEL_CHECK)]),
    dict(key="Ax. (v.)", kind="公理", serial=7, rows=[("ch12", "(v.)")],
         extra=[("P2,3a,3b,3c", "ax_v")],
         exclude=[("7i_model", "m_ax_v", MODEL_CHECK)]),
    dict(key="Ax. (vi.)", kind="公理", serial=8, rows=[("ch12", "(vi.)")],
         exclude=[("8d", "ax_vi_compl", CH_VI), ("13b,8dp", "ax_vi_compl_i", CH_VI), ("8d", "ax_vi_equiv", CH_VI),
                  ("13b,8dp", "ax_vi_equiv_i", CH_VI), ("8d", "ax_vi_mono", CH_VI), ("13b,8dp", "ax_vi_mono_i", CH_VI),
                  ("7i_model", "m_ax_vi", MODEL_CHECK), ("7i_model", "m_ax_vi_compl", MODEL_CHECK_CH_VI),
                  ("7i_model", "m_ax_vi_equiv", MODEL_CHECK_CH_VI), ("7i_model", "m_ax_vi_mono", MODEL_CHECK_CH_VI)]),
    dict(key="Def. I", kind="定義", serial=1, rows=[("ch12", "I.")],
         extra=[("12a,13a,13b,15a,17,19a,8dp,10a,10f,10g,4,6c_inconsistency,7g,18,9b,19b,14a,15c,16b,16c", "PrI")]),
    dict(key="Def. III", kind="定義", serial=3, rows=[("ch12", "III."), ("ch10", "III.")],
         extra=[("P2,3a,3b,3c", "Impossible")]),
    dict(key="Def. IV", kind="定義", serial=4, rows=[("ch12", "IV.")]),
    dict(key="Def. VII", kind="定義", serial=7, rows=[("ch12", "VII."), ("ch10", "VII.")],
         extra=[("P2,3a,3b,3c", "InGroup"), ("10f", "groupOf")]),
    dict(key="Def. XI", kind="定義", serial=11, rows=[("ch12", "XI.")],
         extra=[("13a,19a,10a,10d,10g,10l,10m,12b,6c_model,19b,14a,16b,16c", "def_XI_i"), ("16a", "def_XI")],
         exclude=[("10g", "Independent", CH10_XI),
                  ("13a,10d,10l,10m,12b,6c_model,14a", "model_def_XI_i", MODEL_CHECK), ("16a", "model_def_XI", MODEL_CHECK),
                  ("7i_model", "m_def_XI", MODEL_CHECK)]),
    dict(key="Def. XII", kind="定義", serial=12, rows=[("ch12", "XII.")],
         exclude=[("10g", "Irrelevant", CH10_XII), ("10g", "th_10_XII", CH10_XII), ("10g", "th_10_XII_indep", CH10_XII),
                  ("10g", "th_10_XII_symm", CH10_XII), ("7i_model", "m_def_XII", MODEL_CHECK)]),
    dict(key="Def. XVII", kind="定義", serial=17, rows=[("ch15", "XVII.")],
         extra=[("4,10e,7g", "addTimes"), ("10e,7g", "addTimes_eq")]),
    dict(key="Def. XVIII", kind="定義", serial=18, rows=[("ch15", "XVIII.")],
         extra=[("4", "th_ax_xix_absorbed")]),
]

# ---------------------------------------------------------------------------------------------
# 項目の宣言を拾う規則 (名前・docstring・判定欄・台帳の記録) の字面の側。
# ---------------------------------------------------------------------------------------------
ROMAN = ["I", "II", "III", "IV", "V", "VI", "VII", "VIII", "IX", "X", "XI", "XII", "XIII", "XIV", "XV", "XVI",
         "XVII", "XVIII", "XIX"]
ROM_ALT = "(?:" + "|".join(sorted(ROMAN, key=lambda r: (-len(r), r))) + ")"
AX_TAGS = ["i", "ii", "iii", "iv. a", "iv. b", "iv. c", "v", "vi", "vii"]
DEF_WORD = r"(?:定義|Def\.?|Definition)"
AX_WORD = r"(?:公理|Ax\.?|Axiom)"
IDENT = r"[A-Za-z_][A-Za-z0-9_']*"
DEF_MENTION = re.compile(DEF_WORD + r"\s*(" + ROM_ALT + r"(?:\s*[・,、/–]\s*" + ROM_ALT + r")*)(?![A-Za-z])")
AX_MENTION = re.compile(AX_WORD + r"\s*\(\s*(iv\.?\s*[abc]|vii|vi|v|iii|ii|iv|i)\.?\s*\)")
NAME_TOKEN = re.compile(r"(?:(?<![A-Za-z0-9_])([0-9A-Za-z_]+(?:,[0-9A-Za-z_]+)*)/)?(" + IDENT + ")")
KEYWORD_NAME = re.compile(r"(?:def|定理|公理|theorem|axiom)\s+(?:([0-9A-Za-z_]+(?:,[0-9A-Za-z_]+)*)/)?(" + IDENT + ")")
LIST_SEP = ("・", ",", "、", "/")


def rules_of(kind, key):
    """1 つの番号について、名前の規則・docstring の規則・台帳の記録での名指し (種類, 番号)。"""
    if kind == "定義":
        r = key.split()[1]
        return dict(name=re.compile("def_" + r + r"(?:_[A-Za-z0-9']+)*"),
                    doc=re.compile(r"[\s*]*" + DEF_WORD + r"\s*" + r + r"(?![A-Za-z])"),
                    mention=("定義", r))
    tag = key[key.index("(") + 1:-1].rstrip(".")
    short = tag.replace(". ", "")
    return dict(name=re.compile("ax_" + short + r"(?:_[A-Za-z0-9']+)*"),
                doc=re.compile(r"[\s*]*" + AX_WORD + r"\s*\(?\s*" + tag.replace(". ", r"\.?\s*")
                               + r"\.?\s*\)?(?![A-Za-z])"),
                mention=("公理", short))


def formula_name(it):
    """論理式の名前の規則: `th_<章>_<番号>` か、それに `_src` の付いた形。"""
    base = "th_" + it["rows"][0][0][2:] + "_" + it["key"].strip("()").replace(".", "_")
    return re.compile(re.escape(base) + r"(?:_src)?")


MODEL_PREFIX = r"(?:m|[a-z]*model)_"  # m_・model_・cmodel_ など
MODEL_LABEL = "モデルの検算"


def model_rules(it):
    """1 つの番号について、モデルの上の検算 (モデルの中でその番号の文を証明する定理) を拾う規則。
    name  末尾の名前が、`m_`・`model_` (`cmodel_` など、`model_` で終わる小文字の接頭辞を含む) に、
          その番号の名前の形 (規則「名前」と同じ) を続けたもの。
    doc   docstring の先頭 (強調の記号を除く) が、その番号の名前の形に `:` を続けたもの
          (`ax_v: …`、`def_XI: …`、`ax_vi_mono (phase8d): …`)。"""
    n = (formula_name(it) if it["kind"] == "論理式" else rules_of(it["kind"], it["key"])["name"]).pattern
    return dict(name=re.compile(MODEL_PREFIX + "(?:" + n + ")"),
                doc=re.compile(r"[\s*]*(?:" + n + r")\**\s*(?:\([^)]*\))?\s*[:：]"))


def mentions(sent):
    """文の中の、番号の名指し [(種類, [番号 …])]。定義は並び (・ , 、 /) と範囲 (–) を開く。"""
    out = []
    for m in DEF_MENTION.finditer(sent):
        nums, prev_sep = [], None
        for part in re.finditer(r"(" + ROM_ALT + r")|([・,、/–])", m.group(1)):
            if part.group(2):
                prev_sep = part.group(2)
                continue
            r = part.group(1)
            if prev_sep == "–" and nums:
                nums.extend(ROMAN[ROMAN.index(nums[-1]) + 1:ROMAN.index(r)])
            nums.append(r)
            prev_sep = None
        out.append(("定義", nums))
    for m in AX_MENTION.finditer(sent):
        out.append(("公理", [re.sub(r"[.\s]", "", m.group(1))]))
    return out


def ledger_notes(ch):
    """台帳 1 章ぶんの、表の外の行 (章頭・章末の記録) を文に切ったもの。"""
    out = []
    with open(os.path.join(LEDGER_DIR, ch + ".md"), encoding="utf-8") as fh:
        for line in fh:
            if line.startswith("|") or not line.strip():
                continue
            out.extend(x for x in line.strip().split("。") if x.strip())
    return out


DOC_SRC = re.compile(r"/--(.*?)-/\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
                     r"(?:theorem|lemma|def|axiom|abbrev|opaque|structure|inductive|instance|class)\s+([^\s:({\[]+)", re.S)
DECL_SRC = re.compile(r"^(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|axiom|abbrev|opaque)\s+"
                      r"([^\s:({\[]+)", re.M)


def source_names(rows, ab):
    """dump の前に、規則で拾われうる名前をソースと台帳の字面から広めに集める (断片に渡す名前を決めるため。
    拾う判定そのものは、dump の後に Lean の環境の docstring でやり直す)。"""
    rule_list = [rules_of(it["kind"], it["key"]) for it in ITEMS if it["kind"] != "論理式"]
    forms = [formula_name(it) for it in ITEMS if it["kind"] == "論理式"]
    models = [model_rules(it) for it in ITEMS]
    names = set()
    for f in lean_files():
        with open(f, encoding="utf-8") as fh:
            text = fh.read()
        for m in DECL_SRC.finditer(text):
            tail = m.group(1).split(".")[-1]
            if (any(r["name"].fullmatch(tail) for r in rule_list) or any(r.fullmatch(tail) for r in forms)
                    or any(r["name"].fullmatch(tail) for r in models)):
                names.add(tail)
        for m in DOC_SRC.finditer(text):
            doc = " ".join(m.group(1).split())
            if any(r["doc"].match(doc) for r in rule_list) or any(r["doc"].match(doc) for r in models):
                names.add(m.group(2).split(".")[-1])
    for it in ITEMS:
        for r in item_rows(it, rows):
            names.update(m.group(2) for m in KEYWORD_NAME.finditer(r["LEAN"]))
        names.update(n for _, n in it.get("extra", []))
        names.update(n for _, n, _ in it.get("exclude", []))
        if it["kind"] == "論理式":
            continue
        want = rules_of(it["kind"], it["key"])["mention"]
        for ch in sorted({ch for ch, _ in it["rows"]}):
            for sent in ledger_notes(ch):
                if any(k == want[0] and want[1] in nums for k, nums in mentions(sent)):
                    names.update(m.group(2) for m in NAME_TOKEN.finditer(sent)
                                 if "_" in m.group(2) or (m.group(1) and all(t in ab for t in m.group(1).split(","))))
    return names


# ---------------------------------------------------------------------------------------------
# Lean に足す断片。@@WANT@@ は対象の名前 (短い形) の並びに置き換える。
# ---------------------------------------------------------------------------------------------
SNIPPET = r'''
-- ==== tools/isolated_type.py が写しの末尾に足す断片 (元のファイルには無い) ====
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let want : Array String := #[@@WANT@@]
  let wanted (n : Name) : Bool :=
    let s := toString n
    want.any fun w => s == w || s.endsWith ("." ++ w)
  let modOf (c : Name) : Option String :=
    match env.getModuleIdxFor? c with
    | none => some "."
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if m.getRoot == `phases || m.getRoot == `others then some m.toString else none
  let pick (e : Expr) : Array String := Id.run do
    let mut out : Array String := #[]
    for c in e.getUsedConstants do
      if let some m := modOf c then out := out.push s!"{m}:{c}"
    return out.qsort (· < ·)
  let mut lines : Array String := #[]
  for (n, ci) in env.constants.map₂.toList do
    let kind := match ci with
      | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
      | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
      | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
    let val : Option Expr := match ci with
      | .defnInfo v => some v.value | .thmInfo v => some v.value | .opaqueInfo v => some v.value
      | _ => none
    let line := match (← findDeclarationRanges? n) with
      | some r => r.selectionRange.pos.line | none => 0
    let isP ← try liftTermElabM (Meta.isProp ci.type) catch _ => pure false
    let pflag := if isP then "P" else "-"
    let axs ← if line != 0 && wanted n then
        pure (" ".intercalate (((← collectAxioms n).map toString).qsort (· < ·)).toList)
      else pure "-"
    let tu := pick ci.type
    let vu := match val with | some v => pick v | none => #[]
    let doc := match (← findDocString? env n) with
      | some d => d.map fun c => if c == '\t' || c == '\n' || c == '\r' then ' ' else c
      | none => ""
    lines := lines.push
      s!"@@D\t{n}\t{kind}\t{line}\t{ci.type.hash}\t{pflag}\t{" ".intercalate tu.toList}\t{" ".intercalate vu.toList}\t{axs}\t{doc}"
  for l in lines.qsort (· < ·) do IO.println l
  IO.println s!"@@N\t{lines.size}"
'''


def die(msg):
    print("STOP " + msg)
    sys.exit(2)


def load_clr():
    """tools/check_ledger_refs.py (関門 [4] の道具) の名前の拾い方をそのまま借りる。"""
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "check_ledger_refs.py")
    spec = importlib.util.spec_from_file_location("check_ledger_refs", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


CLR = load_clr()


# ---------------------------------------------------------------------------------------------
# 台帳
# ---------------------------------------------------------------------------------------------
def ledger_rows():
    """台帳の表の行 (dict) を、ファイル名順・行順に返す。'章' に ch12 などを足す。"""
    rows = []
    for path in sorted(glob.glob(os.path.join(LEDGER_DIR, "*.md"))):
        stem = os.path.basename(path)[:-3]
        if not (re.fullmatch(r"ch\d\d", stem) or stem == "notes_III"):
            continue
        hdr = None
        with open(path, encoding="utf-8") as fh:
            for line in fh:
                if not line.startswith("|"):
                    if not line.strip():
                        hdr = None
                    continue
                cells = [c.strip() for c in line.strip().strip("|").split("|")]
                if cells[0] == "行ID":
                    hdr = cells
                    continue
                if not hdr or len(cells) != len(hdr) or cells[0].startswith("---"):
                    continue
                d = dict(zip(hdr, cells))
                d["章"] = stem
                col = next((h for h in hdr if h == "Lean" or h.startswith("既存の Lean")), None)
                d["LEAN"] = d[col] if col else ""
                rows.append(d)
    return rows


def lean_files():
    return sorted(glob.glob("phases/*.lean")) + sorted(glob.glob("others/**/*.lean", recursive=True))


def abbrev_map(files):
    """台帳の略号 → ファイルの列 (tools/axiom_base_usage.py と同じ決め方)。"""
    ph = [f for f in files if f.startswith("phases/")]
    ab = {}
    for f in ph:
        stem = os.path.basename(f)[:-5]
        suf = "pilot" if stem.endswith("_pilot") else stem.split("phase", 1)[-1]
        ab.setdefault(suf, []).append(f)
        ab.setdefault("phase" + suf, []).append(f)
    ab["P2"] = ["phases/keynes_part_ii_phase2.lean"]
    short = {}
    for f in ph:
        suf = os.path.basename(f)[:-5].split("phase", 1)[-1]
        head = suf.split("_")[0]
        if head != suf and head not in ab:
            short.setdefault(head, []).append(f)
    for head, fs in short.items():
        if len(fs) == 1:
            ab[head] = fs
            ab["phase" + head] = fs
    return ab


def short_of(f, ab):
    """ファイル → 台帳の略号 (いちばん短いもの)。others/ はパスから `others/` と `.lean` を落とした形。"""
    if f.startswith("others/"):
        return f[len("others/"):-5]
    if f == "phases/keynes_part_ii_phase2.lean":
        return "P2"
    cands = [a for a, fs in ab.items() if fs == [f]]
    return min(cands, key=lambda a: (len(a), a)) if cands else os.path.basename(f)[:-5]


# `略号/名前` の直後に続く 2 本目以降の名前。tools/check_ledger_refs.py の TAIL (「・」「,」「;」「、」で続くもの) に、
# 「と」で続くものを足した (ch17-097 の「7h/th_17_58_3_src と th_17_58_closed」)。関門 [4] の道具は変えていない。
# 2 本目以降の名前は、直後が区切り (「・」「,」「;」「、」、または「と」と次の名前) か欄末のものだけを拾う
# (名前の直後に散文が続くものは拾わない。ここは関門 [4] の道具と同じ)。
TAIL = re.compile(
    r"\s*(?:[,;、・]|と)\s*(?:(?:全 phase|\w+(?:,\w+)*)/)?"
    r"(?P<bare>[A-Za-zΑ-Ωα-ω_][\w.'′!?]*(?=\s*(?:[,;、・]|$|と\s*[A-Za-zΑ-Ωα-ω_])))?")


def refs_in(text, ab, tail=None):
    """Lean 欄の中の `略号/名前` → (ファイルの列, 名前) の列。2 本目以降は直前の略号を継ぐ。
    tail は 2 本目以降の読み方 (既定はこの道具の TAIL。関門 [4] の道具の読み方と比べるときに CLR.TAIL を渡す)。"""
    tail = tail or TAIL
    found = []
    for m in CLR.REF.finditer(text):
        if m.group(1) == "全 phase":
            continue
        toks = m.group(1).split(",")
        if not all(t in ab for t in toks):
            continue
        files = [f for t in toks for f in ab[t]]
        names = [m.group(2)] + [n for n in m.group(3).split("・") if n]
        pos = m.end()
        while True:
            t = tail.match(text, pos)
            if not t or t.end() == pos:
                break
            if "/" in t.group(0):
                break
            pos = t.end()
            if t.group("bare"):
                names.append(t.group("bare"))
        for n in names:
            found.append((files, n))
    return found


def row_refs(row, ab):
    return refs_in(CLR.strip_parens(row["LEAN"]), ab)


def item_rows(item, rows):
    out = []
    for ch, num in item["rows"]:
        for r in rows:
            if r["章"] != ch:
                continue
            if (num.endswith("*") and r["番号"].startswith(num[:-1])) or r["番号"] == num:
                out.append(r)
    if not out:
        die(f"台帳に {item['key']} の行が無い")
    return out


def want_names(rows, ab):
    """断片に渡す名前 (短い形): 21 個の行と、PRINT が挙げる引用の行の Lean 欄の名前。"""
    by_id = {r["行ID"]: r for r in rows}
    names = set(source_names(rows, ab))
    for it in ITEMS:
        for r in item_rows(it, rows):
            names.update(n for _, n in row_refs(r, ab))
    for p in PRINT.values():
        for rid, _ in p.get("cited", []):
            names.update(n for _, n in row_refs(by_id[rid], ab))
    return sorted(names)


# ---------------------------------------------------------------------------------------------
# dump
# ---------------------------------------------------------------------------------------------
IMPORT = re.compile(r"^import\s+((?:phases|others)\.[A-Za-z0-9_.]+)", re.M)


def module_of(f):
    return f[:-5].replace("/", ".")


def file_of(mod):
    return mod.replace(".", "/") + ".lean"


def dep_path(work, f):
    return os.path.join(work, "dep", f[:-5].replace("/", "__") + ".tsv")


def topo(files):
    """import される側を先に。引数に無い import 先も足す。"""
    order, seen = [], set()

    def visit(f):
        if f in seen:
            return
        seen.add(f)
        with open(f, encoding="utf-8") as fh:
            for m in IMPORT.finditer(fh.read()):
                visit(file_of(m.group(1)))
        order.append(f)

    for f in files:
        visit(f)
    return order


def sha(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def snippet_for(text, want):
    """1 ファイルぶんの断片。対象の名前は、そのファイルに字面のあるものだけ渡す (名前を足したとき、
    その名前の無いファイルは dump し直さずに済む)。"""
    return SNIPPET.replace("@@WANT@@", ", ".join('"' + n + '"' for n in want if n in text))


def do_dump(work, files, seconds, force):
    rows = ledger_rows()
    all_files = lean_files()
    ab = abbrev_map(all_files)
    want = want_names(rows, ab)
    order = topo(files or all_files)
    t0 = time.time()
    done = skipped = 0
    env = dict(os.environ)
    olean_root = os.path.join(work, "olean")
    env["LEAN_PATH"] = os.path.abspath(olean_root)
    for i, f in enumerate(order):
        with open(f, encoding="utf-8") as fh:
            text = fh.read()
        snippet = snippet_for(text, want)
        head = f"#source\t{sha(text)}\t#snippet\t{sha(snippet)}"
        out = dep_path(work, f)
        olean = os.path.join(olean_root, f[:-5] + ".olean")
        if not force and os.path.exists(out) and os.path.exists(olean):
            with open(out, encoding="utf-8") as fh:
                if fh.readline().rstrip("\n") == head:
                    skipped += 1
                    continue
        if seconds is not None and time.time() - t0 > seconds:
            left = len(order) - i
            print(f"dump: 途中で止めた (済み {done}、飛ばした {skipped}、残り {left} 本以下)。同じ命令をもう一度。")
            return 3
        src = os.path.join(work, "src", f)
        os.makedirs(os.path.dirname(src), exist_ok=True)
        os.makedirs(os.path.dirname(olean), exist_ok=True)
        os.makedirs(os.path.dirname(out), exist_ok=True)
        with open(src, "w", encoding="utf-8") as fh:
            fh.write(text + "\n" + snippet)
        t1 = time.time()
        r = subprocess.run(["lake", "env", "lean", "-R", os.path.join(work, "src"), "-o", olean, src],
                           capture_output=True, text=True, env=env)
        outl = r.stdout.split("\n")  # splitlines は docstring の中の改頁などでも切るので使わない
        lines = [l for l in outl if l.startswith("@@D\t")]
        n = [l for l in outl if l.startswith("@@N\t")]
        bad = r.returncode != 0 or not n or int(n[0].split("\t")[1]) != len(lines)
        bad = bad or any(": error" in l for l in outl if not l.startswith("@@D\t"))
        if bad:
            print(r.stdout[-3000:])
            print(r.stderr[-2000:])
            die(f"dump: {f} が通らない (終了コード {r.returncode})")
        with open(out, "w", encoding="utf-8") as fh:
            fh.write(head + "\n" + "\n".join(lines) + "\n")
        done += 1
        print(f"dump: {f} 定数 {len(lines)} ({round(time.time() - t1)} 秒)", flush=True)
    print(f"dump: 済み {done}、飛ばした {skipped}、全 {len(order)} 本")
    return 0


# ---------------------------------------------------------------------------------------------
# 入力 (3): 頁の事実 (1921 年初版の頁画像 folio 115–214 を読んで確かめたもの)。
#   lead   導くところに明記された番号。21 個とも無い (公理・定義は導きそのものが無い)。
#   lead_note  頁の文の様子 (語句は印刷のまま)。
#   cited  ほかの箇所でこの番号を引く行 [(行ID, 印刷の語句)]。語句は台帳の「照合語」に含まれていなければ止まる。
#   other  同じ字面の番号が出るが、この項目への引用ではない行 [(行ID, 何の番号か)]。
#   restated  番号つきで再掲される行 (引用ではない) [(行ID, 照合語の語句)]。
# scan は台帳 (第 II 部) の照合語を走査する正規表現。当たった行は、自分の行・cited・other・restated の
# どれかに入っていなければ止まる (頁の読みと台帳の照合語の食い違いを見逃さないため)。
# ---------------------------------------------------------------------------------------------
LOCAL55 = "(55) の例の等式に振った番号 (folio 163)"
LOCAL57 = "(57) の等式に振った番号 (folio 189–190)"
LOCALERR = "誤差の法則の場合分けに振った番号 (folio 197–203)"
PRINT = {
    "(33.1)": dict(
        folio="147", scan=r"\(33[.·]1\)", lead=[],
        lead_note="言明だけが置かれ、導きの文は無い。冒頭の語 “A fortiori” で直前の (33) に続くが、番号は書かれていない",
        cited=[], other=[], restated=[]),
    "(55)": dict(
        folio="163", scan=r"\(55\)", lead=[],
        lead_note="例として置かれる (“is best shown in the following example”)。例の等式に (i.)〜(vi.) の番号が振られ、"
                  "消去はその番号で進む (“From (i.) and (iii.)”)。第 II 部の定義・公理・論理式の番号は書かれていない",
        cited=[], other=[], restated=[]),
    "(56.2)": dict(
        folio="189", scan=r"\(56[.·]2\)", lead=[],
        lead_note="“Suppose that the à priori probabilities of the causes c₁ and c₂ are to be eliminated. "
                  "The only limit we then have is u < p₁ + p₂.” 番号は書かれていない",
        cited=[], other=[], restated=[]),
    "(56.3)": dict(
        folio="189", scan=r"\(56[.·]3\)", lead=[],
        lead_note="“Suppose that one of the à priori probabilities c₂ is to be eliminated. We then have limits …” "
                  "番号は書かれていない",
        cited=[], other=[], restated=[]),
    "(56.4)": dict(
        folio="189", scan=r"\(56[.·]4\)", lead=[],
        lead_note="“Suppose p₂ is to be eliminated. We then have …” 番号は書かれていない",
        cited=[], other=[], restated=[]),
    "(56.5)": dict(
        folio="189", scan=r"\(56[.·]5\)", lead=[],
        lead_note="“If a₁/a₂h = a₁/h, i.e. if our knowledge of each of the causes is independent, we have a closer "
                  "approximation. For y = ea₁a₂/h = …” 導きの 3 行に番号は書かれていない",
        cited=[], other=[], restated=[]),
    "(57.5)": dict(
        folio="191", scan=r"\(57[.·]5\)", lead=[],
        lead_note="“Let c₁, c₂ … cₙ be small quantities so that their squares and products may be neglected. Then …” "
                  "番号は書かれていない (脚注 1 は Boole の頁を挙げる)",
        cited=[], other=[], restated=[]),
    "(57.6)": dict(
        folio="191", scan=r"\(57[.·]6\)", lead=[],
        lead_note="式 2 行だけが置かれ、番号は書かれていない (“This is Boole's problem IX., p. 357” は Boole の問題の番号)",
        cited=[], other=[], restated=[]),
    "(58.3)": dict(
        folio="193", scan=r"\(58[.·]3\)", lead=[],
        lead_note="式 3 行が置かれ、番号は書かれていない",
        cited=[], other=[], restated=[]),
    "Ax. (i.)": dict(
        folio="135", scan=r"\(i\.\)", lead=None,
        lead_note="公理 (“We shall assume …”)。導きは無い",
        cited=[],
        other=[("ch15-057", LOCAL55), ("ch15-059", LOCAL55), ("ch17-062", LOCAL57), ("ch17-119", LOCALERR)],
        restated=[]),
    "Ax. (iv. a)": dict(
        folio="136", scan=r"\(iv\.(?: ?a)?\)", lead=None,
        lead_note="公理。導きは無い",
        cited=[],
        other=[("ch13-169", "枝 (a)(b)(c) の指定が無い “(iv.)” ((23) の導き、“by II. and (iv.)”、folio 143)"),
               ("ch15-053", LOCAL55), ("ch15-061", LOCAL55)],
        restated=[]),
    "Ax. (v.)": dict(
        folio="137", scan=r"\(v\.\)", lead=None,
        lead_note="公理。導きは無い",
        cited=[("ch14-043", "by (v.).")],
        other=[("ch15-054", LOCAL55), ("ch15-061", LOCAL55), ("ch17-180", LOCALERR)],
        restated=[]),
    "Ax. (vi.)": dict(
        folio="137", scan=r"\(vi\.\)", lead=None,
        lead_note="公理。導きは無い",
        cited=[("ch14-158", "by (vi.) and (12).")],
        other=[("ch15-055", LOCAL55), ("ch15-061", LOCAL55)],
        restated=[]),
    "Def. I": dict(
        folio="134", scan=r"(?<![A-Za-z.])I\.(?![A-Za-z])", lead=None,
        lead_note="定義。導きは無い", cited=[], other=[], restated=[]),
    "Def. III": dict(
        folio="134", scan=r"(?<![A-Za-z])III\.", lead=None,
        lead_note="定義。導きは無い", cited=[], other=[],
        restated=[("ch10-009", "Definition of Impossibility :")]),
    "Def. IV": dict(
        folio="134", scan=r"(?<![A-Za-z])IV\.", lead=None,
        lead_note="定義。導きは無い",
        cited=[("ch13-021", "by IV."), ("ch13-045", "by IV.,")], other=[], restated=[]),
    "Def. VII": dict(
        folio="134", scan=r"(?<![A-Za-z])VII\.", lead=None,
        lead_note="定義。導きは無い", cited=[], other=[],
        restated=[("ch10-011", "such that a/h = 1 is the group h")]),
    "Def. XI": dict(
        folio="136", scan=r"(?<![A-Za-z])XI\.", lead=None,
        lead_note="定義。導きは無い", cited=[], other=[], restated=[]),
    "Def. XII": dict(
        folio="136", scan=r"(?<![A-Za-z])XII\.", lead=None,
        lead_note="定義。導きは無い", cited=[], other=[], restated=[]),
    "Def. XVII": dict(
        folio="158", scan=r"(?<![A-Za-z])XVII\.", lead=None,
        lead_note="定義。導きは無い", cited=[], other=[], restated=[]),
    "Def. XVIII": dict(
        folio="158", scan=r"(?<![A-Za-z])XVIII\.", lead=None,
        lead_note="定義。導きは無い", cited=[], other=[], restated=[]),
}


# ---------------------------------------------------------------------------------------------
# dump の読み込みと、宣言どうしの使用関係
# ---------------------------------------------------------------------------------------------
class World:
    """dump の全体。D[(ファイル, 完全名)] = dict(kind, line, hash, T, V, axioms)。"""

    def __init__(self, work):
        self.files = lean_files()
        self.ab = abbrev_map(self.files)
        self.rows = ledger_rows()
        self.by_id = {r["行ID"]: r for r in self.rows}
        want = want_names(self.rows, self.ab)
        self.D = {}
        for f in self.files:
            path = dep_path(work, f)
            if not os.path.exists(path):
                die(f"dump が無い: {f} (先に dump を打つ)")
            with open(f, encoding="utf-8") as fh:
                text = fh.read()
            src = text.split("\n")
            head = f"#source\t{sha(text)}\t#snippet\t{sha(snippet_for(text, want))}"
            with open(path, encoding="utf-8") as fh:
                lines = fh.read().split("\n")
            first = len(self.D)
            if lines[0] != head:
                die(f"dump が古い: {f} (Lean ファイルか対象の名前が変わった。dump を打ち直す)")
            for line in lines[1:]:
                if not line:
                    continue
                _, name, kind, ln, h, pf, tu, vu, axs, doc = line.split("\t")
                self.D[(f, name)] = dict(
                    kind=kind, line=int(ln), hash=h, prop=(pf == "P"), T=self._refs(f, tu), V=self._refs(f, vu),
                    axioms=None if axs == "-" else axs.split(), doc=doc)
            # 構造体の欄 (射影): 親が帰納型で構成子 mk を持ち、宣言の行が「欄の名前 … :」で始まるもの。
            # 命題の欄の射影は Lean の種別では theorem になるが、証明のある定理ではないので分けて数える。
            for (g, name), rec in list(self.D.items())[first:]:
                parent, _, tail = name.rpartition(".")
                if (rec["line"] > 0 and rec["kind"] in ("theorem", "def") and parent
                        and self.D.get((g, parent), {}).get("kind") == "inductive" and (g, parent + ".mk") in self.D
                        and re.match(re.escape(tail) + r"\s*[:({\[]", src[rec["line"] - 1].strip())):
                    rec["kind"] = "field"
        # 宣言 (位置を持つ定数) と、ファイルごとの「名前の末尾 → 完全名」
        self.decls = sorted(k for k, r in self.D.items() if r["line"] > 0)
        self.phase_decls = [k for k in self.decls if k[0].startswith("phases/")]
        self.by_tail = {}
        for k in self.phase_decls:
            self.by_tail.setdefault(k[1].split(".")[-1], []).append(k)
        self.suffix = {}
        for f, name in self.decls:
            parts = name.split(".")
            for i in range(len(parts)):
                self.suffix.setdefault((f, ".".join(parts[i:])), []).append(name)
        # 語 (完全名か、その末尾) → 宣言の列 (拾い残しの検査で、Lean 欄の語と突き合わせる)
        self.by_word = {}
        for (f, s), names in sorted(self.suffix.items()):
            self.by_word.setdefault(s, []).extend((f, n) for n in names)
        # 畳んだ使用関係
        self.T = {k: self._closure(k, "T") for k in self.decls}
        self.V = {k: self._closure(k, "V") for k in self.decls}
        self.users = {}
        for a in self.decls:
            for b in self.T[a] | self.V[a]:
                self.users.setdefault(b, []).append(a)
        # 台帳の行 → 宣言 (Lean 欄の `略号/名前`)
        self.rows_of = {}
        for r in self.rows:
            for files, short in row_refs(r, self.ab):
                for f in files:
                    for name in self.suffix.get((f, short), []):
                        self.rows_of.setdefault((f, name), [])
                        if r["行ID"] not in self.rows_of[(f, name)]:
                            self.rows_of[(f, name)].append(r["行ID"])

    @staticmethod
    def _refs(f, cell):
        out = []
        for tok in cell.split():
            mod, name = tok.split(":", 1)
            out.append((f if mod == "." else file_of(mod), name))
        return out

    def _closure(self, key, which):
        """key の型 (T) または本体 (V) に現れる宣言。位置を持たない定数は中身に開く。"""
        out, seen, stack = set(), set(), list(self.D[key][which])
        while stack:
            k = stack.pop()
            if k in seen:
                continue
            seen.add(k)
            rec = self.D.get(k)
            if rec is None:
                die(f"dump に無い定数: {k} ({key} から)")
            if rec["line"] > 0:
                out.add(k)
            else:
                stack.extend(rec["T"])
                stack.extend(rec["V"])
        out.discard(key)
        return out

    # ---- 表示 ----
    def disp(self, key):
        """`略号/名前`。名前は、そのファイルの宣言の中で一意になるいちばん短い末尾。"""
        f, name = key
        parts = name.split(".")
        short = name
        for i in range(len(parts) - 1, -1, -1):
            s = ".".join(parts[i:])
            if self.suffix.get((f, s)) == [name]:
                short = s
                break
        if f.startswith("others/"):
            return f"`{f[:-5]}` の `{short}`"
        return f"`{short_of(f, self.ab)}/{short}`"

    def label(self, rid):
        num = self.by_id[rid]["番号"]
        return rid if num in ("—", "") else f"{rid} {num}"

    def with_rows(self, key):
        rs = self.rows_of.get(key, [])
        return self.disp(key) + (" [" + "、".join(self.label(r) for r in rs) + "]" if rs else "")

    def copies(self, key):
        f, name = key
        rec = self.D[key]
        same, diff = [], []
        for g in self.files:
            if g == f or (g, name) not in self.D or self.D[(g, name)]["line"] == 0:
                continue
            o = self.D[(g, name)]
            (same if (o["kind"], o["hash"]) == (rec["kind"], rec["hash"]) else diff).append((g, name))
        return same


KIND_JA = {"axiom": "公理", "def": "定義", "theorem": "定理", "field": "構造体の欄", "opaque": "opaque", "inductive": "帰納型",
           "ctor": "構成子", "rec": "再帰子", "quot": "quot"}
STD_AX = ["propext", "Classical.choice", "Quot.sound"]


PROLOG = "prolog/keynes_axioms_v2.pl"
PROLOG_LINES = ["cites(th14_27, th14_24,", "cites(th14_27, th13_5,", "cites(th14_45, ax_ii,", "cites(th14_45, th13_12,"]
PROLOG_CITE = re.compile(r"^cites\((\w+),\s*(\w+),", re.M)
# 頁の (13)・(16) の導きの語句 (行 ID, 照合語に含まれる語句)。道具が台帳の照合語と突き合わせる。
PAGE_13 = [("ch13-088", "by (iii.), (12), and X."), ("ch13-089", "by (ii.)"), ("ch13-091", "by (iii.), (12), and VI.")]
PAGE_16 = [("ch13-115", "by (1)"), ("ch13-116", "by (15)"), ("ch13-117", "by (1.3)"), ("ch13-118", "by (12) and (iii.).")]


# 修正 r1 で頁画像を 1 頁ずつ読み直した範囲と結果 (初めの folio, 終わりの folio, 結果)。
NONE_R1 = "21 個の番号の引用なし"
PAGES_R1 = [
    (115, 116, NONE_R1),
    (117, 117, NONE_R1 + "。“(i.)”“(ii.)”“(iii.)” は group の定義の条件の番号 (公理の番号ではない)"),
    (118, 119, NONE_R1),
    (120, 120, "定義の一覧 (II.・III.・VI.〜XII.)。番号つきの再掲で、引用ではない。XI.・XII. は Independence・Irrelevance (1 節)"),
    (121, 124, NONE_R1),
    (125, 125, NONE_R1 + "。“(i.)”“(ii.)”“(iii.)” は group の定義 (§ 6) の条件の番号"),
    (126, 126, NONE_R1 + "。“(i.)”“(ii.)”“(iii.)” は fundamental の定義 (§ 7) の条件の番号"),
    (127, 133, NONE_R1 + " (folio 129 の “§ 7 above”・“§ 13”、folio 131 の “§ 11” は節の参照)"),
    (164, 164, NONE_R1 + "。出る引用は “Definition XIII. of Chapter XII.” と “Theorem (33) of Chapter XIV.”"),
    (165, 170, NONE_R1 + " (folio 166 の脚注 “Chapter XXIV. § 3”、folio 167 の脚注 “See Chapter VIII.”、folio 170 の “§ 7” は章・節の参照)"),
    (171, 171, NONE_R1 + "。出る引用は “by (24.1).”"),
    (172, 174, NONE_R1),
    (175, 176, NONE_R1 + "。出る引用は “theorems (38) of Chapter XIV.” (folio 175)、“theorem (38)” (folio 176)"),
    (177, 177, NONE_R1),
    (178, 179, NONE_R1 + "。出る引用は “the formula (38·2)”、“§§ 7, 8 of Chapter XIV.” (folio 178)、“§ 6 above” (folio 179)"),
    (180, 185, NONE_R1),
    (195, 196, NONE_R1),
    (197, 198, NONE_R1 + "。“(i.)” (folio 197)・“(ii.)” (folio 198) は誤差の法則の問いの番号 (公理の番号ではない)"),
    (199, 199, NONE_R1),
    (200, 200, NONE_R1 + "。“(iii.)”“(iv.)” は誤差の法則の問いの番号"),
    (201, 202, NONE_R1),
    (203, 203, NONE_R1 + "。“(v.)”“(vi.)” は § 6 の一般式の番号 (公理 (v.)・(vi.) ではない)"),
    (204, 205, NONE_R1 + "。“(a)”〜“(e)”、“(1)”〜“(12)” は § 7 のまとめの番号"),
    (206, 214, NONE_R1),
]


def prolog_atom(it):
    """項目 → 引用データベースでの名前。第 XV 章の定義 XVII・XVIII は、データベースが `ax_xviii`・`ax_xix` の
    2 つしか持たず、印刷の番号との対応が名前から決まらないので None。"""
    key = it["key"]
    if it["kind"] == "論理式":
        return "th" + it["rows"][0][0][2:] + "_" + key.strip("()").replace(".", "_")
    if it["kind"] == "公理":
        return "ax_" + key[key.index("(") + 1:-1].rstrip(".").replace(". ", "")
    r = key.split()[1]
    return None if r in ("XVII", "XVIII") else "def_" + r.lower()
CARRIER = "記号"
LIMIT_CELL = 12  # 2 節の表の欄に名前を並べる上限。超えたら本数にまとめる (名前は 5 節)
LIMIT_LIST = 40  # 5 節に名前を並べる上限。超えたら本数とファイル別の内訳にまとめる (全件は一覧のファイル)
RULE_ORDER = ["名前", "docstring", "判定欄", "台帳の記録", "同名", MODEL_LABEL]
EXCLUDED_KINDS = ["モデルの上の検算", "別の番号"]

CLASSES = ["両方で孤立", "印刷では孤立、Lean では使われる", "印刷では孤立、Lean では導かれる", "証明の対象でない", "その他"]


def cat(w, key):
    """宣言の種類。公理のうち、型が命題でないもの (命題の型・結合子・確率の関数など) は「記号」。"""
    rec = w.D[key]
    if rec["kind"] == "axiom":
        return "公理" if rec["prop"] else CARRIER
    return KIND_JA[rec["kind"]]


def model_candidates(w, it, strict=False):
    """規則「モデルの検算」で拾う宣言 (phases/ と others/ の全部から)。定理だけを拾う。
    strict のとき、名前がその形なのに定理でない宣言があれば止まる (人が見て決める)。"""
    mr = model_rules(it)
    out = []
    for k in w.decls:
        rec = w.D[k]
        by_name = bool(mr["name"].fullmatch(k[1].split(".")[-1]))
        if by_name and rec["kind"] != "theorem" and strict:
            die(f"{it['key']}: 名前は「{MODEL_LABEL}」の形だが定理でない: {k[0]} の {k[1]} ({KIND_JA[rec['kind']]})")
        if rec["kind"] == "theorem" and (by_name or mr["doc"].match(rec["doc"])):
            out.append(k)
    return out


def abbr_of(w, f):
    return f[:-5] if f.startswith("others/") else short_of(f, w.ab)


def files_of_abbrs(w, abbrs):
    out = []
    for a in abbrs.split(","):
        if a.startswith("others/"):
            out.append(a + ".lean")
        else:
            out.extend(w.ab.get(a) or die(f"略号が分からない: {a}"))
    return out


def note_candidates(w, sent, want):
    """台帳の表の外の記録の 1 文から、番号 want = (種類, 番号) を名指す文に出る宣言を拾う。
    宣言の名前と認めるのは、phases/ の宣言の末尾の名前で、(a) `略号/名前` の形、(b) 下線を含む、
    (c) バッククォートで 1 語だけ囲まれている、のどれか。名前が ・ , 、 / で並ぶときは 1 つの並びと見て、
    番号の並びと長さが同じなら同じ位置のものだけを拾う。番号が 1 つだけの名指しなら、文の中の名前を
    すべて拾う。番号が並びで、名前の並びと長さが合わないものは拾わない。"""
    ms = [nums for kind, nums in mentions(sent) if kind == want[0] and want[1] in nums]
    if not ms:
        return []
    toks = []
    for m in NAME_TOKEN.finditer(sent):
        abbr, name = m.group(1), m.group(2)
        if name not in w.by_tail:
            continue
        if abbr and all(t in w.ab for t in abbr.split(",")):
            files = {f for t in abbr.split(",") for f in w.ab[t]}
            keys = [k for k in w.by_tail[name] if k[0] in files]
            start = m.start()
        else:
            start = m.start(2)
            ticked = sent[start - 1:start] == "`" and sent[m.end():m.end() + 1] == "`"
            if "_" not in name and not ticked:
                continue
            keys = list(w.by_tail[name])
        if keys:
            toks.append((start, m.end(), keys))
    runs = []
    for t in toks:
        if runs and re.sub(r"[`\s定]", "", sent[runs[-1][-1][1]:t[0]]) in LIST_SEP:
            runs[-1].append(t)
        else:
            runs.append([t])
    out = []
    for nums in ms:
        j, k = nums.index(want[1]), len(nums)
        for run in runs:
            if len(run) == k:
                out.extend(run[j][2])
            elif k == 1:
                for t in run:
                    out.extend(t[2])
    return out


def numbering(w):
    """台帳から数え直した、定義・公理・論理式の番号の並び。"""
    defs, axs, forms = [], [], {}
    rng = {"ch13": (1, 23), "ch14": (24, 49), "ch15": (50, 55), "ch17": (56, 58)}
    for r in w.rows:
        ch, num = r["章"], r["番号"]
        if ch in ("ch12", "ch14", "ch15") and re.fullmatch(r"[IVX]+\.", num) and num not in defs:
            defs.append(num)
        if ch in ("ch12", "ch15") and re.fullmatch(r"\((?:i|ii|iii|iv\. [abc]|v|vi|vii)\.?\)", num) and num not in axs:
            axs.append(num)
        m = re.match(r"\((\d+)(?:[.·](\d+))?\)", num)
        if m and ch in rng and rng[ch][0] <= int(m.group(1)) <= rng[ch][1]:
            n = "(" + m.group(1) + ("." + m.group(2) if m.group(2) else "") + ")"
            forms.setdefault(ch, [])
            if n not in forms[ch]:
                forms[ch].append(n)
    return defs, axs, forms


class Item:
    """1 個ぶんの集計。"""

    def __init__(self, w, it):
        self.w, self.it, self.key = w, it, it["key"]
        self.rows = item_rows(it, w.rows)
        self.p = PRINT[self.key]
        # 台帳が指す宣言 (出てきた順)
        self.pointed = []
        for r in self.rows:
            for files, short in row_refs(r, w.ab):
                for f in files:
                    names = w.suffix.get((f, short), [])
                    if not names:
                        die(f"{r['行ID']} の Lean 欄の {short} が {f} の dump に無い")
                    for name in names:
                        if (f, name) not in self.pointed:
                            self.pointed.append((f, name))
        self.collect()
        # 族: 完全名・種別・型のハッシュ値が同じ宣言をまとめる
        self.fams = []
        for key in self.pointed + self.extra:
            rec = w.D[key]
            sig = (key[1], rec["kind"], rec["hash"])
            fam = next((x for x in self.fams if x["sig"] == sig), None)
            if fam is None:
                fam = dict(sig=sig, pointed=[], named=[], copies=w.copies(key))
                self.fams.append(fam)
            fam["pointed" if key in self.pointed else "named"].append(key)
        for fam in self.fams:
            fam["members"] = fam["pointed"] + fam["named"]
            fam["copies"] = [k for k in fam["copies"] if k not in fam["members"]]
            fam["all"] = fam["members"] + fam["copies"]
        self.own = {k for fam in self.fams for k in fam["all"]}
        # モデルの上の検算の定理は、言明にも証明にも `#print axioms` にも、項目の宣言が出ないこと
        own_names = {(k[0], k[1]) for k in self.own}
        for k in sorted(self.model):
            direct = (w.T[k] | w.V[k]) & self.own
            if direct:
                die(f"{self.key}: 「{MODEL_LABEL}」で拾った {abbr_of(w, k[0])}/{k[1]} が項目の宣言を直接使っている: {sorted(direct)}")
            if w.D[k]["axioms"] is None:
                die(f"{self.key}: {abbr_of(w, k[0])}/{k[1]} の `#print axioms` が dump に無い (dump を打ち直す)")
            hit = [a for a in w.D[k]["axioms"] if (k[0], a) in own_names]
            if hit:
                die(f"{self.key}: 「{MODEL_LABEL}」で拾った {abbr_of(w, k[0])}/{k[1]} の `#print axioms` に項目の宣言がある: {hit}")
        # 使うもの: 項目の外 (ext) と、同じ項目の宣言どうし (int)
        self.ext, self.int = {}, {}
        for k in sorted(self.own):
            for u in w.users.get(k, []):
                how = "証明" if k in w.V[u] else "言明"
                d = self.int if u in self.own else self.ext
                d.setdefault(u, {}).setdefault(k, how)
        self.ext_thm = sorted(u for u in self.ext if w.D[u]["kind"] == "theorem")
        self.ext_other = sorted(u for u in self.ext if w.D[u]["kind"] != "theorem")
        # 判定の材料
        self.print_isolated = not self.p["lead"] and not self.p["cited"]
        formula_rows = [r for r in self.rows if r["式/記法"] == "式"]
        self.naming = bool(formula_rows) and all(r["LEAN"].startswith("定") for r in formula_rows)
        self.lean_used = bool(self.ext_thm)
        self.theorems = [k for k in self.pointed + self.extra if w.D[k]["kind"] == "theorem"]
        self.lean_derived = bool(self.theorems)
        if not self.print_isolated:
            self.cls = "その他"
        elif self.naming:
            self.cls = "証明の対象でない"
        elif self.lean_used:
            self.cls = "印刷では孤立、Lean では使われる"
        elif self.lean_derived:
            self.cls = "印刷では孤立、Lean では導かれる"
        else:
            self.cls = "両方で孤立"

    # ---- 宣言を拾う ----
    def collect(self):
        """規則 (名前・docstring・判定欄・台帳の記録・同名) で宣言を拾い、ITEMS の extra・exclude と
        過不足なく合うことを確かめる。self.extra (項目に入れるもの)、self.excluded (除くものと理由)、
        self.how (宣言ごとの拾い方) を作る。"""
        w, it = self.w, self.it
        cand = {}

        def add(k, label):
            cand.setdefault(k, [])
            if label not in cand[k]:
                cand[k].append(label)

        rules = None if it["kind"] == "論理式" else rules_of(it["kind"], self.key)
        name_re = formula_name(it) if rules is None else rules["name"]
        for k in w.phase_decls:
            if name_re.fullmatch(k[1].split(".")[-1]):
                add(k, "名前")
        if rules:
            for k in w.decls:
                if rules["doc"].match(w.D[k]["doc"]):
                    add(k, "docstring")
            for ch in sorted({ch for ch, _ in it["rows"]}):
                for sent in ledger_notes(ch):
                    for k in note_candidates(w, sent, rules["mention"]):
                        add(k, "台帳の記録")
        for r in self.rows:
            row_files = sorted({f for files, _ in row_refs(r, w.ab) for f in files})
            for m in KEYWORD_NAME.finditer(r["LEAN"]):
                fs = row_files
                if m.group(1) and all(t in w.ab for t in m.group(1).split(",")):
                    fs = [f for t in m.group(1).split(",") for f in w.ab[t]]
                for f in fs:
                    for name in w.suffix.get((f, m.group(2)), []):
                        add((f, name), "判定欄")
        self.model = set(model_candidates(w, it, strict=True))
        for k in sorted(self.model):
            add(k, MODEL_LABEL)
        base = set(self.pointed)
        copies = {c for k in self.pointed for c in w.copies(k)}
        entries = [(a, n, None) for a, n in it.get("extra", [])] + list(it.get("exclude", []))

        def resolve():
            """表の (略号の並び, 末尾の名前) を、規則で拾った宣言のうちそのファイル・その名前のものに当てる。"""
            extra, excl = {}, {}
            for abbrs, short, why in entries:
                files = set(files_of_abbrs(w, abbrs))
                for k in cand:
                    if k[0] in files and k[1].split(".")[-1] == short and k not in base and k not in copies:
                        (extra if why is None else excl)[k] = why
            return extra, excl

        while True:  # 同名: 項目の宣言と、末尾の名前・種類が同じ phases/ の別の宣言
            extra, excl = resolve()
            acc = base | copies | set(extra)
            seen = {}
            for k in acc:
                seen.setdefault((k[1].split(".")[-1], cat(w, k)), set()).add(k)
            new = [k for (t, c), src in sorted(seen.items()) for k in w.by_tail.get(t, [])
                   if cat(w, k) == c and k not in base and k not in copies and src - {k}
                   and "同名" not in cand.get(k, [])]
            if not new:
                break
            for k in new:
                add(k, "同名")
        if set(extra) & set(excl):
            die(f"{self.key}: extra と exclude の両方にある宣言: {sorted(set(extra) & set(excl))}")
        for abbrs, short, why in entries:
            for f in files_of_abbrs(w, abbrs):
                if not any(k[0] == f and k[1].split(".")[-1] == short for k in list(extra) + list(excl)):
                    die(f"{self.key}: 表の ({abbrs}, {short}) は {f} で、規則が拾った宣言に当たらない (表から外す)")
        found = set(cand) - base - copies
        listed = set(extra) | set(excl)
        if found != listed:
            msg = [f"{self.key}: 規則で拾った宣言と ITEMS の extra + exclude が合わない"]
            groups = {}
            for k in sorted(found - listed):
                groups.setdefault(k[1].split(".")[-1], []).append(k)
            for tail, ks in sorted(groups.items()):
                abbrs = ",".join(dict.fromkeys(abbr_of(w, k[0]) for k in ks))
                msg.append(f"  表に無い: ({abbrs!r}, {tail!r}),")
                for k in ks:
                    msg.append(f"      {abbr_of(w, k[0])}: {k[1]}  {cat(w, k)}  拾い方 {'・'.join(cand[k])}  "
                               f"docstring: {w.D[k]['doc'][:70]}")
            die("\n".join(msg))
        # モデルの上の検算は、どの項目でも除く側に書いてあること (入れる側・台帳・写しにあれば止まる)
        for k in sorted(self.model):
            if k in base or k in copies:
                die(f"{self.key}: 台帳が指す宣言 (か、その写し) が「{MODEL_LABEL}」の規則に当たる: {abbr_of(w, k[0])}/{k[1]}")
            if k in extra:
                die(f"{self.key}: 「{MODEL_LABEL}」の規則で拾った宣言が extra にある (exclude に移す): {abbr_of(w, k[0])}/{k[1]}")
        self.extra = sorted(extra)
        self.excluded = sorted(excl.items())
        self.how = cand
        self.copies_of_pointed = copies

    def excluded_kind(self, key):
        """除いた宣言の区分。規則「モデルの検算」で拾ったものは「モデルの上の検算」、ほかは「別の番号」。"""
        return EXCLUDED_KINDS[0] if key in self.model else EXCLUDED_KINDS[1]

    # ---- 印刷 ----
    def scan(self):
        """第 II 部の台帳の照合語に、この番号の字面が出る行。区分つき。分類できない行があれば止まる。"""
        own = {r["行ID"] for r in self.rows}
        cited = dict(self.p["cited"])
        other = dict(self.p["other"])
        out = []
        for r in self.w.rows:
            if r["章"] not in PART_II or not re.search(self.p["scan"], r["照合語"]):
                continue
            rid = r["行ID"]
            if rid in own:
                out.append((rid, "自分の行"))
            elif rid in cited:
                out.append((rid, "引用"))
            elif rid in other:
                out.append((rid, other[rid]))
            else:
                die(f"{self.key}: 台帳 {rid} の照合語「{r['照合語']}」に番号の字面があるが、PRINT に区分が無い")
        for rid, words in self.p["cited"] + self.p["restated"]:
            if words not in self.w.by_id[rid]["照合語"]:
                die(f"{self.key}: PRINT の語句「{words}」が台帳 {rid} の照合語に無い")
        for rid in list(cited) + list(other):
            if rid not in {x for x, _ in out}:
                die(f"{self.key}: PRINT の行 {rid} が照合語の走査に当たらない")
        return out

    def lead_cell(self):
        if self.p["lead"] is None:
            return "導きなし (" + self.it["kind"] + ")"
        if not self.p["lead"]:
            return "番号なし"
        return "、".join(f"{words} ({self.w.label(rid)})" for rid, words in self.p["lead"])

    def cited_cell(self):
        if not self.p["cited"]:
            return "引かれない"
        return "引かれる: " + "、".join(
            f"“{words}” ({self.w.label(rid)}、folio {self.w.by_id[rid]['folio']})" for rid, words in self.p["cited"])

    # ---- Lean ----
    def axioms_of(self, key):
        """(公理の列, 記号の列, 標準の公理の列)。名前は末尾だけ。"""
        w, f = self.w, key[0]
        ax, sym, std = [], [], []
        for a in w.D[key]["axioms"] or []:
            if a in STD_AX:
                std.append(a)
                continue
            k = (f, a) if (f, a) in w.D else next((x for x in w.decls if x[1] == a), None)
            if k is None:
                die(f"公理 {a} の宣言が dump に無い ({key})")
            (ax if w.D[k]["prop"] else sym).append(a.split(".")[-1])
        return ax, sym, std

    def depends_cell(self):
        w = self.w
        parts = []
        thms = [k for k in self.pointed if w.D[k]["kind"] == "theorem"]
        if thms:
            ax = sorted({a for k in thms for a in self.axioms_of(k)[0]})
            used = sorted({d for k in thms for d in w.V[k]
                           if d not in self.own and w.D[d]["kind"] == "theorem" and w.rows_of.get(d)})
            s = f"定理 {len(thms)} 本。Keynes の側の公理: " + ("、".join(f"`{a}`" for a in ax) if ax else "なし (記号と Lean の標準の公理だけ)")
            if used:
                s += "。証明が直接使う、ほかの行の定理: " + "、".join(w.with_rows(d) for d in used[:LIMIT_CELL])
                if len(used) > LIMIT_CELL:
                    s += f" ほか {len(used) - LIMIT_CELL} 本"
            parts.append(s)
        for fam in self.fams:
            if not fam["pointed"]:
                continue
            k0 = fam["pointed"][0]
            c = cat(w, k0)
            if c in ("公理", CARRIER):
                parts.append(f"{c} `{k0[1].split('.')[-1]}` として置く ({len(fam['all'])} ファイル)。依存なし")
            elif c == "定義":
                body = sorted(w.V[k0])
                parts.append(f"定義 {w.disp(k0)} (本体に現れる宣言: " + "、".join(w.disp(d) for d in body) + ")")
        if self.extra:
            parts.append("台帳の行が挙げない宣言 (拾い方は 5 節): " + "、".join(
                f"{c} `{t}` ({len(ks)} ファイル)" for (c, t), ks in sorted(self.extra_groups().items())))
        return "<br>".join(parts) if parts else "無し"

    def extra_groups(self):
        """台帳の行が挙げない項目の宣言を (種類, 末尾の名前) でまとめたもの。"""
        groups = {}
        for k in self.extra:
            groups.setdefault((cat(self.w, k), k[1].split(".")[-1]), []).append(k)
        return groups

    def users_cell(self):
        w = self.w
        if not self.ext:
            s = "使う定理なし"
            if self.int:
                s += f" (同じ項目の宣言どうしの使用が {len(self.int)} 本あるだけ)"
            return s
        n_proof = sum(1 for u in self.ext_thm if "証明" in self.ext[u].values())
        rows = sorted({r for u in self.ext_thm for r in w.rows_of.get(u, [])})
        if len(self.ext_thm) <= LIMIT_CELL:
            s = f"定理 {len(self.ext_thm)} 本: " + "、".join(w.with_rows(u) for u in self.ext_thm)
        else:
            files = sorted({u[0] for u in self.ext_thm})
            s = (f"定理 {len(self.ext_thm)} 本 ({len(files)} ファイル; 証明で {n_proof}、言明だけで "
                 f"{len(self.ext_thm) - n_proof})。うち台帳に行のある定理が挙がる行は {len(rows)} 行。名前は 5 節と一覧のファイル")
        if self.ext_other:
            s += f"<br>定理でない宣言 (定義・公理の文) {len(self.ext_other)} 本"
        return s

    def class_cell(self):
        s = "**" + self.cls + "**"
        if self.cls == "その他":
            bits = []
            if self.lean_used:
                bits.append("使われる")
            if self.lean_derived:
                bits.append("導かれる")
            s += ": 印刷でほかの箇所から引かれている。Lean では" + ("、".join(bits) if bits else "導かれず使われない")
        elif self.cls == "印刷では孤立、Lean では使われる" and self.lean_derived:
            s += " (Lean では導かれてもいる)"
        elif self.cls == "証明の対象でない":
            s += " (台帳の判定が 定 = 名付けだけの定義)"
        return s


# ---------------------------------------------------------------------------------------------
# 台帳の Lean 欄の拾い残しの検査 (修正 r3)。
#   21 個の行と、PRINT が挙げる引用の行の Lean 欄から、拾った名前と略号を除いたあとに、宣言名
#   (phases/・others/ の宣言の完全名か、その末尾) と一致する語が残っていないことを確かめる。
#   括弧の外: 規則「台帳」が拾った名前を除いて、1 語でも残れば止まる (読み方が拾い残している)。
#   括弧の中: 規則「台帳」「判定欄」が拾った名前を除いて残る語は、下の表 PAREN_WORDS (行 ID → 語と理由)
#             と過不足なく合わなければ止まる。括弧の中は説明で、式の文字・記号の名前・比べる相手の名前が
#             出る。人が読んで、その行が挙げる宣言でないことを確かめたものだけを表に書く。
# ---------------------------------------------------------------------------------------------
NAME_START = "A-Za-zΑ-Ωα-ω_"
NAME_REST = "A-Za-z0-9_.'′!?Α-Ωα-ω₀-₉ₐ-ₜᵢ-ᵪ"  # 下付きの数字・文字は Lean の名前の続きの字 (cᵣ は c と別の語)
WORD = re.compile("(?<![" + NAME_REST + "])[" + NAME_START + "][" + NAME_REST + "]*")
W_LETTER = "式の文字 (同じ字を名前にもつ宣言が別にあるだけで、その宣言を指していない)"
W_PREMISE = "行の定理の前提の名前 (同じ字を名前にもつ宣言が別にあるだけ)"
W_NUMBER = "定義の番号のローマ数字 (同じ字を名前にもつ宣言が別にあるだけ)"
W_SYMBOL = "説明の式に出る、記号・定義の名前 (行の定理の言明をどう書いたかの説明で、その行が挙げる宣言ではない)"
W_COUNTER = "反例のモデルの説明に出る、法則の組の構造体・その欄・比べる公理の名前 (その行が挙げる宣言ではない)"
W_COMPARE = "比べる相手として出る定理 (同じ項目のほかの行が挙げていて、項目の宣言には入っている)"
PAREN_WORDS = {
    "ch15-056": [("PrI", W_SYMBOL)],
    "ch15-057": [("th_15_55_worked", W_COMPARE)],
    "ch15-067": [("c", W_LETTER), ("a", W_LETTER), ("b", W_LETTER)],
    "ch15-068": [("a", W_LETTER), ("b", W_LETTER), ("c", W_LETTER)],
    "ch17-030": [("PrLaws", W_COUNTER), ("iii_true", W_COUNTER), ("ax_iii_op", W_COUNTER), ("def_XI", W_COUNTER)],
    "ch17-031": [("c", W_LETTER), ("p", W_LETTER), ("Pr", W_SYMBOL)],
    "ch17-032": [("c", W_LETTER), ("p", W_LETTER), ("Pr", W_SYMBOL)],
    "ch17-033": [("c", W_LETTER), ("p", W_LETTER), ("Pr", W_SYMBOL)],
    "ch17-037": [("PrLaws", W_COUNTER), ("iii_true", W_COUNTER), ("ax_iii_op", W_COUNTER), ("def_XI", W_COUNTER)],
    "ch17-072": [("s", W_LETTER)],
    "ch17-098": [("a", W_LETTER), ("p", W_LETTER)],
    "ch12-061": [("sgn", W_SYMBOL)],
    "ch12-064": [("sgn", W_SYMBOL)],
    "ch14-158": [("a", W_LETTER)],
    "ch12-005": [("I", W_NUMBER), ("a", W_LETTER), ("P", W_LETTER)],
    "ch12-007": [("P", W_LETTER), ("PrI", W_SYMBOL), ("a", W_LETTER)],
    "ch10-009": [("a", W_LETTER), ("PrI", W_SYMBOL)],
    "ch12-008": [("PrI", W_SYMBOL), ("a", W_LETTER), ("P", W_LETTER), ("Pr", W_SYMBOL)],
    "ch13-045": [("P", W_LETTER), ("PrI", W_SYMBOL)],
    "ch12-011": [("a", W_LETTER)],
    "ch10-011": [("a", W_LETTER)],
    "ch12-029": [("Q", W_LETTER)],
    "ch15-001": [("a", W_LETTER), ("P", W_LETTER)],
    "ch15-002": [("H", W_PREMISE), ("a", W_LETTER)],
}


def blank_abbrs(text, ab):
    """`略号/名前` の略号の部分 (ファイルを 1 つに決めない `全 phase/` も) を空白に替える。略号は名前ではない。"""
    out = list(text)
    for m in CLR.REF.finditer(text):
        if m.group(1) == "全 phase" or all(t in ab for t in m.group(1).split(",")):
            for i in range(m.start(1), m.end(1) + 1):
                out[i] = " "
    return "".join(out)


def cell_words(w, text, picked):
    """text の語 (英字・ギリシャ文字・下線で始まる並び) のうち、picked に無く、宣言名と一致するもの (出てきた順)。"""
    out = []
    for m in WORD.finditer(blank_abbrs(text, w.ab)):
        t = m.group(0).rstrip(".")
        if t and t not in picked and t in w.by_word and t not in out:
            out.append(t)
    return out


def row_leftover(w, row, tail=None):
    """1 行の Lean 欄の拾い残し (括弧の外に残る語, 括弧の中にだけ残る語)。tail は refs_in と同じ。"""
    cell = row["LEAN"]
    outside = CLR.strip_parens(cell)
    picked = {n for _, n in refs_in(outside, w.ab, tail)}
    out = cell_words(w, outside, picked)
    keyword = {m.group(2) for m in KEYWORD_NAME.finditer(cell)}
    inside = [t for t in cell_words(w, cell, picked | keyword) if t not in out]
    return out, inside


def word_decl(w, t):
    """語 t と名前が一致する宣言の例 (1 本) と本数。"""
    ks = w.by_word[t]
    return f"{abbr_of(w, ks[0][0])}/{ks[0][1]}", len(ks)


def check_leftover(w, items):
    """21 個の行と引用の行の Lean 欄に拾い残しが無いことを確かめ (あれば止まる)、文書に書く材料を返す:
    target  検査した行 [(項目の番号, 行, 項目の行か)]
    paren   括弧の中の語 [(項目の番号, 行 ID, [(語, 一致する宣言の例, 本数, 理由) …])]
    others  ほかの行 (全章) で括弧の外に残る語 [(行 ID, [全 phase の形で挙がる語], [そのほかの語])]
    reading 「と」を足した読み方で、拾う名前が関門 [4] の道具の読み方と変わる行 [(行 ID, [増えた名前])]"""
    target, seen = [], set()
    for x in items:
        for own, r in [(True, r) for r in x.rows] + [(False, w.by_id[rid]) for rid, _ in x.p["cited"]]:
            if r["行ID"] not in seen:
                seen.add(r["行ID"])
                target.append((x.key, r, own))
    bad, paren = [], []
    for key, r, _ in target:
        rid = r["行ID"]
        out, inside = row_leftover(w, r)
        for t in out:
            d, n = word_decl(w, t)
            bad.append(f"  {rid} ({key}): 括弧の外に `{t}` が残る (同じ名前の宣言: {d}" + (f" ほか {n - 1} 本" if n > 1 else "")
                       + f")  欄: {r['LEAN'][:120]}")
        reg = PAREN_WORDS.get(rid, [])
        if sorted(inside) != sorted(t for t, _ in reg):
            bad.append(f"  {rid} ({key}): 括弧の中の語が表 PAREN_WORDS と合わない。欄にある語: "
                       + "、".join(f"{t} ({word_decl(w, t)[0]})" for t in inside) + "  表: " + "、".join(t for t, _ in reg)
                       + f"\n      欄: {r['LEAN'][:200]}\n      貼る形: {rid!r}: [" + ", ".join(f'("{t}", W_…)' for t in inside) + "],")
        elif reg:
            paren.append((key, rid, [(t, *word_decl(w, t), why) for t, why in reg]))
    for rid in PAREN_WORDS:
        if rid not in seen:
            bad.append(f"  表 PAREN_WORDS の {rid} は、21 個の行でも引用の行でもない (表から外す)")
    if bad:
        die("台帳の Lean 欄に拾い残しがある (拾った名前を除いたあとに、宣言名と一致する語が残る)\n" + "\n".join(bad))
    others, reading = [], []
    gate_abbrs = set(w.ab) | {"全 phase"}
    for r in w.rows:
        outside = CLR.strip_parens(r["LEAN"])
        new = [n for _, n in refs_in(outside, w.ab)]
        old = [n for _, n in refs_in(outside, w.ab, CLR.TAIL)]
        if new != old:
            reading.append((r["行ID"], [n for n in new if n not in old]))
        if r["行ID"] in seen:
            continue
        out, _ = row_leftover(w, r)
        if out:
            gate = set(CLR.names_in(outside, gate_abbrs))
            others.append((r["行ID"], [t for t in out if t in gate], [t for t in out if t not in gate]))
    return dict(target=target, paren=paren, others=others, reading=reading)


def leftover_section(w, left):
    """5 節の「台帳の Lean 欄の拾い残しの検査」。"""
    L = []
    A = L.append
    n_own = sum(1 for _, _, own in left["target"] if own)
    n_pairs = sum(len(ws) for _, _, ws in left["paren"])
    A("### 台帳の Lean 欄の拾い残しの検査")
    A("")
    A("規則「台帳」の読み方: 項目の行の Lean 欄から括弧書きを除き、`略号/名前` の名前を拾う。続く 2 本目以降は、"
      "「・」「,」「;」「、」「と」で並べた名前 (`10a/th_a, th_b`、`7h/th_a と th_b` の `th_b`) を、直前の略号のファイルの宣言として拾う。"
      "2 本目以降の名前は、直後が区切りか欄末のものだけを拾う (名前の直後に散文が続くものは拾わない)。"
      "「と」のほかは関門 [4] の道具 `tools/check_ledger_refs.py` の読み方と同じで、「と」はこの道具の側で足した (関門の道具は変えていない)。"
      f"全章の台帳 {len(w.rows)} 行のうち、「と」を足したことで拾う名前が変わる行は {len(left['reading'])} 行"
      + (" (" + "、".join(f"{rid}: " + "・".join(f"`{n}`" for n in ns) for rid, ns in left["reading"]) + ")" if left["reading"] else "") + "。")
    A("")
    A(f"検査: 21 個の行 ({n_own} 行) と、印刷でその番号を引く行 ({len(left['target']) - n_own} 行) の Lean 欄から、拾った名前と略号を除いたあとに、"
      f"宣言名 (`phases/`・`others/` の宣言 {len(w.decls)} 本の完全名か、その末尾) と一致する語が残っていないかを確かめる。"
      "括弧の外に 1 語でも残れば、道具は行 ID と語を出して止まる。"
      "括弧の中 (説明) に残る語は、人が読んで、その行が挙げる宣言でないことを確かめたものを道具の表 `PAREN_WORDS` に理由つきで書いてあり、"
      "欄にある語と表とが過不足なく合わなければ止まる。")
    A("")
    A(f"- 結果: 検査した {len(left['target'])} 行で、括弧の外に残る語は 0。括弧の中の語は {len(left['paren'])} 行に {n_pairs} 件 (下の表)。")
    A("")
    A("| 項目 | 行 | 括弧の中の語 (名前が一致する宣言の例) | その行が挙げる宣言でない理由 |")
    A("|---|---|---|---|")
    for key, rid, ws in left["paren"]:
        by_why = {}
        for t, d, n, why in ws:
            by_why.setdefault(why, []).append(f"`{t}` ({d}" + (f" ほか {n - 1} 本" if n > 1 else "") + ")")
        for why, cells in by_why.items():
            A(f"| {key} | {rid} | " + "、".join(cells) + f" | {why} |")
    A("")
    n_rest = len(w.rows) - len(left["target"])
    allp, rest = {}, []
    for rid, a, b in left["others"]:
        for t in a:
            allp.setdefault(t, []).append(rid)
        if b:
            rest.append(rid + " " + "・".join(f"`{t}`" for t in b))
    A(f"- ほかの行 (全章の台帳の残り {n_rest} 行) では、拾い残しがあっても道具は止まらない。同じ数え方で、括弧の外に宣言名と一致する語が残る行は {len(left['others'])} 行。"
      "これらの語にあたる宣言には、角括弧の行 ID にその行が出ない。")
    A("    - `全 phase/名前` の形で挙がる語 (ファイルを 1 つに決めない書き方なので、この道具は行に結び付けない): "
      + ("、".join(f"`{t}` ({'、'.join(rids)})" for t, rids in allp.items()) or "なし") + "。")
    A("    - そのほか: " + ("、".join(rest) or "なし") + "。この中には、式の文字や、`略号 等/` と書かれた略号が、宣言名と一致しただけのものを含む (仕分けはしていない)。")
    A("")
    return L


# ---------------------------------------------------------------------------------------------
# 項目の宣言である定理のうち、公理で置いた確率の関数の上で述べられていないものの区分 (修正 r3)。
#   機械で拾う: `#print axioms` に Keynes の側の公理も記号も出ない定理。そのうち、言明にも証明にも
#   リポジトリの宣言が現れないものは、機械で OFF_NONE とする。残りは、言明と証明を読んで下の表に書く
#   ((略号, 末尾の名前) → (区分, 何の上で述べられているか))。表と過不足なく合わなければ止まる。
# ---------------------------------------------------------------------------------------------
OFF_MODEL = "モデルの上の定理"
OFF_NUMBERS = "数の計算"
OFF_REALS = "実数の変数の上の定理"
OFF_NONE = "リポジトリの宣言を使わない定理"
OFF_ORDER = [OFF_MODEL, OFF_NUMBERS, OFF_REALS, OFF_NONE]
OFF_CARRIER = {
    ("15a", "th_17_56_2_eq_model"): (OFF_MODEL, "4 世界 (`Fin 4`) の数え上げの確率 `finPr` の値の等式"),
    ("15a", "th_17_56_2_strict_cm"): (
        OFF_MODEL, "「法則の組 `PrLaws` を満たすどの関数でも狭義の不等式が成り立つ」の否定。証明は `finPr` を例に渡す"),
    ("15a", "th_17_56_5_eq_model"): (OFF_MODEL, "4 世界 (`Fin 4`) の数え上げの確率 `finPr` の値の等式"),
    ("15a", "th_17_56_5_strict_cm"): (
        OFF_MODEL, "「法則の組 `PrLaws` を満たすどの関数でも狭義の不等式が成り立つ」の否定。証明は `finPr` を例に渡す"),
    ("10d", "th_17_57_l072_printed_fails"): (
        OFF_MODEL, "4 世界 (`Fin 4`) の数え上げの確率 `Erratum57.P` の値の等式と不等式"),
    ("7i", "printed_58_3_false"): (
        OFF_NUMBERS, "有理数 a = 1/2・p = 3/4 と、それから作る `q`・`G` の値の計算 (世界の集合も確率の関数も無い)"),
    ("4", "th_ax_xviii_absorbed"): (OFF_REALS, "任意の実数 P と自然数 n についての等式 (反復和の定義 `addTimes` を使う)"),
    ("10e", "addTimes_eq"): (OFF_REALS, "任意の実数 P と自然数 n についての等式 (反復和の定義 `addTimes` を使う)"),
    ("7g", "addTimes_eq"): (OFF_REALS, "任意の実数 P と自然数 n についての等式 (反復和の定義 `addTimes` を使う)"),
}


def off_carrier(w, items):
    """項目の宣言である定理のうち、`#print axioms` に Keynes の側の公理も記号も出ないもの
    [(項目, 宣言, 区分, 説明, 言明・証明に現れる定理でない宣言の列)]。表 OFF_CARRIER と合わなければ止まる。"""
    out, hit, bad = [], set(), []
    for x in items:
        for k in x.pointed + x.extra:
            if w.D[k]["kind"] != "theorem":
                continue
            if w.D[k]["axioms"] is None:
                die(f"{x.key}: {abbr_of(w, k[0])}/{k[1]} の `#print axioms` が dump に無い (dump を打ち直す)")
            ax, sym, _ = x.axioms_of(k)
            if ax or sym:
                continue
            used = sorted(w.T[k] | w.V[k])
            objs = [d for d in used if w.D[d]["kind"] != "theorem"]
            reg = (abbr_of(w, k[0]), k[1].split(".")[-1])
            if not used:
                if reg in OFF_CARRIER:
                    bad.append(f"  表 OFF_CARRIER の {reg} は、言明にも証明にもリポジトリの宣言が現れない (表から外す)")
                out.append((x, k, OFF_NONE, "言明にも証明にもリポジトリの宣言が現れない (Mathlib の実数の算術だけで証明されている)", objs))
            elif reg not in OFF_CARRIER:
                bad.append(f"  表 OFF_CARRIER に無い: {reg!r}: (OFF_…, \"…\"),   {x.key}  言明・証明に現れる宣言: "
                           + "、".join(d[1] for d in used) + f"  docstring: {w.D[k]['doc'][:70]}")
            else:
                hit.add(reg)
                out.append((x, k, *OFF_CARRIER[reg], objs))
    for reg in OFF_CARRIER:
        if reg not in hit:
            bad.append(f"  表 OFF_CARRIER の {reg} に当たる定理が無い (項目の宣言でないか、`#print axioms` に公理か記号が出る。表から外す)")
    if bad:
        die("公理も記号も `#print axioms` に出ない定理と、表 OFF_CARRIER が合わない\n" + "\n".join(bad))
    return out


def off_carrier_lines(w, off):
    """5 節の「除いた宣言」の末尾に置く、off_carrier の結果の表。"""
    L = []
    A = L.append
    per = {c: [(x, k) for x, k, c2, _, _ in off if c2 == c] for c in OFF_ORDER}
    A("上の 4 行は名前の形 (`model`・`m_`) で拾ったもので、モデルの上で述べられていても名前がその形でない定理は出ない。名前の形によらない数え方を次に置く。")
    A("")
    A(f"項目の宣言である定理のうち、`#print axioms` に Keynes の側の公理も記号も出ないもの (機械で拾った全部): {len(off)} 本。"
      "公理で置いた確率の関数 (`Pr`・`PrI`) を使わずに述べられ、証明されている定理である。"
      f"このうち、言明にも証明にもリポジトリの宣言が現れないものは、機械で「{OFF_NONE}」とする。"
      "残りの区分は、言明と証明を読んで道具の表 `OFF_CARRIER` に書き入れたもので、機械で拾った定理と表とが過不足なく合わなければ道具は止まる。"
      "台帳がその項目の行の Lean 欄に挙げる定理は、どの区分でも規則「台帳」で項目の宣言に入れてある (除いていない)。")
    A("")
    A("| 項目 | 定理 | 拾い方 | 区分 | 何の上で述べられているか | 言明・証明に現れる、定理でない宣言 |")
    A("|---|---|---|---|---|---|")
    for c in OFF_ORDER:
        for x, k, c2, what, objs in off:
            if c2 != c:
                continue
            how = "台帳" if k in x.pointed else "・".join(l for l in RULE_ORDER if l in x.how.get(k, []))
            A(f"| {x.key} | {w.with_rows(k)} | {how} | {c} | {what} | " + ("、".join(w.disp(d) for d in objs) or "—") + " |")
    A("")
    A("- 区分ごとの本数: " + "、".join(f"{c} {len(per[c])} 本" for c in OFF_ORDER) + "。")
    for c in (OFF_MODEL, OFF_NUMBERS):
        if per[c]:
            kinds = sorted({x.it["kind"] for x, _ in per[c]})
            A(f"- {c} ({len(per[c])} 本): " + "、".join(f"{x.key} の {w.disp(k)}" for x, k in per[c])
              + "。項目の種類は" + "・".join(kinds) + "だけで、"
              + ("公理・定義の項目には無い (公理・定義の文の検算ではない)。" if kinds == ["論理式"] else "公理・定義の項目のものを含む。"))
    A("")
    return L


def users_block(w, item, fam):
    """族 fam を使う宣言の一覧 (文書の節用)。"""
    lines = []
    ext = {u: hows for u, hows in item.ext.items() if any(k in fam["all"] for k in hows)}
    inn = {u: hows for u, hows in item.int.items() if any(k in fam["all"] for k in hows)}
    if not ext and not inn:
        return ["    - これを使う宣言: なし"]

    def how_of(u, hows):
        return "証明で" if any(h == "証明" for k, h in hows.items() if k in fam["all"]) else "言明だけで"

    thm = sorted(u for u in ext if w.D[u]["kind"] == "theorem")
    oth = sorted(u for u in ext if w.D[u]["kind"] != "theorem")
    if thm:
        if len(thm) <= LIMIT_LIST:
            lines.append(f"    - これを使う定理 (項目の外): {len(thm)} 本")
            for u in thm:
                lines.append(f"        - {w.with_rows(u)} — {how_of(u, ext[u])}")
        else:
            n_proof = sum(1 for u in thm if how_of(u, ext[u]) == "証明で")
            rows = sorted({r for u in thm for r in w.rows_of.get(u, [])})
            with_row = sum(1 for u in thm if w.rows_of.get(u))
            lines.append(f"    - これを使う定理 (項目の外): {len(thm)} 本 (証明で {n_proof}、言明だけで {len(thm) - n_proof})。"
                         f"台帳に行のある定理は {with_row} 本、それらが挙がる行は {len(rows)} 行。ファイル別の本数:")
            per = {}
            for u in thm:
                per[u[0]] = per.get(u[0], 0) + 1
            lines.append("        - " + "、".join(
                (f"`{f[:-5]}`" if f.startswith("others/") else f"`{short_of(f, w.ab)}`") + f" {n}" for f, n in sorted(per.items())))
            lines.append("        - 名前と行 ID の全件は一覧のファイル (`_users.tsv`) にある")
    else:
        lines.append("    - これを使う定理 (項目の外): なし")
    if oth:
        if len(oth) <= LIMIT_LIST:
            lines.append(f"    - これを使う、定理でない宣言: {len(oth)} 本 — " + "、".join(
                f"{w.disp(u)} ({cat(w, u)})" for u in oth))
        else:
            per = {}
            for u in oth:
                per[cat(w, u)] = per.get(cat(w, u), 0) + 1
            lines.append(f"    - これを使う、定理でない宣言: {len(oth)} 本 (" + "、".join(f"{c} {n}" for c, n in sorted(per.items())) + ")")
    if inn:
        lines.append(f"    - 同じ項目の宣言どうしの使用: " + "、".join(
            f"{w.disp(u)} ({how_of(u, inn[u])})" for u in sorted(inn)))
    return lines


def decl_block(w, item, fam):
    """族 1 つぶんの記述 (B の 1・2・3)。"""
    lines = []
    k0 = fam["members"][0]
    c = cat(w, k0)

    def where(keys):
        return "、".join(f"{w.disp(k)} ({k[0]}:{w.D[k]['line']})" for k in keys)

    def how(keys):
        return "・".join(l for l in RULE_ORDER if any(l in item.how.get(k, []) for k in keys))

    rows = sorted({r for k in fam["members"] for r in w.rows_of.get(k, [])})
    if fam["pointed"]:
        lines.append(f"- **{c}** {where(fam['pointed'])} — 台帳が指す" + ("。挙げる行: " + "、".join(w.label(r) for r in rows) if rows else ""))
        if fam["named"]:
            lines.append(f"    - 同じ完全名・種別・型の宣言で、台帳のこの項目の行が挙げないもの (拾い方: {how(fam['named'])}): {where(fam['named'])}")
    else:
        lines.append(f"- **{c}** {where(fam['named'])} — 台帳のこの項目の行は挙げていない。拾い方: {how(fam['named'])}"
                     + ("。この宣言を挙げる台帳の行: " + "、".join(w.label(r) for r in rows) if rows else ""))
    if fam["copies"]:
        lines.append("    - 写し (完全名・種別・型のハッシュ値が同じ; 台帳のこの項目の行は挙げていない): " + "、".join(
            f"`{abbr_of(w, k[0])}`" for k in fam["copies"]))
    for k in fam["members"]:
        rec = w.D[k]
        if rec["kind"] == "theorem":
            ax, sym, std = item.axioms_of(k)
            lines.append(f"    - {w.disp(k)} の `#print axioms`: 公理 " + ("、".join(f"`{a}`" for a in ax) if ax else "なし")
                         + "; 記号 " + ("、".join(f"`{a}`" for a in sym) if sym else "なし")
                         + "; Lean の標準 " + ("、".join(f"`{a}`" for a in std) if std else "なし"))
            groups = {}
            for d in sorted(w.V[k]):
                groups.setdefault(cat(w, d), []).append(d)
            if groups:
                lines.append(f"    - {w.disp(k)} の証明に現れる宣言: " + "; ".join(
                    f"{g} " + "、".join(w.with_rows(d) for d in ds) for g, ds in sorted(groups.items())))
            else:
                lines.append(f"    - {w.disp(k)} の証明に現れる宣言: なし (リポジトリの宣言を使わない)")
        elif rec["kind"] == "def" and k == k0:
            lines.append(f"    - 定義の本体に現れる宣言: " + ("、".join(w.with_rows(d) for d in sorted(w.V[k])) or "なし"))
        elif k == k0:
            lines.append(f"    - 依存: なし ({c}として置かれる)。文に現れる宣言: " + ("、".join(w.disp(d) for d in sorted(w.T[k])) or "なし"))
    lines.extend(users_block(w, item, fam))
    return lines


def picked_table(w, items):
    """5 節の「宣言の拾い方」の表: 項目ごとに、拾って入れた宣言と除いた宣言。"""
    lines = ["| 項目 | 台帳が指す | 写し | 規則で拾って入れた宣言 (ファイル; 拾い方) | 規則で拾って除いた宣言 (ファイル; 拾い方): 理由 |",
             "|---|---|---|---|---|"]
    for x in items:
        def cell(keys):
            groups = {}
            for k in keys:
                groups.setdefault((cat(w, k), k[1].split(".")[-1]), []).append(k)
            return groups

        ins = "<br>".join(
            f"{c} `{t}` (" + "・".join(f"`{abbr_of(w, k[0])}`" for k in ks) + "; "
            + "・".join(l for l in RULE_ORDER if any(l in x.how[k] for k in ks)) + ")"
            for (c, t), ks in sorted(x.extra_groups().items())) or "—"
        why = dict(x.excluded)
        # 同じ理由で除いた宣言は 1 つにまとめ、理由は 1 度だけ書く
        by_reason = {}
        for (c, t), ks in sorted(cell(why).items()):
            for reason in sorted({why[k] for k in ks}):
                sub = [k for k in ks if why[k] == reason]
                by_reason.setdefault(reason, []).append(
                    f"{c} `{t}` (" + "・".join(f"`{abbr_of(w, k[0])}`" for k in sub) + "; "
                    + "・".join(l for l in RULE_ORDER if any(l in x.how[k] for k in sub)) + ")")
        outs = ["、".join(names) + ": " + reason for reason, names in by_reason.items()]
        lines.append(f"| {x.key} | {len(x.pointed)} 本 | {len(x.copies_of_pointed - set(x.pointed))} 本 | {ins} | "
                     + ("<br>".join(outs) or "—") + " |")
    return lines


def survey28(w, items):
    """定義 19・公理 9 の全部に「名前」「docstring」の規則を当てた結果 (人の仕分けの前の本数)。"""
    keys21 = {x.key for x in items}
    lines = ["| 番号 | 台帳の行 | 台帳が指す宣言 | 「名前」で拾う宣言 | 「docstring」で拾う宣言 | 「モデルの検算」で拾う定理 | 21 個に入るか |",
             "|---|---|---|---|---|---|---|"]

    def tails(keys):
        names = sorted({k[1].split(".")[-1] for k in keys})
        if not names:
            return "0 本"
        return (f"{len(keys)} 本 (" + "、".join(f"`{n}`" for n in names[:6])
                + (f" ほか {len(names) - 6} 種" if len(names) > 6 else "") + ")")

    groups = (("定義", ["Def. " + r for r in ROMAN], ("ch12", "ch14", "ch15")),
              ("公理", ["Ax. (" + t + ("" if " " in t else ".") + ")" for t in AX_TAGS], ("ch12", "ch15")))
    for kind, keys, chs in groups:
        for key in keys:
            num = key.split()[1] + "." if kind == "定義" else key[4:]
            rows = [r for r in w.rows if r["章"] in chs and r["番号"] == num]
            if not rows:
                die(f"{key}: 台帳に行が無い")
            pointed = {(f, n) for r in rows for files, short in row_refs(r, w.ab) for f in files
                       for n in w.suffix.get((f, short), [])}
            rules = rules_of(kind, key)
            byname = [k for k in w.phase_decls if rules["name"].fullmatch(k[1].split(".")[-1])]
            bydoc = [k for k in w.decls if rules["doc"].match(w.D[k]["doc"])]
            bymodel = model_candidates(w, dict(kind=kind, key=key))
            lines.append(f"| {key} | {len(rows)} | {len(pointed)} 本 | {tails(byname)} | {tails(bydoc)} | {tails(bymodel)} | "
                         + ("入る" if key in keys21 else "—") + " |")
    return lines


def tsv_lists(w, items):
    """全件の一覧 2 本 (項目の宣言、それを使う宣言)。"""
    decls = ["項目\t扱い\t拾い方\t種類\t略号\tファイル\t完全名\t行\t台帳の行\t除いた理由\t除いた区分"]
    users = ["項目\t使われる宣言の略号\t使われる宣言\t使う宣言の略号\t使う宣言のファイル\t使う宣言\t使う宣言の種類\t行\t使い方\t項目の内外\t使う宣言を挙げる台帳の行"]
    for x in items:
        for fam in x.fams:
            for k in fam["all"]:
                how = "台帳" if k in fam["pointed"] else "写し" if k in fam["copies"] else "+".join(
                    l for l in RULE_ORDER if l in x.how[k])
                decls.append("\t".join([x.key, "項目の宣言", how, cat(w, k), abbr_of(w, k[0]), k[0], k[1], str(w.D[k]["line"]),
                                        "、".join(w.rows_of.get(k, [])), "", ""]))
        for k, why in x.excluded:
            decls.append("\t".join([x.key, "除いた", "+".join(l for l in RULE_ORDER if l in x.how[k]), cat(w, k),
                                    abbr_of(w, k[0]), k[0], k[1], str(w.D[k]["line"]), "、".join(w.rows_of.get(k, [])), why,
                                    x.excluded_kind(k)]))
        for where, d in (("外", x.ext), ("内", x.int)):
            for u in sorted(d):
                for k in sorted(d[u]):
                    users.append("\t".join([x.key, abbr_of(w, k[0]), k[1], abbr_of(w, u[0]), u[0], u[1], cat(w, u),
                                            str(w.D[u]["line"]), d[u][k], where, "、".join(w.rows_of.get(u, []))]))
    excl = ["項目\t除いた区分\t拾い方\t種類\t略号\tファイル\t完全名\t行\t#print axioms の公理\t#print axioms の記号\tこれを使う宣言\t除いた理由"]
    for x in items:
        for k, why in x.excluded:
            if k in x.model:
                ax, sym, _ = x.axioms_of(k)
                ax_cell, sym_cell = "、".join(ax) or "なし", "、".join(sym) or "なし"
                use_cell = "、".join(abbr_of(w, u[0]) + "/" + u[1] for u in sorted(w.users.get(k, []))) or "なし"
            else:
                ax_cell = sym_cell = use_cell = "—"
            excl.append("\t".join([x.key, x.excluded_kind(k), "+".join(l for l in RULE_ORDER if l in x.how[k]), cat(w, k),
                                   abbr_of(w, k[0]), k[0], k[1], str(w.D[k]["line"]), ax_cell, sym_cell, use_cell, why]))
    return "\n".join(decls) + "\n", "\n".join(users) + "\n", "\n".join(excl) + "\n"


FIELD_SET_TAIL = r")[ \t]*:=[ \t]*(.+?)[ \t]*,?[ \t]*$"


def field_fillings(w, x):
    """構造体を組む宣言の中の、欄への書き入れ (字面が「<その番号の名前の形> := …」である行) を、
    右辺ごとにまとめたもの [(右辺, 右辺の区分, [(ファイル, 行) …])]。"""
    it = x.it
    n = (formula_name(it) if it["kind"] == "論理式" else rules_of(it["kind"], it["key"])["name"]).pattern
    rx = re.compile(r"^[ \t]+(?:" + n + FIELD_SET_TAIL, re.M)
    groups = {}
    for f in w.files:
        with open(f, encoding="utf-8") as fh:
            text = fh.read()
        for m in rx.finditer(text):
            rhs = m.group(1)
            keys = [(f, name) for name in w.suffix.get((f, rhs), [])]
            if keys and all(k in x.model for k in keys):
                what = "除いた検算の定理を渡す"
            elif keys and all(k in x.own for k in keys):
                what = "項目の宣言を渡す (囲む宣言は「使う宣言」に出る)"
            else:
                what = "項をじかに書く (名前の付いた宣言にならない)"
            groups.setdefault((rhs, what), []).append((f, text.count("\n", 0, m.start()) + 1))
    return [(rhs, what, locs) for (rhs, what), locs in sorted(groups.items())]


def is_model_named(key):
    return "model" in key[1].lower() or key[1].split(".")[-1].startswith("m_")


def excluded_section(w, items, base):
    """5 節の「除いた宣言 (基準と一覧)」。"""
    L = []
    A = L.append
    usage = os.path.join(LEDGER_DIR, "axiom_ii_usage.md")
    with open(usage, encoding="utf-8") as fh:
        usage_text = fh.read()
    usage_line = next((l for l in usage_text.split("\n") if "モデルの上の検算" in l and "数えていない" in l), None)
    usage_names = ["m_ax_ii", "m_ax_iii_ev", "model_ax_ii"]
    if usage_line is None or any(n not in usage_line for n in usage_names):
        die(f"{usage} に、モデルの上の検算 ({'・'.join(usage_names)}) を数えないという行が無い")
    rows = [(x, k, why) for x in items for k, why in x.excluded]
    model_rows = [(x, k, why) for x, k, why in rows if k in x.model]
    other_rows = [(x, k, why) for x, k, why in rows if k not in x.model]
    builders = sorted({u for x, k, _ in model_rows for u in w.users.get(k, [])})
    A("### 除いた宣言 (基準と一覧)")
    A("")
    A("**基準 (モデルの上の検算)。** モデルの中でその番号の文が成り立つことを証明する定理 (規則「モデルの検算」で拾うもの) は、"
      f"{len(items)} 個のどの項目でも項目の宣言に入れない。"
      "この表が並べるのは、公理・定義の宣言が Lean の証明の中で何から使われるかであり、これらの定理は当の公理・定義の宣言を仮定として使っていない: "
      "言明にも証明にも項目の宣言が現れず、`#print axioms` にも項目の宣言が出ない (道具が 1 本ずつ確かめ、出れば止まる)。"
      "項目の宣言でなくなるので、これらの定理を欄に渡してモデルの構造体を組む宣言 (下の表の「これを使う宣言」) も、「使う定理」に数えない。"
      f"`{usage}` が " + "・".join(f"`{n}`" for n in usage_names) + " を「モデルの上の検算」として数えないのと同じ扱いである。")
    A("")
    per_item = {}
    for x, k, _ in model_rows:
        per_item[x.key] = per_item.get(x.key, 0) + 1
    A(f"- 除いた宣言は、項目ごとに数えて {len(rows)} 行: {EXCLUDED_KINDS[0]} {len(model_rows)} 行、{EXCLUDED_KINDS[1]} {len(other_rows)} 行。"
      f"機械で読める形は `{base}_excluded.tsv` (同じ {len(rows)} 行。1 行目は列の名前)。`{base}_decls.tsv` の「除いた」の行とも同じ宣言である。")
    A(f"- {EXCLUDED_KINDS[0]}のある項目: {len(per_item)} 個 (" + "、".join(f"{k} {n} 本" for k, n in per_item.items()) + ")。"
      "ほかの " + str(len(items) - len(per_item)) + " 個には、規則「モデルの検算」で拾われる宣言が無い。")
    A(f"- {EXCLUDED_KINDS[0]}の定理を使う宣言 (モデルの構造体を組むもの): {len(builders)} 本"
      + (" — " + "、".join(w.disp(u) for u in builders) if builders else "") + "。"
      + "このうち、項目の宣言をほかの形で直接使っていて「使う宣言」に残るもの: "
      + ("、".join(w.disp(u) for u in builders if any(u in x.ext or u in x.int for x in items)) or "なし") + "。")
    A("")
    A(f"{EXCLUDED_KINDS[0]} ({len(model_rows)} 行):")
    A("")
    A("| 項目 | 宣言 | ファイル:行 | 拾い方 | `#print axioms` の公理; 記号 | これを使う宣言 | 除いた理由 |")
    A("|---|---|---|---|---|---|---|")
    for x, k, why in model_rows:
        ax, sym, _ = x.axioms_of(k)
        A(f"| {x.key} | {w.disp(k)} ({cat(w, k)}) | {k[0]}:{w.D[k]['line']} | " + "・".join(l for l in RULE_ORDER if l in x.how[k])
          + " | 公理 " + ("、".join(f"`{a}`" for a in ax) or "なし") + "; 記号 " + ("、".join(f"`{a}`" for a in sym) or "なし")
          + " | " + ("、".join(w.disp(u) for u in sorted(w.users.get(k, []))) or "なし") + f" | {why} |")
    A("")
    A(f"{EXCLUDED_KINDS[1]} ({len(other_rows)} 行):")
    A("")
    A("| 項目 | 宣言 | ファイル:行 | 拾い方 | 除いた理由 |")
    A("|---|---|---|---|---|")
    for x, k, why in other_rows:
        A(f"| {x.key} | {w.disp(k)} ({cat(w, k)}) | {k[0]}:{w.D[k]['line']} | " + "・".join(l for l in RULE_ORDER if l in x.how[k])
          + f" | {why} |")
    A("")
    # 欄への書き入れ
    fills = [(x, field_fillings(w, x)) for x in items]
    fills = [(x, g) for x, g in fills if g]
    A("構造体を組む宣言の中の、欄への書き入れ (字面が「その番号の名前の形 `:=` …」である行を `phases/`・`others/` の全ファイルから拾ったもの): "
      + (f"{sum(len(locs) for _, g in fills for _, _, locs in g)} 行 ({'、'.join(x.key for x, _ in fills)})。" if fills else "0 行。")
      + "項をじかに書いた欄は名前の付いた宣言にならないので、除く対象にも「使う宣言」にもならない (その項が項目の宣言を使っていれば、囲む宣言が「使う宣言」に出る)。")
    A("")
    for x, g in fills:
        for rhs, what, locs in g:
            A(f"- {x.key}: 右辺 `{rhs}` — {what}。{len(locs)} 行 (" + "、".join(f"{abbr_of(w, f)}:{ln}" for f, ln in locs) + ")")
    A("")
    # 除いたあとに残る、名前にモデルの語を含む宣言
    own = [(x, k) for x in items for k in sorted(x.own) if is_model_named(k)]
    use = [(x, u) for x in items for u in sorted(set(x.ext) | set(x.int)) if is_model_named(u)]
    fields = [(x, k) for x, k in own if cat(w, k) == "構造体の欄"]
    pointed = [(x, k) for x, k in own if cat(w, k) != "構造体の欄" and k in x.pointed]
    rest = [(x, k) for x, k in own if cat(w, k) != "構造体の欄" and k not in x.pointed]
    A("除いたあとに残る宣言のうち、完全名に `model` を含むか、末尾の名前が `m_` で始まるもの (機械で拾った全部):")
    A("")
    A(f"- 項目の宣言にある構造体の欄: {len(fields)} 本" + (" (" + "、".join(f"{x.key}: {w.disp(k)}" for x, k in fields) + ")" if fields else "")
      + "。公理の組を仮定として束ねた構造体の欄で、モデルの中の証明ではない (欄を使う定理は、その文を仮定として使う)。")
    A(f"- 項目の宣言にある、台帳が指す宣言: {len(pointed)} 本" + (" (" + "、".join(f"{x.key}: {w.with_rows(k)} ({cat(w, k)})" for x, k in pointed) + ")" if pointed else "")
      + "。台帳がその項目の行の Lean 欄に挙げる宣言で、規則「台帳」で入る。"
      + ("どれも論理式の項目の行のもので、公理・定義の項目には無い (公理・定義の文の検算ではない)。" if pointed and all(x.it["kind"] == "論理式" for x, _ in pointed) else ""))
    A(f"- 項目の宣言にある、そのほかの宣言: {len(rest)} 本" + (" (" + "、".join(f"{x.key}: {w.disp(k)} ({cat(w, k)})" for x, k in rest) + ")" if rest else "") + "。")
    A(f"- 項目の宣言を使う宣言: {len(use)} 本" + (" (" + "、".join(
        f"{x.key}: {w.disp(u)} ({cat(w, u)}、項目の{'外' if u in x.ext else '内'})" for x, u in use) + ")" if use else "") + "。")
    A("")
    return L, (len(rows), len(model_rows), len(other_rows))


def citing_block(w, item):
    """印刷でこの項目を引く行の、Lean の定理 (項目の宣言を使うかどうか)。"""
    lines = []
    for rid, words in item.p["cited"]:
        r = w.by_id[rid]
        lines.append(f"- {w.label(rid)} (folio {r['folio']}、“{words}”)。この行の Lean 欄が挙げる宣言:")
        for files, short in row_refs(r, w.ab):
            for f in files:
                for name in w.suffix.get((f, short), []):
                    k = (f, name)
                    hit = sorted((w.V[k] | w.T[k]) & item.own)
                    here = sorted(x for x in item.own if x[0] == f)
                    lines.append(f"    - {w.disp(k)} ({cat(w, k)}) の証明に現れる宣言: " + ("、".join(w.with_rows(d) for d in sorted(w.V[k])) or "なし"))
                    if hit:
                        lines.append("        - この項目の宣言を使う: " + "、".join(w.disp(x) for x in hit))
                    elif here:
                        lines.append("        - この項目の宣言 (" + "、".join(w.disp(x) for x in here) + ") は同じファイルにあるが、使っていない")
                    else:
                        lines.append("        - この項目の宣言は、このファイルには無い (phases/ の各ファイルは互いを import しない)")
    return lines


def build(work, base):
    """文書と一覧 2 本の中身を作る。base は文書のファイル名から拡張子を除いたもの (一覧の名前に使う)。"""
    w = World(work)
    items = [Item(w, it) for it in ITEMS]
    left = check_leftover(w, items)
    off = off_carrier(w, items)
    decls_tsv, users_tsv, excl_tsv = tsv_lists(w, items)
    n_decl_lines, n_user_lines = decls_tsv.count("\n") - 1, users_tsv.count("\n") - 1
    excl_lines, excl_counts = excluded_section(w, items, base)
    if excl_tsv.count("\n") - 1 != excl_counts[0]:
        die("除いた宣言の一覧の行数が文書の表と合わない")
    defs, axs, forms = numbering(w)
    roman = ["I.", "II.", "III.", "IV.", "V.", "VI.", "VII.", "VIII.", "IX.", "X.", "XI.", "XII.", "XIII.", "XIV.",
             "XV.", "XVI.", "XVII.", "XVIII.", "XIX."]
    n_forms = sum(len(v) for v in forms.values())
    for x in items:
        it = x.it
        if it["kind"] == "定義" and defs.index(it["rows"][0][1]) + 1 != it["serial"]:
            die(f"{x.key}: 通し番号が台帳の並びと合わない")
        if it["kind"] == "公理" and axs.index(it["rows"][0][1]) + 1 != it["serial"]:
            die(f"{x.key}: 通し番号が台帳の並びと合わない")
    scans = {x.key: x.scan() for x in items}
    twenty = [x for x in items if x.key != "Def. IV"]
    counts = {c: sum(1 for x in items if x.cls == c) for c in CLASSES}
    counts20 = {c: sum(1 for x in twenty if x.cls == c) for c in CLASSES}
    L = []
    A = L.append
    # ---- English summary ----
    A("# The 20 “isolated” items of the 2012 thesis: printed citations and Lean dependencies (B79)")
    A("")
    A("**Generated by `tools/isolated_type.py` from the ledgers (`docs/全数台帳`) and from the Lean environment of every file "
      "under `phases/` and `others/`. Do not edit by hand.** The maintainer's 2012 master's thesis (unpublished) followed only the "
      "citations that Keynes prints on the page (“by (24.2) and (4)”) through the 139 definitions, axioms and numbered formulae "
      "of Part II, and called *isolated* an item that is derived from nothing and cited by nothing. A number that is not cited "
      "is not thereby unused. For the 20 isolated items (and Definition IV, which the thesis lists in its text but not in its "
      "table) this file sets side by side (A) what the 1921 page prints and (B) what the Lean declarations depend on and are "
      "used by, the latter read mechanically from the compiled environment. The complete lists (every declaration counted "
      "under an item, every declaration that uses one, and every declaration picked up by the rules but excluded, with the "
      "reason) are in the three tab-separated files next to this one, "
      f"`{base}_decls.tsv`, `{base}_users.tsv` and `{base}_excluded.tsv`, written by the same run of the tool. "
      "Theorems that prove an axiom or definition statement inside a model (`m_ax_…`, `m_def_…`, `model_def_…`) are excluded "
      "from every item alike: such a theorem does not use the axiom or definition as a hypothesis, so neither it nor the "
      f"declaration that assembles the model from it is counted as a use ({excl_counts[1]} of the {excl_counts[0]} excluded rows). "
      "Names are read from the Lean column of the ledger rows by the rule of `tools/check_ledger_refs.py`, extended in this tool "
      "to a second name joined by 「と」; the tool stops if, after the names it has read are removed, any word left in the Lean "
      "column of an item's row coincides with the name of a declaration and is not accounted for.")
    A("")
    A("| class | of the 21 | of the 20 |")
    A("|---|---|---|")
    en = {"両方で孤立": "isolated in print and in Lean",
          "印刷では孤立、Lean では使われる": "isolated in print, used in Lean",
          "印刷では孤立、Lean では導かれる": "isolated in print, derived in Lean",
          "証明の対象でない": "not an object of proof (naming definition)",
          "その他": "other (the page does cite the number)"}
    for c in CLASSES:
        A(f"| {en[c]} | {counts[c]} | {counts20[c]} |")
    A("")
    A("The body below is in Japanese; the tables carry row ids of the ledgers and Lean names, which need no translation.")
    A("")
    # ---- 日本語 ----
    A("## この文書について")
    A("")
    A("- 作り方: `tools/isolated_type.py` が、台帳 (`docs/全数台帳/ch*.md`) と、`phases/`・`others/` の全ファイルの Lean の環境から作る。手で直さない。"
      "作り直しは末尾の「道具の使い方」。")
    A("- 対象: 2012 年の修士論文 (未公刊。以下「修論」) が、第 II 部の定義・公理・論理式 139 個のうち「孤立型」(どこからも導かれず、どの導出にも引かれない) とした 20 個と、"
      "修論の本文の一覧だけに出る定義 IV の、合わせて 21 個。修論は、Keynes が頁に明記した引用だけをたどっている。")
    A("- 書いてあること: (A) 1921 年初版の頁の事実 (番号の引用の有無と、その語句・行 ID) と、(B) Lean の環境から機械で取り出した事実 (何に依存し、何から使われるか)。"
      "Keynes の意図についての読みは書かない。Lean の定理が使っているという事実は「Lean の証明では使われている」と書く。")
    A("- 頁の事実 (A) は、頁画像を読んで道具の中の表 `PRINT` に書き入れたもの。語句は台帳の「照合語」と機械で突き合わせ、合わなければ道具が止まる。"
      "数 (本数・行数) はどれも道具の出力で、手では書いていない。")
    A(f"- 全件の一覧: 項目の宣言の全部 (拾い方・ファイル・行・挙げる台帳の行、除いたものと理由) は `{base}_decls.tsv` ({n_decl_lines} 行)、"
      f"項目の宣言を使う宣言の全部 (名前・種類・使い方・挙げる台帳の行 ID) は `{base}_users.tsv` ({n_user_lines} 行)、"
      f"規則で拾って除いた宣言の全部 (宣言名・ファイル・行・項目・除いた区分と理由) は `{base}_excluded.tsv` ({excl_counts[0]} 行)。どれもタブ区切りで 1 行目が列の名前 (行数は 1 行目を除く)。"
      "この文書と同じ実行で道具が書き、`check` が 4 本とも道具の出力と同じであることを確かめる。本数の多い項目 (公理 (i.)・定義 I) は、文書には本数とファイル別の内訳を書き、名前は一覧のファイルに置く。")
    A("- モデルの中で公理・定義の文を証明する定理 (モデルの上の検算) は、21 個のどの項目でも項目の宣言に入れず、「使う定理」にも数えない。基準と、除いた宣言の一覧は 5 節の「除いた宣言」。")
    A("")
    A("## 1. 数え方の確認 (139 個、定義 19・公理 9)")
    A("")
    A("台帳の「番号」欄を、出てくる順に数え直した結果。")
    A("")
    A(f"- 定義: **{len(defs)}** 個 — " + " ".join(defs) + f" (第 XII 章 I〜XIV、第 XIV 章 XV・XVI、第 XV 章 XVII〜XIX)。"
      + ("ローマ数字の並びと同じ。" if defs == roman else "**ローマ数字の並びと合わない。**"))
    A(f"- 公理: **{len(axs)}** 個 — " + "、".join(f"{i + 1} = {a}" for i, a in enumerate(axs))
      + "。(iv.) は枝 (a)(b)(c) で数える。(vii.) は第 XV 章。")
    A(f"- 論理式: **{n_forms}** 個 — " + "、".join(f"第 {c[2:]} 章 {len(v)}" for c, v in forms.items())
      + " (番号の小数つきを別に数える。第 XVII 章 folio 195 以降の、その場の列挙の番号は数えない)。")
    A(f"- 合わせて {len(defs)} + {len(axs)} + {n_forms} = **{len(defs) + len(axs) + n_forms}** 個。")
    A("- 修論の通し番号との対応 (定義は上の並びの順、公理は上の番号): "
      + "、".join(f"{x.it['kind']} {x.it['serial']} = {x.key}" for x in items if x.it["serial"]) + "。")
    A("- 第 X 章 folio 120 の定義の一覧は “the numbers referring to the numbers of Chapter XII.” と断るが、そこでの XI・XII は Independence・Irrelevance で、"
      "第 XII 章の XIII・XIV にあたる (台帳 ch10-018・ch10-021 の備考に既記録)。この文書の定義 XI・XII は第 XII 章の番号 (除法・減法の定義) である。")
    A("")
    A("## 2. 表 (21 行)")
    A("")
    A("列の読み方: 「印刷: 導きの番号」は、その式・公理・定義を導くところに Keynes が明記した番号。「印刷: ほかからの引用」は、第 II 部 (第 X〜XVII 章) のほかの箇所でその番号が引かれるか。"
      "「Lean: 何に依存するか」は台帳の該当行が指す宣言の `#print axioms` と証明に直接現れる宣言。「Lean: 何から使われるか」は、項目の宣言 (台帳が指すもの、その写し、5 節の拾い方で入れたもの) を言明か証明で直接使う、項目の外の定理。"
      "定理が何本もあるとき、表の公理の並びはそれらの合併 (定理ごとの内訳は 5 節)。くわしくは 4・5 節。")
    A("")
    A("| 項目 | folio | 印刷: 導きの番号 | 印刷: ほかからの引用 | Lean: 何に依存するか | Lean: 何から使われるか | 分類 |")
    A("|---|---|---|---|---|---|---|")
    for x in items:
        name = x.key + (f" (修論の{x.it['kind']} {x.it['serial']})" if x.it["serial"] else "")
        A(f"| {name} | {x.p['folio']} | {x.lead_cell()} | {x.cited_cell()} | {x.depends_cell()} | {x.users_cell()} | {x.class_cell()} |")
    A("")
    A("## 3. 分類ごとの個数")
    A("")
    A("分類は次の順に機械で決める (道具の `Item`)。(1) 印刷でほかの箇所から引かれているか、導きに番号があれば「その他」(四つの分類の前提が成り立たない)。"
      "(2) 台帳の式行の判定がどれも 定 (名付けだけの定義) なら「証明の対象でない」。(3) 項目の外の定理が、項目の宣言 (写しと、5 節の拾い方で入れた宣言を含む) を言明か証明で使っていれば「印刷では孤立、Lean では使われる」。"
      "(4) 項目の宣言に定理 (証明のあるもの) があれば「印刷では孤立、Lean では導かれる」。(5) どれでもなければ「両方で孤立」。"
      "(3) と (4) の両方が成り立つ項目は (3) に入れ、表に「Lean では導かれてもいる」と書く。")
    A("")
    A("| 分類 | 21 個のうち | 修論の表の 20 個のうち | 項目 |")
    A("|---|---|---|---|")
    for c in CLASSES:
        A(f"| {c} | {counts[c]} | {counts20[c]} | " + ("、".join(x.key for x in items if x.cls == c) or "—") + " |")
    A("")
    both = [x.key for x in items if x.print_isolated and not x.naming and x.lean_used and x.lean_derived]
    A(f"- 印刷では孤立で、Lean では使われも導かれもする項目: {len(both)} 個" + (" (" + "、".join(both) + ")" if both else "") + "。")
    A("- 「その他」の内訳は 6 節。")
    A("")
    # ---- 4. 印刷 ----
    A("## 4. 印刷の引用 (項目ごと)")
    A("")
    A("頁を読んだ範囲: folio 115–214 (第 X〜XVII 章の全頁)。このうち folio 134–163 (第 XII〜XV 章) と 186–194 (第 XVII 章 §§1–2) は、この表を作るときに頁画像を 1 頁ずつ読んだ。"
      f"残りの {sum(b - a + 1 for a, b, _ in PAGES_R1)} 頁 (folio 115–133 の第 X・XI 章と第 XII 章の初めの頁、164–185 の第 XVI 章、195–214 の第 XVII 章 §§3–12) は、"
      "初めは別の読み手 (同じ頁画像を読む補助の実行) の書き出しによっていたが、修正 r1 でこの表の作り手が頁画像 (722×1204 画素の全頁の画像) を 1 頁ずつ読み直した。"
      "読めなかった頁は無い。この範囲に、21 個の番号を引く箇所は無い。字面が同じ番号は出るが、どれもその場の列挙の番号である (下の表)。"
      "folio 146 の “by (v.).” と folio 151 の “by (vi.) and (12).” は原寸の切り抜きでも確かめた。")
    A("")
    A("| folio | 読み直した結果 |")
    A("|---|---|")
    for a, b, note in PAGES_R1:
        A(f"| {a}" + (f"–{b}" if b != a else "") + f" | {note} |")
    A("")
    A("この範囲で、21 個に入る定義の語が、番号を添えずに使われている:“group” (folio 117・125・126; 定義 VII の語)、“impossible” (folio 196 の脚注; 定義 III の語)。"
      "“independent”・“irrelevant” (folio 171・181・183・195・204・212・214 ほか) は第 XII 章の定義 XIII・XIV の語で、21 個には入らない。この文書の「引用」は番号つきのものだけを数える。")
    A("")
    A("「照合語の走査」は、台帳 (第 II 部、ch10〜ch17) の「照合語」欄にその番号の字面が出る行を機械で拾ったもの。字面が同じでも別の番号 (その場の列挙) である行は、区分を添えて挙げる。")
    A("")
    for x in items:
        w_ = x.w
        A(f"### {x.key}" + (f" (修論の{x.it['kind']} {x.it['serial']})" if x.it["serial"] else "") + f" — folio {x.p['folio']}")
        A("")
        A("- 台帳の行: " + "、".join(f"{r['行ID']} ({r['式/記法']})" for r in x.rows))
        A("- 導きの番号: " + x.lead_cell() + "。" + x.p["lead_note"] + "。")
        if x.p["cited"]:
            A("- ほかの箇所での引用: " + "、".join(
                f"{w_.label(rid)} (folio {w_.by_id[rid]['folio']}) の “{words}”" for rid, words in x.p["cited"]) + "。")
        else:
            A("- ほかの箇所での引用: 無い (folio 115–214 に、この番号を引く箇所は無い)。")
        if x.p["restated"]:
            A("- 番号つきの再掲 (引用ではない): " + "、".join(
                f"{rid} (folio {w_.by_id[rid]['folio']}、“{words}”)" for rid, words in x.p["restated"])
              + "。第 X 章 §4 の定義の一覧。")
        sc = scans[x.key]
        if sc:
            A(f"- 照合語の走査: {len(sc)} 行 — " + "、".join(f"{rid} [{what}]" for rid, what in sc) + "。")
        else:
            A("- 照合語の走査: 0 行。")
        A("")
    # ---- 5. Lean ----
    A("## 5. Lean の依存 (項目ごと)")
    A("")
    A("言葉づかい: 「宣言」は、ソースに書かれた定理・定義・公理 (Lean が自動で作る補助の定数は、それを使う宣言に畳む)。"
      "「記号」は、`axiom` で置かれているが型が命題でないもの (命題の型 `IProp`、結合子、確率の関数 `PrI`・`Pr`、整合の述語 `Cons` など)。"
      "「証明に現れる」「言明に現れる」は直接の出現だけ。`#print axioms` は Lean の `collectAxioms` の結果 (間接の依存を含む)。"
      "「写し」は、完全名・種別・型のハッシュ値が同じ別ファイルの宣言 (phases/ の各ファイルは自前の公理を置く)。"
      "「構造体の欄」は、公理の組を仮定として束ねた構造体 (`Sys` など) の欄で、定理には数えない。"
      f"使う定理が {LIMIT_LIST} 本を超えるときは本数とファイル別の内訳にまとめ、名前は一覧のファイルに置く。角括弧の中は、その宣言を Lean 欄に挙げる台帳の行。")
    A("")
    A("「証明で」は、使う側の宣言の本体 (定理なら証明項、定義なら定義の本体) にその宣言が直接現れること (言明にも現れる場合を含む)。「言明だけで」は、型 (定理の言明、公理の文) にだけ現れ、本体には現れないこと。")
    A("")
    A("### 宣言の拾い方 (規則と結果)")
    A("")
    A("項目の宣言は、次の規則で機械的に拾う。")
    A("")
    A("- **台帳**: 項目の行の Lean 欄 (括弧の外) の `略号/名前` と、それに「・」「,」「;」「、」「と」で続く 2 本目以降の名前。"
      "拾い残しが無いことは道具が確かめる (下の「台帳の Lean 欄の拾い残しの検査」)。")
    A("- **写し**: 台帳が指す宣言と、完全名・種別・型のハッシュ値がどれも同じ、別ファイルの宣言。")
    A("- **名前**: 末尾の名前がその番号の形である、`phases/` の宣言。論理式は `th_<章>_<番号>` か、それに `_src` の付いた形。定義は `def_<ローマ数字>` か、それに `_…` の続く形。公理は `ax_<番号>` か、それに `_…` の続く形 ((iv. a) は `ax_iva`)。")
    A("- **docstring**: Lean の環境から取り出した docstring の先頭 (強調の記号 `**` を除く) が、その番号の見出しである宣言 (「定義 XVII」「Def. XI」「Def.XI」「Ax.(v)」「Ax. (v.)」「公理 (v.)」の形)。docstring の途中で番号に触れるだけの宣言 (その番号を使う側の定理など) は拾わない。")
    A("- **判定欄**: 項目の行の Lean 欄 (括弧の中を含む) に「def 名前」「定理 名前」「公理 名前」と書かれた宣言。")
    A("- **台帳の記録**: その番号の行がある章の台帳の、表の外の記録 (章頭と章末) のうち、番号を名指す文 (「Def. IV・V」「定義 XVII」「Ax. (iv. a)」の形。文は「。」で切る) に名前が出る宣言。名前と認めるのは `略号/名前` の形、下線を含む名前、バッククォートで 1 語だけ囲まれた名前。番号が並びで書かれ、名前も同じ長さの並びで書かれているときは、同じ位置の名前だけを拾う。")
    A("- **同名**: 上のどれかで項目の宣言になったものと、末尾の名前と種類 (公理・記号・定義・定理・構造体の欄) が同じ、`phases/` の別の宣言。phases/ の各ファイルは自前の公理と記号を置き、名前空間や文が違うと写しにならないので、これで拾う。")
    A(f"- **{MODEL_LABEL}**: 末尾の名前が、`m_`・`model_` (`cmodel_` のように、`model_` で終わる小文字の接頭辞を含む) に、その番号の名前の形 (規則「名前」と同じ形) を続けた定理。"
      "または、docstring の先頭 (強調の記号 `**` を除く) が、その番号の名前の形に `:` を続けたもの (`ax_v: …`、`def_XI: …`、`ax_vi_mono (phase8d): …` の形) である定理。"
      "`phases/` と `others/` の全ファイルから拾う。この規則で拾った定理は、どの項目でも項目の宣言に入れず、除く側に書く (基準は下の「除いた宣言」)。")
    A("")
    A("「台帳」「写し」のほかの規則で拾った宣言は、人が見て、項目の宣言に入れるか (道具の表 `ITEMS` の `extra`)、除くか (`exclude`、理由つき) を決めて書き入れてある。"
      f"除く理由は二つで、別の番号のものであること ({EXCLUDED_KINDS[1]}) と、モデルの中でその番号の文を証明する定理であること ({EXCLUDED_KINDS[0]}) である。"
      "道具は、規則で拾った宣言がこの二つの表と過不足なく合わなければ止まる (Lean ファイルや台帳が変わって新しい宣言が拾われたら、表に書き入れるまで文書は作られない)。"
      f"「{MODEL_LABEL}」で拾った定理が `extra` にあるか、台帳が指す宣言・その写しに当たるときも止まる。"
      f"論理式 9 個には「名前」「判定欄」「同名」「{MODEL_LABEL}」を、定義・公理の 12 個にはすべての規則を当てる。")
    A("")
    L.extend(picked_table(w, items))
    A("")
    none = [x.key for x in items if not x.extra and not x.excluded]
    A(f"- 規則で拾って入れた宣言のある項目: {sum(1 for x in items if x.extra)} 個。規則で拾って除いた宣言のある項目: {sum(1 for x in items if x.excluded)} 個。"
      f"「台帳」「写し」のほかに何も拾われなかった項目: {len(none)} 個 (" + "、".join(none) + ")。")
    model_defs = {t: sum(1 for k in w.by_tail.get(t, []) if cat(w, k) == "定義") for t in ("Cons", "PrI")}
    off_model = [(x, k) for x, k, c, _, _ in off if c == OFF_MODEL]
    off_num = [(x, k) for x, k, c, _, _ in off if c == OFF_NUMBERS]
    A("- 規則が拾わないもの: (1) docstring を持たず、名前もその番号の形でなく、台帳にも名前が出ない宣言は、内容がその番号に当たっていても拾われない。"
      "(2) 番号を使う側の定理 (docstring の途中で「公理 (i) の但し書き」「Def. X と Def. XI」のように触れるもの) は、項目の宣言には入れず、使う宣言の側に出る。"
      f"(3) 規則「{MODEL_LABEL}」は名前と docstring の字面で拾う。モデルの中でその番号の文を証明していても、名前が `m_`・`model_` の形でなく、docstring の先頭もその番号の名前の形でない定理は拾われない "
      "(モデルの構造体を組む宣言の中に、欄の証明を名前を付けずにじかに書いたものは宣言にならない。下の「除いた宣言」に、欄への書き入れの行を全部挙げる)。"
      "(4) 項目の宣言である記号 `Cons`・`PrI` と同じ名前の定義 (`phases/` に `Cons` が "
      f"{model_defs['Cons']} 本、`PrI` が {model_defs['PrI']} 本。モデルの中で記号を解釈した def) は、種類が記号と違うので「同名」では拾わず、項目の宣言に入らない。"
      f"(5) 台帳が式の行の Lean 欄に挙げる定理は、モデルの上で述べられたものでも規則「台帳」で項目の宣言に入る (規則「{MODEL_LABEL}」に当たれば道具が止まる)。"
      f"該当の定理は {len(off_model)} 本: " + "、".join(f"{x.key} の {w.disp(k)}" for x, k in off_model) + "。"
      + (f"ほかに、モデルではなく数の計算で印刷の形を反駁する定理が {len(off_num)} 本: " + "、".join(f"{x.key} の {w.disp(k)}" for x, k in off_num) + "。" if off_num else "")
      + "数え方 (`#print axioms` に Keynes の側の公理も記号も出ない定理を機械で全部拾い、区分を付ける) と全部の一覧は、下の「除いた宣言」の末尾。")
    A("")
    L.extend(leftover_section(w, left))
    A(f"参考: 定義 19・公理 9 の全部に「名前」「docstring」「{MODEL_LABEL}」の規則を当てた結果 (21 個に入らない番号は、拾った本数を示すだけで、入れる・除くの仕分けはしていない)。")
    A("")
    L.extend(survey28(w, items))
    A("")
    L.extend(excl_lines)
    L.extend(off_carrier_lines(w, off))
    for x in items:
        A(f"### {x.key}" + (f" (修論の{x.it['kind']} {x.it['serial']})" if x.it["serial"] else ""))
        A("")
        if not x.fams:
            A("- 対応する宣言: 無し")
        for fam in x.fams:
            L.extend(decl_block(w, x, fam))
        if x.p["cited"]:
            A("")
            A("印刷でこの番号を引く行の Lean の定理:")
            A("")
            L.extend(citing_block(w, x))
        A("")
    # ---- 6. 食い違い ----
    A("## 6. 修論の数え上げとの食い違い")
    A("")
    A("頁の事実と、修論が孤立型とした一覧 (表の 20 個、本文の一覧の定義 IV) とを比べた結果。修論そのものはこのリポジトリに無いので、比べたのは一覧の番号だけである。")
    A("")
    n = 0
    for x in items:
        if x.p["cited"]:
            n += 1
            where = "、".join(f"{w.label(rid)} (folio {w.by_id[rid]['folio']}) の “{words}”" for rid, words in x.p["cited"])
            if x.key == "Def. IV":
                A(f"- **{x.key}**: 頁は {where} で引いている。修論の本文の一覧は定義 4 を孤立型に挙げ、表は挙げない。頁の事実は表の側と合う (孤立型でない)。")
            else:
                A(f"- **{x.key}** (修論の{x.it['kind']} {x.it['serial']}): 頁は {where} で引いている。頁に明記された引用だけをたどるなら、この番号は引かれている。")
    A(f"- 上の {n} 個のほかの {len(items) - n} 個は、頁の事実が修論の一覧と合う (導きに番号が無く、ほかの箇所からも引かれない)。")
    A("- 公理 (iv. a) について: “(iv.)” が枝の指定なしで引かれる箇所がある (ch13-169 (23)、folio 143 の “by II. and (iv.)”)。枝 (a) を名指す引用は無い。")
    with open(PROLOG, encoding="utf-8") as fh:
        pl = fh.read()
    for needle in PROLOG_LINES:
        if needle not in pl:
            die(f"{PROLOG} に {needle} の行が無い")
    for rid, words in (("ch14-042", "by (24) and hypothesis"), ("ch14-043", "by (v.)."), ("ch14-158", "by (vi.) and (12).")):
        if words not in w.by_id[rid]["照合語"]:
            die(f"台帳 {rid} の照合語に「{words}」が無い")
    A(f"- リポジトリの引用データベース `{PROLOG}` (2026 年の再作成版) は、(27) の引用元を (24) と (5)、(45) の引用元を (ii) と (12) としている "
      "(`" + "`、`".join(PROLOG_LINES) + "`)。"
      "頁は (27) で “by (24) and hypothesis” (ch14-042)・“by (v.).” (ch14-043)、(45) で “by (vi.) and (12).” (ch14-158) である。"
      "(45) の件は `docs/COLLATION_INDEX_7F.md` と台帳 ch14-158 の備考に既記録。")
    atoms = {prolog_atom(x.it): x.key for x in items if prolog_atom(x.it)}
    cites = PROLOG_CITE.findall(pl)
    cited_by = [(a, b) for a, b in cites if b in atoms]
    for rid, words in PAGE_13 + PAGE_16:
        if words not in w.by_id[rid]["照合語"]:
            die(f"台帳 {rid} の照合語に「{words}」が無い")
    for a, b in (("th13_13", "ax_i"), ("th13_16", "ax_i")):
        if (a, b) not in cited_by:
            die(f"{PROLOG} に cites({a}, {b}, …) の行が無い")
    A(f"- 同じデータベースが 21 個のどれかを引用元 (`cites` の第 2 引数) に挙げる行は {len(cited_by)} 行: "
      + "、".join(f"`cites({a}, {b}, …)`" for a, b in cited_by) + "。"
      "このうち (13) と (16) が公理 (i) を引くとする 2 行は、頁と合わない。頁の (13) (folio 141) の導きは "
      + "・".join(f"“{words}” ({rid})" for rid, words in PAGE_13) + "、(16) (folio 142) の導きは "
      + "・".join(f"“{words}” ({rid})" for rid, words in PAGE_16) + " で、どちらも (i.) を引いていない。"
      "頁に明記された引用では公理 (i.) はどこからも引かれず (4 節)、修論の一覧 (公理 1 は孤立型) と合う。"
      "(2) と (7) が定義 IV を引くとする 2 行は、頁の “by IV.” と合う。"
      "頁が引いている公理 (v.) ((27)) と公理 (vi.) ((45)) を引用元に挙げる行は、このデータベースに無い。")
    forms = [x for x in items if x.it["kind"] == "論理式"]
    by_form = {x.key: [(a, b) for a, b in cites if a == prolog_atom(x.it)] for x in forms}
    have = [x.key for x in forms if by_form[x.key]]
    A(f"- 同じデータベースは、21 個のうちの論理式 {len(forms)} 個のうち {len(have)} 個に引用元を挙げている ("
      + "; ".join(f"{k}: " + "、".join(f"`{b}`" for _, b in by_form[k]) for k in have) + ")。"
      "頁のこれらの式の導きには番号が書かれていない (4 節)。引用元を挙げない論理式: "
      + ("、".join(x.key for x in forms if not by_form[x.key]) or "なし") + "。")
    ch15_names = re.findall(r"^defined_in\(((?:ax|def)_\w+),\s*15,", pl, re.M)
    if ch15_names != ["ax_xviii", "ax_xix", "ax_mae"]:
        die(f"{PROLOG} の第 15 章の公理・定義の defined_in が ax_xviii・ax_xix・ax_mae の 3 行でない: {ch15_names}")
    if ("th15_50", "ax_xix") not in cites:
        die(f"{PROLOG} に cites(th15_50, ax_xix, …) の行が無い")
    for rid in ("ch15-018", "ch15-023"):
        if "by (XIX.)" not in w.by_id[rid]["照合語"]:
            die(f"台帳 {rid} の照合語に「by (XIX.)」が無い")
    A("- このデータベースは第 XV 章の公理・定義として " + "・".join(f"`{n}`" for n in ch15_names) + " の 3 つを置き (`defined_in` の行)、印刷の定義 XVII・XVIII・XIX と公理 (vii.) の 4 つとは数が合わない。"
      "`ax_xviii` の説明 (同じ確率を繰り返し足した和) は印刷の定義 XVII (ch15-001) の内容で、名前の番号が印刷より 1 つ大きい "
      "(phase4 の呼び名が同じようにずれている件は台帳 ch15 の章末の所見に既記録)。一方、頁の (50) の “by (XIX.)” (ch15-018・ch15-023) にあたる行は `cites(th15_50, ax_xix, …)` で、"
      "ここでは名前の番号が印刷の番号と同じに使われている。対応が 1 つに決まらないので、定義 XVII・XVIII はこの突き合わせに入れていない。データベースのファイルは変えていない。")
    A("")
    A("## 7. 道具の使い方")
    A("")
    A("```")
    A("python3 -I -B tools/isolated_type.py dump <作業dir> --seconds 500   # 終了コード 3 なら同じ命令をもう一度 (Lean を全ファイルに回す)")
    A("python3 -I -B tools/isolated_type.py render <作業dir> docs/ISOLATED_TYPE_2012.md   # 文書と、同じ場所の一覧 3 本 (_decls.tsv・_users.tsv・_excluded.tsv) を書く")
    A("python3 -I -B tools/isolated_type.py check  <作業dir> docs/ISOLATED_TYPE_2012.md   # 4 本とも道具の出力と同じかを確かめる")
    A("```")
    A("")
    A(f"- 入力: 道具の中の表 `ITEMS` (21 個と台帳の章・番号、規則で拾った宣言の入れる・除くの仕分けと除く理由) と `PRINT` (頁の事実)、台帳の該当行の Lean 欄と章頭・章末の記録、`phases/` {sum(1 for f in w.files if f.startswith('phases/'))} 本と "
      f"`others/` {sum(1 for f in w.files if f.startswith('others/'))} 本の Lean ファイル。")
    A(f"- dump が読んだ宣言: {len(w.decls)} 本 (位置を持つ定数)。うち定理 {sum(1 for k in w.decls if w.D[k]['kind'] == 'theorem')} 本、"
      f"構造体の欄 {sum(1 for k in w.decls if w.D[k]['kind'] == 'field')} 本。")
    A("- `<作業dir>` は `build/` の下など、リポジトリに入らない場所に置く。元の Lean ファイルは書き換えない。")
    A("- 関門 `tools/check_all.sh` には入れていない (dump が Lean を全ファイルに回すので、関門の時間が倍になる)。")
    A("")
    counts_line = "分類: " + "、".join(f"{c} {counts[c]} ({counts20[c]})" for c in CLASSES) + " — 21 個のうち (修論の表の 20 個のうち)"
    counts_line += (f"\nLean では使われる {sum(1 for x in items if x.print_isolated and not x.naming and x.lean_used)}、"
                    f"使われず導かれる {counts['印刷では孤立、Lean では導かれる']}、使われも導かれもする {len(both)} (印刷では孤立で、証明の対象である項目のうち)")
    counts_line += f"\n除いた宣言: {excl_counts[0]} 行 ({EXCLUDED_KINDS[0]} {excl_counts[1]}、{EXCLUDED_KINDS[1]} {excl_counts[2]})"
    counts_line += (f"\n拾い残しの検査: {len(left['target'])} 行、括弧の外に残る語 0、括弧の中の語 {sum(len(ws) for _, _, ws in left['paren'])} 件 ({len(left['paren'])} 行)。"
                    f"「と」で拾う名前が増える行 {len(left['reading'])}。ほかの行で括弧の外に語が残る行 {len(left['others'])}")
    counts_line += "\n公理も記号も出ない定理: " + "、".join(f"{c} {sum(1 for o in off if o[2] == c)}" for c in OFF_ORDER)
    for x in items:
        n_thm = sum(1 for k in x.own if w.D[k]["kind"] == "theorem")
        counts_line += (f"\n  {x.key}: 項目の宣言 {len(x.own)} (うち定理 {n_thm})、使う定理 {len(x.ext_thm)}、定理でない使う宣言 {len(x.ext_other)}、"
                        f"除いた {len(x.excluded)} (検算 {sum(1 for k, _ in x.excluded if k in x.model)}) — {x.cls}")
    return {"": "\n".join(L), "_decls": decls_tsv, "_users": users_tsv, "_excluded": excl_tsv}, counts_line


def do_render(work, out, check):
    if not out.endswith(".md"):
        die("文書の名前は .md で終わること")
    stem = out[:-3]
    texts, counts_line = build(work, os.path.basename(stem))
    paths = {stem + (".md" if suffix == "" else suffix + ".tsv"): text for suffix, text in texts.items()}
    rc = 0
    for path, text in paths.items():
        size = len(text.encode("utf-8"))
        if check:
            old = None
            if os.path.exists(path):
                with open(path, encoding="utf-8", newline="") as fh:
                    old = fh.read()
            if old != text:
                print(f"STALE {path} (render し直す)")
                rc = 1
            else:
                print(f"ok {path} は道具の出力と同じ ({size} バイト)")
        else:
            with open(path, "w", encoding="utf-8", newline="") as fh:
                fh.write(text)
            print(f"render: {path} ({size} バイト)")
    print(counts_line)
    return rc


def do_users(work, ref):
    """`略号/名前` (others/ はパスと名前を空白で) の宣言について、使うもの・使われるものを全部出す。"""
    w = World(work)
    if "/" in ref and not ref.startswith("others/"):
        abbr, short = ref.split("/", 1)
        files = w.ab.get(abbr) or die(f"略号が分からない: {abbr}")
    else:
        path, short = ref.split()
        files = [path if path.endswith(".lean") else path + ".lean"]
    keys = [(f, n) for f in files for n in w.suffix.get((f, short), [])]
    if not keys:
        die(f"宣言が無い: {ref}")
    for key in keys:
        rec = w.D[key]
        print(f"{w.with_rows(key)} — {KIND_JA[rec['kind']]}、{key[0]}:{rec['line']}")
        if rec["axioms"] is not None:
            print("  公理 (#print axioms): " + " ".join(rec["axioms"]))
        print("  言明に現れる宣言: " + "、".join(w.with_rows(k) for k in sorted(w.T[key])))
        print("  本体に現れる宣言: " + "、".join(w.with_rows(k) for k in sorted(w.V[key])))
        us = sorted(w.users.get(key, []))
        print(f"  これを使う宣言: {len(us)} 本")
        for u in us:
            how = "証明" if key in w.V[u] else "言明"
            print(f"    {w.with_rows(u)} — {KIND_JA[w.D[u]['kind']]}、{how}で")
    return 0


def do_leftover(work):
    """全章の台帳の行について、Lean 欄の括弧の外に、拾った名前のほかに宣言名と一致する語が残る行を出す。
    この道具の読み方 (「と」を足したもの) と、関門 [4] の道具 tools/check_ledger_refs.py の読み方の両方で数える。"""
    w = World(work)
    gate_abbrs = set(w.ab) | {"全 phase"}
    n_mine = n_gate = 0
    for r in w.rows:
        outside = CLR.strip_parens(r["LEAN"])
        mine, _ = row_leftover(w, r)
        gate = cell_words(w, outside, set(CLR.names_in(outside, gate_abbrs)))
        if not mine and not gate:
            continue
        n_mine += bool(mine)
        n_gate += bool(gate)
        print(f"{r['行ID']} ({r['式/記法']})  この道具の読み方で残る語: {'、'.join(mine) or 'なし'}  "
              f"関門 [4] の道具の読み方で残る語: {'、'.join(gate) or 'なし'}")
    print(f"台帳の行 {len(w.rows)}。括弧の外に宣言名と一致する語が残る行: この道具の読み方で {n_mine}、関門 [4] の道具の読み方で {n_gate}")
    return 0


def main(argv):
    if len(argv) < 3:
        print(__doc__)
        return 2
    cmd, work = argv[1], argv[2]
    if cmd == "leftover":
        return do_leftover(work)
    if cmd in ("render", "check"):
        if len(argv) != 4:
            print(__doc__)
            return 2
        return do_render(work, argv[3], cmd == "check")
    if cmd == "users":
        return do_users(work, " ".join(argv[3:]))
    if cmd == "dump":
        rest, seconds, force = [], None, False
        it = iter(argv[3:])
        for a in it:
            if a == "--seconds":
                seconds = float(next(it))
            elif a == "--force":
                force = True
            else:
                rest.append(a)
        return do_dump(work, rest, seconds, force)
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
