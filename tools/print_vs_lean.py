#!/usr/bin/env python3
"""print_vs_lean — 第 II 部の 139 項目 (定義 19・公理 9・論理式 111) のすべてについて、頁に明記された引用
(頁の事実) と、Lean の証明での依存 (機械の事実) を並べた文書 docs/PART_II_PRINT_VS_LEAN.md を作る (B88)。
tools/isolated_type.py (B79。21 項目) を 139 項目に広げたもので、同じ dump と同じ拾い方の規則を使う。

使い方 (リポジトリの根で):
  python3 -I -B tools/print_vs_lean.py dump   <作業dir> [--seconds N] [ファイル …]
  python3 -I -B tools/print_vs_lean.py render <作業dir> docs/PART_II_PRINT_VS_LEAN.md
  python3 -I -B tools/print_vs_lean.py check  <作業dir> docs/PART_II_PRINT_VS_LEAN.md
  python3 -I -B tools/print_vs_lean.py cands  <作業dir>

dump   tools/isolated_type.py の dump と同じ (写しの末尾に同じ断片を足して `lake env lean` にかける)。
       `collectAxioms` (`#print axioms` と同じ集合) を取る名前だけを、139 項目ぶんに広げてある。
render 文書 (.md) と、同じ場所の一覧 2 本 (`<文書の名前>_edges.tsv`・`<文書の名前>_items.tsv`) を書く。
check  render と同じ内容を作り、置いてある 3 本とバイト単位で比べる (違えば終了コード 1)。
cands  規則で拾った宣言のうち、下の表 EXTRA・EXCLUDE にまだ書かれていないものを、貼れる形で全項目ぶん出す。

入力: (1) docs/part_ii_statements/statements.json (頁の側。139 項目の `cited_ids`・`citations`・`mentions`)。
      (2) 台帳 (docs/全数台帳) の、項目 ID の欄がその項目である行の Lean 欄。(3) dump の出力。
      (4) 下の表 EXTRA・EXCLUDE (規則で拾った宣言を項目に入れるか除くか)。B79 の 21 項目のぶんは
          tools/isolated_type.py の表 ITEMS をそのまま使う (ここには書かない)。
出力は、同じ入力と同じ Lean ファイルからは、いつ回しても同じバイト列になる (日付を書かない)。
tools/isolated_type.py・台帳・statements.json は読むだけで、書き換えない。
関門 tools/check_all.sh には入れていない (dump が Lean を全ファイルに回すため)。
"""
import difflib
import hashlib
import importlib.util
import json
import os
import re
import sys

sys.dont_write_bytecode = True


def _load(name):
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), name + ".py")
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


IT = _load("isolated_type")
die = IT.die

STATEMENTS = "docs/part_ii_statements/statements.json"
B79_DOC = "docs/ISOLATED_TYPE_2012.md"
# 10 節で比べる相手の版。文書を作り直したときにリポジトリにあった B79_DOC (版の名前と、ファイルの SHA-256)。
# B88 では v1.47、B90 で v1.48 に改めた (v1.48 で B79_DOC が作り直され、(57.6) の分類が変わったため)。
# B90 r1 で、v1.48 のあとに B79_DOC を作り直した (phase10b の行番号と others/tp12/axiom_iii_equiv_sources を読ませるため)。
# B98 で、v1.51 のあとに B79_DOC を作り直した (v1.50・v1.51 で入った others/ の 9 本を読ませるため)。
# 3 つ目は、版 (タグ) のファイルをそのあとに作り直したときの、作り直しの名前 (版のファイルそのものなら空)。
# まだ付いていないタグの名は書かない。
# ファイルがこれと違えば、文書は「この版のものとは違う」と書く (版の名前を言い切らない)。
B79_DOC_AT = ("v1.51", "b8c82e30ef8c8158e7e5f04ee9607c8268f5dfd90c3a0ace6e0fc8abe4cffc2c", "B98")
KIND_JA = {"definition": "定義", "axiom": "公理", "formula": "論理式"}
# 第 X 章 folio 120 の定義の一覧 (番号つきの再掲) の行を、どの項目の行に数えるか。
# 一覧の XI.・XII. は Independence・Irrelevance で、第 XII 章の番号では XIII・XIV (台帳 ch10-018・ch10-021 の備考、
# tools/isolated_type.py の CH10_XI・CH10_XII)。
CH10_ITEM = {"Def. II": "Def. II", "Def. III": "Def. III", "Def. VI": "Def. VI", "Def. VII": "Def. VII",
             "Def. VIII": "Def. VIII", "Def. IX": "Def. IX", "Def. X": "Def. X",
             "Def. XI": "Def. XIII", "Def. XII": "Def. XIV"}

# ---------------------------------------------------------------------------------------------
# 入力 (4): 規則 (名前・docstring・判定欄・台帳の記録・同名) で拾った宣言の仕分け。B79 の 21 項目のほかの
# 118 項目のぶん。書き方は tools/isolated_type.py の ITEMS と同じ: EXTRA は (略号の並び, 末尾の名前)、
# EXCLUDE は (略号の並び, 末尾の名前, 理由)。規則「モデルの検算」で拾う定理は、どの項目でも一律に除くので
# (B79 修正 r2 の裁定)、ここには書かず、道具が理由 IT.MODEL_CHECK を付けて除く側に入れる。
# ---------------------------------------------------------------------------------------------
# 除く理由 (区分は EXCLUDED_KIND で引く)。
IS_AX_II = "公理 (ii.) の宣言。台帳 ch12 の章頭の同じ文にこの番号と並んで出るので拾われる"
IS_AX_II_ROW = "公理 (ii.) の行 (ch12-016・017) の定理。台帳 ch12 の章頭の同じ文にこの番号と並んで出るので拾われる"
IS_XIV = ("定義 XIV (第 X 章 folio 120 の一覧では XII、Irrelevance) の def。台帳の章頭の同じ文にこの番号と並んで出るので拾われる")
IS_XIII = "定義 XIII (Independence) の def。この項目の行が前提として挙げる def と同じ名前なので拾われる"
IS_36 = "論理式 (36) の定理。行の Lean 欄の括弧の中に、前提として使う定理として書かれているので拾われる"
IS_40 = "論理式 (40) の定理。台帳 ch14 の章頭の同じ文にこの番号と並んで出るので拾われる"
IS_41 = "論理式 (41) の定理。行の Lean 欄に、この定義の def を使う定理として書かれているので拾われる"
IS_XVI = "定義 XVI の行 (ch14-131) の定理。台帳 ch14 の章頭の同じ文にこの番号と並んで出るので拾われる"
IS_XVII = ("定義 XVII の def (反復和)。tools/isolated_type.py の表で定義 XVII の項目の宣言に入っている。"
           "docstring の先頭の「定義XIX機構」で拾われる")
FIN_MODEL = ("モデルの上の定理。有限のモデル (数え上げの確率) の中でこの番号の文が成り立つことを証明する定理で、"
             "この番号の公理・定義の宣言を仮定として使っていない")
MODEL_INST = ("モデルの上の定理。反例のモデルがこの番号の文の当該の場合を満たすことを確かめる定理で、"
              "この番号の公理・定義の宣言を仮定として使っていない")
MODEL_SET = ("モデルの上の補題。世界の集合の包含についての同値で、確率の関数もこの番号の宣言も使っていない")
MODEL_READ = "モデルの確率 PrM でこの番号の文を書いた def (モデルの中の読み)。この番号の宣言を使っていない"
NOT_DERIVABLE = ("この番号の文 (またはその逆向き) がある公理の組から出ないことを、モデルを挙げて示す定理。"
                 "この番号の公理・定義の宣言を仮定として使っていない")
ALG_FORM = ("公理 (iii.) の印刷の 4 本を、積・和・否定をもつ構造の等式として書いた構造体 (others/tp12 の検討)。"
            "確率の関数の上の公理 (iii.) の宣言ではない")
NOTATION = ("記法「⊃」の def。行の定理の言明を書くのに使う記号で、この番号の式の定理ではない "
            "(行の Lean 欄の括弧の中に「def iimp」と書かれているので拾われる)")
# others/tp12/axiom_iii_equiv_sources.lean (B89) が、頁の文を定理の仮定に受け取るために置いた def と、その def の文を
# phase6c の上で証明し直した定理 (B90 で書き入れた)。項目の宣言はこれまで phases/ のものだけで、others/ の宣言は
# 1 つも入れていないので、同じ扱いにして除く (司令塔の裁定、B90 r1: 除く。モデルの上の検算を一律に除くのと同じ扱い。
# 区分の名は道具の中の仕分けの名)。入れる側に書くと Lean の直接の依存は 3 組増える (B90 r1 の報告: 公理 (ii.) が
# (12)・定義 VI・定義 X を使う組。3 組とも定理 stmtII_holds の証明から。試しの render で比べた)。
RESTATED = ("頁のこの番号の文を、定理の仮定に受け取るために命題として書いた def (others/tp12 の検討)。"
            "台帳が指す宣言ではない。others/ の宣言は項目の宣言に入れていない")
REPROVED = ("上の def の文が phase6c の公理から出ることを、others/tp12 の検討のなかで証明し直した定理。"
            "台帳が指す定理 (10i/th_12_r017) とは別のファイルの宣言。others/ の宣言は項目の宣言に入れていない")
# B98: v1.50・v1.51 で入った others/tp14/derive_from_listed_items_10k.lean (B95) と
# others/tp15x17/derive_from_listed_items_10l.lean (B96) の宣言のうち、規則「docstring」で拾われる 13 本
# (定義 VI に 1、定義 X に 11、公理 (iii.) に 1)。上と同じ扱いで除く (司令塔の裁定、B98 第 2 回)。
# 理由は宣言ごとに言明と証明を読んで 3 つに分けた (下の 3 本)。「この項目の宣言を使っていない」は、
# dump の使用関係をたどって確かめた (13 本とも、直接にも、たどった先でも、その項目の宣言に着かない)。
# 入れる側に書くと Lean の直接の依存は 1 組増える (B98 第 2 回の報告: 定義 X が公理 (i.) を使う組。定理
# sum_neg_const・sum_neg_le_one の仮定 `Cons h` から。試しの render で比べた)。
OPS_STMT = ("この項目の宣言の型を、記号の組を欄にもつ構造 `Ops` の上に命題として書いた def (others/ の検討)。"
            "仮定を満たして式を満たさない構造 (モデル) を挙げる定理の言明に使うために置かれ、この項目の宣言を使っていない。"
            "others/ の宣言は項目の宣言に入れていない")
FROM_STMT = ("この項目の宣言の型を仮定に取り (`type_of%`)、そこから別の式を導く定理 (others/ の検討)。"
             "この項目の宣言そのものは使っていない。others/ の宣言は項目の宣言に入れていない")
WITHOUT_STMT = ("定義 X の左右どちらかの形を外した仮定の組から (51) が出ないことを、構造 `Ops` の上のモデルを挙げて示す定理 "
                "(others/ の検討)。この項目の宣言を使っていない。others/ の宣言は項目の宣言に入れていない")
KIND_OTHER, KIND_MODEL, KIND_MODEL_HAND, KIND_NOT_STMT = "別の番号", "モデルの上の検算", "モデルの上の定理", "番号の文でない"
KIND_OTHERS_DIR = "others/ の検討で書いた文"
EXCLUDED_KIND = {IS_AX_II: KIND_OTHER, IS_AX_II_ROW: KIND_OTHER, IS_XIV: KIND_OTHER, IS_XIII: KIND_OTHER,
                 IS_36: KIND_OTHER, IS_40: KIND_OTHER, IS_41: KIND_OTHER, IS_XVI: KIND_OTHER, IS_XVII: KIND_OTHER,
                 FIN_MODEL: KIND_MODEL_HAND, MODEL_INST: KIND_MODEL_HAND, MODEL_SET: KIND_MODEL_HAND,
                 MODEL_READ: KIND_MODEL_HAND, NOT_DERIVABLE: KIND_MODEL_HAND,
                 ALG_FORM: KIND_NOT_STMT, NOTATION: KIND_NOT_STMT,
                 RESTATED: KIND_OTHERS_DIR, REPROVED: KIND_OTHERS_DIR,
                 OPS_STMT: KIND_OTHERS_DIR, FROM_STMT: KIND_OTHERS_DIR, WITHOUT_STMT: KIND_OTHERS_DIR}
EXCLUDED_KINDS = [KIND_MODEL, KIND_MODEL_HAND, KIND_OTHER, KIND_NOT_STMT, KIND_OTHERS_DIR]

EXTRA = {
    "Def. II": [("P2,3a,3b,3c", "Certain")],
    "Def. VI": [("P2,3a,3b,3c", "Inconsistent"),
                ("19a,10b,10e,10h,10i,10j,10k,10l,10m,9a,9b,9c,13a,15a,10a,10c,10d,10f,10g,16a,6c,14a,16b,16c", "cons_of_pos"),
                ("13a,19a,10a,10f,10g,19b,14a,16b,16c", "cons_of_pos_src")],
    "Def. VIII": [("P2,3a,3b,3c", "KEq"), ("16a", "def_VIII"),
                  ("13a,10a,10b,10c,10d,10e,10g,10h,10l,10m,12b,16a,6c,6c_inconsistency,6c_model,6c_necessity,9b,14a,16b,16c",
                   "def_VIII_i"),
                  ("6c_necessity", "def_VIII_i_bicond"),
                  ("13a,10a,10d,10g,10l,10m,12b,6c_model,6c_necessity,14a,16b,16c", "def_VIII_i_src"),
                  ("16a", "def_VIII_src")],
    "Ax. (iii.)": [("9b", "ax_iii_all"), ("6a,6b", "ax_iii_ev"),
                   ("P2,3a,3b,3c,3d,4,5,6a,6b,7a,7b,7c,7e,7g,7h,7i,pilot", "ax_iii_op"),
                   ("6c_skeleton", "ax_iii_pedantic"),
                   ("13a,15a,19a,10a,10d,10f,10g,10l,10m,12b,6c_inconsistency,6c_model,6c_necessity,9b,9c,14a,16b,16c",
                    "ax_iii_taut"),
                   ("6c_necessity", "ax_iii_taut_cons"),
                   ("P2,3a,3b,3c,3d,4,5,6a,6b,7a,7b,7c,7g,7h,7i", "ax_iii_true")],
    "Def. IX": [("16a", "def_IX"),
                ("13a,13b,15a,19a,8dp,10a,10d,10f,10g,10l,10m,12b,6c_inconsistency,6c_model,6c_necessity,9b,9c,14a,16b,16c",
                 "def_IX_i")],
    "Def. X": [("13a,13b,15a,19a,8dp,10a,10d,10f,10g,10l,10m,12b,6c_inconsistency,6c_model,6c_necessity,9b,9c,19b,14a,16b,16c",
                "def_X_left_i"),
               ("13a,13b,15a,19a,8dp,10a,10d,10f,10g,10l,10m,12b,6c_inconsistency,6c_model,6c_necessity,9b,9c,19b,14a,16b,16c",
                "def_X_right_i")],
    "Ax. (iv. b)": [("12a", "ax_ivb_add_eq"), ("12a", "ax_ivb_add_gt"), ("12a", "ax_ivb_mul_eq"), ("12a", "ax_ivb_mul_lt")],
    "Ax. (iv. c)": [("P2,3a,3b,3c", "ax_ivc"), ("12a", "ax_ivc_add"), ("12a", "ax_ivc_mul")],
    "Def. XIII": [("10a,10c,10g,10i,10k,14a", "Independent"), ("10i", "independent_intro")],
    "Def. XIV": [("13a,19a,14a", "Irrelevant"), ("10a", "th_12_XIV_indep"), ("10a,14a", "th_12_XIV_symm")],
    "(1)": [("13a,15a,19a,10a,10f,10g,6c_inconsistency,9b,14a,16b,16c", "th_13_1_i")],
    "(2)": [("P2", "th_13_2")],
    "(3)": [("P2", "th_13_3")],
    "(10)": [("6b", "th_13_10")],
    "(11)": [("6b", "th_13_11")],
    "(12)": [("6c_inconsistency,9b", "th_12_i"), ("13a,15a,10a,14a,16b,16c", "th_12_i_short")],
    "(13)": [("13a", "th_13_13_conj_i")],
    "(24)": [("13a,15a", "th_24_i")],
    "(24.4)": [("6b", "th_14_24_4")],
    "(25)": [("6a", "th_14_25")],
    "(25.1)": [("6a", "th_14_25_1")],
    "(26)": [("6b", "th_14_26")],
    "(26.1)": [("6b", "th_14_26_1")],
    "(28)": [("6b", "th_14_28")],
    "(36)": [("10i,14a", "th_14_36_i")],
    "(43)": [("3c", "th_14_43")],
    "(44)": [("3b", "th_14_44")],
    "(46.1)": [("6a", "th_14_46_1")],
    "(46.2)": [("6a", "th_14_46_2")],
    "(48.1)": [("7h", "th_14_48_1_src")],
    "(49.1)": [("6a", "th_14_49_1"), ("7h", "th_14_49_1_src")],
    "(50)": [("4", "th_15_50"), ("7g", "th_15_50_src")],
    "(58)": [("10d", "boole58_old_inconsistent"), ("10d", "boole58_satisfiable"), ("10d", "model_old_neg078_fails")],
    "(58.2)": [("5", "th_17_58_2")],
}
EXCLUDE = {
    "Def. VI": [("13a,19a,10a,10g,P2,3a,3b,3c,14a", "Irrelevant", IS_XIV),
                ("others/tp15x17/derive_from_listed_items_10l", "OVI", OPS_STMT)],
    "Def. VIII": [("7i_model", "KEqM", MODEL_READ), ("P2,3a,3b,3c", "ax_ii", IS_AX_II),
                  ("16b", "csubset_miff_iff", MODEL_SET), ("9c", "finPr_VIII", FIN_MODEL),
                  ("6c_necessity", "not_def_VIII_back", NOT_DERIVABLE),
                  ("10d,10l,10m,12b,6c_model,6c_necessity,9b,14a", "subset_miff_iff", MODEL_SET),
                  ("10i", "th_12_r017", IS_AX_II_ROW)],
    "Ax. (ii.)": [("others/tp12/axiom_iii_equiv_sources", "StmtII", RESTATED),
                  ("others/tp12/axiom_iii_equiv_sources", "stmtII_holds", REPROVED)],
    "Ax. (iii.)": [("others/tp12/axiom_iii_comm_assoc", "Pr4", ALG_FORM), ("9c", "finPr_taut", FIN_MODEL),
                   ("others/tp12/axiom_iii_equiv_sources", "StmtLine3", RESTATED),
                   ("others/tp14/derive_from_listed_items_10k", "SIII", OPS_STMT)],
    "Def. IX": [("9c", "finPr_IX", FIN_MODEL)],
    "Def. X": [("P2,3a,3b,3c", "ax_ii", IS_AX_II), ("9b", "corrected_form_holds", MODEL_INST),
               ("9c", "finPr_X_left", FIN_MODEL), ("9c", "finPr_X_right", FIN_MODEL),
               ("7i", "model_satisfies_X_instances", MODEL_INST),
               ("others/tp15x17/limits_55_sharp", "stmt56_1_needs_def_X", NOT_DERIVABLE),
               ("10i", "th_12_r017", IS_AX_II_ROW),
               ("others/tp14/derive_from_listed_items_10k", "SXl", OPS_STMT),
               ("others/tp14/derive_from_listed_items_10k", "SXr", OPS_STMT),
               ("others/tp14/derive_from_listed_items_10k", "conjL_zero_from_Xleft", FROM_STMT),
               ("others/tp14/derive_from_listed_items_10k", "conjL_zero_from_Xright", FROM_STMT),
               ("others/tp15x17/derive_from_listed_items_10l", "OXl", OPS_STMT),
               ("others/tp15x17/derive_from_listed_items_10l", "OXr", OPS_STMT),
               ("others/tp15x17/derive_from_listed_items_10l", "comm_of_X", FROM_STMT),
               ("others/tp15x17/derive_from_listed_items_10l", "sum_neg_const", FROM_STMT),
               ("others/tp15x17/derive_from_listed_items_10l", "sum_neg_le_one", FROM_STMT),
               ("others/tp15x17/derive_from_listed_items_10l", "not_51_without_Xleft", WITHOUT_STMT),
               ("others/tp15x17/derive_from_listed_items_10l", "not_51_without_Xright", WITHOUT_STMT)],
    "Ax. (iv. b)": [("13a,19a,10a,10g,P2,3a,3b,3c,14a", "Irrelevant", IS_XIV)],
    "Def. XIII": [("10i", "th_14_36_i", IS_36)],
    "(16.1)": [("10j", "iimp", NOTATION)],
    "(16.3)": [("10j", "iimp", NOTATION)],
    "(17)": [("10j", "iimp", NOTATION)],
    "(31)": [("10a,10c,10g,10i,10k,14a", "Independent", IS_XIII)],
    "(36)": [("10a,10g,14a", "Independent", IS_XIII)],
    "Def. XV": [("7b", "th_14_40", IS_40), ("3b", "th_14_41_b", IS_41), ("10c", "th_14_r131", IS_XVI)],
    "Def. XIX": [("7g", "addTimes", IS_XVII)],
}


def load_statements():
    with open(STATEMENTS, encoding="utf-8") as fh:
        return json.load(fh)


def item_specs(st, rows):
    """139 項目の (statements.json の項目, IT.Item と同じ形の dict, 台帳の行の列)。
    台帳の行は、項目 ID の欄がその項目である行 (その項目の章と、定義は第 X 章の再掲の行)。"""
    b79 = {it["key"]: it for it in IT.ITEMS}
    out = []
    for s in st["items"]:
        key, ch = s["item_id"], "ch%d" % s["chapter"]
        rs = [r for r in rows if (r["章"] == ch and r["項目ID"] == key)
              or (r["章"] == "ch10" and CH10_ITEM.get(r["項目ID"]) == key)]
        if not rs:
            die(f"台帳に {key} の行が無い")
        missing = [x for x in s["ledger_rows"] if x not in {r["行ID"] for r in rs}
                   and x not in s["lead_ledger_rows"]]
        if missing:
            die(f"{key}: statements.json の ledger_rows のうち、項目 ID の欄で拾えない行がある: {missing}")
        chs = list(dict.fromkeys(r["章"] for r in rs))
        it = dict(key=key, kind=KIND_JA[s["kind"]], serial=None, rows=[(c, None) for c in chs])
        if key in b79:
            it["extra"] = list(b79[key].get("extra", []))
            it["exclude"] = list(b79[key].get("exclude", []))
        else:
            it["extra"] = list(EXTRA.get(key, []))
            it["exclude"] = list(EXCLUDE.get(key, []))
        out.append((s, it, rs))
    for d in (EXTRA, EXCLUDE):
        for key in d:
            if key in b79:
                die(f"表に {key} がある (B79 の 21 項目は tools/isolated_type.py の ITEMS を使う)")
            if key not in {s["item_id"] for s in st["items"]}:
                die(f"表の {key} は 139 項目に無い")
    return out


# ---------------------------------------------------------------------------------------------
# dump: 断片に渡す名前 (collectAxioms を取る名前) を 139 項目ぶんに広げる。
# tools/isolated_type.py の want_names を、メモリの上で、広げたものに差し替える (ファイルは変えない)。
# World は dump の見出しをこの名前の並びで確かめるので、dump と render・check は同じ並びを使う。
# ---------------------------------------------------------------------------------------------
_ORIG_WANT = IT.want_names


def want_names(rows, ab):
    names = set(_ORIG_WANT(rows, ab))
    specs = item_specs(load_statements(), rows)
    for r in rows:
        if r["章"] in IT.PART_II:
            names.update(n for _, n in IT.row_refs(r, ab))
            names.update(m.group(2) for m in IT.KEYWORD_NAME.finditer(r["LEAN"]))
    rule_list = [IT.rules_of(it["kind"], it["key"]) for _, it, _ in specs if it["kind"] != "論理式"]
    forms = [IT.formula_name(it) for _, it, _ in specs if it["kind"] == "論理式"]
    models = [IT.model_rules(it) for _, it, _ in specs]
    for f in IT.lean_files():
        with open(f, encoding="utf-8") as fh:
            text = fh.read()
        for m in IT.DECL_SRC.finditer(text):
            tail = m.group(1).split(".")[-1]
            if (any(r["name"].fullmatch(tail) for r in rule_list) or any(r.fullmatch(tail) for r in forms)
                    or any(r["name"].fullmatch(tail) for r in models)):
                names.add(tail)
        for m in IT.DOC_SRC.finditer(text):
            doc = " ".join(m.group(1).split())
            if any(r["doc"].match(doc) for r in rule_list) or any(r["doc"].match(doc) for r in models):
                names.add(m.group(2).split(".")[-1])
    # 表 EXTRA・EXCLUDE の名前は足さない (構造体の欄の名前は `#print axioms` が要らず、足すと、その字面を含む
    # ファイルが全部 dump し直しになる)。項目の宣言である定理に `#print axioms` が無ければ、render が止まる。
    for _, it, _ in specs:
        if it["kind"] == "論理式":
            continue
        want = IT.rules_of(it["kind"], it["key"])["mention"]
        for ch, _ in it["rows"]:
            for sent in IT.ledger_notes(ch):
                if any(k == want[0] and want[1] in nums for k, nums in IT.mentions(sent)):
                    names.update(m.group(2) for m in IT.NAME_TOKEN.finditer(sent)
                                 if "_" in m.group(2) or (m.group(1) and all(t in ab for t in m.group(1).split(","))))
    return sorted(names)


IT.want_names = want_names


# ---------------------------------------------------------------------------------------------
# 項目の宣言。拾い方は IT.Item.collect (B79 の規則) をそのまま使う。
# ---------------------------------------------------------------------------------------------
class PItem(IT.Item):
    """1 項目ぶん。IT.Item の、頁の表 PRINT に関わらない部分 (宣言の拾い方・族・モデルの検算の確かめ)。"""

    def __init__(self, w, s, it, rows):
        self.w, self.s, self.it, self.key = w, s, it, it["key"]
        self.rows = rows
        self.pointed, self.unresolved = [], []
        for r in rows:
            for files, short in IT.row_refs(r, w.ab):
                for f in files:
                    names = w.suffix.get((f, short), [])
                    if not names:
                        self.unresolved.append((r["行ID"], f, short))
                    for name in names:
                        if (f, name) not in self.pointed:
                            self.pointed.append((f, name))
        # 規則「モデルの検算」で拾う定理は一律に除く (表に書いてあるものはそのまま)
        base = set(self.pointed) | {c for k in self.pointed for c in w.copies(k)}
        listed = {(f, n) for a, n, _ in it["exclude"] for f in IT.files_of_abbrs(w, a)}
        for k in IT.model_candidates(w, it):
            tail = k[1].split(".")[-1]
            if k not in base and (k[0], tail) not in listed:
                it["exclude"].append((IT.abbr_of(w, k[0]), tail, IT.MODEL_CHECK))
                listed.add((k[0], tail))
        self.collect()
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
        own_names = {(k[0], k[1]) for k in self.own}
        for k in sorted(self.model):
            direct = (w.T[k] | w.V[k]) & self.own
            if direct:
                die(f"{self.key}: 「{IT.MODEL_LABEL}」で拾った {IT.abbr_of(w, k[0])}/{k[1]} が項目の宣言を直接使っている: {sorted(direct)}")
            if w.D[k]["axioms"] is None:
                die(f"{self.key}: {IT.abbr_of(w, k[0])}/{k[1]} の `#print axioms` が dump に無い (dump を打ち直す)")
            hit = [a for a in w.D[k]["axioms"] if (k[0], a) in own_names]
            if hit:
                die(f"{self.key}: 「{IT.MODEL_LABEL}」で拾った {IT.abbr_of(w, k[0])}/{k[1]} の `#print axioms` に項目の宣言がある: {hit}")

    def how_of(self, k):
        """宣言の拾い方 (一覧の欄)。"""
        if k in self.pointed:
            return "台帳"
        if k in self.copies_of_pointed or k not in self.how:
            return "写し"
        return "+".join(l for l in IT.RULE_ORDER if l in self.how[k])


# ---------------------------------------------------------------------------------------------
# 集計
# ---------------------------------------------------------------------------------------------
MARKS = ["✓", "≈", "✎", "外", "定", "未"]
IV_KEY = "Ax. (iv.)"  # 枝 (a)(b)(c) の指定なしで印刷される番号。139 項目には入らない
IV_BRANCHES = ["Ax. (iv. a)", "Ax. (iv. b)", "Ax. (iv. c)"]

# この道具を作るときに、1921 年初版の頁画像で読み直した folio (手の記録)。
# 引用・言及のある folio がこの表に無ければ、文書の 11 節に「読み直していない」と出る。
PAGE_READ = {120, 135, 136, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 150, 151, 152, 153, 154,
             159, 162, 188, 189, 191}
BOTH, PAGE, LEAN = "両方", "頁だけ", "Lean だけ"
LIMIT_USERS = 3  # 文書の「Lean だけ」の表で、1 組に並べる「使う宣言」の上限 (全件は一覧のファイル)


def fline(w, k):
    return f"{k[0]}:{w.D[k]['line']}"


class Study:
    """139 項目の宣言と、頁の引用・Lean の直接の依存の関係。"""

    def __init__(self, work):
        self.w = w = IT.World(work)
        self.st = load_statements()
        self.items = [PItem(w, s, it, rows) for s, it, rows in item_specs(self.st, w.rows)]
        self.by_key = {x.key: x for x in self.items}
        self.order = {x.key: i for i, x in enumerate(self.items)}
        self.key_of_id = {x.s["id"]: x.key for x in self.items}
        if len(self.items) != 139 or len(self.by_key) != 139:
            die(f"項目が 139 個でない: {len(self.items)}")
        # import の閉包 (ファイル → そこから見えるファイル)
        imp = {}
        for f in w.files:
            with open(f, encoding="utf-8") as fh:
                imp[f] = [IT.file_of(m.group(1)) for m in IT.IMPORT.finditer(fh.read())]
        self.vis = {}
        for f in w.files:
            seen, stack = set(), [f]
            while stack:
                g = stack.pop()
                if g not in seen:
                    seen.add(g)
                    stack.extend(imp.get(g, []))
            self.vis[f] = seen
        self.ctors = {}
        for (f, n), rec in w.D.items():
            if rec["kind"] == "ctor":
                self.ctors.setdefault((f, n.rpartition(".")[0]), []).append((f, n))
        self._closure = {}
        self.n_axiom_checked = self.check_axioms()
        self.overlap()
        self.owner = {}
        for x in self.items:
            for k in sorted(x.own):
                self.owner.setdefault(k, []).append(x.key)
        self.check_hand_excluded()
        self.edges()
        self.page()
        self.page_check()
        self.classify()

    # ---- 使用関係の閉包 (`#print axioms` と同じたどり方) ----
    def closure(self, k):
        """定数 k から、言明と本体に現れる定数をたどって着く定数の全部 (k を含む)。Lean の `collectAxioms` と同じ
        たどり方: 定理・定義は言明と本体、公理は言明、帰納型は言明と構成子。"""
        if k in self._closure:
            return self._closure[k]
        D, seen, stack = self.w.D, set(), [k]
        while stack:
            c = stack.pop()
            if c in seen:
                continue
            seen.add(c)
            rec = D.get(c)
            if rec is None:
                die(f"dump に無い定数: {c} ({k} から)")
            stack.extend(rec["T"])
            stack.extend(rec["V"])
            if rec["kind"] == "inductive":
                stack.extend(self.ctors.get(c, []))
        self._closure[k] = seen
        return seen

    def resolve_axiom(self, k, a):
        """`#print axioms` の名前 a (完全名) を、k のファイルから見える宣言に当てる。"""
        cands = [(g, a) for g in sorted(self.vis[k[0]]) if (g, a) in self.w.D]
        if len(cands) != 1:
            die(f"`#print axioms` の {a} ({k}) に当たる宣言が 1 つに決まらない: {cands}")
        return cands[0]

    def check_axioms(self):
        """dump が `collectAxioms` を取った宣言の全部で、その結果 (Lean の標準の公理を除く) が、dump の使用関係の
        閉包に入る公理の全部と同じであることを確かめる。合わなければ止まる。"""
        n = 0
        for k, rec in sorted(self.w.D.items()):
            if rec["axioms"] is None or rec["line"] == 0:
                continue
            real = sorted(self.resolve_axiom(k, a) for a in rec["axioms"] if a not in IT.STD_AX)
            mine = sorted(c for c in self.closure(k) if self.w.D[c]["kind"] == "axiom")
            if real != mine:
                die(f"`#print axioms` と使用関係の閉包が合わない: {k}\n  collectAxioms だけ: "
                    f"{[c for c in real if c not in mine][:5]}\n  閉包だけ: {[c for c in mine if c not in real][:5]}")
            n += 1
        return n

    # ---- 2 つ以上の項目に入る宣言 ----
    def overlap(self):
        """定理でない宣言 (def・公理・記号・構造体の欄) が、定義・公理の項目と論理式の項目の両方に入るときは、
        定義・公理の項目の側だけに数える (論理式の項目の行が、定義の関係を再掲して同じ def を挙げている場合)。
        そのほかの重なり (定理) はそのまま両方に入れ、一覧に出す。定理でない宣言の、そのほかの重なりは止まる。"""
        w = self.w
        owner = {}
        for x in self.items:
            for k in x.own:
                owner.setdefault(k, []).append(x)
        self.moved, self.shared = [], []
        for k in sorted(owner):
            xs = owner[k]
            if len(xs) < 2:
                continue
            if w.D[k]["kind"] == "theorem":
                self.shared.append((k, [x.key for x in xs]))
                continue
            base = [x for x in xs if x.it["kind"] != "論理式"]
            forms = [x for x in xs if x.it["kind"] == "論理式"]
            if len(base) != 1:
                die(f"定理でない宣言 {k} が 2 つ以上の項目に入り、定義・公理の項目が 1 つに決まらない: {[x.key for x in xs]}")
            for x in forms:
                x.own.discard(k)
                self.moved.append((k, x.key, base[0].key))

    def check_hand_excluded(self):
        """表で「モデルの上の定理」として除いた宣言が、その項目の宣言を、直接にも、たどった先でも使っていないこと。"""
        for x in self.items:
            for k, why in x.excluded:
                if EXCLUDED_KIND.get(why) != KIND_MODEL_HAND:
                    continue
                hit = sorted((self.closure(k) - {k}) & x.own)
                if hit:
                    die(f"{x.key}: 「{KIND_MODEL_HAND}」として除いた {IT.abbr_of(self.w, k[0])}/{k[1]} が項目の宣言を使っている: {hit[:5]}")

    def excluded_kind(self, x, k, why):
        if k in x.model:
            return KIND_MODEL
        if why not in EXCLUDED_KIND:
            # B79 の表から来た理由 (別の番号)
            return KIND_OTHER
        return EXCLUDED_KIND[why]

    # ---- Lean の依存 ----
    def edges(self):
        """L[(X, Y)] = [(使う宣言 k, 使われる宣言 d, 使い方)]: X の項目の宣言 k の言明か本体に、Y の項目の宣言 d が直接
        現れる (d は X の項目の宣言ではない)。A[(X, Y)] = [(k, d)]: X の項目の宣言である定理 k の `#print axioms` に、
        Y の項目の宣言 d (公理・記号) が出る。"""
        w = self.w
        self.L, self.A, self.skipped = {}, {}, []
        for x in self.items:
            for k in sorted(x.own):
                for d in sorted(w.T[k] | w.V[k]):
                    if d in x.own:
                        continue
                    for y in self.owner.get(d, []):
                        if y == x.key:
                            continue
                        if y in self.owner[k]:
                            # k は Y の項目の宣言でもある (2 つの項目に入る定理)。関係には数え、印を付けて一覧に出す
                            self.skipped.append((x.key, y, k, d))
                        self.L.setdefault((x.key, y), []).append((k, d, "証明" if d in w.V[k] else "言明だけ"))
                rec = w.D[k]
                if rec["kind"] != "theorem":
                    continue
                if rec["axioms"] is None:
                    die(f"{x.key}: 項目の宣言である定理 {IT.abbr_of(w, k[0])}/{k[1]} の `#print axioms` が dump に無い "
                        "(名前を want_names に足して dump を打ち直す)")
                for a in rec["axioms"]:
                    if a in IT.STD_AX:
                        continue
                    d = self.resolve_axiom(k, a)
                    if d in x.own:
                        continue
                    for y in self.owner.get(d, []):
                        if y != x.key:
                            self.A.setdefault((x.key, y), []).append((k, d))

    def page(self):
        """P[(X, Y)] = [引用 (語句・folio)]: 頁が X の導きで Y の番号を挙げる。枝なしの (iv.) は P_iv に分ける。"""
        self.P, self.P_iv, self.mentions = {}, [], {}
        for x in self.items:
            for c in x.s["citations"]:
                if c["target"] in self.key_of_id:
                    self.P.setdefault((x.key, self.key_of_id[c["target"]]), []).append(c)
                elif c["target"] == "ax-iv":
                    self.P_iv.append((x.key, c))
                else:
                    die(f"{x.key}: 引用先 {c['target']} が 139 項目にも (iv.) にも当たらない")
            if sorted(x.s["cited_ids"]) != sorted({c["target"] for c in x.s["citations"]}):
                die(f"{x.key}: statements.json の cited_ids と citations が合わない")
            for m in x.s["mentions"]:
                t = m.get("target")
                if t in self.key_of_id:
                    self.mentions.setdefault((x.key, self.key_of_id[t]), []).append(m)
        want = self.st["counts"]["distinct_item_cited_pairs"]
        if len(self.P) + len({k for k, _ in self.P_iv}) != want:
            die(f"頁の関係の本数が statements.json の counts ({want}) と合わない")

    def page_check(self):
        """頁の側のデータの確かめ: folio ごとの引用・言及の件数と、引用の語句が台帳の項目の行の照合語にあるか。"""
        self.by_folio, self.phrase_hit, self.number_hit, self.phrase_miss = {}, 0, 0, []
        for x in self.items:
            ch = "ch%d" % x.s["chapter"]
            for c in x.s["citations"]:
                self.by_folio.setdefault(int(c["folio"]), [0, 0])[0] += 1
                own = [r for r in self.w.rows
                       if r["章"] == ch and r["folio"] == str(c["folio"]) and r["項目ID"] == x.key]
                if any(c["phrase"] in r["照合語"] for r in own):
                    self.phrase_hit += 1
                elif any(c["printed"] in r["照合語"] or c["printed"].replace(".", "·") in r["照合語"] for r in own):
                    self.number_hit += 1
                else:
                    self.phrase_miss.append((x.key, c))
            for m in x.s["mentions"]:
                self.by_folio.setdefault(int(m["folio"]), [0, 0])[1] += 1

    def classify(self):
        self.pairs = {}
        for p in sorted(set(self.P) | set(self.L), key=lambda p: (self.order[p[0]], self.order[p[1]])):
            self.pairs[p] = BOTH if p in self.P and p in self.L else PAGE if p in self.P else LEAN
        self.out_page = {x.key: [y for (a, y) in self.P if a == x.key] for x in self.items}
        self.in_page = {x.key: [a for (a, y) in self.P if y == x.key] for x in self.items}
        self.out_lean = {x.key: [y for (a, y) in self.L if a == x.key] for x in self.items}
        self.in_lean = {x.key: [a for (a, y) in self.L if y == x.key] for x in self.items}
        for d in (self.out_page, self.in_page, self.out_lean, self.in_lean):
            for k in d:
                d[k].sort(key=self.order.get)

    # ---- 1 組ぶんの材料 ----
    def cats(self, keys):
        out = {}
        for k in keys:
            c = IT.cat(self.w, k)
            out[c] = out.get(c, 0) + 1
        return out

    def cats_cell(self, keys):
        c = self.cats(keys)
        return "、".join(f"{n} {c[n]}" for n in ("定理", "公理", IT.CARRIER, "定義", "構造体の欄", "帰納型", "opaque") if n in c) or "なし"

    def pair_lean(self, p):
        """1 組の Lean の直接の使用のまとめ。"""
        uses = self.L.get(p, [])
        users = sorted({k for k, _, _ in uses})
        targets = sorted({d for _, d, _ in uses})
        proof_users = sorted({k for k, _, h in uses if h == "証明"})
        thm_users = [k for k in users if self.w.D[k]["kind"] == "theorem"]
        tcats = sorted({IT.cat(self.w, d) for d in targets})
        both_sides = sorted({k for k in users if p[1] in self.owner[k]})
        return dict(uses=uses, users=users, targets=targets, proof_users=proof_users, thm_users=thm_users, tcats=tcats,
                    symbol_only=bool(targets) and tcats == [IT.CARRIER], both_sides=both_sides,
                    only_both_sides=bool(users) and len(both_sides) == len(users))

    def pair_indirect(self, p):
        """頁だけの組について、直接でない使い方: X の項目の宣言のうち、使用関係をたどると Y の項目の宣言に着くものの本数、
        `#print axioms` に Y の公理・記号が出る定理の本数、Y の宣言が見える環境にある X の定理の本数。"""
        x, y = self.by_key[p[0]], self.by_key[p[1]]
        target = y.own - x.own
        reach = [k for k in sorted(x.own) if (self.closure(k) - {k}) & target]
        ax = sorted({k for k, _ in self.A.get(p, [])})
        y_files = {d[0] for d in target}
        thms = [k for k in sorted(x.own) if self.w.D[k]["kind"] == "theorem"]
        same = [k for k in thms if self.vis[k[0]] & y_files]
        y_ax = any(self.w.D[d]["kind"] == "axiom" for d in target)
        return dict(reach=reach, ax=ax, thms=thms, same=same, y_ax=y_ax, n_target=len(target))

    def marks(self, x):
        """項目の行の判定の内訳 (式の行だけ)。"""
        out = {}
        for r in x.rows:
            if r["式/記法"] != "式":
                continue
            m = r["LEAN"][:1]
            m = m if m in MARKS else "他"
            out[m] = out.get(m, 0) + 1
        return out

    def marks_cell(self, x):
        m = self.marks(x)
        n_other = sum(1 for r in x.rows if r["式/記法"] != "式")
        s = " ".join(f"{k}{m[k]}" for k in MARKS + ["他"] if k in m) or "式の行なし"
        return s + (f" (ほかに式でない行 {n_other})" if n_other else "")


# ---------------------------------------------------------------------------------------------
# B79 (docs/ISOLATED_TYPE_2012.md) の 21 項目との突き合わせ
# ---------------------------------------------------------------------------------------------
def b79_doc_classes():
    """B79 の文書の 3 節の表から、項目 → 分類。"""
    with open(B79_DOC, encoding="utf-8") as fh:
        text = fh.read()
    start = text.index("## 3. 分類ごとの個数")
    end = text.index("## 4.", start)
    out = {}
    for line in text[start:end].split("\n"):
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) == 4 and cells[0] in IT.CLASSES and cells[3] != "—":
            for key in cells[3].split("、"):
                out[key] = cells[0]
    return out


def b79_doc_version():
    """(版の名前, B79_DOC が B79_DOC_AT の版のものと同じか, SHA-256)。"""
    with open(B79_DOC, "rb") as fh:
        h = hashlib.sha256(fh.read()).hexdigest()
    return B79_DOC_AT[0], h == B79_DOC_AT[1], h


IV_NO_LETTER = re.compile(r"枝[^。\n]{0,14}指定(が無い|なし)")


def iv_records(S, key, c):
    """枝の指定の無い “(iv.)” (項目 key の引用 c) について、記録のある場所を、その場所を読んで確かめてから並べる。
    読んで見つからなかった場所は並べない。1 つも無ければ止まる。"""
    out = []
    x = S.by_key[key]
    if any("printed without a letter" in n for n in x.s.get("notes", [])):
        out.append(f"`{STATEMENTS}` の {key} の `notes` (“(iv.)” が字なしで印刷されていると書く)")
    with open(B79_DOC, encoding="utf-8") as fh:
        heads, head = [], ""
        for line in fh.read().split("\n"):
            if line.startswith("#"):
                head = line.lstrip("#").strip()
            elif c["printed"] in line and IV_NO_LETTER.search(line) and head not in heads:
                heads.append(head)
    if heads:
        out.append(f"`{B79_DOC}` の {len(heads)} か所 (見出し " + "、".join(f"「{h}」" for h in heads) + " の下)")
    rows = [r for r in S.w.rows if r["章"] == "ch%d" % x.s["chapter"] and r["folio"] == str(c["folio"])
            and r["項目ID"] == key and c["phrase"] in r["照合語"]]
    if rows:
        out.append("台帳 " + "・".join(r["行ID"] for r in rows) + " の照合語の欄 (印刷の語句 “"
                   + rows[0]["照合語"].strip() + "” を載せる)")
    if not out:
        die(f"{key} の “{c['printed']}”: 記録のある場所が 1 つも見つからない")
    return out


def b79_compare(S):
    """21 項目について、B79 の道具の拾い方 (IT.Item) とこの道具の結果を比べる。
    返すもの: 行の列 (表示用) と、食い違いの列。"""
    w = S.w
    doc_cls = b79_doc_classes()
    rows, bad = [], []
    for it in IT.ITEMS:
        b = IT.Item(w, it)
        x = S.by_key.get(it["key"])
        if x is None:
            bad.append(f"{it['key']}: 139 項目に無い")
            continue
        key = x.key
        if key not in doc_cls:
            bad.append(f"{key}: {B79_DOC} の 3 節の表に無い")
            continue
        notes = []
        if doc_cls[key] != b.cls:
            notes.append(f"{B79_DOC} の分類「{doc_cls[key]}」と、いまの Lean ファイルから B79 の道具の決め方で出る分類「{b.cls}」が違う")
        rb, rx = [r["行ID"] for r in b.rows], [r["行ID"] for r in x.rows]
        if sorted(rb) != sorted(rx):
            notes.append("台帳の行の拾い方 (B79 は番号の欄、この道具は項目 ID の欄) で行が違う: B79 だけ "
                         + ("、".join(r for r in rb if r not in rx) or "なし") + "; この道具だけ " + ("、".join(r for r in rx if r not in rb) or "なし"))
        moved = {k for k, frm, _ in S.moved if frm == key}
        if b.own != x.own | moved:
            only_b = sorted(b.own - x.own - moved)
            only_x = sorted(x.own - b.own)
            notes.append("項目の宣言が違う: B79 だけ " + ("、".join(IT.abbr_of(w, k[0]) + "/" + k[1] for k in only_b) or "なし")
                         + "; この道具だけ " + ("、".join(IT.abbr_of(w, k[0]) + "/" + k[1] for k in only_x) or "なし"))
        if moved:
            notes.append("定義・公理の項目の側に数えた宣言 (重なりの扱い): " + "、".join(IT.abbr_of(w, k[0]) + "/" + k[1] for k in sorted(moved)))
        page_isolated = not S.out_page[key] and not S.in_page[key] and not any(a == key for a, _ in S.P_iv)
        if page_isolated != b.print_isolated:
            notes.append(f"頁の引用の有無が違う: B79 の表 PRINT は{'引用なし' if b.print_isolated else '引用あり'}、"
                         f"statements.json は{'引用なし' if page_isolated else '引用あり'}")
        if b.p["lead"] is not None and bool(b.p["lead"]) != bool(S.out_page[key]):
            notes.append("導きの番号の有無が B79 の表 PRINT と statements.json で違う")
        b_cited = sorted({w.by_id[rid]["項目ID"] for rid, _ in b.p["cited"]})
        if b_cited != sorted(S.in_page[key]):
            notes.append(f"この番号を引く項目が違う: B79 {b_cited}、statements.json {sorted(S.in_page[key])}")
        in_thm = sorted({k for a in S.in_lean[key] for k, _, _ in S.L[(a, key)] if w.D[k]["kind"] == "theorem"})
        not_in_b = [k for k in in_thm if k not in b.ext and k not in b.int]
        if not_in_b:
            notes.append("この道具が「使う定理」とした宣言が、B79 の道具の「使う宣言」(項目の外・内) に無い: "
                         + "、".join(IT.abbr_of(w, k[0]) + "/" + k[1] for k in not_in_b[:5]))
        own_thm = [k for k in x.own if w.D[k]["kind"] == "theorem"]
        if b.cls == "両方で孤立" and (in_thm or own_thm):
            notes.append("B79 の分類は「両方で孤立」だが、この道具では使う定理か項目の定理がある")
        if b.cls == "印刷では孤立、Lean では導かれる" and in_thm:
            notes.append("B79 の分類は「導かれる」(使われない) だが、この道具では使う定理がある")
        if b.cls == "証明の対象でない" and set(S.marks(x)) != {"定"}:
            notes.append("B79 の分類は「証明の対象でない」だが、式の行の判定が 定 だけでない")
        in_items_all = len(S.in_lean[key])
        rows.append(dict(key=key, cls=doc_cls[key], recomputed=b.cls, n_own=len(x.own), b_users=len(b.ext_thm),
                         in_thm=len(in_thm), in_items=len({a for a in S.in_lean[key]
                                                           if any(w.D[k]["kind"] == "theorem" for k, _, _ in S.L[(a, key)])}),
                         in_items_all=in_items_all, out_items=len(S.out_lean[key]),
                         page_out=len(S.out_page[key]), page_in=len(S.in_page[key]), notes=notes))
        bad.extend(f"{key}: {n}" for n in notes if not n.startswith("定義・公理の項目の側に数えた"))
    for key in doc_cls:
        if key not in {it["key"] for it in IT.ITEMS}:
            bad.append(f"{key}: {B79_DOC} の表にあるが、tools/isolated_type.py の ITEMS に無い")
    return rows, bad


# ---------------------------------------------------------------------------------------------
# 文書と一覧
# ---------------------------------------------------------------------------------------------
def b79_regen(work):
    """B79 の文書と一覧を、いまの dump から B79 の道具で作り直し、リポジトリにあるものとの違いを行数で返す (書き出さない)。"""
    stem = B79_DOC[:-3]
    try:
        texts, _ = IT.build(work, os.path.basename(stem))
    except SystemExit:
        return None
    out = []
    for suffix, text in texts.items():
        path = stem + (".md" if suffix == "" else suffix + ".tsv")
        if not os.path.exists(path):
            out.append((path, False, "(ファイルが無い)", text.count("\n")))
            continue
        with open(path, encoding="utf-8", newline="") as fh:
            old = fh.read()
        minus = plus = 0
        for line in difflib.unified_diff(old.split("\n"), text.split("\n"), lineterm="", n=0):
            if line.startswith(("---", "+++", "@@")):
                continue
            minus += line.startswith("-")
            plus += line.startswith("+")
        out.append((path, old == text, minus, plus))
    return out


def dn(w, k):
    """一覧での宣言の書き方: 略号/完全名。"""
    return IT.abbr_of(w, k[0]) + "/" + k[1]


def tails(w, keys):
    """宣言の列を (種類, 末尾の名前) にまとめた書き方。"""
    seen = []
    for k in keys:
        t = (IT.cat(w, k), k[1].split(".")[-1])
        if t not in seen:
            seen.append(t)
    return "、".join(f"{c} `{t}`" for c, t in sorted(seen))


def phrases(cs):
    out = []
    for c in cs:
        s = f"“{c['phrase']}” (folio {c['folio']})"
        if s not in out:
            out.append(s)
    return "、".join(out)


def names(keys, limit=None):
    keys = list(keys)
    if not keys:
        return "—"
    if limit is not None and len(keys) > limit:
        return f"{len(keys)} 項目 (名前は一覧のファイル)"
    return "、".join(keys)


def make_tsvs(S):
    w = S.w
    items = ["項目\t種類\t章\tfolio\t台帳の行\t式の行の判定\t項目の宣言\tうち定理\t頁: 導きに明記された番号\t頁: この番号を引く項目"
             "\tLean: 直接使う項目\tLean: この項目の宣言を直接使う項目\tLean: #print axioms に公理・記号が出る項目"
             "\t両方\t頁だけ\tLean だけ\t頁: 言及だけの番号"]
    for x in S.items:
        key = x.key
        out_p = list(S.out_page[key]) + [IV_KEY + " [枝の指定なし]" for a, _ in S.P_iv if a == key]
        ax_items = sorted({y for (a, y) in S.A if a == key}, key=S.order.get)
        ment = sorted({y for (a, y) in S.mentions if a == key}, key=S.order.get)
        cells = [key, x.it["kind"], str(x.s["chapter"]), " ".join(str(f) for f in x.s["folios"]),
                 " ".join(r["行ID"] for r in x.rows), S.marks_cell(x), str(len(x.own)),
                 str(sum(1 for k in x.own if w.D[k]["kind"] == "theorem")),
                 "、".join(out_p), "、".join(S.in_page[key]), "、".join(S.out_lean[key]), "、".join(S.in_lean[key]),
                 "、".join(ax_items),
                 "、".join(y for y in S.out_page[key] if S.pairs[(key, y)] == BOTH),
                 "、".join(y for y in S.out_page[key] if S.pairs[(key, y)] == PAGE),
                 "、".join(y for y in S.out_lean[key] if S.pairs[(key, y)] == LEAN),
                 "、".join(ment)]
        items.append("\t".join(cells))
    edges = ["使う項目\t使われる項目\t区分\t取り方\t頁の語句\tfolio\t使う宣言の略号\t使う宣言のファイル\t使う宣言\t行\t使う宣言の種類"
             "\t使われる宣言\t使われる宣言の種類\t使い方\t使う宣言が相手の項目にも入る"]
    all_pairs = sorted(set(S.pairs) | set(S.A), key=lambda p: (S.order[p[0]], S.order[p[1]]))
    for p in all_pairs:
        cls = S.pairs.get(p, "`#print axioms` だけ")
        cs = S.P.get(p, [])
        ph = " / ".join(dict.fromkeys(c["phrase"] for c in cs))
        fo = " ".join(dict.fromkeys(str(c["folio"]) for c in cs))
        head = [p[0], p[1], cls]
        ax = set(S.A.get(p, []))
        direct = set()
        if cls == PAGE:
            edges.append("\t".join(head + ["—", ph, fo] + [""] * 9))
        for k, d, how in S.L.get(p, []):
            direct.add((k, d))
            got = "直接 + #print axioms" if (k, d) in ax else "直接"
            edges.append("\t".join(head + [got, ph, fo, IT.abbr_of(w, k[0]), k[0], k[1], str(w.D[k]["line"]), IT.cat(w, k),
                                           dn(w, d), IT.cat(w, d), how, "はい" if p[1] in S.owner[k] else ""]))
        for k, d in sorted(ax - direct):
            edges.append("\t".join(head + ["#print axioms だけ", ph, fo, IT.abbr_of(w, k[0]), k[0], k[1], str(w.D[k]["line"]),
                                           IT.cat(w, k), dn(w, d), IT.cat(w, d), "", "はい" if p[1] in S.owner[k] else ""]))
    decls = ["項目\t扱い\t拾い方\t種類\t略号\tファイル\t完全名\t行\t台帳の行\t除いた区分\t除いた理由"]
    for x in S.items:
        moved = {k: to for k, frm, to in S.moved if frm == x.key}
        for k in sorted(x.own | set(moved)):
            how = "定義・公理の項目の側に数える (" + moved[k] + ")" if k in moved else "項目の宣言"
            decls.append("\t".join([x.key, how, x.how_of(k), IT.cat(w, k), IT.abbr_of(w, k[0]), k[0], k[1], str(w.D[k]["line"]),
                                    "、".join(w.rows_of.get(k, [])), "", ""]))
        for k, why in x.excluded:
            decls.append("\t".join([x.key, "除いた", "+".join(l for l in IT.RULE_ORDER if l in x.how[k]), IT.cat(w, k),
                                    IT.abbr_of(w, k[0]), k[0], k[1], str(w.D[k]["line"]), "、".join(w.rows_of.get(k, [])),
                                    S.excluded_kind(x, k, why), why]))
    return "\n".join(items) + "\n", "\n".join(edges) + "\n", "\n".join(decls) + "\n"


def build(work, base):
    S = Study(work)
    w = S.w
    b79_rows, b79_bad = b79_compare(S)
    items_tsv, edges_tsv, decls_tsv = make_tsvs(S)
    by_cls = {c: [p for p, v in S.pairs.items() if v == c] for c in (BOTH, PAGE, LEAN)}
    info = {p: S.pair_lean(p) for p in S.L}
    ind = {p: S.pair_indirect(p) for p in by_cls[PAGE]}
    kind_of = {x.key: x.it["kind"] for x in S.items}
    n_iv = len({a for a, _ in S.P_iv})

    def count(ps, pred):
        return sum(1 for p in ps if pred(p))

    lean_sym = count(by_cls[LEAN], lambda p: info[p]["symbol_only"])
    lean_stmt = count(by_cls[LEAN], lambda p: not info[p]["proof_users"])
    lean_shared = [p for p in S.L if info[p]["only_both_sides"]]
    both_stmt = count(by_cls[BOTH], lambda p: not info[p]["proof_users"])
    page_reach = count(by_cls[PAGE], lambda p: ind[p]["reach"])
    page_ax = count(by_cls[PAGE], lambda p: ind[p]["ax"])
    page_nosame = count(by_cls[PAGE], lambda p: not ind[p]["same"])
    isolated = [x.key for x in S.items if not S.in_lean[x.key] and not S.out_lean[x.key]]
    no_out = [x.key for x in S.items if not S.out_lean[x.key]]
    no_in = [x.key for x in S.items if not S.in_lean[x.key]]
    no_decl = [x.key for x in S.items if not x.own]
    no_thm = [x.key for x in S.items if x.own and not any(w.D[k]["kind"] == "theorem" for k in x.own)]
    all_mi = [x.key for x in S.items if set(S.marks(x)) == {"未"}]
    no_formula_row = [x.key for x in S.items if not S.marks(x)]
    unresolved = [(x.key, rid, f, n) for x in S.items for rid, f, n in x.unresolved]
    # 定義・公理の項目への依存: 直接と `#print axioms`
    base_pairs = sorted({p for p in set(S.L) | set(S.A) | set(S.P) if kind_of[p[1]] != "論理式"},
                        key=lambda p: (S.order[p[0]], S.order[p[1]]))
    tab = {}
    for p in base_pairs:
        t = ("直接" if p in S.L else "") + ("+" if p in S.L and p in S.A else "") + ("#print axioms" if p in S.A else "")
        t = t or "どちらにも出ない"
        tab.setdefault(t, [0, 0])
        tab[t][0] += 1
        tab[t][1] += p in S.P
    L = []
    A = L.append
    # ---- English summary ----
    A("# Part II, the 139 numbered items: citations printed on the page and dependencies in the Lean proofs (B88)")
    A("")
    A("**Generated by `tools/print_vs_lean.py` from `docs/part_ii_statements/statements.json`, the ledgers (`docs/全数台帳`) and the "
      "Lean environment of every file under `phases/` and `others/`. Do not edit by hand.** For each of the 139 items of Part II "
      "(19 definitions, 9 axioms, 111 numbered formulae) this file sets side by side (A) the numbers that the 1921 page cites in "
      "the derivation of the item (“by (24.2) and (4)”) and (B) the other items whose Lean declarations occur directly in the "
      "statement or the proof of a Lean declaration of the item. It extends `docs/ISOLATED_TYPE_2012.md` (B79, 21 items) to all "
      "139 items and uses the same rules for deciding which declarations belong to an item. "
      "The Lean side records how the proofs in this repository are assembled: another proof of the same statement may use other "
      "items, so a pair found only on one side says nothing by itself about the mathematics, and nothing here is a reading of "
      "which numbers Keynes used. A dependency taken from `#print axioms` (indirect) is kept apart from a direct occurrence.")
    A("")
    A("| relation on the 139 items | pairs (citing item, cited item) |")
    A("|---|---|")
    A(f"| cited on the page (between the 139 items) | {len(S.P)} |")
    A(f"| used directly in a Lean declaration | {len(S.L)} |")
    A(f"| both | {len(by_cls[BOTH])} |")
    A(f"| page only | {len(by_cls[PAGE])} |")
    A(f"| Lean only | {len(by_cls[LEAN])} |")
    A(f"| Lean only, where every declaration used is a symbol (`PrI`, `Cons`: the probability function and the consistency predicate) | {lean_sym} |")
    A(f"| page only, where a declaration of the cited item is reached indirectly (through other declarations) | {page_reach} |")
    A("")
    A(f"Besides the {len(S.P)} pairs, the derivation of (23) cites “(iv.)” without a letter ({n_iv} place); it is listed apart "
      "because (iv.) as a whole is not one of the 139 items. "
      f"The complete lists are in `{base}_items.tsv` (one row per item), `{base}_edges.tsv` (one row per use) and "
      f"`{base}_decls.tsv` (the declarations counted under each item). The body below is in Japanese.")
    A("")
    # ---- 日本語 ----
    A("## この文書について")
    A("")
    A("- 作り方: `tools/print_vs_lean.py` が、頁の側のデータ `docs/part_ii_statements/statements.json`、台帳 (`docs/全数台帳/ch*.md`)、"
      "`phases/`・`others/` の全ファイルの Lean の環境から作る。手で直さない。数 (本数・組の数) はどれも道具の出力である。作り直しは末尾の「道具の使い方」。")
    A("- 対象: 第 II 部の定義 19・公理 9・論理式 111 の 139 項目の全部。`docs/ISOLATED_TYPE_2012.md` (B79) は、このうち 21 項目について同じことを並べた。"
      "項目の宣言の拾い方と、除く宣言の基準は、B79 のもの (同文書の 5 節) をそのまま使う (この道具は `tools/isolated_type.py` を読み込んで、その規則を呼ぶ)。")
    A("- 書いてあること: (A) 頁の事実: 項目の導きに Keynes が明記した番号 (`statements.json` の `cited_ids`。語句と folio は `citations`)。"
      "(B) Lean の事実: 項目の宣言の言明か証明に、ほかの項目の宣言が直接現れること。")
    A("- **断り。** (B) は、このリポジトリの Lean の証明がいまどう組まれているかの記録である。同じ言明を別の道筋で証明すれば、使う項目は変わりうる。"
      "「頁だけ」は「頁は番号を挙げるが、いまの Lean の証明はその項目の宣言を直接には使っていない」、"
      "「Lean だけ」は「頁は番号を挙げないが、いまの Lean の証明 (か言明) はその項目の宣言を使っている」という事実だけを言う。"
      "Keynes がその番号を用いたかどうかの読みは、この文書には書かない。"
      f"また、定理が 2 つの項目に入るとき ({len(S.shared)} 本) は両方の項目に数えて印を付けているので、Lean の直接の依存 {len(S.L)} 組のうち "
      f"{len(lean_shared)} 組は、この数え方だけで成り立つ (相手の項目にも入る定理による使用のほかに、使用が無い。一覧は 9 節)。")
    A("- 言葉づかい: 「Lean の証明では使われている」は、使う側の宣言の本体 (定理なら証明項) に、その宣言が直接現れること。"
      "「言明だけ」は、型 (定理の言明、公理の文) にだけ現れること。直接でない依存 (`#print axioms` に出る、使用関係をたどると着く) は、直接の依存と分けて書く。")
    A("")
    # ---- 1 ----
    A("## 1. 数え方")
    A("")
    A("- **項目と台帳の行。** 139 項目は `statements.json` の項目。項目の行は、台帳の「項目ID」欄がその項目である行 "
      f"(第 XII〜XVII 章) と、第 X 章 folio 120 の定義の一覧 (番号つきの再掲) の行。一覧の XI.・XII. は Independence・Irrelevance で、"
      "第 XII 章の番号では XIII・XIV なので、定義 XIII・XIV の行に数える (台帳 ch10-018・ch10-021 の備考に既記録。B79 と同じ扱い)。")
    A("- **項目の宣言。** B79 の規則 (台帳・写し・名前・docstring・判定欄・台帳の記録・同名・モデルの検算) で拾う。"
      "「台帳」「写し」のほかの規則で拾った宣言を項目に入れるか除くかは、B79 の 21 項目は `tools/isolated_type.py` の表 `ITEMS` をそのまま使い、"
      "残りの 118 項目はこの道具の表 `EXTRA`・`EXCLUDE` に書いてある (9 節)。規則で拾った宣言が表と過不足なく合わなければ、道具は止まる。")
    A(f"- **2 つ以上の項目に入る宣言。** 定理でない宣言 (def・公理・記号・構造体の欄) が、定義・公理の項目と論理式の項目の両方に入るときは、"
      f"定義・公理の項目の側だけに数える (論理式の行が定義の関係を再掲して同じ def を挙げている場合。{len(S.moved)} 本)。"
      f"定理が 2 つの項目に入るとき ({len(S.shared)} 本) は両方に入れ、その定理が相手の項目の宣言を使う場合も関係に数えて、一覧に印を付ける (9 節)。")
    A("- **Lean の直接の依存。** 項目 X の宣言 k (定理・定義・公理・構造体の欄) の言明か本体に、項目 Y (X と別) の宣言 d が直接現れるとき、"
      "「X は Y を直接使う」と数える (d が X の項目の宣言でもあるときは数えない)。Lean が自動で作る補助の定数は、それを使う宣言に畳む (B79 と同じ)。"
      "ほかの宣言を介した依存は数えない。")
    A(f"- **`#print axioms`。** 項目の宣言である定理について、Lean の `collectAxioms` の結果 (間接の依存を含む) に、ほかの項目の宣言 (公理・記号) が出るかどうかを、"
      f"直接の出現と分けて取る (8 節)。`collectAxioms` の結果は、dump の使用関係をたどった閉包に入る公理の全部と同じである (道具が {S.n_axiom_checked} 本の宣言で確かめ、合わなければ止まる)。")
    A("- **突き合わせ。** 組 (X, Y) を、頁が引き Lean も直接使う「両方」、頁は引くが Lean は直接使わない「頁だけ」、頁は引かないが Lean は直接使う「Lean だけ」に分ける。"
      "頁の側は、導きに明記された引用 (`cite`) だけを数え、言及 (`mention`) は数えない (7 節に別に挙げる)。")
    A("")
    # ---- 2 ----
    A("## 2. 139 項目の上の関係 (本数)")
    A("")
    A("| | 組の数 |")
    A("|---|---|")
    A(f"| 頁の引用 (139 項目のあいだ) | {len(S.P)} |")
    A(f"| Lean の直接の依存 | {len(S.L)} |")
    A(f"| **両方** | **{len(by_cls[BOTH])}** |")
    A(f"| **頁だけ** | **{len(by_cls[PAGE])}** |")
    A(f"| **Lean だけ** | **{len(by_cls[LEAN])}** |")
    A("")
    A(f"- 頁の引用は、ほかに (23) の導きの “(iv.)” (枝 (a)(b)(c) の指定なし) が {n_iv} か所ある。(iv.) の全体は 139 項目に入らないので、上の表の外に置く (6 節)。")
    A(f"- 「両方」{len(by_cls[BOTH])} 組のうち、Lean の側が言明だけのもの (証明項には現れない): {both_stmt} 組。")
    A(f"- 「頁だけ」{len(by_cls[PAGE])} 組のうち、X の宣言から使用関係をたどると Y の宣言に着くもの (ほかの宣言を介した依存): {page_reach} 組。"
      f"X の定理の `#print axioms` に Y の公理・記号が出るもの: {page_ax} 組。"
      f"Y の宣言が見える環境 (同じファイルか、import の先) に X の定理が 1 本も無いもの: {page_nosame} 組 (phases/ の各ファイルは互いを import しない)。")
    A(f"- 「Lean だけ」{len(by_cls[LEAN])} 組のうち、使われる宣言が記号 (確率の関数 `PrI`・整合の述語 `Cons`) だけのもの: {lean_sym} 組。"
      f"言明だけのもの: {lean_stmt} 組。")
    A("")
    A("相手の項目 (使われる側) の種類で分けた本数:")
    A("")
    A("| 使われる項目の種類 | 頁の引用 | Lean の直接の依存 | 両方 | 頁だけ | Lean だけ | Lean だけのうち記号だけ |")
    A("|---|---|---|---|---|---|---|")
    for kd in ("定義", "公理", "論理式"):
        A(f"| {kd} | {count(S.P, lambda p: kind_of[p[1]] == kd)} | {count(S.L, lambda p: kind_of[p[1]] == kd)} | "
          f"{count(by_cls[BOTH], lambda p: kind_of[p[1]] == kd)} | {count(by_cls[PAGE], lambda p: kind_of[p[1]] == kd)} | "
          f"{count(by_cls[LEAN], lambda p: kind_of[p[1]] == kd)} | "
          f"{count(by_cls[LEAN], lambda p: kind_of[p[1]] == kd and info[p]['symbol_only'])} |")
    A("")
    A("「Lean だけ」を、使われる項目ごとに数えたもの (多い順):")
    A("")
    A("| 使われる項目 | Lean だけの組 | 使われる宣言 |")
    A("|---|---|---|")
    per_y = {}
    for p in by_cls[LEAN]:
        per_y.setdefault(p[1], []).append(p)
    for y in sorted(per_y, key=lambda y: (-len(per_y[y]), S.order[y])):
        A(f"| {y} | {len(per_y[y])} | " + tails(w, sorted({d for p in per_y[y] for d in info[p]['targets']})) + " |")
    A("")
    # ---- 3 ----
    A("## 3. 項目ごとの表 (139 行)")
    A("")
    A("列の読み方: 「式の行の判定」は台帳の項目の行のうち式の行の判定の内訳。「項目の宣言」は種類ごとの本数 (写しを含む)。"
      "「頁が引く」は導きに明記された番号、「Lean が直接使う」は項目の宣言が言明か証明で直接使う、ほかの項目。"
      "「頁で引かれる」「Lean で使われる」は逆向き (12 項目を超えるときは数だけ)。全件は一覧のファイル。")
    A("")
    A("| 項目 | folio | 式の行の判定 | 項目の宣言 | 両方 | 頁だけ | Lean だけ | 頁で引かれる | Lean で使われる |")
    A("|---|---|---|---|---|---|---|---|---|")
    for x in S.items:
        key = x.key
        both = [y for y in S.out_page[key] if S.pairs[(key, y)] == BOTH]
        ponly = [y for y in S.out_page[key] if S.pairs[(key, y)] == PAGE]
        if any(a == key for a, _ in S.P_iv):
            ponly = ponly + ["(iv.) [枝の指定なし; 6 節]"]
        lonly = [y for y in S.out_lean[key] if S.pairs[(key, y)] == LEAN]
        A(f"| {key} | {'・'.join(str(f) for f in x.s['folios'])} | {S.marks_cell(x)} | {S.cats_cell(x.own)} | {names(both)} | {names(ponly)} | "
          f"{names(lonly)} | {names(S.in_page[key], 12)} | {names(S.in_lean[key], 12)} |")
    A("")
    # ---- 4 ----
    A(f"## 4. 頁だけ ({len(by_cls[PAGE])} 組): 頁は引くが、Lean の証明は直接には使わない")
    A("")
    A("列の読み方: 「X の定理」は項目 X の宣言である定理の本数。「Y が見える」は、そのうち、Y の項目の宣言が見える環境 (同じファイルか import の先) にある定理の本数。"
      "「たどると着く」は、X の項目の宣言のうち、使用関係をたどると Y の項目の宣言に着くものの本数 (ほかの宣言を介した依存)。"
      "「`#print axioms`」は、X の定理のうち、`#print axioms` に Y の項目の公理・記号が出るものの本数 (Y の項目に公理・記号の宣言が無いときは —)。")
    A("")
    A("| 引く項目 X | 引かれる項目 Y | 頁の語句 | X の定理 | Y が見える | たどると着く | `#print axioms` |")
    A("|---|---|---|---|---|---|---|")
    for p in by_cls[PAGE]:
        i = ind[p]
        A(f"| {p[0]} | {p[1]} | {phrases(S.P[p])} | {len(i['thms'])} | {len(i['same'])} | {len(i['reach'])} | "
          + (str(len(i['ax'])) if i['y_ax'] else "—") + " |")
    A("")
    reach_pairs = [p for p in by_cls[PAGE] if ind[p]["reach"]]
    A(f"「たどると着く」が 1 本以上ある {len(reach_pairs)} 組について、たどると着く宣言:")
    A("")
    for p in reach_pairs:
        A(f"- {p[0]} → {p[1]}: " + "、".join(f"{w.disp(k)} ({fline(w, k)})" for k in ind[p]["reach"]))
    A("")
    # ---- 5 ----
    A(f"## 5. Lean だけ ({len(by_cls[LEAN])} 組): 頁は番号を挙げないが、Lean の証明 (か言明) は使う")
    A("")
    A(f"列の読み方: 「使う宣言」は、項目 X の宣言のうち、Y の項目の宣言を直接使うもの (ファイル:行。{LIMIT_USERS} 本を超えるときは初めの {LIMIT_USERS} 本と残りの本数。"
      f"全件は `{base}_edges.tsv`)。「使い方」は、使う宣言のうち、証明 (本体) で使うものと、言明だけで使うものの本数。")
    A("")
    A("| 使う項目 X | 使われる項目 Y | 使われる宣言 | 使う宣言 (ファイル:行) | 使い方 |")
    A("|---|---|---|---|---|")
    for p in by_cls[LEAN]:
        i = info[p]
        us = sorted(i["users"], key=lambda k: (k[0], w.D[k]["line"]))
        cell = "、".join(f"{w.disp(k)} ({fline(w, k)})" for k in us[:LIMIT_USERS])
        if len(us) > LIMIT_USERS:
            cell += f" ほか {len(us) - LIMIT_USERS} 本"
        n_proof = len(i["proof_users"])
        how = "、".join(s for s in (f"証明 {n_proof}" if n_proof else "", f"言明だけ {len(us) - n_proof}" if len(us) - n_proof else "") if s)
        A(f"| {p[0]} | {p[1]} | {tails(w, i['targets'])} | {cell} | {how} |")
    A("")
    # ---- 6 ----
    A("## 6. (23) の導きの “(iv.)” (枝の指定なし)")
    A("")
    for a, c in S.P_iv:
        A(f"- 頁: {a} の導きに “{c['phrase']}” (folio {c['folio']})。“(iv.)” は枝 (a)(b)(c) の指定なしで印刷されている"
          + ("。頁画像で読んだ (11 節)" if int(c["folio"]) in PAGE_READ else "")
          + "。既記録: " + "、".join(iv_records(S, a, c)) + "。")
        for y in IV_BRANCHES:
            p = (a, y)
            d = "直接使う: " + "、".join(f"{w.disp(k)}" for k in info[p]["users"]) if p in S.L else "直接には使わない"
            ax = sorted({k for k, _ in S.A.get(p, [])})
            A(f"    - Lean: {a} の項目の宣言は {y} の項目の宣言を{d}。`#print axioms` に出る定理: {len(ax)} 本。")
    A("")
    # ---- 7 ----
    A("## 7. Lean の側で関係を持たない項目、宣言の無い項目、言及")
    A("")
    A(f"- どの項目からも使われず、どの項目も使わない項目 (Lean の直接の依存で): {len(isolated)} 個" + (" — " + "、".join(isolated) if isolated else "") + "。")
    for key in isolated:
        x = S.by_key[key]
        A(f"    - {key}: 項目の宣言 {S.cats_cell(x.own)} (" + "、".join(f"{w.disp(k)} ({fline(w, k)})" for k in sorted(x.own)) + ")。"
          f"式の行の判定: {S.marks_cell(x)}。頁の引用: 引く {len(S.out_page[key])}、引かれる {len(S.in_page[key])}。")
    A(f"- ほかの項目を直接使わない項目: {len(no_out)} 個 — " + names(no_out) + "。")
    A(f"- ほかのどの項目からも直接使われない項目: {len(no_in)} 個 — " + names(no_in) + "。")
    A(f"- 項目の宣言が 1 本も無い項目: {len(no_decl)} 個" + (" — " + "、".join(no_decl) if no_decl else "") + "。")
    A(f"- 式の行の判定が 未 だけの項目: {len(all_mi)} 個" + (" — " + "、".join(all_mi) if all_mi else "") + "。"
      f"式の行が無い項目 (参考・裸記号の行だけ): {len(no_formula_row)} 個" + (" — " + "、".join(no_formula_row) if no_formula_row else "") + "。")
    A(f"- 項目の宣言に定理 (証明のあるもの) が無い項目: {len(no_thm)} 個 — " + names(no_thm) + "。公理・記号・構造体の欄として置かれ、言明での使用だけが数えられる。")
    A("")
    ment_pairs = sorted(S.mentions, key=lambda p: (S.order[p[0]], S.order[p[1]]))
    A(f"頁が番号を言及するだけの箇所 (`statements.json` の `mentions`。引用に数えていない): 139 項目のあいだで {len(ment_pairs)} 組。")
    A("")
    A("| 言及する項目 | 言及される項目 | 頁の語句 | 頁の引用 | Lean の直接の依存 |")
    A("|---|---|---|---|---|")
    for p in ment_pairs:
        A(f"| {p[0]} | {p[1]} | {phrases(S.mentions[p])} | {'あり' if p in S.P else 'なし'} | {'あり' if p in S.L else 'なし'} |")
    A("")
    # ---- 8 ----
    A("## 8. 定義・公理の項目への依存: 直接の出現と `#print axioms`")
    A("")
    A("使われる側が定義・公理の項目である組について、Lean の依存をどちらから取れるかで分けた本数。"
      "「直接」は言明か証明に宣言が直接現れること、「`#print axioms`」は、項目の定理の `#print axioms` に相手の項目の公理・記号が出ること (間接の依存を含む)。"
      "def で置かれた定義 (`Certain`・`Independent` など) は公理ではないので `#print axioms` には出ない。")
    A("")
    A("| 取り方 | 組の数 | うち頁が引く組 |")
    A("|---|---|---|")
    for t in ("直接+#print axioms", "直接", "#print axioms", "どちらにも出ない"):
        if t in tab:
            label = {"直接+#print axioms": "直接にも `#print axioms` にも出る", "直接": "直接だけ", "#print axioms": "`#print axioms` だけ (間接)",
                     "どちらにも出ない": "どちらにも出ない (頁の引用だけ)"}[t]
            A(f"| {label} | {tab[t][0]} | {tab[t][1]} |")
    A("")
    A("頁が定義・公理を引く組の 1 本ずつ:")
    A("")
    A("| 引く項目 | 引かれる定義・公理 | 頁の語句 | 直接 | `#print axioms` に出る定理 |")
    A("|---|---|---|---|---|")
    for p in base_pairs:
        if p not in S.P:
            continue
        ax = sorted({k for k, _ in S.A.get(p, [])})
        y_ax = any(w.D[d]["kind"] == "axiom" for d in S.by_key[p[1]].own)
        direct = "なし"
        if p in S.L:
            i = info[p]
            direct = ("証明で" if i["proof_users"] else "言明だけで") + f" {len(i['users'])} 本 (" + tails(w, i["targets"]) + ")"
        A(f"| {p[0]} | {p[1]} | {phrases(S.P[p])} | {direct} | " + (f"{len(ax)} 本" if y_ax else "— (公理・記号の宣言なし)") + " |")
    A("")
    # ---- 9 ----
    # 区分 KIND_OTHERS_DIR で除いた宣言 (9 節の文の本数・ファイル・名前は、ここで数えたものから書く)
    od_rows = [(x.key, k, why) for x in S.items for k, why in x.excluded if S.excluded_kind(x, k, why) == KIND_OTHERS_DIR]
    od_decls = sorted({k for _, k, _ in od_rows})
    od_files = sorted({k[0] for k in od_decls})
    od_whys = [why for why in EXCLUDED_KIND if EXCLUDED_KIND[why] == KIND_OTHERS_DIR and any(y == why for _, _, y in od_rows)]
    not_phases = sorted(k for k in S.owner if not k[0].startswith("phases/"))
    if not_phases:
        die(f"項目の宣言に phases/ のほかの宣言が入っている (9 節の文と合わない): {not_phases[:5]}")
    if any(not f.startswith("others/") for f in od_files):
        die(f"区分「{KIND_OTHERS_DIR}」に others/ のほかのファイルの宣言がある: {od_files}")
    od_kind_ja = {RESTATED: "頁の文を、定理の仮定に受け取るために命題として書いた def", REPROVED: "その文を phase6c の上で証明し直した定理",
                  OPS_STMT: "項目の宣言の型を、記号の組を欄にもつ構造 `Ops` の上に命題として書いた def",
                  FROM_STMT: "項目の宣言の型を仮定に取って別の式を導く定理",
                  WITHOUT_STMT: "定義 X の左右どちらかの形を外した仮定の組から (51) が出ないことをモデルで示す定理"}
    A("## 9. 項目の宣言の拾い方 (B79 の 21 項目のほかの 118 項目)")
    A("")
    A("規則は `docs/ISOLATED_TYPE_2012.md` の 5 節「宣言の拾い方 (規則と結果)」と同じ (道具は `tools/isolated_type.py` の `Item.collect` を呼ぶ)。"
      "「台帳」「写し」のほかの規則で拾った宣言の仕分けは次のとおり。入れるのは、その番号の文を述べる宣言 (def・公理・構造体の欄。作用形・確実形・但し書き付き・逆向きなど、"
      "書き方の違うものを含む) と、その番号の式の定理 (名前がその番号の形のもの、同じ名前の別ファイルのもの)。"
      f"除くのは、{KIND_OTHER} (別の番号のもの)、{KIND_MODEL} (規則「{IT.MODEL_LABEL}」で拾う定理。B79 の裁定どおり一律)、"
      f"{KIND_MODEL_HAND} (有限のモデルの中の定理・モデルの集合の補題・公理の組から出ないことをモデルで示す定理。その項目の宣言を、たどった先でも使っていないことを道具が確かめる)、"
      f"{KIND_NOT_STMT} (記法の def、別の構造の上の書き直し)、"
      f"{KIND_OTHERS_DIR} (`others/` のファイル {len(od_files)} 本 — " + "、".join(f"`{f}`" for f in od_files)
      + f" — の宣言 {len(od_decls)} 本: " + "、".join(f"{od_kind_ja[y]} {len({k for _, k, z in od_rows if z == y})} 本" for y in od_whys)
      + "。項目の宣言に入れているのは phases/ の宣言だけで、others/ の宣言は 1 つも入れていない)。")
    A("")
    A("| 項目 | 台帳が指す | 写し | 規則で拾って入れた宣言 (ファイル; 拾い方) | 規則で拾って除いた宣言 (ファイル; 拾い方): 区分 |")
    A("|---|---|---|---|---|")
    b79_keys = {it["key"] for it in IT.ITEMS}
    n_ex = {k: 0 for k in EXCLUDED_KINDS}
    for x in S.items:
        for k, why in x.excluded:
            n_ex[S.excluded_kind(x, k, why)] += 1
        if x.key in b79_keys or (not x.extra and not x.excluded):
            continue

        def cell(keys):
            groups = {}
            for k in keys:
                groups.setdefault((IT.cat(w, k), k[1].split(".")[-1]), []).append(k)
            return groups

        ins = "<br>".join(
            f"{c} `{t}` (" + "・".join(f"`{IT.abbr_of(w, k[0])}`" for k in ks) + "; "
            + "・".join(l for l in IT.RULE_ORDER if any(l in x.how[k] for k in ks)) + ")"
            for (c, t), ks in sorted(cell(x.extra).items())) or "—"
        why_of = dict(x.excluded)
        outs = "<br>".join(
            f"{c} `{t}` (" + "・".join(f"`{IT.abbr_of(w, k[0])}`" for k in ks) + "; "
            + "・".join(l for l in IT.RULE_ORDER if any(l in x.how[k] for k in ks)) + "): "
            + "・".join(sorted({S.excluded_kind(x, k, why_of[k]) for k in ks}))
            for (c, t), ks in sorted(cell(why_of).items())) or "—"
        A(f"| {x.key} | {len(x.pointed)} 本 | {len(x.copies_of_pointed - set(x.pointed))} 本 | {ins} | {outs} |")
    A("")
    n_plain = sum(1 for x in S.items if x.key not in b79_keys and not x.extra and not x.excluded)
    A(f"- 118 項目のうち、「台帳」「写し」のほかに何も拾われなかった項目: {n_plain} 個。B79 の 21 項目の仕分けは `docs/ISOLATED_TYPE_2012.md` の 5 節。")
    A(f"- 除いた宣言 (139 項目の合計、項目ごとに数える): " + "、".join(f"{k} {n_ex[k]} 行" for k in EXCLUDED_KINDS)
      + f"。理由つきの全件は `{base}_decls.tsv` の「除いた」の行。")
    A("- 仕分けで決めたこと (B88 修正 r1 の裁定で、そのままでよいとされた): 定義 VI の逆向きの公理 `cons_of_pos` (docstring が「Def. VI の逆向き」と名指す) を定義 VI の項目の宣言に入れた。"
      "公理 (iii.) は、作用形 `ax_iii_op`・確実形 `ax_iii_true`・証拠の側の形 `ax_iii_ev`・但し書き付きの `ax_iii_taut`・量化子への拡張 `ax_iii_all` を、どれも公理 (iii.) の項目の宣言に入れた。"
      "第 I 部のファイルの `Irrelevant` (folio 55 の無関連) は、同じ名前の def として定義 XIV の項目の宣言に入れた。"
      "記法「⊃」の def `iimp` (phase10j) は、(16.1)・(16.3)・(17) の行の Lean 欄の括弧の中に名前が書かれているので拾われるが、"
      "行の定理の言明を書くのに使う記号で、その番号の式の定理ではないので、3 項目とも項目の宣言から除いた。")
    od_list = []
    for f in od_files:
        per_item = []
        for x in S.items:
            ks = [k for key, k, _ in od_rows if key == x.key and k[0] == f]
            if ks:
                per_item.append(tails(w, ks) + f" ({x.key})")
        od_list.append(f"`{f}` の" + "、".join(per_item))
    od_how = [l for l in IT.RULE_ORDER if any(l in S.by_key[key].how[k] for key, k, _ in od_rows)]
    A(f"- 仕分けで決めたこと (5 つ目。司令塔の裁定、B90 r1。B98 で、そのあとに足された `others/` のファイルの宣言にも同じ扱いを当てた): "
      f"`others/` の宣言のうち次の {len(od_decls)} 本 ({len(od_rows)} 行) は、規則「" + "」「".join(od_how) + "」で拾われるが、項目の宣言から除いた "
      f"(除いた区分「{KIND_OTHERS_DIR}」。区分の名は、この道具の中の仕分けの名)。"
      + "; ".join(od_list) + "。"
      "項目の宣言に入れているのは、台帳が指す宣言と、その写し・書き方の違うもので、`phases/` の検証の中に置かれたものだけである。"
      f"この {len(od_decls)} 本は、頁の文や項目の宣言の型から何が出るか・出ないかを調べるために `others/` で書かれたもの ("
      + "、".join(f"{od_kind_ja[y]} {len({k for _, k, z in od_rows if z == y})} 本" for y in od_whys)
      + ") なので、モデルの上の検算を一律に除いている (B79 修正 r2 の裁定) のと同じ扱いにした。理由つきの 1 本ずつは "
      f"`{base}_decls.tsv` の「除いた」の行。")
    A("")
    A(f"**台帳の Lean 欄の名前のうち、dump に宣言が無いもの**: {len(unresolved)} 件。")
    A("")
    for key, rid, f, n in unresolved:
        A(f"- {key} の行 {rid}: `{IT.abbr_of(w, f)}/{n}` — `{f}` に `{n}` の宣言が無い (Lean 欄の略号の並びに、この名前を宣言していないファイルが入っている)。")
    A("")
    A(f"**2 つの項目に入る定理**: {len(S.shared)} 本。")
    A("")
    for k, keys in S.shared:
        A(f"- {w.disp(k)} ({fline(w, k)}): " + "、".join(keys))
    A("")
    A(f"関係が、相手の項目にも入る定理による使用だけで成り立っている組: {len(lean_shared)} 組"
      + (" — " + "、".join(f"{a} → {b} ({S.pairs[(a, b)]})" for a, b in lean_shared) if lean_shared else "") + "。")
    A("")
    A(f"**定義・公理の項目の側だけに数えた宣言** (論理式の行も挙げている def): {len(S.moved)} 本。")
    A("")
    mv = {}
    for k, frm, to in S.moved:
        mv.setdefault((frm, to), []).append(k)
    for (frm, to), ks in mv.items():
        A(f"- {frm} の行が挙げるが {to} の側に数える: " + "、".join(w.disp(k) for k in ks))
    A("")
    # ---- 10 ----
    A("## 10. B79 の 21 項目との突き合わせ")
    A("")
    A(f"`{B79_DOC}` の 3 節の分類と、この道具の結果を比べる。確かめること: (1) 文書の分類が、いまの Lean ファイルから B79 の道具の決め方 (`isolated_type.Item`) で出る分類と同じ。"
      "(2) 項目の行 (B79 は番号の欄、この道具は項目 ID の欄で拾う) が同じ。(3) 項目の宣言が同じ。(4) 頁の引用の有無・引く項目が、B79 の表 `PRINT` と `statements.json` で同じ。"
      "(5) この道具が「使う定理」とした宣言が、B79 の道具の「使う宣言」にある。(6) 分類「両方で孤立」「導かれる」「証明の対象でない」の項目で、この道具の結果がそれと両立する。"
      "食い違いがあっても、この道具は B79 の文書を直さない。")
    A("")
    b79_ver, b79_same, b79_hash = b79_doc_version()
    b79_redo = B79_DOC_AT[2]
    if b79_same and b79_redo:
        A(f"比べた相手は、{b79_ver} の `{B79_DOC}` を、そのあとに {b79_redo} で作り直したものである "
          f"(リポジトリの {b79_ver} にあるファイルとは内容が違う。SHA-256 の初めの 12 桁 `{b79_hash[:12]}`)。"
          "下の食い違いの件数はこの作り直したファイルについてのもので、相手の文書がまた作り直されれば変わりうる。")
        b79_when = f"{b79_redo} で作り直した文書について "
    elif b79_same:
        A(f"比べた相手は、{b79_ver} の `{B79_DOC}` である (リポジトリの {b79_ver} にあるファイル。SHA-256 の初めの 12 桁 `{b79_hash[:12]}`)。"
          f"下の食い違いの件数は {b79_ver} の時点のもので、相手の文書が作り直されれば変わりうる。")
        b79_when = f"{b79_ver} の時点で "
    else:
        A(f"比べた相手は、いまリポジトリにある `{B79_DOC}` である (SHA-256 の初めの 12 桁 `{b79_hash[:12]}`。{b79_ver} にあったファイルとは内容が違う)。")
        b79_when = ""
    A("")
    A("| 項目 | B79 の文書の分類 | いまの Lean ファイルでの分類 (B79 の決め方) | 頁: 引く / 引かれる | Lean: この項目を使う項目 (うち定理で) | B79 の数え方での使う定理 (項目の外の全部) | 食い違い |")
    A("|---|---|---|---|---|---|---|")
    for r in b79_rows:
        diff = [n for n in r["notes"] if not n.startswith("定義・公理の項目の側に数えた")]
        A(f"| {r['key']} | {r['cls']} | {r['recomputed']} | {r['page_out']} / {r['page_in']} | {r['in_items_all']} ({r['in_items']}) | {r['b_users']} | "
          + ("<br>".join(diff) or "なし") + " |")
    A("")
    A(f"- 食い違い: {b79_when}{len(b79_bad)} 件。")
    for b in b79_bad:
        A(f"    - {b}")
    for r in b79_rows:
        if r["cls"] != r["recomputed"]:
            b = IT.Item(w, next(it for it in IT.ITEMS if it["key"] == r["key"]))
            A(f"    - {r['key']} を使う定理 (いまの Lean ファイルで、項目の外): " + "、".join(f"{w.disp(u)} ({fline(w, u)})" for u in b.ext_thm)
              + f"。`{B79_DOC}` が作られたあとに足されたファイルの定理が項目の宣言を使っていれば、文書の分類は古くなる。")
    A("- 「この項目を使う項目」は 139 項目のあいだの関係で、B79 の「使う定理」は項目に入らない定理 (補題・others/ の定理) も数えるので、後者のほうが大きい。")
    A("")
    regen = b79_regen(work)
    if regen is None:
        A("B79 の文書と一覧を、いまの Lean ファイルから B79 の道具で作り直す試しは、道具が止まったので比べていない。")
    else:
        A("参考: B79 の文書と一覧 4 本を、いまの Lean ファイルから B79 の道具 (`isolated_type.build`) で作り直したものと、リポジトリにあるものとの違い "
          "(作り直したものはどこにも書き出していない。B79 の 4 本は関門の検査に入っていない):")
        A("")
        A("| ファイル | 同じか | リポジトリの側だけにある行 | 作り直した側だけにある行 |")
        A("|---|---|---|---|")
        for path, same, minus, plus in regen:
            A(f"| `{path}` | {'同じ' if same else '違う'} | {minus} | {plus} |")
    A("")
    # ---- 11 ----
    A("## 11. 頁の側のデータの確かめ")
    A("")
    n_cite = sum(v[0] for v in S.by_folio.values())
    n_ment = sum(v[1] for v in S.by_folio.values())
    unread = sorted(f for f in S.by_folio if f not in PAGE_READ)
    A(f"頁の側は `{STATEMENTS}` をそのまま使う (引用 {n_cite} 件、言及 {n_ment} 件)。道具が確かめるのは、各項目の `cited_ids` と `citations` が合うこと、"
      "引用先が 139 項目か “(iv.)” に当たること、組の数が同ファイルの `counts` と合うこと (合わなければ止まる)。")
    A("")
    A(f"- 引用の語句と台帳の照合語: 引用 {n_cite} 件のうち、語句がその項目の同じ folio の行の「照合語」欄にそのままあるもの {S.phrase_hit} 件、"
      f"語句は無いが印刷の番号の字面はあるもの {S.number_hit} 件、どちらも無いもの {len(S.phrase_miss)} 件 "
      "(台帳の照合語は行の式の手がかりの語で、導きの語句を全部は載せていない。無いことは食い違いではない)。")
    if S.phrase_miss:
        uniq = list(dict.fromkeys((k, c["phrase"], c["folio"]) for k, c in S.phrase_miss))
        A(f"    - どちらも無いもの (語句で {len(uniq)} 種。1 つの語句が 2 つの番号を挙げるときは 2 件に数えている): "
          + "、".join(f"{k} “{ph}” (folio {f})" for k, ph, f in uniq) + "。")
    A(f"- 頁画像での読み直し (手の記録。道具の表 `PAGE_READ`): 引用・言及のある folio {len(S.by_folio)} 頁のうち {len(S.by_folio) - len(unread)} 頁を、"
      "この道具を作るときに 1921 年初版の頁画像で読み、その頁の引用・言及の語句が頁に印刷されていることを 1 件ずつ見た (違いは無かった)。"
      + ("読み直していない folio: " + "、".join(str(f) for f in unread) + "。" if unread else "読み直していない folio は無い。")
      + "第 X 章 folio 120 の定義の一覧 (XI. Independence・XII. Irrelevance) も頁画像で見た。")
    A("")
    A("| folio | 引用 | 言及 | 頁画像で読み直した |")
    A("|---|---|---|---|")
    for f in sorted(S.by_folio):
        A(f"| {f} | {S.by_folio[f][0]} | {S.by_folio[f][1]} | {'はい' if f in PAGE_READ else 'いいえ'} |")
    A("")
    # ---- 12 ----
    A("## 12. 道具の使い方")
    A("")
    A("```")
    A("python3 -I -B tools/print_vs_lean.py dump <作業dir> --seconds 380   # 終了コード 3 なら同じ命令をもう一度 (Lean を全ファイルに回す)")
    A(f"python3 -I -B tools/print_vs_lean.py render <作業dir> docs/{base}.md   # 文書と、同じ場所の一覧 3 本 (_items.tsv・_edges.tsv・_decls.tsv) を書く")
    A(f"python3 -I -B tools/print_vs_lean.py check  <作業dir> docs/{base}.md   # 4 本とも道具の出力と同じかを確かめる")
    A("python3 -I -B tools/print_vs_lean.py cands  <作業dir>                 # 規則で拾った宣言のうち、表に無いものを貼れる形で出す")
    A("```")
    A("")
    A(f"- 入力: `{STATEMENTS}` (頁の側)、台帳の項目の行の Lean 欄と章頭・章末の記録、`phases/` {sum(1 for f in w.files if f.startswith('phases/'))} 本と "
      f"`others/` {sum(1 for f in w.files if f.startswith('others/'))} 本の Lean ファイル、`tools/isolated_type.py` (規則と、21 項目の表)、この道具の表 `EXTRA`・`EXCLUDE`。")
    A(f"- dump が読んだ宣言: {len(w.decls)} 本 (位置を持つ定数)。139 項目の宣言: 延べ {sum(len(x.own) for x in S.items)} 本 (別々の宣言で {len(S.owner)} 本)。")
    A(f"- 一覧: `{base}_items.tsv` ({items_tsv.count(chr(10)) - 1} 行)、`{base}_edges.tsv` ({edges_tsv.count(chr(10)) - 1} 行)、`{base}_decls.tsv` ({decls_tsv.count(chr(10)) - 1} 行)。"
      "どれもタブ区切りで 1 行目が列の名前 (行数は 1 行目を除く)。")
    A("- dump は `tools/isolated_type.py` の dump と同じ断片を使い、`#print axioms` を取る名前だけを 139 項目ぶんに広げてある (その道具のファイルは変えず、読み込んだあとメモリの上で名前の並びを差し替える)。"
      "そのため、この道具の作業 dir は `tools/isolated_type.py` の `check` には使えない (見出しが合わず「dump が古い」で止まる)。")
    A("- `<作業dir>` は `build/` の下など、リポジトリに入らない場所に置く。元の Lean ファイル・台帳・`statements.json`・`tools/isolated_type.py` は書き換えない。")
    A("- 関門 `tools/check_all.sh` には入れていない (dump が Lean を全ファイルに回すため)。")
    A("")
    cl = [f"頁の引用 {len(S.P)} 組 (ほかに (iv.) {n_iv} か所)、Lean の直接の依存 {len(S.L)} 組",
          f"両方 {len(by_cls[BOTH])}、頁だけ {len(by_cls[PAGE])}、Lean だけ {len(by_cls[LEAN])}",
          f"Lean だけのうち記号だけ {lean_sym}、言明だけ {lean_stmt}; 両方のうち言明だけ {both_stmt}",
          f"頁だけのうち: たどると着く {page_reach}、#print axioms に出る {page_ax}、Y が見える定理が無い {page_nosame}",
          "定義・公理への依存の取り方: " + "、".join(f"{t} {v[0]} (頁が引く {v[1]})" for t, v in sorted(tab.items())),
          f"Lean で関係を持たない項目 {len(isolated)}: {'、'.join(isolated)}",
          f"宣言の無い項目 {len(no_decl)}、式の行が 未 だけの項目 {len(all_mi)}、式の行が無い項目 {len(no_formula_row)}: {'、'.join(no_formula_row)}",
          f"定理の無い項目 {len(no_thm)}: {'、'.join(no_thm)}",
          f"dump に無い台帳の名前 {len(unresolved)}: " + "、".join(f"{rid} {IT.abbr_of(w, f)}/{n}" for _, rid, f, n in unresolved),
          f"2 つの項目に入る定理 {len(S.shared)}、定義・公理の側に数えた宣言 {len(S.moved)}、重なる定理だけで成り立つ組 {len(lean_shared)}",
          "除いた宣言: " + "、".join(f"{k} {n_ex[k]}" for k in EXCLUDED_KINDS),
          f"`#print axioms` と閉包の一致を確かめた宣言 {S.n_axiom_checked}",
          f"引用の語句と照合語: 語句あり {S.phrase_hit}、番号の字面だけ {S.number_hit}、どちらも無い {len(S.phrase_miss)}; "
          f"頁画像で読み直していない folio {len(unread)}",
          "B79 の 4 本の作り直しとの違い (リポジトリだけ/作り直しだけ の行): "
          + ("比べていない" if regen is None else "、".join(f"{os.path.basename(p)} {'同じ' if s else f'{m}/{q}'}" for p, s, m, q in regen)),
          f"B79 との食い違い ({b79_when or 'いまの文書で '}相手の SHA-256 {b79_hash}) {len(b79_bad)}: " + " / ".join(b79_bad)]
    texts = {".md": "\n".join(L), "_items.tsv": items_tsv, "_edges.tsv": edges_tsv, "_decls.tsv": decls_tsv}
    return texts, "\n".join(cl)


def do_render(work, out, check):
    if not out.endswith(".md"):
        die("文書の名前は .md で終わること")
    stem = out[:-3]
    texts, counts = build(work, os.path.basename(stem))
    rc = 0
    for suffix, text in texts.items():
        path = stem + suffix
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
    print(counts)
    return rc


def do_cands(work):
    w = IT.World(work)
    n = 0
    for s, it, rows in item_specs(load_statements(), w.rows):
        try:
            PItem(w, s, it, rows)
        except SystemExit:
            n += 1
    print(f"cands: 表と合わない項目 {n}")
    return 1 if n else 0


def main(argv):
    if len(argv) < 3:
        print(__doc__)
        return 2
    cmd, work = argv[1], argv[2]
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
        return IT.do_dump(work, rest, seconds, force)
    if cmd == "cands":
        return do_cands(work)
    if cmd in ("render", "check"):
        if len(argv) != 4:
            print(__doc__)
            return 2
        return do_render(work, argv[3], cmd == "check")
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
