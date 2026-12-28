#!/usr/bin/env python3
"""latex_part_ii — 全数台帳 ch10〜ch17 (第 II 部) の「転記 (印刷どおり)」の欄を LaTeX に組む。

入力: docs/全数台帳/ch10.md〜ch17.md の表と章頭の記録、docs/COLLATION_INDEX_1921.md。
出力: docs/latex_part_ii/ch10.tex〜ch17.tex と、それを束ねる main.tex (XeLaTeX か LuaLaTeX 用)、README.md。
      出力は入力だけで決まる (日付・乱数・環境に依らない)。何度回しても同じ。
      PDF は作らない (組版は TeX のある別の環境でする)。この道具がするのは .tex の静的な検査まで。
台帳・COLLATION・既存の道具は読むだけで、書き換えない。

使い方 (リポジトリの根で):
  python3 -I -B tools/latex_part_ii.py --write        docs/latex_part_ii/ に書く
  python3 -I -B tools/latex_part_ii.py --check        書かずに、(1) 作り直しとバイト一致、(2) 往復の検査、
                                                      (3) 出どころの検査、(4) TeX の形の検査、(5) 上書きの一覧と
                                                      頁との見比べの記録の検査 をする (違えば終了コード 1)
  python3 -I -B tools/latex_part_ii.py --rules        変換の規則の一覧を出す
  python3 -I -B tools/latex_part_ii.py --report       章ごとの行数 (組んだ・上書きした・未変換)・未変換の行・
                                                      英語の注の当たり方・飛ばした注の一覧を出す
  python3 -I -B tools/latex_part_ii.py --overrides    上書きの一覧 (行 ID・folio・頁のとおりの LaTeX・根拠の画像) を出す
  python3 -I -B tools/latex_part_ii.py --compare      頁の画像と全行を見比べた頁の、行ごとの結果と、長い横線の位置を出す
  python3 -I -B tools/latex_part_ii.py --dots         転記に積の点のある行の全部 (行 ID・folio・頁での高さ・直したかどうか・見た枠)
  python3 -I -B tools/latex_part_ii.py --measure DIR  長い横線の左右の端を、DIR にある原寸の頁画像 (folio_NNN.png) から
                                                      測り直して表 RULE_POS と比べる (画像はリポジトリの外)
  python3 -I -B tools/latex_part_ii.py --provenance   出力に載る日本語の出どころの一覧を出す
  python3 -I -B tools/latex_part_ii.py --sample SEED  頁との見比べに使う行を章ごとに無作為に選んで出す (10% 以上、各章 10 行以上)
  python3 -I -B tools/latex_part_ii.py --diff-tag TAG 「転記」の欄を git のタグ TAG の台帳と比べる (git show だけを使う)

=== 対象の行の決め方 (台帳の「式/記法」の欄で機械的に決める) ===
  式・記法・裸記号 … 組む。裸記号の行は台帳の集計で数えない行 (補則 1) だが、印刷にある記号の転記なので載せる
                     (種別はそのまま表示する)。式番号の付いた定義・公理の行は 式 の行に入っている。
  参考             … 式として組まない (語による言明の要約・脚注の番号範囲で、印刷の式の転記ではない)。
                     行は一覧に残し、転記の欄をそのまま載せて「未変換」に数える。

=== 変換の規則 (転記の欄の書き方 → LaTeX) ===
規則に当てはまらない行は推定で組まず、「未変換」にする (転記の欄をそのまま載せる)。
 R1  英字 1 字                → そのまま (数式の斜体)。字体の別は転記に無いので区別しない。
 R2  英字の並び               → 語の表 WORDS にある語 (前が行頭・空白・開き括弧・引用符、後ろが行末・空白・句読点・
                                閉じ括弧のとき) は \\KT{…} (= \\text{…}、前後で行を折れる)。隣の空白も中に入れる。
                                log は \\log。
                                それ以外は変数の並置としてそのまま。4 字以上で a b c d e h x 以外の字を含む並びは、
                                語か並置か決められないので未変換。"a minimum" の a、"etc." "i.e." "Prob." は語。
 R3  ギリシャ字               → \\gamma \\delta \\epsilon (ϵ; 印刷の形) … \\phi (ϕ; 印刷の形) \\psi \\omega。Σ → \\sum、Π → \\prod。
 R4  下付きの字 ₁ ₂ ₙ ᵣ ᵢ     → _1 _2 _n _r _i (波括弧なし)。2 字以上続くときは _{{…}}。
     ASCII の _s              → _{s} (波括弧つき 1 字)。 ASCII の _{…} → _{…} (中身を同じ規則で変換)。
 R5  上付きの字 ² ³ ⁿ ᵐ ʰ …   → ^2 ^3 ^n ^m ^h … (波括弧なし)。2 字以上続くとき (⁶⁸、ᵗʰ) は ^{{…}}。
     ASCII の ^q、^{…}        → ^{q}、^{…}。脚注番号の ¹ ² も同じ (印刷の位置のまま上付き)。
     {aʰb} の ʰ は上付きの h として組む (波括弧は \\{ \\})。
 R6  ′ ″ ‴                    → ' '' '''。
 R7  バー: ā ȳ、字 + U+0304    → \\bar{a} \\bar{y} \\bar{h}。二重のバー (ā̄) は \\bar{\\bar{a}}。
     (X の上にバー)            → \\KBarOver{X} (= \\overline{X}; 注記の丸括弧は印刷の字ではないので組まない)。
     X (上にバー)              → 横線の下の字の並びの直後に置く注記。横線の左の端は転記に書かれておらず (備考にある)、
                                規則では組めない。頁の画像で範囲を確かめた行は上書きの一覧 OVERRIDES で組む。
                                確かめていない行は未変換。
 R8  分数: X/Y (分数)          → \\KFrac{X}{Y} (= \\frac)。 X/Y (分数: 上 X 下 Y) → \\KFracUL{X}{Y}。
     P X/Y (分数の前に P)      → \\KFracPre{P}{X}{Y}。 ½ ¼ ⅖ ⅗ → \\tfrac{1}{2} … 。
     それ以外の / と ÷ は 1 行のまま (/ → /、÷ → \\div)。台帳は積み上げた分数を ÷ または / と丸括弧で
     1 行に書く。どの丸括弧が印刷の字で、どれが転記の便宜かは転記から決められないので、分数の形に戻さない。
 R9  関係・演算の記号         → = + < > はそのまま、− → -、≠ \\neq、≡ \\equiv、≤ \\leq、≥ \\geq、⩽ \\leqslant、
                                ⩾ \\geqslant、≮ \\nless、⋚ \\lesseqgtr (上が <、下が > の活字)、⋛ \\gtreqless、
                                ∝ \\propto、⊃ \\supset、∴ \\therefore、
                                ± \\pm、∓ \\mp、÷ \\div、· \\cdot、⇒ \\Rightarrow、∫ \\int、√ \\surd (丸括弧はそのまま)、
                                ∣ \\vert、… \\ldots、⋮ \\vdots。
 R10 積の点「 . 」            → 前が空白か行頭、後ろが空白か行末の . は \\mathbin{.}。それ以外の . は句点としてそのまま。
 R11 括弧・句読点             → ( ) [ ] , ; : ! / はそのまま。{ } → \\{ \\} (ASCII の _ ^ の直後の波括弧は R4・R5)。
 R12 引用符・ダッシュ ‘ ’ “ ” — → \\KT{} の中にそのまま。
 R13 空白                     → そのまま (数式の中の空白は TeX が無視する)。制御綴りの直後には区切りの空白を 1 つ置く。
 R14 表示・行内               → 台帳の「種別」が 表示 の行は \\displaystyle、行内 の行は本文の大きさで組む。
 上のどれにも当たらない字・注記 (日本語の注記など) を含む行は未変換。

=== 上書きの一覧 (式は頁の印刷を優先する) ===
 規則では頁のとおりに組めない行を、頁の画像のとおりに組む。種類は 3 つ。
   scope   … 転記が長い横線を「(上にバー)」と書く行 (範囲は備考にある)。横線の端を頁のとおりに組む。
   layout  … 転記は頁と同じ字だが、1 行の書き方では分数の並びを読み分けられない行。頁のとおり積み上げた分数に組む。
   differs … 台帳の転記が頁の印刷と違うと分かった行。台帳は直さず、ここで頁のとおりに組む (B82 で台帳を頁に合わせて
             直したので、今は 0 行)。
 表 OVERRIDES に、行 ID・folio・頁のとおりの LaTeX・根拠にした画像 (原寸の頁画像の名前と切り抜きの枠)・一覧を
 作ったときの台帳の転記を持つ。上書きした行には、式の下に、頁の画像で見たことの英語の注と、台帳の転記の欄そのものを
 載せる。
 上書きした行の検査: (a) .tex の式が表の LaTeX と 1 字ずつ同じ、(b) 台帳の転記が一覧を作ったときのままである
 (変わっていたら止まる。上書きを見直す)、(c) 上書きの LaTeX から上書きの分 (長いバー、細い空白) を取り除くと、
 台帳の転記を規則で変換したものと同じになる (free の行はこの突き合わせをしない。転記に読み替えを当ててから比べる
 行は、表の edit に読み替えを書く)。
 長い横線 (否定の長いバー) は、頁で横線の下にある字だけを \\overline の中に入れる。始まりと終わりの位置 (原寸画像の
 画素) は表 RULE_POS に持ち、式に長いバーのある行がすべてこの表にあることを検査する。横線の下の字は転記と同じで
 位置だけがずれている行は、式を規則で組んだまま、表 PAGE_NOTES の英語の注を足す。

=== 往復の検査 ===
 出力した .tex を読み直し、\\KFormI{…}・\\KFormD{…} の中の LaTeX を、変換とは別に書いた逆向きの表
 (INV_SYM など) で転記の書き方に戻して、台帳の「転記」の欄と 1 字ずつ比べる。「既存の Lean」(判定・定理名)・
 「備考」・「照合語」の欄も、.tex から戻した文字列を台帳の欄と 1 字ずつ比べる。
 上書きした行は往復の検査に入れず、上の (a)〜(c) で別枠に数える。
 往復の検査は台帳の転記との一致しか見ない。転記そのものの欠け (頁にあって転記に無い字・バー) は、頁の画像との
 見比べでしか見つからない。全行を頁の画像と見比べた頁は、表 PAGE_COMPARE に行の範囲と結果を持つ。

=== 英語の注 ===
 台帳の備考 (と判定の欄) にある、印刷の形・判読・欠け・印刷の引用番号についての注は、表 PRINT_NOTES で短い英語に
 して式の脇に置く。備考の日本語はそのまま下に載る。
 引き金の語 (NOTE_TRIGGER) があって表 PRINT_NOTES に当たらない断片は、次のどちらかになる。
  (a) 表 NOTE_SKIP に当たる … 印刷の形の注ではない (Lean の前提の補い方、判定の経緯、Gutenberg の転記、印刷形の反例の
      名前など) として英語にしない。--report の「飛ばした注」に行 ID つきで全部出す。
  (b) どちらにも当たらない … --report の「英語にしていない注」に出す (0 個でなければ表を直す)。
 引き金の語を含まない備考は機械では拾えない。✎ の行と「所見候補」と書かれた行の備考は人が全部読み、印刷の字の欠け・
 誤りを言う注は PRINT_NOTES に入れた。
"""
import json
import os
import re
import subprocess
import sys

sys.dont_write_bytecode = True

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEDGER_DIR = os.path.join("docs", "全数台帳")
COLLATION = os.path.join("docs", "COLLATION_INDEX_1921.md")
OUT_DIR = os.path.join("docs", "latex_part_ii")
CHAPTERS = list(range(10, 18))
# この一覧を作った台帳の版 (git のタグ)。作り直すときに書き換える。--diff-tag LEDGER_TAG で違いを確かめられる。
# LEDGER_AFTER は、そのタグのあとに台帳に入った直しで、まだタグの付いていないもの (無ければ空)。
LEDGER_TAG = "v1.48"
LEDGER_AFTER = ("B90 の直し (ch11 の章頭の記録の 1 文と ch14-039 の備考の語を言い換えた。ch12-026・027 の判定の欄の"
                "ファイルの略号の並びを、宣言のあるファイルだけにした。転記の欄は変えていない)")
LEDGER_VER = LEDGER_TAG + (" に " + LEDGER_AFTER + " を入れたもの" if LEDGER_AFTER else "")

C_ID, C_FOLIO, C_SEC, C_POS, C_DISP, C_NUM = "行ID", "folio", "§", "位置", "種別", "番号"
C_T, C_KIND, C_CITE, C_RE, C_LEAN, C_ANCHOR, C_NOTE = (
    "転記 (印刷どおり)", "式/記法", "引用元", "再掲", "既存の Lean", "照合語", "備考")
KIND_SET = ("式", "記法", "裸記号")          # 組む行
KIND_REF = "参考"                            # 組まない行
MARKS = ("✓", "≈", "✎", "定", "未", "外")
MARK_KEY = {"✓": "ok", "≈": "eq", "✎": "err", "定": "def", "未": "mi", "外": "ext"}
BAR = "̄"


# --------------------------------------------------------------------------------------
# 台帳・COLLATION の読み込み
# --------------------------------------------------------------------------------------
def read_text(rel):
    with open(os.path.join(ROOT, rel), encoding="utf-8") as f:
        return f.read()


def parse_ledger(text, ch):
    """(題, 章頭の記録 [(ラベル, 本文)], 行 [dict], 台帳の集計表 {区分: 本数})"""
    lines = text.split("\n")
    title = lines[0].split("— ", 1)[1].strip()
    records, rows, totals = [], [], {}
    head = None
    in_table = False
    in_totals = False
    for ln in lines[1:]:
        if ln.startswith("| " + C_ID):
            head = [c.strip() for c in ln.split("|")[1:-1]]
            in_table = True
            continue
        if in_table and re.match(r"\| ch\d\d-\d+ ", ln):
            cells = [c.strip() for c in ln.split("|")[1:-1]]
            if len(cells) != len(head):
                raise SystemExit(f"ch{ch}: 列の数が合わない: {ln[:60]}")
            rows.append(dict(zip(head, cells)))
            continue
        if ln.startswith("## "):
            in_table = False
            in_totals = ln.strip() == "## 集計"
            continue
        if in_totals:
            m = re.match(r"\| (.+?) \| (\d+) \|$", ln)
            if m:
                totals[m.group(1)] = int(m.group(2))
            elif ln.startswith("(") or ln.startswith("folio"):
                in_totals = False
            continue
        if head is None:
            if ln.startswith("- "):
                body = ln[2:]
                m = re.match(r"(.+?)(?= \(|（|:|：)", body)
                records.append([m.group(1).strip() if m else body, body])
            elif ln.startswith("  ") and records:
                records[-1][1] += "\n" + ln
    return title, records, rows, totals


def parse_collation(text):
    """行別の表 [(章, 定理, folio, Phase, 分類, 注記)]、6c の表、† の段落と項目、撤回の項目。"""
    sect = None
    main, sixc, dagger, retract = [], [], [], []
    for ln in text.split("\n"):
        if ln.startswith("## "):
            sect = ln[3:]
            continue
        if sect is None:
            continue
        if ln.startswith("|") and not ln.startswith("|---") and not ln.startswith("| 章"):
            cells = [c.strip() for c in ln.split("|")[1:-1]]
            if sect == "行別" and len(cells) == 6:
                main.append(tuple(cells))
            elif sect.startswith("6c ") and len(cells) == 6:
                sixc.append(tuple(cells))
        elif sect == "行別" and (ln.startswith("† ") or ln.startswith("- **F-B77")):
            dagger.append(ln[2:] if ln.startswith("- ") else ln)
        elif sect == "撤回" and ln.startswith("- "):
            retract.append(ln[2:])
    return main, sixc, dagger, retract


# --------------------------------------------------------------------------------------
# 転記 → LaTeX (数式)
# --------------------------------------------------------------------------------------
class Unconv(Exception):
    def __init__(self, key, detail=""):
        super().__init__(key)
        self.key, self.detail = key, detail


WORDS = set("""If Lower Prob Upper all always and answer any are arguments as asserts at be between black both by
case conversely correct decreases equal equivalent etc exists finally first gives greater greatest have heads if in
inconsistent increases independent irrelevant is it least less lie lies limits minimum much must nearly negative
not of or positive probability question reply same second sign terms th than the then this to toss twice unity
unless vanish we where whichever white""".split())
PHRASES = ("etc.", "i.e.", "Prob.")
JUXTA_OK = set("abcdehx")
SUB = {"₀": "0", "₁": "1", "₂": "2", "₃": "3", "ₙ": "n", "ᵢ": "i", "ᵣ": "r"}
SUP = {"¹": "1", "²": "2", "³": "3", "⁴": "4", "⁶": "6", "⁸": "8", "ⁿ": "n", "ᵐ": "m", "ʰ": "h", "ʳ": "r",
       "ʸ": "y", "ˡ": "l", "ᵗ": "t"}
PRIME = {"′": "'", "″": "''", "‴": "'''"}
GREEK = {"γ": "gamma", "δ": "delta", "ε": "epsilon", "η": "eta", "θ": "theta", "λ": "lambda", "μ": "mu",
         "ν": "nu", "ρ": "rho", "σ": "sigma", "τ": "tau", "υ": "upsilon", "φ": "phi", "ψ": "psi", "ω": "omega"}
SYM = {"−": "-", "≠": "\\neq ", "≡": "\\equiv ", "≤": "\\leq ", "≥": "\\geq ", "⩽": "\\leqslant ",
       "⩾": "\\geqslant ", "≮": "\\nless ", "⋚": "\\lesseqgtr ", "⋛": "\\gtreqless ", "∝": "\\propto ",
       "⊃": "\\supset ",
       "∴": "\\therefore ", "±": "\\pm ", "∓": "\\mp ", "÷": "\\div ", "·": "\\cdot ", "⇒": "\\Rightarrow ",
       "∫": "\\int ", "√": "\\surd ", "∣": "\\vert ", "…": "\\ldots ", "⋮": "\\vdots ", "Σ": "\\sum ",
       "Π": "\\prod ", "½": "\\tfrac{1}{2}", "¼": "\\tfrac{1}{4}", "⅖": "\\tfrac{2}{5}", "⅗": "\\tfrac{3}{5}"}
LITERAL = set("()[],;:!/=+<>0123456789")
TEXTCH = set("‘’“”—")
PRECOMP = {"ā": "a", "ȳ": "y"}
CJK = re.compile(r"[　-ヿ一-鿿＀-￯]")
PUA0 = 0xE000


def match_brace(s, i):
    """s[i] == '{' に対応する '}' の位置 (\\{ \\} は数えない)。"""
    depth = 0
    k = i
    while k < len(s):
        if s[k] == "\\":
            k += 2
            continue
        if s[k] == "{":
            depth += 1
        elif s[k] == "}":
            depth -= 1
            if depth == 0:
                return k
        k += 1
    raise Unconv("char", "波括弧が閉じていない")


def is_single_atom(s):
    """1 字 (+ バー) か。"""
    return len(s) >= 1 and all(c == BAR for c in s[1:]) and s[0] != BAR


def conv_math(s):
    """転記の文字列 → LaTeX (数式モードの中身)。規則に当たらなければ Unconv。"""
    frags = {}

    def put(tex):
        ch = chr(PUA0 + len(frags))
        frags[ch] = tex
        return ch

    if "(上にバー)" in s:
        raise Unconv("barscope")
    # (X の上にバー)
    tag = " の上にバー)"
    while tag in s:
        idx = s.index(tag)
        depth, j = 0, idx - 1
        while j >= 0:
            if s[j] == ")":
                depth += 1
            elif s[j] == "(":
                if depth == 0:
                    break
                depth -= 1
            j -= 1
        if j < 0:
            raise Unconv("annot", "の上にバー の開き括弧が無い")
        s = s[:j] + put("\\KBarOver{" + conv_math(s[j + 1:idx]) + "}") + s[idx + len(tag):]
    # 分数の注記
    simple = r"([^\s/()]+)/([^\s/()]+)"

    def frac_pre(m):
        if m.group(1) != m.group(4):
            raise Unconv("annot", "分数の前に の字が合わない")
        return put("\\KFracPre{%s}{%s}{%s}" % (conv_math(m.group(1)), conv_math(m.group(2)), conv_math(m.group(3))))

    def frac_ul(m):
        if (m.group(1), m.group(2)) != (m.group(3), m.group(4)):
            raise Unconv("annot", "分数: 上 下 の字が合わない")
        return put("\\KFracUL{%s}{%s}" % (conv_math(m.group(1)), conv_math(m.group(2))))

    s = re.sub(r"(?<!\S)(\S+) " + simple + r" \(分数の前に (\S+)\)", frac_pre, s)
    s = re.sub(r"(?<!\S)" + simple + r" \(分数: 上 (\S+) 下 (\S+)\)", frac_ul, s)
    s = re.sub(r"(?<!\S)" + simple + r" \(分数\)",
               lambda m: put("\\KFrac{%s}{%s}" % (conv_math(m.group(1)), conv_math(m.group(2)))), s)
    if CJK.search(s):
        raise Unconv("annot")
    return conv_linear(s, frags)


def conv_linear(s, frags):
    toks = []   # (種類, 文字列): 'tex' / 'text' / 'sp'
    n = len(s)
    i = 0

    def bars_after(k):
        b = 0
        while k + b < n and s[k + b] == BAR:
            b += 1
        return b

    def word_ok(i0, j0):
        prev = s[i0 - 1] if i0 > 0 else ""
        nxt = s[j0] if j0 < n else ""
        return (prev == "" or prev in " (‘“") and (nxt == "" or nxt in " .,;:)’”")

    while i < n:
        c = s[i]
        if c in frags:
            toks.append(("tex", frags[c]))
            i += 1
            continue
        if c == " ":
            toks.append(("sp", " "))
            i += 1
            continue
        prev = s[i - 1] if i > 0 else ""
        if not (prev.isascii() and prev.isalpha()):
            ph = next((p for p in PHRASES if s.startswith(p, i)), None)
            if ph:
                toks.append(("text", ph))
                i += len(ph)
                continue
        if c.isascii() and c.isalpha() or c in PRECOMP or c in GREEK:
            b = bars_after(i + 1)
            if b or c in PRECOMP:
                base = PRECOMP.get(c, c)
                base = "\\" + GREEK[base] + " " if base in GREEK else base
                k = b + (1 if c in PRECOMP else 0)
                toks.append(("tex", "\\bar{" * k + base + "}" * k))
                i += 1 + b
                continue
            if c in GREEK:
                toks.append(("tex", "\\" + GREEK[c] + " "))
                i += 1
                continue
            j = i
            while j < n and s[j].isascii() and s[j].isalpha() and not bars_after(j + 1):
                j += 1
            if j == i:      # 次の字にバーが付く (上で処理済みのはず)
                raise Unconv("char", "バーの付き方")
            run = s[i:j]
            if run == "a" and s.startswith(" minimum", j) and prev == " ":
                toks.append(("text", run))
            elif run in WORDS and word_ok(i, j) and not (run == "th" and prev != " "):
                toks.append(("text", run))
            elif run == "log":
                toks.append(("tex", "\\log "))
            elif len(run) >= 4 and not set(run) <= JUXTA_OK:
                raise Unconv("word", run)
            else:
                toks.append(("tex", run))
            i = j
            continue
        if c in SUB or c in SUP:
            tab, mark = (SUB, "_") if c in SUB else (SUP, "^")
            j = i
            while j < n and s[j] in tab:
                j += 1
            body = "".join(tab[x] for x in s[i:j])
            toks.append(("tex", mark + body if len(body) == 1 else mark + "{{" + body + "}}"))
            i = j
            continue
        if c in "_^":
            if i + 1 >= n:
                raise Unconv("char", "行末の " + c)
            if s[i + 1] == "{":
                k = match_brace(s, i + 1)
                inner = s[i + 2:k]
                if is_single_atom(inner) or inner == "":
                    raise Unconv("collision", s[i:k + 1])
                toks.append(("tex", c + "{" + conv_linear(inner, frags) + "}"))
                i = k + 1
            else:
                b = bars_after(i + 2)
                atom = s[i + 1:i + 2 + b]
                if atom[0] in " _^{}":
                    raise Unconv("char", "_ ^ の後ろ")
                toks.append(("tex", c + "{" + conv_linear(atom, frags) + "}"))
                i += 2 + b
            continue
        if c in PRIME:
            if i + 1 < n and s[i + 1] in PRIME:
                raise Unconv("collision", "プライムの連続")
            toks.append(("tex", PRIME[c]))
        elif c in SYM:
            toks.append(("tex", SYM[c]))
        elif c in LITERAL:
            toks.append(("tex", c))
        elif c == "{":
            toks.append(("tex", "\\{"))
        elif c == "}":
            toks.append(("tex", "\\}"))
        elif c == ".":
            before = i == 0 or s[i - 1] == " "
            after = i + 1 == n or s[i + 1] == " "
            toks.append(("tex", "\\mathbin{.}" if before and after and n > 1 else "."))
        elif c in TEXTCH:
            toks.append(("text", c))
        else:
            raise Unconv("char", "U+%04X" % ord(c))
        i += 1
    # 語と、その隣の空白を \text{} にまとめる
    out = []
    k = 0
    while k < len(toks):
        if toks[k][0] == "tex":
            out.append(toks[k][1])
            k += 1
            continue
        j = k
        while j < len(toks) and toks[j][0] in ("sp", "text"):
            j += 1
        seg = toks[k:j]
        if any(t[0] == "text" for t in seg):
            out.append("\\KT{" + "".join(t[1] for t in seg) + "}")
        else:
            out.append("".join(t[1] for t in seg))
        k = j
    return "".join(out)


# --------------------------------------------------------------------------------------
# LaTeX → 転記 (往復の検査用。上の表を逆に引かず、別に書いた表で戻す)
# --------------------------------------------------------------------------------------
INV_SYM = {
    "neq": "≠", "equiv": "≡", "leq": "≤", "geq": "≥", "leqslant": "⩽", "geqslant": "⩾", "nless": "≮",
    "lesseqgtr": "⋚", "gtreqless": "⋛", "propto": "∝", "supset": "⊃", "therefore": "∴", "pm": "±", "mp": "∓", "div": "÷",
    "cdot": "·", "Rightarrow": "⇒", "int": "∫", "surd": "√", "vert": "∣", "ldots": "…", "vdots": "⋮",
    "sum": "Σ", "prod": "Π", "log": "log",
    "gamma": "γ", "delta": "δ", "epsilon": "ε", "eta": "η", "theta": "θ", "lambda": "λ", "mu": "μ", "nu": "ν",
    "rho": "ρ", "sigma": "σ", "tau": "τ", "upsilon": "υ", "phi": "φ", "psi": "ψ", "omega": "ω",
}
INV_SUB = {"0": "₀", "1": "₁", "2": "₂", "3": "₃", "n": "ₙ", "i": "ᵢ", "r": "ᵣ"}
INV_SUP = {"1": "¹", "2": "²", "3": "³", "4": "⁴", "6": "⁶", "8": "⁸", "n": "ⁿ", "m": "ᵐ", "h": "ʰ", "r": "ʳ",
           "y": "ʸ", "l": "ˡ", "t": "ᵗ"}
INV_TFRAC = {("1", "2"): "½", ("1", "4"): "¼", ("2", "5"): "⅖", ("3", "5"): "⅗"}
INV_PRIME = {1: "′", 2: "″", 3: "‴"}


def inv_group(t, i):
    """t[i] == '{' の群の中身と、閉じ括弧の次の位置。"""
    if i >= len(t) or t[i] != "{":
        raise ValueError("群が無い: " + t[i:i + 20])
    depth, k = 0, i
    while k < len(t):
        if t[k] == "\\":
            k += 2
            continue
        if t[k] == "{":
            depth += 1
        elif t[k] == "}":
            depth -= 1
            if depth == 0:
                return t[i + 1:k], k + 1
        k += 1
    raise ValueError("群が閉じない")


def inv_math(t):
    out = []
    i = 0
    n = len(t)
    while i < n:
        c = t[i]
        if c == "\\":
            if t[i + 1] in "{}":
                out.append(t[i + 1])
                i += 2
                continue
            m = re.match(r"[A-Za-z]+", t[i + 1:])
            if not m:
                raise ValueError("制御綴り: " + t[i:i + 10])
            name = m.group(0)
            i += 1 + len(name)
            if name == "bar":
                g, i = inv_group(t, i)
                d = inv_math(g)
                out.append("ā" if d == "a" else "ȳ" if d == "y" else d + "̄")
            elif name == "KT":
                g, i = inv_group(t, i)
                out.append(g)
            elif name == "mathbin":
                g, i = inv_group(t, i)
                if g != ".":
                    raise ValueError("mathbin")
                out.append(".")
            elif name == "tfrac":
                a, i = inv_group(t, i)
                b, i = inv_group(t, i)
                out.append(INV_TFRAC[(a, b)])
            elif name == "KBarOver":
                g, i = inv_group(t, i)
                out.append("(" + inv_math(g) + " の上にバー)")
            elif name == "KFrac":
                a, i = inv_group(t, i)
                b, i = inv_group(t, i)
                out.append(inv_math(a) + "/" + inv_math(b) + " (分数)")
            elif name == "KFracUL":
                a, i = inv_group(t, i)
                b, i = inv_group(t, i)
                a, b = inv_math(a), inv_math(b)
                out.append("%s/%s (分数: 上 %s 下 %s)" % (a, b, a, b))
            elif name == "KFracPre":
                p, i = inv_group(t, i)
                a, i = inv_group(t, i)
                b, i = inv_group(t, i)
                p = inv_math(p)
                out.append("%s %s/%s (分数の前に %s)" % (p, inv_math(a), inv_math(b), p))
            else:
                if name not in INV_SYM:
                    raise ValueError("逆向きの表に無い制御綴り: \\" + name)
                if i >= n or t[i] != " ":
                    raise ValueError("制御綴りの後ろに区切りの空白が無い: \\" + name)
                i += 1
                out.append(INV_SYM[name])
            continue
        if c in "_^":
            tab = INV_SUB if c == "_" else INV_SUP
            if t[i + 1] == "{":
                g, i = inv_group(t, i + 1)
                if g.startswith("{") and inv_group(g, 0)[1] == len(g):
                    out.append("".join(tab[x] for x in g[1:-1]))
                else:
                    d = inv_math(g)
                    single = len(d) >= 1 and all(x == "̄" for x in d[1:])
                    out.append(c + d if single else c + "{" + d + "}")
            else:
                out.append(tab[t[i + 1]])
                i += 2
            continue
        if c == "'":
            k = i
            while k < n and t[k] == "'":
                k += 1
            out.append(INV_PRIME[k - i])
            i = k
            continue
        if c == "-":
            out.append("−")
        elif c in "{}$":
            raise ValueError("裸の " + c)
        else:
            out.append(c)
        i += 1
    return "".join(out)


# --------------------------------------------------------------------------------------
# 文章 (判定・備考・照合語など) の TeX への写し方と、その逆
# --------------------------------------------------------------------------------------
TEXT_ESC = {"\\": "\\textbackslash{}", "{": "\\{", "}": "\\}", "_": "\\KU{}", "^": "\\textasciicircum{}",
            "#": "\\#", "%": "\\%", "&": "\\&", "$": "\\$", "~": "\\textasciitilde{}", "`": "\\textasciigrave{}"}
# 本文の中に出てくる、ASCII でも和文でもない字。main.tex の \newunicodechar で次の形に組む。
TEXT_UNI = {
    "§": "\\S{}", "¬": "\\ensuremath{\\neg}", "±": "\\ensuremath{\\pm}", "×": "\\ensuremath{\\times}",
    "·": "\\ensuremath{\\cdot}", "÷": "\\ensuremath{\\div}", "à": "\\`a",
    "¹": "\\ensuremath{{}^{1}}", "²": "\\ensuremath{{}^{2}}", "³": "\\ensuremath{{}^{3}}",
    "⁴": "\\ensuremath{{}^{4}}", "⁶": "\\ensuremath{{}^{6}}", "⁸": "\\ensuremath{{}^{8}}",
    "ⁿ": "\\ensuremath{{}^{\\mathrm{n}}}", "ᵐ": "\\ensuremath{{}^{\\mathrm{m}}}",
    "ʰ": "\\ensuremath{{}^{\\mathrm{h}}}", "ʳ": "\\ensuremath{{}^{\\mathrm{r}}}",
    "ʸ": "\\ensuremath{{}^{\\mathrm{y}}}", "ˡ": "\\ensuremath{{}^{\\mathrm{l}}}",
    "ᵗ": "\\ensuremath{{}^{\\mathrm{t}}}",
    "₀": "\\ensuremath{{}_{0}}", "₁": "\\ensuremath{{}_{1}}", "₂": "\\ensuremath{{}_{2}}",
    "₃": "\\ensuremath{{}_{3}}", "ₖ": "\\ensuremath{{}_{\\mathrm{k}}}", "ₙ": "\\ensuremath{{}_{\\mathrm{n}}}",
    "ₛ": "\\ensuremath{{}_{\\mathrm{s}}}", "ᵢ": "\\ensuremath{{}_{\\mathrm{i}}}",
    "ᵣ": "\\ensuremath{{}_{\\mathrm{r}}}",
    "¼": "\\ensuremath{\\tfrac{1}{4}}", "½": "\\ensuremath{\\tfrac{1}{2}}", "⅖": "\\ensuremath{\\tfrac{2}{5}}",
    "⅗": "\\ensuremath{\\tfrac{3}{5}}",
    "ā": "\\KTbar{a}", "ȳ": "\\KTbar{y}",
    "Π": "\\ensuremath{\\Pi}", "Σ": "\\ensuremath{\\Sigma}", "Φ": "\\ensuremath{\\Phi}",
    "α": "\\ensuremath{\\alpha}", "β": "\\ensuremath{\\beta}", "γ": "\\ensuremath{\\gamma}",
    "δ": "\\ensuremath{\\delta}", "ε": "\\ensuremath{\\epsilon}", "η": "\\ensuremath{\\eta}",
    "θ": "\\ensuremath{\\theta}", "λ": "\\ensuremath{\\lambda}", "μ": "\\ensuremath{\\mu}",
    "ν": "\\ensuremath{\\nu}", "ρ": "\\ensuremath{\\rho}", "σ": "\\ensuremath{\\sigma}",
    "τ": "\\ensuremath{\\tau}", "υ": "\\ensuremath{\\upsilon}", "φ": "\\ensuremath{\\phi}",
    "ψ": "\\ensuremath{\\psi}", "ω": "\\ensuremath{\\omega}",
    "–": "\\textendash{}", "—": "\\textemdash{}", "‘": "\\textquoteleft{}", "’": "\\textquoteright{}",
    "“": "\\textquotedblleft{}", "”": "\\textquotedblright{}", "…": "\\ensuremath{\\ldots}",
    "′": "\\ensuremath{{}'}", "″": "\\ensuremath{{}''}", "‴": "\\ensuremath{{}'''}",
    "‾": "\\textasciimacron{}", "†": "\\dag{}", "★": "\\ensuremath{\\bigstar}",
    "ℚ": "\\ensuremath{\\mathbb{Q}}", "ℝ": "\\ensuremath{\\mathbb{R}}", "ℕ": "\\ensuremath{\\mathbb{N}}",
    "ℤ": "\\ensuremath{\\mathbb{Z}}",
    "→": "\\ensuremath{\\rightarrow}", "↔": "\\ensuremath{\\leftrightarrow}",
    "⇐": "\\ensuremath{\\Leftarrow}", "⇒": "\\ensuremath{\\Rightarrow}", "⇔": "\\ensuremath{\\Leftrightarrow}",
    "∀": "\\ensuremath{\\forall}", "∃": "\\ensuremath{\\exists}", "∏": "\\ensuremath{\\prod}",
    "∑": "\\ensuremath{\\sum}", "−": "\\ensuremath{-}", "∓": "\\ensuremath{\\mp}", "√": "\\ensuremath{\\surd}",
    "∝": "\\ensuremath{\\propto}", "∣": "\\ensuremath{\\vert}", "∧": "\\ensuremath{\\wedge}",
    "∨": "\\ensuremath{\\vee}", "∫": "\\ensuremath{\\int}", "∴": "\\ensuremath{\\therefore}",
    "≈": "\\ensuremath{\\approx}", "≠": "\\ensuremath{\\neq}", "≡": "\\ensuremath{\\equiv}",
    "≤": "\\ensuremath{\\leq}", "≥": "\\ensuremath{\\geq}", "≮": "\\ensuremath{\\nless}",
    "⊃": "\\ensuremath{\\supset}", "⊤": "\\ensuremath{\\top}", "⊥": "\\ensuremath{\\bot}",
    "⋚": "\\ensuremath{\\lesseqgtr}", "⋛": "\\ensuremath{\\gtreqless}", "⋮": "\\ensuremath{\\vdots}",
    "⩽": "\\ensuremath{\\leqslant}", "⩾": "\\ensuremath{\\geqslant}",
    "✎": "\\ding{46}", "✓": "\\ding{51}",
}
used_uni = set()


def tex_text(s):
    """台帳・COLLATION の文字列を、字を変えずに TeX の本文に写す (特殊文字とバーだけ書き換える)。"""
    out = []
    i, n = 0, len(s)
    while i < n:
        c = s[i]
        b = 0
        while i + 1 + b < n and s[i + 1 + b] == BAR:
            b += 1
        if b:
            if not c.isalpha():
                raise SystemExit("バーの付く字が英字・ギリシャ字でない: U+%04X in %s" % (ord(c), s[:40]))
            if not c.isascii():
                used_uni.add(c)
            out.append("\\KTbar{" * b + c + "}" * b)
            i += 1 + b
            continue
        if c in TEXT_ESC:
            out.append(TEXT_ESC[c])
        elif c == "-" and i + 1 < n and s[i + 1] == "-":
            out.append("-{}")
        elif c == "\n":
            out.append(" ")
        elif 0x20 <= ord(c) < 0x7f or CJK.match(c):
            out.append(c)
        elif c in TEXT_UNI:
            used_uni.add(c)
            out.append(c)
        else:
            raise SystemExit("本文の字の表 TEXT_UNI に無い字: U+%04X (%s) in %s" % (ord(c), c, s[:60]))
        i += 1
    return "".join(out)


INV_TEXT = [("\\textbackslash{}", "\\"), ("\\textasciicircum{}", "^"), ("\\textasciitilde{}", "~"),
            ("\\textasciigrave{}", "`"), ("\\KU{}", "_"), ("\\{", "{"), ("\\}", "}"), ("\\#", "#"), ("\\%", "%"),
            ("\\&", "&"), ("\\$", "$"), ("-{}", "-")]


def untex_text(t):
    out = []
    i, n = 0, len(t)
    while i < n:
        if t.startswith("\\KTbar{", i):
            depth = 0
            while t.startswith("\\KTbar{", i):
                depth += 1
                i += 7
            out.append(t[i] + "̄" * depth)
            i += 1
            if t[i:i + depth] != "}" * depth:
                raise ValueError("KTbar")
            i += depth
            continue
        for a, b in INV_TEXT:
            if t.startswith(a, i):
                out.append(b)
                i += len(a)
                break
        else:
            if t[i] in "\\{}":
                raise ValueError("本文の中の裸の " + t[i] + ": " + t[max(0, i - 10):i + 20])
            out.append(t[i])
            i += 1
    return "".join(out)


# --------------------------------------------------------------------------------------
# 印刷の形・判読についての注 → 短い英語 (式の脇に置く)
# --------------------------------------------------------------------------------------
def M(s):
    """注の中の式の断片を数式にする。"""
    return "$" + conv_math(s) + "$"


NOTE_TRIGGER = re.compile(r"印刷|活字|判読|欠け|バー|分数|切り出し|行末|の上下|脚注番号|誤植|中黒|次行")
# (正規表現, 英語の注を作る関数)。上から順に、当たったものをすべて付ける。
PRINT_NOTES = [
    (r"分数(?:の形)?で印刷 \(÷ は転記の便宜\)",
     lambda m: "printed as a built-up fraction; $\\div$ is the ledger's one-line notation"),
    (r"分数 (\d) つの積", lambda m: "product of %s built-up fractions in print" % m.group(1)),
    (r"分数 (\d) つ(?!の積)", lambda m: "%s built-up fractions in print" % m.group(1)),
    (r"分数 \(?(\d) 段\)?", lambda m: "built-up fraction with %s levels in print" % m.group(1)),
    (r"指数は分数 (\S+?)。", lambda m: "the exponent is the built-up fraction %s in print" % M(m.group(1))),
    (r"連鎖 \(分数 (1/c₂)\)", lambda m: "built-up fraction %s in print" % M(m.group(1))),
    (r"分数の連鎖 \(行内、行末\)", lambda m: "chain of built-up fractions in print, in the line, at the line end"),
    (r"分数(?!(?:の形)?で印刷 \(÷)(?! \d つ)(?! \(?\d 段)(?! 1/c₂)(?! bz)(?!の連鎖 \(行内)(?:の形)?(?:で印刷)?",
     lambda m: "built-up fraction in print"),
    (r"長い横線は「\+ b」の上だけで、a には届かない。読みは (a \+ b) の全体の否定",
     lambda m: "the long rule in print covers ``$+\\,b$'' only and does not reach $a$; "
               "it is read as the negation of %s" % M(m.group(1))),
    (r"(?<![ʰ\w])(a) の上に二重バー", lambda m: "double bar over %s in print" % M(m.group(1))),
    # ch13-117 (folio 142): B87 で判定を ✎ に改めた (修正形: 横線を h̄₁h₂ の全体に)。備考は、頁の横線の位置、
    # 字面どおりの形 (h̄₁ と h̄₂ の連言)、導出が与える形 (h̄₁h₂ の全体の否定) の順に書いてある。
    (r"h₁ の上に短いバー。長い横線は h₁ の字の右 \(添字 1 の上\) から h₂ を越えて斜線の上まで。字面どおりに読めば "
     r"(h" + BAR + "₁) と (h" + BAR + r"₂) の連言 \((h" + BAR + "₁h" + BAR + r"₂/h = 1)\)。導出 \(前行の "
     r"(h" + BAR + r"₁h₂/h = 0) から \(1\.3\)\) が与えるのは (h" + BAR + "₁h₂) の全体の否定",
     lambda m: "in print a short bar stands over $h_1$, and a long rule runs from just after the letter $h_1$ "
               "(above its subscript 1) over $h_2$ to above the solidus; read as printed, the line is "
               "%s, the conjunction of %s and %s; the derivation (from %s in the line before, by (1.3)) gives "
               "the negation of the whole of %s, which is the corrected form of the verdict"
               % (M(m.group(3)), M(m.group(1)), M(m.group(2)), M(m.group(4)), M(m.group(5)))),
    (r"^(a \+ ā) 全体の上にバー", lambda m: "bar over the whole of %s in print" % M(m.group(1))),
    # folio 190 の長い横線の行 (上書きの一覧の scope の行)。備考から作るこの注は、上書きの一覧の注 (頁の画素で
    # 測った範囲) と重なるので、その行の drop で落とす。英語の注は行ごとに 1 つにする。
    (r"(ā₁ā₂|ā₁ … ā_\{r−1\}|ā … ā_\{r−1\}) の上にさらにバー \(二重バー\)",
     lambda m: NOTE_FURTHER + "%s (double bar) in print" % M(m.group(1))),
    (r"a₂ の項は (a₁) の a の上に短いバーが 2 本、上下に重なる \(二重バー; 長い横線ではない\)",
     lambda m: "in the term with $a_2$, two short bars, one above the other, over the letter $a$ of %s in print "
               "(a double bar, not a long rule)" % M(m.group(1))),
    (r"印刷の ā の添字 1 の欠けは ā₁ と読む", lambda m: "subscript 1 of $\\bar{a}$ missing in print"),
    (r"不等号の活字は「=」に斜線", lambda m: "type: $=$ with a stroke"),
    (r"^≠ の活字", lambda m: "type $\\neq$"),
    (r"⋚ は = の上に <、下に > を重ねた活字",
     lambda m: "type in print: $<$ above, $=$ in the middle, $>$ below ($\\lesseqgtr$)"),
    (r"活字は ≥ \(= の上に >\)", lambda m: "type: $>$ above $=$"),
    (r"活字は < に斜線", lambda m: "type: $<$ with a stroke"),
    (r"活字は > の下に =", lambda m: "type: $=$ below $>$"),
    (r"活字は < の下に =", lambda m: "type: $=$ below $<$"),
    (r"活字は > の下に横線", lambda m: "type: a line below $>$"),
    (r"活字は ⩾ \(切り出しで確認\)", lambda m: "type $\\geqslant$; checked on an enlarged crop"),
    (r"2 倍切り出しで判読", lambda m: "read from a 2x enlarged crop"),
    (r"脚注番号 (\d) が (b̄) の直後に印刷",
     lambda m: "footnote mark %s printed directly after %s" % (m.group(1), M(m.group(2)))),
    (r"Σ の上下限 n, 1 は行内に小さく印刷", lambda m: "limits $n$, $1$ of $\\Sigma$ printed small, in the line"),
    (r"Σ の上下に n, 1 / n, 2", lambda m: "$n$ above and $1$ below the first $\\Sigma$, $n$ above and $2$ below the second, in print"),
    (r"Σ の上下に n, 1(?! /)", lambda m: "$n$ above and $1$ below $\\Sigma$ in print"),
    (r"Σ の上下に q, 1 と r, 1", lambda m: "$q$ above and $1$ below the first $\\Sigma$, $r$ above and $1$ below the second, in print"),
    (r"Σ の上下に n\+1, 1", lambda m: "$n+1$ above and $1$ below $\\Sigma$ in print"),
    (r"Σ の上下に r = n, r = 1", lambda m: "$r = n$ above and $r = 1$ below $\\Sigma$ in print"),
    (r"Π の上に n − 1、指数 −n", lambda m: "$n - 1$ above $\\Pi$ in print; exponent $-n$"),
    (r"Π の上に r − 1、下に 1", lambda m: "$r - 1$ above and $1$ below $\\Pi$ in print"),
    (r"Π の上下に q = m, q = 1", lambda m: "$q = m$ above and $q = 1$ below $\\Pi$ in print"),
    (r"Π の後に積の各因子も書いてある \(印刷どおり\)", lambda m: "the factors are also written out after $\\Pi$, as printed"),
    (r"行末で (= \S+?) が次行へ", lambda m: "line break before %s in print" % M(m.group(1))),
    (r"行末の \+ で次行へ続く", lambda m: "continues on the next line after the $+$ at the line end"),
    (r"番号 (\([iv]+\.\)) は行末", lambda m: "number %s at the end of the line in print" % m.group(1)),
    (r"(?:印刷 )?2 行にまたがる(?: \(「[^」]*」が次行\))?", lambda m: "runs over two lines in print"),
    (r"波括弧で縦に並ぶ \(印刷 (\d) 行\)", lambda m: "stacked in braces over %s lines in print" % m.group(1)),
    (r"波括弧 \(印刷 (\d) 行\)", lambda m: "braces over %s lines in print" % m.group(1)),
    (r"狭義の ([<>]) \(切り出しで確認\)", lambda m: "strict $%s$; checked on an enlarged crop" % m.group(1)),
    (r"印刷は (eˡ) \(Gutenberg", lambda m: "print reads %s" % M(m.group(1))),
    (r"印刷は (φ\(z\)) \(z = φ\(y\) と定義した直後",
     lambda m: "print reads %s, just after defining $z = \\phi (y)$" % M(m.group(1))),
    (r"印刷に「= 0」あり", lambda m: "``$= 0$'' is present in print"),
    (r"印刷は 4 乗", lambda m: "fourth power in print"),
    (r"印刷は (φ′\(y\)\(y − y_q\)) \(Gutenberg", lambda m: "print reads %s" % M(m.group(1))),
    (r"印刷は ≠ \(Gutenberg", lambda m: "print reads $\\neq$"),
    (r"印刷は (h′₂) \(プライムが h と添字の間\) と (h₂′) が混在",
     lambda m: "print has both %s (prime between $h$ and the subscript) and %s" % (M(m.group(1)), M(m.group(2)))),
    (r"番号の区切りが中黒「41·1」", lambda m: "number printed with a raised dot: 41$\\cdot$1"),
    (r"引用「formula \(38·2\)」\(中黒\)", lambda m: "cited in print as formula (38$\\cdot$2), with a raised dot"),
    (r"印刷は「(x/bx)」\((x/bh) の誤植か; 切り出し画像 crop_154 で確認\)",
     lambda m: "print reads %s (perhaps a misprint for %s; checked on an enlarged crop)" % (M(m.group(1)), M(m.group(2)))),
    (r"印刷は (a/a₁h₂h₂) \((a/a₁h₁h₂) の誤植か",
     lambda m: "print reads %s (perhaps a misprint for %s)" % (M(m.group(1)), M(m.group(2)))),
    (r"Σ の上限が「(r = x)」\((r = n) の誤植",
     lambda m: "upper limit of $\\Sigma$ printed %s (a misprint for %s)" % (M(m.group(1)), M(m.group(2)))),
    (r"分母の \((1 − x₂)\) は印刷どおり", lambda m: "denominator $(%s)$ as printed" % conv_math(m.group(1))),
    (r"印刷の波括弧は .+? で位置が不揃い \(印刷どおり転記\)",
     lambda m: "positions of the braces uneven in print; transcribed as printed"),
    (r"印刷は x′/a, x′/c \(h なし\) で、2 項目は斜線の位置がずれた「x′b/」\(2 倍切り出しで確認; x′/b と読む\)",
     lambda m: "print has $x'/a$, $x'/c$ (no $h$); in the second term the solidus is displaced: $x'b/$ "
               "(checked on a 2x enlarged crop; read as $x'/b$)"),
    (r"指数内の θ\(y_q y\) はコンマなし \(活字\)", lambda m: "no comma in $\\theta (y_{q} y)$ in the exponent in print"),
    (r"積分に dy なし \(印刷どおり", lambda m: "no $dy$ after the integral, as printed"),
    (r"φ‴\(o\) の o は小文字 \(活字\)", lambda m: "the $o$ in $\\phi '''(o)$ is a lower-case letter in print"),
    (r"^左辺が φ\(x\)", lambda m: "left side reads $\\phi (x)$ in print"),
    (r"前件と後件の間に「then」の語が無い \(印刷どおり\)",
     lambda m: "no word ``then'' between antecedent and consequent, as printed"),
    (r"印刷は 2k²", lambda m: "print reads $2k^2$"),
    # ch17-083 (folio 192): 頁では (p − a)/(1 − a) と次の分数の間に点が無い (上の行 ch17-082 にはある)。
    # 頁の原寸画像 (img_all/hires/folio_192.png の 380 1340 900 1670 x3) で確かめた (B82 r1)。
    (r"(\(p − a\)/\(1 − a\)) と次の分数の間に点は無い \(第 3 行 ch17-082 にはある\)",
     lambda m: "no point between %s and the next fraction in print (the line above, ch17-082, has one)"
               % M(m.group(1))),
    # --- 印刷の字の欠け・誤り・印刷の引用番号 (引き金の語が無い備考を含む。✎ の行と「所見候補」の行の備考を読んで入れた) ---
    (r"印刷に \(x/h\)ⁿ が無い", lambda m: "the factor $(x/h)^n$ is absent in print"),
    (r"A なしで印刷", lambda m: "printed without the factor $A$"),
    (r"第 1 の指数に負号が無い", lambda m: "no minus sign in the first exponent in print"),
    (r"連鎖の頭は ch14-161 \(印刷は x′/a … で h なし\)",
     lambda m: "the head of this chain (ch14-161) is printed $x'/a \\ldots$, without $h$"),
    (r"連鎖の頭 ch14-164 は x′/ah \(h あり\) で印刷",
     lambda m: "the head of this chain (ch14-164) is printed $x'/ah$, with $h$"),
    (r"B は印刷に定義が無く", lambda m: "$B$ is not defined in print"),
    (r"ε′ の指数 n は n − 1",
     lambda m: "the exponent in $\\epsilon'$ is $n$ in print (the corrected form in the verdict has $n - 1$)"),
    (r"k の 1 乗", lambda m: "first power of $k$ in print"),
    (r"指数は (h²x²) \(台帳_1911番号", lambda m: "the exponent is %s in print" % M(m.group(1))),
    # ch17-160 (folio 200): 指数の積分は φ₁(z) で、プライムが無い (次の where の行 ch17-161 は φ₁′(z))。
    # 頁の原寸画像 (img_all/hires/folio_200.png の 560 1255 1000 1330 x4) で確かめた。
    (r"積分項を where 行の ∫φ₁′\(z\)/z dz で読む \(T-3\)",
     lambda m: "the integral in the exponent is printed $\\int \\frac{\\phi _1(z)}{z}\\,dz$, with no prime on "
               "$\\phi _1$; the next line (ch17-161, after ``where'') has $\\phi _1'(z)$ in the same integral"),
    (r"印刷の引用は「(by II\.)」", lambda m: "cited in print as ``%s''" % m.group(1)),
    (r"引用「(by II\. and \(iv\.\)|by \(vi\.\)|from \(32\)|Theorem \(33\))」",
     lambda m: "cited in print as ``%s''" % m.group(1)),
    (r"Def\. XII \(第 XII 章では XIV\) の予告",
     lambda m: "numbered XII. here; the same definition is numbered XIV. in Chapter XII"),
    (r"根号は (x/h \. x̄/h) 全体にかかる",
     lambda m: "the radical sign has a line over the whole of %s in print; "
               "the parentheses are the ledger's one-line notation" % M(m.group(1))),
    (r"根号は (\(y − y_q\)²) 全体",
     lambda m: "the radical sign has a line over the whole of %s in print; "
               "the outer parentheses are the ledger's one-line notation" % M(m.group(1))),
]
NOTE_GENERIC_FRACTION = "built-up fraction in print"
NOTE_FURTHER = "a further bar over "
# 引き金の語はあるが、印刷の形の注ではない (Lean の前提の補い方、判定の経緯、Gutenberg の転記、印刷形の反例の名前、
# 「印刷どおり」と述べているだけ、など)。英語にしない。当たった断片は --report の「飛ばした注」に全部出す。
NOTE_SKIP = re.compile(
    r"印刷どおり|印刷に無い|印刷の ?(前|但|条|比|形|分数|一般|公理|項|関係|1 行|誤り|略記|特例|ch|式|a|x|⩽|狭|定|証|番|「|結|"
    r"左|右|仮|例|不|字|添|順|\(|Π|Σ|非|等式|対独立|上限|冪)|印刷形|印刷が|印刷も|印刷は定義 XVII|印刷行|"
    r"印刷のまま|印刷本数|印刷にある|印刷されて|印刷で引|印刷では|二重バーを inot|バー ↔|印刷 [a-zA-Z(]|印刷と|"
    r"画像は次行|次行の|印刷「the|活字の揺れ|の活字を表す|印刷の φ\(z\) の読み")


def print_notes(row):
    """行の備考・判定の欄から英語の注を作る。
    (注のリスト, どの表にも当たらなかった引き金の断片のリスト, NOTE_SKIP で飛ばした断片のリスト)"""
    notes, miss, skipped = [], [], []
    for col in (C_NOTE, C_LEAN):
        src = row[col]
        hit_spans = []
        for pat, fn in PRINT_NOTES:
            for m in re.finditer(pat, src):
                try:
                    notes.append(fn(m))
                except Unconv:
                    miss.append(m.group(0))
                    continue
                hit_spans.append(m.span())
        for m in NOTE_TRIGGER.finditer(src):
            if any(a <= m.start() < b for a, b in hit_spans):
                continue
            around = src[max(0, m.start() - 14):m.end() + 18]
            sk = NOTE_SKIP.search(around)
            if sk:
                skipped.append((col, sk.group(0), around))
                continue
            miss.append(around)
    # 同じ事柄の注が重なったら 1 つにする: 「N 段の分数」「分数 N つ」などの詳しい注があれば、ただの「分数」の注は落とす
    if NOTE_GENERIC_FRACTION in notes and any(
            x != NOTE_GENERIC_FRACTION and "built-up fraction" in x for x in notes):
        notes = [x for x in notes if x != NOTE_GENERIC_FRACTION]
    drop = OVERRIDES.get(row[C_ID], {}).get("drop", [])
    seen, out = set(), []
    for x in notes:
        if x not in seen and not any(x.startswith(d) for d in drop):
            seen.add(x)
            out.append(x)
    return out, miss, skipped


# --------------------------------------------------------------------------------------
# 上書きの一覧 (規則では頁のとおりに組めない行を、頁の画像のとおりに組む)。
#   folio  … 台帳の folio (検査で台帳と比べる)
#   kind   … scope: 転記が長い横線を「(上にバー)」と書く行 (範囲は備考にある)。横線の端を頁のとおりに組む
#            layout: 転記は頁と同じ字だが、1 行の書き方では分数の並びを読み分けられない行。積み上げた分数に組む
#            differs: 台帳の転記が頁の印刷と違う行 (B82 で台帳を頁に合わせて直したので、今は 0 行)
#   tex    … 頁のとおりの LaTeX (\overline = 長いバー)
#   img    … 根拠にした画像 (1921 年版の頁の原寸画像。原典照合の画像の置き場からの相対の名前)
#   box    … その画像で見た切り抜きの枠 "x0 y0 x1 y1" (原寸画像の画素) と拡大率
#   ledger … この一覧を作ったときの台帳の転記の欄 (台帳が変わったら --check が止める)
#   edit   … 上書きの分を取り除いた LaTeX と比べる前に、台帳の転記に当てる読み替え [(前, 後), …]。
#            scope の行は、まず転記から「 (上にバー)」を取る。そのあと edit を順に当てる (「前」は転記に
#            ちょうど 1 箇所なければ止まる)。edit が無ければ転記そのまま。
#            free が True の行は突き合わせない (分数を積み上げた形に組み直した行)
#   note   … 式の脇に置く英語の注 (頁の画像で見た、横線の範囲・点の有無)
#   drop   … 台帳の備考から機械で作った英語の注のうち、上の note と重なるので載せないもの (前方一致)。
#            英語の注は、同じ事柄について行ごとに 1 つにする
# 長い横線の組み方: 頁で横線の下にある字だけを \overline の中に入れる。folio 190 では、横線は最後の ā の字で
# 終わる行が多い (\overline{… \bar{a}}_{r-1})。ch17-049 だけは添字の上まで掛かる (\overline{… \bar{a}_{r-1}})。
# 横線が隣の字に数画素かかる (ch17-044・045 は添字 2 の左端に 2 画素・1 画素)・全体が数画素ずれている、は式に入れず
# 注に書く。始まりと終わりの位置 (原寸画像の画素) は表 RULE_POS。
# --------------------------------------------------------------------------------------
F190 = "img_all/hires/folio_190.png"
BAR_R = "\\overline{\\bar{a}_1 \\ldots  \\bar{a}}_{r-1}"
BAR_R_FULL = "\\overline{\\bar{a}_1 \\ldots  \\bar{a}_{r-1}}"
BAR_12 = "\\overline{\\bar{a}_1\\bar{a}}_2"
RUN_R = "the long rule runs from $\\bar{a}_1$ to the letter of the last $\\bar{a}$"
RUN_12 = "the long rule runs from $\\bar{a}_1$ to the letter of $\\bar{a}_2$"
NOT_R = " (the subscript $r-1$ and $a_r$ are not under the rule)"
OVERRIDES = {
    "ch14-227": {
        "folio": "156", "kind": "layout", "img": "img_all/hires/folio_156.png", "box": "450 760 1050 1010 x4",
        "ledger": "cᵣ/v = (cᵣ/ε v/cᵣ) ÷ Σ_{r=1}^{r=n} cᵣ/ε . v/cᵣ,",
        "tex": "\\frac{c_r}{v} = \\frac{\\dfrac{c_r}{\\epsilon }\\;\\dfrac{v}{c_r}}"
               "{\\displaystyle \\sum _{r=1}^{r=n} \\dfrac{c_r}{\\epsilon } \\mathbin{.} \\dfrac{v}{c_r}},",
        "free": True, "drop": [NOTE_GENERIC_FRACTION],
        "note": ["set as on the page, with built-up fractions: no point between the two fractions of the numerator "
                 "in print (the denominator has one)"]},
    "ch17-044": {
        "folio": "190", "kind": "scope", "img": F190, "box": "150 130 1445 480 x2",
        "ledger": "eā₁ā₂a₃/h = eā₁ā₂/a₃h . c₃ = c₃{e/a₃h − eā₁ā₂ (上にバー)/a₃h}",
        "tex": "e\\bar{a}_1\\bar{a}_2a_3/h = e\\bar{a}_1\\bar{a}_2/a_3h \\mathbin{.} c_3 = "
               "c_3\\{e/a_3h - e" + BAR_12 + "/a_3h\\}",
        "drop": [NOTE_FURTHER],
        "note": ["second term in the braces: " + RUN_12 + " (on the page image the rule ends at the left edge of "
                 "the subscript 2, 2 pixels over it; $e$ is not under the rule)"]},
    "ch17-045": {
        "folio": "190", "kind": "scope", "img": F190, "box": "150 130 1445 480 x2",
        "ledger": "= c₃p₃ − eā₁ā₂ (上にバー)a₃/h,",
        "tex": "= c_3p_3 - e" + BAR_12 + "a_3/h,",
        "drop": [NOTE_FURTHER],
        "note": [RUN_12 + " (on the page image the rule ends at the left edge of the subscript 2, 1 pixel over it; "
                 "$e$ and $a_3$ are not under the rule)"]},
    "ch17-046": {
        # a₂ の項: a の字の上に短いバーが 2 本、上下に重なる (長い横線ではない)。転記は ā̄₁ (ch12-020 と同じ二重のバー)。
        # その英語の注は備考から作る。ここの注は a₃ の項の長い横線だけ。
        "folio": "190", "kind": "scope", "img": F190, "box": "840 415 1100 500 x6",
        "ledger": "∴ e/h = eā₁ā₂ā₃/h + c₁p₁ + c₂p₂ + c₃p₃ − eā" + BAR + "₁a₂/h − eā₁ā₂ (上にバー)a₃/h.",
        "tex": "\\therefore  e/h = e\\bar{a}_1\\bar{a}_2\\bar{a}_3/h + c_1p_1 + c_2p_2 + c_3p_3 - "
               "e\\bar{\\bar{a}}_1a_2/h - e" + BAR_12 + "a_3/h.",
        "drop": [NOTE_FURTHER],
        "note": ["in the term with $a_3$, " + RUN_12 + " (the subscript 2, $e$ and $a_3$ are not under the rule)"]},
    "ch17-049": {
        "folio": "190", "kind": "scope", "img": F190, "box": "854 679 1188 764 x6",
        "ledger": "= eā₁ … āᵣ/h + cᵣ{e/aᵣh − eā₁ … ā_{r−1} (上にバー)/aᵣh}",
        "tex": "= e\\bar{a}_1 \\ldots  \\bar{a}_r/h + c_r\\{e/a_rh - e" + BAR_R_FULL + "/a_rh\\}",
        "drop": [NOTE_FURTHER],
        "note": ["second term in the braces: the long bar is set over $\\bar{a}_1 \\ldots \\bar{a}_{r-1}$; the "
                 "printed rule is longer here than in the other lines of this page: it begins above $e$ (the right "
                 "three fifths of the letter lie under it), covers the subscript $r-1$, and ends just before the "
                 "top of the solidus"]},
    "ch17-050": {
        "folio": "190", "kind": "scope", "img": F190, "box": "700 670 1300 820 x4",
        "ledger": "= eā₁ … āᵣ/h + cᵣpᵣ − eā₁ … ā_{r−1} (上にバー)aᵣ/h,",
        "tex": "= e\\bar{a}_1 \\ldots  \\bar{a}_r/h + c_rp_r - e" + BAR_R + "a_r/h,",
        "drop": [NOTE_FURTHER],
        "note": [RUN_R + NOT_R]},
    "ch17-051": {
        "folio": "190", "kind": "scope", "img": F190, "box": "600 800 1400 910 x3",
        "ledger": "∴ finally we have e/h = eā₁ … āₙ/h + Σ₁ⁿ cᵣpᵣ − Σ₂ⁿ eā … ā_{r−1} (上にバー)aᵣ/h.",
        "tex": "\\therefore \\KT{ finally we have }e/h = e\\bar{a}_1 \\ldots  \\bar{a}_n/h + \\sum _1^n c_rp_r - "
               "\\sum _2^n e\\overline{\\bar{a} \\ldots  \\bar{a}}_{r-1}a_r/h.",
        "drop": [NOTE_FURTHER],
        "note": ["the long rule runs from the first $\\bar{a}$ to the letter of the last $\\bar{a}$" + NOT_R]},
    "ch17-053": {
        "folio": "190", "kind": "scope", "img": F190, "box": "100 900 1445 1380 x2",
        "ledger": "∴ e/h = Σ₁ⁿ cᵣpᵣ − Σ₂ⁿ eā₁ … ā_{r−1} (上にバー)aᵣ/h",
        "tex": "\\therefore  e/h = \\sum _1^n c_rp_r - \\sum _2^n e" + BAR_R + "a_r/h",
        "drop": [NOTE_FURTHER],
        "note": [RUN_R + NOT_R]},
    "ch17-054": {
        "folio": "190", "kind": "scope", "img": F190, "box": "100 900 1445 1380 x2",
        "ledger": "eā₁ … ā_{r−1} (上にバー)aᵣ/h = nᵣ ;",
        "tex": "e" + BAR_R + "a_r/h = n_r ;",
        "drop": [NOTE_FURTHER],
        "note": [RUN_R + NOT_R]},
    "ch17-057": {
        "folio": "190", "kind": "scope", "img": F190, "box": "100 1380 1445 1700 x2",
        "ledger": "eā₁ … ā_{r−1} (上にバー)aᵣ/h = eā₁ … ā_{r−1} (上にバー)/aᵣh . cᵣ",
        "tex": "e" + BAR_R + "a_r/h = e" + BAR_R + "/a_rh \\mathbin{.} c_r",
        "drop": [NOTE_FURTHER],
        "note": ["on both sides " + RUN_R + NOT_R + "; on the left side the printed rule begins a little to the "
                 "left, above the right half of $e$"]},
    "ch17-058": {
        "folio": "190", "kind": "scope", "img": F190, "box": "100 1640 1445 2000 x2",
        "ledger": "= cᵣ . e/ā₁ … ā_{r−1} (上にバー)aᵣh{1 − ā₁ … ā_{r−1}/aᵣh}",
        "tex": "= c_r \\mathbin{.} e/" + BAR_R + "a_rh\\{1 - \\bar{a}_1 \\ldots  \\bar{a}_{r-1}/a_rh\\}",
        "drop": [NOTE_FURTHER],
        "note": ["after $e/$, a long rule over $\\bar{a}_1$ to the last $\\bar{a}$; the printed rule is set a little "
                 "to the left here: it begins above the top of the solidus and ends above the middle of the short "
                 "bar of the last $\\bar{a}$" + NOT_R + "; no long rule inside the braces in print"]},
    "ch17-059": {
        "folio": "190", "kind": "scope", "img": F190, "box": "100 1640 1445 2000 x2",
        "ledger": "= cᵣ[1 − Π₁^{r−1}(1 − c₁) … (1 − c_{r−1})]e/ā₁ … ā_{r−1} (上にバー)aᵣh.",
        "tex": "= c_r[1 - \\prod _1^{r-1}(1 - c_1) \\ldots  (1 - c_{r-1})]e/" + BAR_R + "a_rh.",
        "drop": [NOTE_FURTHER],
        "note": ["after $e/$, " + RUN_R + NOT_R]},
    "ch17-060": {
        "folio": "190", "kind": "scope", "img": F190, "box": "100 1640 1445 2000 x2",
        "ledger": "e/ā₁ … ā_{r−1} (上にバー)aᵣh = mᵣ,",
        "tex": "e/" + BAR_R + "a_rh = m_r,",
        "drop": [NOTE_FURTHER],
        "note": ["after $e/$, " + RUN_R + NOT_R]},
}
BAR_SCOPE_TAG = " (上にバー)"
# B82 で台帳を頁に合わせて直し、上書きの一覧から外した行 (行 ID, 頁の印刷)。README に、今の転記と並べて出す。
UNOVERRIDDEN = [
    ("ch12-018", "長い横線は「+ b」の上だけで、a には届かない"),
    ("ch12-047", "活字は上が <、中が =、下が >"),
    ("ch12-048", "同上"),
    ("ch12-050", "同上"),
    ("ch12-051", "同上"),
    ("ch13-117", "h₁ の上に短いバー。長い横線は h₁ の字の右 (添字 1 の上) から h₂ を越えて斜線の上まで"),
]
OVERRIDE_CS = {"overline", "frac", "dfrac", "displaystyle"}


def strip_override(tex):
    """上書きの LaTeX から上書きの分を取り除く (長いバーは中身だけ残す、細い空白は消す)。"""
    out = tex.replace("\\,", "").replace("\\;", "")
    tag = "\\overline{"
    while tag in out:
        i = out.index(tag)
        k = match_brace(out, i + len(tag) - 1)
        out = out[:i] + out[i + len(tag):k] + out[k + 1:]
    return out


def override_base_ok(rid):
    """上書きの分を取り除いた LaTeX が、台帳の転記を規則で変換したものと (空白を除いて) 同じか。"""
    return re.sub(r"\s+", "", strip_override(OVERRIDES[rid]["tex"])) == re.sub(r"\s+", "", conv_math(override_base(rid)))


def override_base(rid):
    """上書きの分を取り除いた LaTeX と比べる転記: 台帳の転記から「 (上にバー)」を取り (scope の行)、edit を当てたもの。"""
    ov = OVERRIDES[rid]
    base = ov["ledger"].replace(BAR_SCOPE_TAG, "") if ov["kind"] == "scope" else ov["ledger"]
    for old, new in ov.get("edit", []):
        if base.count(old) != 1:
            raise SystemExit("上書きの一覧の読み替えの「前」が転記に %d 箇所: %s %s" % (base.count(old), rid, old))
        base = base.replace(old, new)
    return base


# --------------------------------------------------------------------------------------
# 頁の画像と全行を見比べた頁の記録 (長いバーのある頁 135・142・143・144・190 と、ch14-227 のある 156)。
#   first・last・n … その頁の台帳の行の範囲と行数 (検査で台帳と比べる。行が増減したら止まる)
#   imgs           … 見た画像 (頁全体の画像と、原寸画像の切り抜きの枠)
#   diff           … 上書きの一覧にある行 (規則では頁のとおりに組めない行)。B82 で台帳を頁に合わせて直したので、
#                    転記が頁の印刷と違う行 (種類 differs) は今は無い
#   remark         … 見比べで気づいたこと
# 見比べたもの: 字・添字・プライム・バー (1 字のバーと長いバー。長いバーは始まりと終わりの位置まで、表 RULE_POS)・
#               関係の記号・積の点・括弧・句読点。
# 見比べていないもの: 字体 (立体・斜体)、字の間隔、分数や根号を 1 行に書くための丸括弧 (台帳の決め)。
# --------------------------------------------------------------------------------------
PAGE_COMPARE = {
    "135": {
        "first": "ch12-015", "last": "ch12-027", "n": 13,
        "imgs": ["img_all/folio_135.png", "img_all/hires/folio_135.png: 300 560 1200 900 x3; "
                 "300 780 1350 1060 x2; 130 1720 1350 1970 x2"],
        "diff": [],
        "remark": {"ch12-016": "頁は「(a≡b)/h = 1,」。B82 r1 で転記の末尾に「,」を入れた (B80 の見比べは見落としていた)",
                   "ch12-017": "頁は「x/ah = x/bh.」。B82 r1 で転記の末尾に「.」を入れた (同上)",
                   "ch12-022": "頁は「a/h = 1,」。B82 r1 で転記の末尾に「,」を入れた (同上)",
                   "ch12-023": "頁は「ah≡h.」。B82 r1 で転記の末尾に「.」を入れた (同上)",
                   "ch12-018": "長い横線は「+ b」の上だけで、a には掛からない (位置は下の表)。B82 で転記・備考を"
                               "頁に合わせて直したので、規則で組める",
                   "ch12-024": "記法の行。「;」は台帳の区切りで、頁では本文の中に ab/h・ab̄/h・a/h が順に出る",
                   "ch12-025": "記法の行。「;」は台帳の区切り",
                   "ch12-020": "a の上に短いバーが 2 本、上下に重なる (転記・備考のとおり)"}},
    "142": {
        "first": "ch13-109", "last": "ch13-141", "n": 33,
        "imgs": ["img_all/folio_142.png", "img_all/hires/folio_142.png: 130 120 1445 560 x2; 130 560 1445 900 x2; "
                 "130 900 1445 1260 x2; 130 1250 1445 1700 x2; 130 1690 1445 2300 x2; 130 530 1445 900 x2; "
                 "600 685 880 765 x6"],
        "diff": [],
        "remark": {"ch13-117": "h₁ の上に短いバー。長い横線は h₁ の字の右 (添字 1 の上) から始まり、h₂ を越えて斜線の上まで"
                               "延びる。h̄₁h₂ の全体に掛かる 1 本のバーではない (位置は下の表)。B82 で転記・備考を頁に合わせて"
                               "直したので、規則で組める",
                   "ch13-133": "1 つ目の ā のバーは活字が弧の形に見える。ā と読んだ (転記のとおり)"}},
    "143": {
        "first": "ch13-142", "last": "ch13-170", "n": 29,
        "imgs": ["img_all/folio_143.png", "img_all/hires/folio_143.png: 130 300 1445 560 x2; 130 640 1445 1040 x2; "
                 "130 1230 1445 1720 x2; 570 335 880 410 x6; 610 405 850 475 x6"],
        "diff": [],
        "remark": {"ch13-143": "長い横線は a の左端から ā の右端まで (a + ā の全体)。頁に内側の丸括弧は無い (転記の丸括弧は"
                               "「の上にバー」の注記の括弧で、組んだ式にも無い)",
                   "ch13-144": "長い横線は a + ā の幅と同じ長さで、全体が左に約 7 画素ずれている (a の手前から始まり、ā の短い"
                               "バーの中ほどで終わる)。横線の下の字は a・+・ā で転記と同じなので、式は転記のとおりに組み、"
                               "ずれを英語の注に書いた (位置は下の表)"}},
    "144": {
        "first": "ch14-001", "last": "ch14-014", "n": 14,
        "imgs": ["img_all/folio_144.png", "img_all/hires/folio_144.png: 130 920 1445 1290 x2; 130 1280 1445 1650 x2; "
                 "130 1730 1445 2220 x2; 620 1025 860 1095 x6"],
        "diff": [],
        "remark": {"ch14-002": "長い横線は ā の左端から b の右端の少し先まで (āb の全体。転記のとおり)",
                   "ch14-007": "記法の行。「;」は台帳の区切り", "ch14-008": "記法の行。「;」は台帳の区切り"}},
    "190": {
        "first": "ch17-042", "last": "ch17-061", "n": 20,
        "imgs": ["img_all/folio_190.png", "img_all/hires/folio_190.png: 150 130 1445 480 x2; 700 180 1100 250 x4; "
                 "150 410 800 500 x4; 700 410 1300 500 x4; 100 520 1445 880 x2; 700 670 1300 820 x4; "
                 "600 800 1400 910 x3; 100 900 1445 1380 x2; 100 1380 1445 1700 x2; 100 1640 1445 2000 x2; "
                 "840 415 1100 500 x6; 長い横線 13 本それぞれの x6 の枠は下の表"],
        "diff": ["ch17-044", "ch17-045", "ch17-046", "ch17-049", "ch17-050", "ch17-051", "ch17-053", "ch17-054",
                 "ch17-057", "ch17-058", "ch17-059", "ch17-060"],
        "remark": {"ch17-042": "末尾の項は ea₁a₂/h で、バーは無い (転記のとおり)",
                   "ch17-044": "横線は ā₂ の字で終わる。右端は添字 2 の左端に 2 画素かかる",
                   "ch17-045": "横線は ā₂ の字で終わる。右端は添字 2 の左端に 1 画素かかる。a₃ には掛からない",
                   "ch17-046": "a₂ の項は、a₁ の a の字の上に短いバーが 2 本、上下に重なる (長い横線ではない)。a₃ の項の"
                               "横線は ā₂ の字で終わる",
                   # 長さは表 RULE_POS から道具が入れる (下の fill_rule_lengths)
                   "ch17-049": "横線がこの頁のほかの行より長い (%(len049)d 画素。ほかは、ā₁ā₂ の上の %(n12)d 本が "
                               "%(lo12)d〜%(hi12)d、ā₁ … ā_{r−1} の上の %(nr)d 本が %(lor)d〜%(hir)d): e の右 3/5 の"
                               "上から始まり、添字 r − 1 を越えて斜線の上端の手前まで。式は ā₁ … ā_{r−1} の上のバーに"
                               "組み、e に掛かることは英語の注に書いた (裁定待ち)",
                   "ch17-050": "横線は最後の ā の字で終わり、添字 r − 1 と aᵣ には掛からない",
                   "ch17-051": "Σ の後ろの 1 つ目の ā に添字 1 が無い (転記・判定の欄のとおり)。横線は最後の ā の字で終わる",
                   "ch17-053": "横線は最後の ā の字で終わり、添字 r − 1 と aᵣ には掛からない",
                   "ch17-054": "横線は最後の ā の字で終わり、添字 r − 1 と aᵣ には掛からない",
                   "ch17-055": "式の末尾に終止符は無い。点に見えるのは nᵣ の添字 r の右肩の玉 (B81 の見比べで分かり、"
                               "B82 で転記の末尾の「.」を取った。B80 の見比べは、転記のとおり終止符があると読んでいた)",
                   "ch17-057": "両辺とも横線は最後の ā の字で終わる。左辺の横線は e の右半分の上から始まる",
                   "ch17-058": "横線は全体が左に約 7 画素ずれている (斜線の上端の上から始まり、最後の ā の短いバーの中ほどで"
                               "終わる)。波括弧の中の ā₁ … ā_{r−1}/aᵣh には長いバーが無い",
                   "ch17-059": "横線は ā₁ の左端から最後の ā の字の右端まで",
                   "ch17-060": "横線は ā₁ の左端から最後の ā の字の右端まで"}},
    "156": {
        "first": "ch14-221", "last": "ch14-228", "n": 8,
        "imgs": ["img_all/folio_156.png", "img_all/hires/folio_156.png: 100 150 1445 650 x2; 450 760 1050 1010 x4; "
                 "450 1100 1050 1340 x4"],
        "diff": ["ch14-227"],
        "remark": {"ch14-221": "頁は「and denotes it by δ a/b.」で、記法の直後に文の終止符がある。B82 r2 で転記の末尾に"
                               "「.」を入れた (r1 は、記法を名付ける行として比べていなかった。見た枠: "
                               "img_all/hires/folio_156.png: 125 165 1335 290 x2)",
                   "ch14-222": "頁は「Thus δ a/b = 0, where」。B82 r1 で転記の末尾に「,」を入れた (B80 の見比べは"
                               "見落としていた)",
                   "ch14-223": "頁は文の終わりの「… = b/ε . a/b.」。B82 r1 で転記の末尾に「.」を入れた (同上)。"
                               "小さい字の分数の間の点は、高さを判じられない (下の「積の点の高さ」)",
                   "ch14-227": "分子の 2 つの分数の間に点が無い (B82 で直した転記のとおり)。1 行の転記では分数の並びを"
                               "読み分けられないので、頁のとおり積み上げた分数に組んだ",
                   "ch14-228": "分子の 2 つの分数の間に点がある (転記のとおり)。ch14-227 の分子には無い",
                   "ch14-225": "丸括弧 (A/B) は台帳が分数を 1 行に書くための括弧"}},
}
# 長いバーを探して、頁全体の画像を粗く見た頁 (全行の見比べはしていない)。長いバーは上の 5 頁のほかに見つからなかった。
# folio 184 の根号の上の横線 (ch16-129・ch16-130) は否定のバーではなく、台帳は丸括弧で書く (規則 R9)。
PAGE_SCANNED = ["120", "121", "134", "139", "140", "141", "146", "150", "152", "153", "154", "157", "162", "182",
                "183", "184", "188", "189", "192"]
# 全行の見比べをした頁ではないが、その行だけを原寸の切り抜きで確かめた行 (folio 136 の (iv. c) の活字。上が <、中が =、
# 下が >。B82 で転記を ⋚ に直したので、規則で組める)。上書きの一覧の行が見比べた頁に無ければ、ここに要る。
OVERRIDE_SINGLE = ["ch12-047", "ch12-048", "ch12-050", "ch12-051"]
SINGLE_IMG = "img_all/hires/folio_136.png: 100 1780 1445 2330 x2"

# --------------------------------------------------------------------------------------
# B82 r1: 式の末尾の句読点と、積の点の高さ (裁定: どちらも台帳の転記に書く。決まりは docs/全数台帳/README.md。
# 測った値と判じ方は docs/全数台帳/ch14.md の章頭の B82 r1 の記録)。
#   PUNCT_FIXED … 全行を見比べた 6 頁で、式の末尾の句読点が頁と違っていて、転記に入れた行 (行 ID → 頁の句読点)
#   PUNCT_IMGS  … 末尾の句読点を比べたときに見た枠 (folio → 原寸画像の枠)
#   DOT_RAISED  … 転記の積の点を「·」に直した行 (行 ID → (「·」の数, 頁でのその点の場所))
#   DOT_KEPT    … もとから「·」で、頁でも中ほどの高さと確かめた行 (行 ID → 「·」の数)
#   DOT_OPEN    … 高さを判じられず、直していない行 (行 ID → 測った値)
#   DOT_ABSENT  … 転記に点があったが頁に点が無く、取った行 (行 ID → 場所)
# 検査 (dot_punct_check): PUNCT_FIXED の行は見比べた頁にあって、今の転記がその句読点で終わる。「·」のある行は
# DOT_RAISED・DOT_KEPT の行だけで、数も合う。DOT_OPEN・DOT_ABSENT の行に「·」は無い。
# --------------------------------------------------------------------------------------
PUNCT_FIXED = {"ch12-016": ",", "ch12-017": ".", "ch12-022": ",", "ch12-023": ".", "ch14-221": ".", "ch14-222": ",",
               "ch14-223": "."}
PUNCT_FIXED_R2 = ["ch14-221"]       # このうち r2 で入れた行 (r1 は比べていなかった)
# 全行を見比べた 6 頁の行のうち、末尾の句読点の決まりの対象にしていない行 (B82 r2 で頁を見て、理由を付けた)。
# 行 ID → (なぜ対象にしないか, 頁でその記法の後ろにあるもの, 見た枠)。6 頁の、式でない行 (記法・裸記号) は、
# PUNCT_FIXED の ch14-221 とこの表の行で全部 (dot_punct_check が確かめる)。
PUNCT_SKIP = {
    "ch12-015": ("裸の記号の行 (字 P だけ)。式ではない",
                 "頁は「relation of probability P between a as conclusion」で、P の後ろに句読点は無い",
                 "folio_135.png: 125 545 1335 615 x2"),
    "ch12-024": ("本文の中に離れて出る 3 つの記法を、台帳の区切り「;」でつないだ行。1 つの式ではない",
                 "頁は「relations ab/h and ab̄/h as being the probable relation a/h ; and the product」で、最後の a/h の"
                 "後ろに文の「;」がある (転記に入れていない)",
                 "folio_135.png: 125 1655 1335 1830 x2"),
    "ch12-025": ("同上 (3 つの記法を「;」でつないだ行)",
                 "頁は「relations a/bh and b/h as being the probable relation ab/h. That」で、最後の ab/h の後ろに文の"
                 "終止符がある (転記に入れていない)",
                 "folio_135.png: 125 1655 1335 1830 x2"),
    "ch13-121": ("裸の記号の行 (⊃ だけ)。式ではない",
                 "頁は「where ‘ ⊃ ’ symbolises ‘ implies.’」で、記号は引用符の中にあり、後ろに句読点は無い",
                 "folio_142.png: 125 845 1335 915 x2"),
    "ch14-007": ("本文の中の 2 つの形を、台帳の区切り「;」でつないだ行。1 つの式ではない",
                 "頁は「in the form a/h + (b/h − ab/h), or in the form b/h + (a/h − ab/h).」で、1 つ目の後ろに「,」、"
                 "2 つ目の後ろに文の終止符がある (転記に入れていない)",
                 "folio_144.png: 125 1335 1335 1500 x2"),
    "ch14-008": ("本文の中の 2 つの記法を、台帳の区切り「;」でつないだ行 (頁では「is equal to」の語でつながる)。"
                 "1 つの式ではない",
                 "頁は「the probability (b/h − ab/h) is equal to āb/h, as appears」で、āb/h の後ろに文の「,」がある "
                 "(転記に入れていない)",
                 "folio_144.png: 125 1335 1335 1500 x2"),
}
DOT_OPEN_REMARK = "点の高さは画像で判じられない"      # 判じられない行の台帳の備考に書く文 (B82 r2 の裁定)
PUNCT_IMGS = {
    "135": "130 700 1340 1070; 130 1660 1340 1980",
    "142": "130 150 1340 900; 130 880 1340 1630; 130 1610 1340 2300",
    "143": "130 150 1340 900; 130 880 1340 1630; 130 1610 1340 2300",
    "144": "130 880 1340 1520; 130 1500 1340 2300",
    "156": "130 150 1340 760; 130 740 1340 1400",
    "190": "130 150 1340 900; 130 880 1340 1640; 130 1560 1340 2300; 780 1280 920 1350 x6; 960 1930 1100 2010 x6",
}
DOT_RAISED = {
    "ch14-093": (1, "2 つの波括弧の間の点 (等号の中心と同じ高さ。同じ行の並び線の点より 9.5 画素高い)"),
    "ch14-102": (1, "2 つの分数の間の点 (横線の中心から −1.5 画素)"),
    "ch14-152": (1, "2 つの波括弧の間の点 (下端が並び線より 3 画素高い。同じ行の終止符より高い)"),
    "ch14-185": (3, "行頭・角括弧の前・角括弧の中の点 (横線の中心から −0.5・−0.5・0.0 画素)"),
    "ch14-188": (1, "2 つ目と 3 つ目の分数の間の点 (横線の中心から −2.0 画素。行末の終止符は +4.5)"),
    "ch14-198": (2, "角括弧の中の分数の間の点 2 つ (横線の中心から 0.0・−2.5 画素)"),
    "ch14-199": (1, "2 つ目の角括弧の中の点 (横線の中心から +0.75 画素)"),
    "ch14-200": (1, "角括弧の中の点 (横線の中心から −1.0 画素)"),
    "ch17-082": (1, "(p − a)/(1 − a) と次の分数の間の点 (左右の横線の中心から +0.5・−1.5 画素)"),
}
DOT_KEPT = {"ch14-131": 1, "ch14-132": 1, "ch14-187": 4, "ch14-190": 2}
DOT_OPEN = {
    "ch10-035": "横線の中心から +2.0〜+2.5 画素。行末の終止符より 2.5 画素高いだけ",
    "ch14-181": "3 つ目の分数の前の点。横線の中心から +2.0 画素。番号「(47).」の終止符と 1 画素の差",
    "ch14-182": "角括弧の中の点。横線の中心から +0.75 画素だが、行末の終止符と 2 画素の差 (行頭の点は +5.0 で、並び線の上)",
    "ch14-223": "小さい字の分数。横線の中心から +2.25・+2.75 画素。行末の終止符と 1〜1.5 画素の差",
    "ch14-227": "分母の点。横線の中心から +2.5 画素",
    "ch14-228": "分子の点は横線の中心から +1.75 画素、分母の点は +1.5 と 0.0 で、1 つの高さにまとまらない",
    "ch16-115": "横線の中心から +1.0・+0.75 画素だが、次の行 ch16-116 の終止符が同じ高さ",
    "ch16-116": "横線の中心から +1.0〜+1.5 画素。行末の終止符が点と同じ高さ (0.5 画素の差)",
}
DOT_ABSENT = {"ch17-083": "(p − a)/(1 − a) と次の大きな分数の間 (img_all/hires/folio_192.png: 380 1340 900 1670 x3)"}
MID_DOT = "·"
BASE_DOT = re.compile(r"(?:^| )\.(?= |$)")       # 前が行頭か空白、後ろが空白か行末の「.」(並び線の上の積の点)


def dot_rows(data):
    """転記に積の点のある行。[(行 ID, folio, 並び線の点の数, 「·」の数)]"""
    out = []
    for ch in CHAPTERS:
        for r in data[ch]["rows"]:
            nb, nm = len(BASE_DOT.findall(r[C_T])), r[C_T].count(MID_DOT)
            if nb or nm:
                out.append((r[C_ID], r[C_FOLIO], nb, nm))
    return out


def dot_table(data):
    """積の点のある行の全部の一覧。[(行 ID, folio, 「.」の数, 「·」の数, 頁での高さ, 直したかどうか)]"""
    out = []
    for rid, folio, nb, nm in dot_rows(data):
        rest = ("。ほかの %d 個は並び線の上" % nb) if nb else ""
        if rid in DOT_RAISED:
            height, fixed = "中ほど (%d 個)%s" % (nm, rest), "直した (「.」→「·」 %d 個)" % DOT_RAISED[rid][0]
        elif rid in DOT_KEPT:
            height, fixed = "中ほど (%d 個)%s" % (nm, rest), "直していない (もとから「·」)"
        elif rid in DOT_OPEN:
            height, fixed = "判じられない (どの点かは上の表)", "直していない (「.」のまま。備考に書いた)"
        else:
            height, fixed = "並び線の上", "直していない (「.」のまま)"
        out.append((rid, folio, nb, nm, height, fixed))
    return out


def cmd_dots():
    """--dots: 積の点のある行の全部の一覧を、見た枠 (図鑑の座標表のその行の帯) つきで出す。"""
    data, _ = load()
    dot_punct_check(data)
    band = {}
    for ch in CHAPTERS:
        try:
            for c in json.loads(read_text("docs/atlas/ch%d/coords.json" % ch)):
                band[c["id"]] = "folio_%03d.png: %d %d %d %d" % (c["folio"], c["x0"], c["y0"], c["x1"], c["y1"])
        except (OSError, ValueError, KeyError):
            pass
    tab = dot_table(data)
    print("行 ID | folio | 転記の「.」 | 転記の「·」 | 頁での高さ | 直したかどうか | 見た枠 (img_all/hires/)")
    for rid, folio, nb, nm, height, fixed in tab:
        print("%s | %s | %d | %d | %s | %s | %s" % (rid, folio, nb, nm, height, fixed, band.get(rid, "—")))
    print("dot_rows=%d raised_rows=%d kept_rows=%d open_rows=%d baseline_rows=%d fixed_rows=%d absent_rows=%d" % (
        len(tab), len(DOT_RAISED), len(DOT_KEPT), len(DOT_OPEN),
        sum(1 for t in tab if t[4] == "並び線の上"), sum(1 for t in tab if t[5].startswith("直した")), len(DOT_ABSENT)))
    print("punct: fixed_rows=%d (%s) skipped_rows=%d (%s) compared_folios=%d" % (
        len(PUNCT_FIXED), " ".join(PUNCT_FIXED), len(PUNCT_SKIP), " ".join(PUNCT_SKIP), len(PAGE_COMPARE)))
    return 0


def dot_punct_check(data):
    """表 PUNCT_FIXED・DOT_* が台帳と合わなければ止まる。"""
    row = {r[C_ID]: r for ch in CHAPTERS for r in data[ch]["rows"]}
    if sorted(PUNCT_IMGS) != sorted(PAGE_COMPARE):
        raise SystemExit("末尾の句読点を比べた頁の表が、見比べた頁の表と違う")
    for rid, p in PUNCT_FIXED.items():
        if rid not in row or row[rid][C_FOLIO] not in PAGE_COMPARE or not row[rid][C_T].endswith(p):
            raise SystemExit("末尾の句読点を入れた行の表が台帳と合わない: " + rid)
        if rid not in PAGE_COMPARE[row[rid][C_FOLIO]]["remark"]:
            raise SystemExit("末尾の句読点を入れた行に、見比べの記録の「気づいたこと」が無い: " + rid)
    want = {rid: n for rid, (n, _) in DOT_RAISED.items()}
    want.update(DOT_KEPT)
    if len(want) != len(DOT_RAISED) + len(DOT_KEPT):
        raise SystemExit("積の点の表: 同じ行が「直した行」と「もとからの行」の両方にある")
    got = {rid: nm for rid, _, _, nm in dot_rows(data) if nm}
    if got != want:
        raise SystemExit("転記に「·」のある行が、積の点の表と違う: " + " ".join(
            sorted(rid for rid in set(got) | set(want) if got.get(rid) != want.get(rid))))
    non_formula = sorted(r[C_ID] for ch in CHAPTERS for r in data[ch]["rows"]
                         if r[C_FOLIO] in PAGE_COMPARE and r[C_KIND] != "式")
    if non_formula != sorted(list(PUNCT_SKIP) + [x for x in PUNCT_FIXED_R2]):
        raise SystemExit("見比べた頁の、式でない行が、末尾の句読点の表 (PUNCT_SKIP・PUNCT_FIXED_R2) と合わない")
    if any(rid not in PUNCT_FIXED for rid in PUNCT_FIXED_R2):
        raise SystemExit("PUNCT_FIXED_R2 の行が PUNCT_FIXED に無い")
    has = {rid for rid, _, _, _ in dot_rows(data)}
    for rid in DOT_OPEN:
        if rid not in has or rid in want:
            raise SystemExit("高さを判じられない行の表が台帳と合わない: " + rid)
        if DOT_OPEN_REMARK not in row[rid][C_NOTE]:
            raise SystemExit("高さを判じられない行の備考に「%s」が無い: %s" % (DOT_OPEN_REMARK, rid))
    for rid, r in row.items():
        if DOT_OPEN_REMARK in r[C_NOTE] and rid not in DOT_OPEN:
            raise SystemExit("備考に「%s」とある行が、高さを判じられない行の表に無い: %s" % (DOT_OPEN_REMARK, rid))
    for rid in DOT_ABSENT:
        if rid not in row or rid in has:
            raise SystemExit("頁に点が無い行の表が台帳と合わない (転記に点が残っている): " + rid)

# --------------------------------------------------------------------------------------
# 頁の画像から足す英語の注 (式は台帳の転記を規則で組んだまま。上書きの一覧には入れない)。
# 横線の下の字は転記と同じだが、横線の位置がずれている行。全行を見比べた頁の行に限る。
# --------------------------------------------------------------------------------------
PAGE_NOTES = {
    "ch13-144": {
        "folio": "143", "img": "img_all/hires/folio_143.png", "box": "610 405 850 475 x6",
        "note": ["in print the long rule has the width of $a + \\bar{a}$ but is set a little to the left: it begins "
                 "before $a$ and ends above the middle of the short bar of $\\bar{a}$"]},
}

# --------------------------------------------------------------------------------------
# 長い横線 (否定の長いバー) の始まりと終わりの位置。folio 135・142・143・144・190 の 18 本。
# 原寸の頁画像 (img_all/hires/folio_NNN.png、幅 1445 画素) の画素で測った。
#   y・x0・x1 … 横線の高さと左右の端 (横に続く黒の連なりを機械で拾った値)
#   box       … 目で見た切り抜きの枠と拡大率
#   under     … 横線の下にある字と、その左右の端 (連結成分で測った値)。「字」は添字を除いた字の本体
#   start・end … 横線の始まり・終わりが字のどこに当たるか
#   n         … その行の式の中の長いバー (\overline・\KBarOver) のうち何番目か (左から 1, 2)
# 検査: 式に長いバーのある行は、すべてこの表にある (本数も同じ)。--measure DIR で、画像から横線の端を測り直して
# この表と比べる (画像はリポジトリの外にあるので、関門の検査には入れない)。
# --------------------------------------------------------------------------------------
RULE_POS = [
    {"id": "ch12-018", "n": 1, "folio": "135", "y": 813, "x0": 657, "x1": 705, "box": "587 793 775 878 x6",
     "under": "+ (655–678)・b (687–703)",
     "start": "+ の左端から 2 画素右。a (626–644) には掛からない", "end": "b の右端から 2 画素右 (≡ 707〜 の手前)"},
    {"id": "ch13-117", "n": 1, "folio": "142", "y": 701, "x0": 696, "x1": 761, "box": "600 685 880 765 x6",
     "under": "h₁ の添字 1 (697–709)・h₂ (711–731)・添字 2 (733–745)・斜線 (747–759)",
     "start": "h₁ の字 (677–693) の右、添字 1 の上。h₁ の短いバー (682–697) の右端に続く高さ違いの線",
     "end": "斜線の右端から 2 画素右 (次の h 761〜 の左端)"},
    {"id": "ch13-143", "n": 1, "folio": "143", "y": 355, "x0": 681, "x1": 759, "box": "570 335 880 410 x6",
     "under": "a (678–697)・+ (708–730)・ā (740–759)",
     "start": "a の左端から 3 画素右", "end": "ā の右端"},
    {"id": "ch13-144", "n": 1, "folio": "143", "y": 419, "x0": 639, "x1": 721, "box": "610 405 850 475 x6",
     "under": "a (646–666)・+ (677–700)・ā (708–727、短いバー 714–727)",
     "start": "a の左端から 7 画素左", "end": "ā の短いバーの中ほど (ā の右端から 6 画素左)。斜線 (729–741) には掛からない"},
    {"id": "ch14-002", "n": 1, "folio": "144", "y": 1040, "x0": 759, "x1": 798, "box": "620 1025 860 1095 x6",
     "under": "ā (757–777)・b (779–794)",
     "start": "ā の左端から 2 画素右", "end": "b の右端から 4 画素右 (斜線 795–808 の下端の上)"},
    {"id": "ch17-044", "n": 1, "folio": "190", "y": 305, "x0": 973, "x1": 1022, "box": "903 285 1092 370 x6",
     "under": "ā₁ (字と添字 966–999、短いバー 971–985)・ā₂ の字 (999–1019)",
     "start": "ā₁ の短いバーの左端から 2 画素右。e (951–964) には掛からない",
     "end": "ā₂ の字の右端から 3 画素右。添字 2 (1021〜) の左端に 2 画素かかる"},
    {"id": "ch17-045", "n": 1, "folio": "190", "y": 371, "x0": 650, "x1": 703, "box": "580 351 773 436 x6",
     "under": "ā₁ (字と添字 649–682)・ā₂ の字 (682–702)",
     "start": "ā₁ の左端から 1 画素右。e (634–646) には掛からない",
     "end": "ā₂ の字の右端から 1 画素右。添字 2 (703–716) の左端に 1 画素かかる"},
    {"id": "ch17-046", "n": 1, "folio": "190", "y": 440, "x0": 1066, "x1": 1116, "box": "996 420 1186 505 x6",
     "under": "ā₁ (1066–1085)・添字 1 (1087–1099)・ā₂ の字 (1101–1119)",
     "start": "ā₁ の左端。e (1051–1063) には掛からない",
     "end": "ā₂ の字の右端から 3 画素左。添字 2 (1121–1133) には掛からない"},
    {"id": "ch17-049", "n": 1, "folio": "190", "y": 699, "x0": 924, "x1": 1118, "box": "854 679 1188 764 x6",
     "under": "e (919–931) の右 8 画素・ā₁ (934–953)・添字 1 (954–966)・… ・ā (1043–1061)・添字 r − 1 (1063–1110)・"
              "斜線 (1114–1126) の左 5 画素",
     "start": "e の左端から 5 画素右 (e の右 3/5 が横線の下)",
     "end": "添字の 1 (1102–1110) の右端から 8 画素右、斜線の上端の手前"},
    {"id": "ch17-050", "n": 1, "folio": "190", "y": 761, "x0": 866, "x1": 994, "box": "796 741 1064 826 x6",
     "under": "ā₁ (字と添字 868–900)・… ・ā の字 (976–996)",
     "start": "ā₁ の左端から 2 画素左 (e 853–866 の右端)",
     "end": "最後の ā の字の右端から 2 画素左。添字 r − 1 (996〜) には掛からない"},
    {"id": "ch17-051", "n": 1, "folio": "190", "y": 851, "x0": 992, "x1": 1101, "box": "922 831 1171 916 x6",
     "under": "ā (993–1012)・… ・ā の字 (1087–1106)",
     "start": "1 つ目の ā の左端から 1 画素左。e (978–990) には掛からない",
     "end": "最後の ā の字の右端から 5 画素左。添字 r − 1 (1108〜) には掛からない"},
    {"id": "ch17-053", "n": 1, "folio": "190", "y": 1098, "x0": 761, "x1": 887, "box": "691 1078 957 1163 x6",
     "under": "ā₁ (760–779)・添字 1 (781–792)・… ・ā の字 (868–887)",
     "start": "ā₁ の左端から 1 画素右。e (745–757) には掛からない",
     "end": "最後の ā の字の右端。添字 r − 1 (888〜) には掛からない"},
    {"id": "ch17-054", "n": 1, "folio": "190", "y": 1192, "x0": 575, "x1": 693, "box": "505 1172 763 1257 x6",
     "under": "ā₁ (568–586、短いバー 573–586)・添字 1 (588–600)・… ・ā の字 (675–694)",
     "start": "ā₁ の短いバーの左端から 2 画素右。e (553–565) には掛からない",
     "end": "最後の ā の字の右端から 1 画素左。添字 r − 1 (695〜) には掛からない"},
    {"id": "ch17-057", "n": 1, "folio": "190", "y": 1608, "x0": 219, "x1": 343, "box": "149 1588 413 1673 x6",
     "under": "e (212–224) の右 6 画素・ā₁ (227–246)・添字 1 (248–259)・… ・ā の字 (325–344)",
     "start": "e の左端から 7 画素右 (e の右半分が横線の下)",
     "end": "最後の ā の字の右端から 1 画素左。添字 r − 1 (344〜) には掛からない"},
    {"id": "ch17-057", "n": 2, "folio": "190", "y": 1606, "x0": 522, "x1": 642, "box": "452 1586 712 1671 x6",
     "under": "ā₁ (字と添字 519–551)・… ・ā の字 (626–645)",
     "start": "ā₁ の左端から 3 画素右。e (505–517) には掛からない",
     "end": "最後の ā の字の右端から 3 画素左。添字 r − 1 (647〜) には掛からない"},
    {"id": "ch17-058", "n": 1, "folio": "190", "y": 1669, "x0": 586, "x1": 712, "box": "516 1649 782 1734 x6",
     "under": "斜線 (578–590) の右 5 画素・ā₁ (字と添字 592–625)・… ・ā の字 (700–719、短いバー 705–719)",
     "start": "ā₁ の左端から 6 画素左、斜線の上端の上",
     "end": "最後の ā の短いバーの中ほど (字の右端から 7 画素左)。添字 r − 1 (719〜) には掛からない"},
    {"id": "ch17-059", "n": 1, "folio": "190", "y": 1756, "x0": 1034, "x1": 1160, "box": "964 1736 1230 1821 x6",
     "under": "ā₁ (1033–1052)・添字 1 (1054–1066)・… ・ā の字 (1141–1160)",
     "start": "ā₁ の左端から 1 画素右。斜線 (1019–1032) には掛からない",
     "end": "最後の ā の字の右端。添字 r − 1 (1162〜) には掛からない"},
    {"id": "ch17-060", "n": 1, "folio": "190", "y": 1858, "x0": 581, "x1": 705, "box": "511 1838 775 1923 x6",
     "under": "ā₁ (字と添字 579–612)・… ・ā の字 (686–705)",
     "start": "ā₁ の左端から 2 画素右。斜線 (565–576) には掛からない",
     "end": "最後の ā の字の右端。添字 r − 1 (706〜) には掛からない"},
]


def fill_rule_lengths():
    """folio 190 の見比べの記録 (ch17-049) に、横線の長さを表 RULE_POS から入れる (数を手で書かない)。"""
    ln = lambda rp: rp["x1"] - rp["x0"] + 1
    f190 = [rp for rp in RULE_POS if rp["folio"] == "190"]
    l049 = [ln(rp) for rp in f190 if rp["id"] == "ch17-049"]
    l12 = [ln(rp) for rp in f190 if rp["id"] in ("ch17-044", "ch17-045", "ch17-046")]
    lr = [ln(rp) for rp in f190 if rp["id"] not in ("ch17-044", "ch17-045", "ch17-046", "ch17-049")]
    if len(l049) != 1 or not l12 or not lr or max(l12 + lr) >= l049[0]:
        raise SystemExit("長い横線の表から folio 190 の長さを入れられない")
    rem = PAGE_COMPARE["190"]["remark"]
    rem["ch17-049"] = rem["ch17-049"] % {"len049": l049[0], "n12": len(l12), "lo12": min(l12), "hi12": max(l12),
                                         "nr": len(lr), "lor": min(lr), "hir": max(lr)}


fill_rule_lengths()


# --------------------------------------------------------------------------------------
# 章ごとの考察に引く、台帳の章頭の記録からの抜き書き (記録のラベル, 始まり, 終わり)。
# 道具は「始まり … 終わり」を記録の本文から 1 字も変えずに切り出す (見つからなければ止まる)。
# --------------------------------------------------------------------------------------
PICKS = {
    10: [
        ("第 4 回", "未 6 行をすべて定理に落とした", "式行数は 29 のまま)。"),
        ("第 6 回", "これで Def. II・III・VII・XII の予告 4 本がすべて 定。", None),
        ("第 7 回", "印刷に但し書きの無い行に足した前提は、", "(細則: Cons を足しただけの形は ✓)。"),
        ("第 7 回 r1", "ch10-025 の転記を印刷どおり", "で確認)。"),
    ],
    11: [
        # 記録の途中の本数 (✓ 27・≈ 3、✓ 25・≈ 4・未 1) は今の集計と違うので、そこを含めずに抜く
        ("第 4 回", "phase6c の KeynesI (IProp・PrI・Cons) の部分集合の上で述べた。", "(ch10.md 細則 2)。"),
        ("第 4 回", "直し 3 回目: ch11-033", "反例モデル nec_11_033_hh を置いた"),
    ],
    12: [
        ("第 4 回", "(iv. b)(iv. c) の「unless …」は前提", "(Bool の sgn) で書いた。"),
        ("第 5 回", "定義 I–XIV の内訳は ✓ 10 / ≈ 4 / 定 5。", None),
        ("B51", "未 2 (ch12-055, 058) は判定を変えず、", "形式化の境界の記録)。"),
        ("第 6 回", "判定の変更は ch12-016 の ≈ → ✓ の 1 行", "Cons h・Cons (iand a h) を足す。"),
    ],
    13: [
        ("第 3 回", "Lean が背景の h を足した形", "は ≈ (一般形)。"),
        ("第 4 回", "未だった式行 111 本", "新しい公理なし)。"),
        ("第 4 回", "(e) 本公理系には前提側の置換", "各行の定理はそれぞれ成り立つ。"),
        ("第 5 回", "判定が変わった行は ch13-023 (≈ → ✓) の 1 行 (備考に理由)。", None),
    ],
    14: [
        ("第 4 回", "✎ は ch14-091", "所見候補 3 を反例で確認)。"),
        ("第 4 回の直し", "ch14-162 は連鎖の頭 ch14-161 の印刷", "で ✎ (所見候補 7)。"),
        ("B51", "ch14-175 は 未 (Keynes が却下:", "simplified_46_fails)。"),
        ("第 5 回", "h̄/h = 0 (したがって (26) の印刷どおりの前提 h)", "式行数 188 は不変。"),
    ],
    15: [
        ("第 3 回", "(52)(53) は ✎", "strict_fails)。"),
        ("第 4 回", "(f) (52) の証明行の狭義 >", "`th_15_vii_int_reading_fails`)。"),
        ("第 5 回", "(52)(53) の印刷形 (狭義の不等号) の反駁は、", "でも置いた。"),
    ],
    16: [
        ("第 4 回", "(d) ch16-111 の分母", "(所見候補 F16.1)。"),
        ("B51", "裸の「未」6 行", "に限るので付けない)。"),
    ],
    17: [
        ("不等号の活字", "「⩽」「⩾」は印刷の", "COLLATION の S 判定と整合)。"),
        ("第 4 回", "近似の「=」(ch17-072, 215, 216, 217)", "修正形と合わせて ✎。"),
        ("第 5 回", "≈→✎ 3 行 (061 (57.1)", "を前提に)。"),
        ("第 5 回", "内訳は ✓ 92・≈ 72・✎ 19・定 19・未 0。", None),
        ("第 5 回 r1", "folio 192 の印刷「x_s/xᵣ … x_t t̄h = x_s/t̄h」は本文", "場合に限った"),
    ],
}


def pick_excerpts(ch, records):
    out = []
    for label, start, end in PICKS[ch]:
        bodies = [b for lab, b in records if lab == label]
        if len(bodies) != 1:
            raise SystemExit(f"ch{ch}: 章頭の記録「{label}」が {len(bodies)} 個")
        body = bodies[0]
        if body.count(start) != 1:
            raise SystemExit(f"ch{ch}「{label}」: 始まりが {body.count(start)} 箇所: {start}")
        a = body.index(start)
        if end is None:
            b = a + len(start)
        else:
            k = body.find(end, a)
            if k < 0:
                raise SystemExit(f"ch{ch}「{label}」: 終わりが無い: {end}")
            b = k + len(end)
        out.append((label, body[a:b]))
    return out


COUNT_PAT = re.compile(r"✓ (\d+)・≈ (\d+)(?:・✎ (\d+))?(?:・定 (\d+))?(?:・未 (\d+))?")


def stale_counts(text, st):
    """抜き書きの中の章の判定の本数 (✓ N・≈ N …) のうち、今の集計と違うもの。"""
    bad = []
    for m in COUNT_PAT.finditer(text):
        for mark, val in zip(("✓", "≈", "✎", "定", "未"), m.groups()):
            if val is not None and int(val) != st[mark]:
                bad.append("%s: 今の集計は %s %d" % (m.group(0), mark, st[mark]))
    return bad


# --------------------------------------------------------------------------------------
# 道具が作る日本語 (見出し・凡例・ラベル)。出力に載る日本語のうち、台帳・COLLATION から来ないものはここだけ。
# --------------------------------------------------------------------------------------
L = {
    "title": "Keynes『確率論』(1921) 第 II 部の式の一覧と行ごとの検証結果",
    "legend": "凡例",
    "legend_items": [
        "基準にした版: J. M. Keynes, \\textit{A Treatise on Probability}, Macmillan, 1921 (初版)。"
        "この一覧の式は、全数台帳 (docs/全数台帳/ch10.md〜ch17.md) の「転記 (印刷どおり)」の欄を、"
        "道具 tools/latex\\_part\\_ii.py の規則で LaTeX に直したものである。規則では頁のとおりに組めない行は、"
        "頁の画像のとおりに組んだ (下の「上書きした行」)。訳書の文・図・頁は入れていない。",
        "頁は 1921 年版に印刷された頁番号 (folio) で示す。",
        "行 ID の読み方: chNN-KKK は、第 NN 章の台帳の KKK 番目の行。",
        "式は印刷どおりに組む。台帳が印刷の誤りとして \\ding{46} を付けた行も、式は印刷のままである。"
        "直した形は、その行の判定・備考と、その行の下に引いた COLLATION の行に書かれている。",
        "台帳の転記は式を 1 行に書く。積み上げた分数は「$\\div$」または「/」と丸括弧で 1 行に書かれており、"
        "この一覧もそのとおりに組む (転記に「(分数)」の注記がある箇所だけ分数の形に組む)。"
        "字体 (立体・斜体) の別は転記に無いので、英字 1 字はすべて数式の斜体で組む。",
        "上書きした行: 転記が長い横線を「(上にバー)」と書く行 (範囲は備考にある) と、1 行の転記では分数の並びを"
        "読み分けられない行 (ch14-227) は、1921 年版の頁の画像で確かめて、頁のとおりに組んだ。その行には、式の下に、"
        "根拠にした画像 (原寸の頁画像の名前と切り抜きの枠)、頁の画像で見たことの英語の注、台帳の転記の欄を載せる。"
        "頁との見比べで頁の印刷と違うと分かった転記は、台帳を頁に合わせて直してある (台帳の章頭の B82 の記録)。",
        "往復の検査は台帳の転記との一致しか見ない。転記そのものの欠けは、頁との見比べでしか見つからない。"
        "全行を頁の画像と見比べた頁は folio %(compared)s である (行ごとの結果と、長い横線の始まり・終わりの位置は "
        "README.md)。長い横線は、頁で横線の下にある字だけを横線の下に組んだ。",
        "角括弧の英語の注 [\\,\\ldots\\ in print] は、台帳の備考・判定の欄にある印刷の形・判読・欠け・印刷の引用番号に"
        "ついての注を、道具の表で短い英語にしたものである。もとの日本語の注は備考の欄にそのまま載っている。",
        "判定の記号 (台帳の式の行): \\ding{51} 印刷形、$\\approx$ 同値形、\\ding{46} 修正形、定 定義対応、未。"
        "記法・裸記号・参考の行には判定の記号が無い。判定・定理名と備考は、台帳の欄を 1 字も変えずに載せる。",
        "載せる行: 台帳の「式/記法」の欄が 式・記法・裸記号 の行を組む。裸記号の行は台帳の集計で数えない行だが、"
        "印刷にある記号の転記なので載せる。参考 の行は式として組まず、転記の欄をそのまま載せて未変換に数える。",
        "未変換の行: 変換の規則に当てはまらない行は推定で組まず、転記の欄をそのまま載せる。"
        "全 %(total)d 行のうち、規則で組んだ行 %(conv)d、上書きした行 %(over)d、未変換 %(unconv)d (下の一覧)。",
        "この一覧は、台帳の版 (タグ) %(tag)s から作った。",
        "章ごとの考察は、docs/COLLATION\\_INDEX\\_1921.md の行と、台帳の章頭の記録からの抜き書きである "
        "(1 字も変えない。文の途中から抜いたものがある)。文ごとに出どころを付ける。"
        "抜き書きの中の本数は、その記録の回の時点の数である (回は出どころに示す)。今の本数は各章の「集計」の表にある。",
        "COLLATION の行別の表のうち、分類が E で注記が空の行 (印刷と Lean が同じ形で、注記に書くことが無い行) は、"
        "章ごとの考察に引かない。分類が E でも注記のある行と、E 以外の分類の行は考察に引く。"
        "\\ding{46} の行の下には、その番号の行別の表の行を、分類によらず全部引く。",
        "組版は XeLaTeX または LuaLaTeX。PDF は別の環境で組む (この道具がするのは .tex の静的な検査まで)。"
        "この .tex は道具が作る。手で直さない。",
    ],
    "unconv_head": "未変換の行の一覧",
    "unconv_none": "未変換の行は無い。",
    "ov_head": "上書きした行の一覧",
    "ov_none": "上書きした行は無い。",
    "ovkind": {"scope": "転記は長い横線を「(上にバー)」と書く。横線の端を頁のとおりに組んだ",
               "layout": "転記は頁と同じ字。分数を頁のとおり積み上げて組んだ",
               "differs": "台帳の転記が頁と違う"},
    "override": "上書き",
    "ov_text": "頁の画像のとおりに組んだ。",
    "ov_img": "根拠の画像",
    "ov_box": "枠",
    "ledger_t": "台帳の転記",
    "row_folio": "folio",
    "row_num": "番号",
    "restate": "再掲",
    "cite": "引用元",
    "unconv": "未変換",
    "raw": "転記の欄",
    "anchor": "照合語",
    "verdict": "判定・定理名",
    "remark": "備考",
    "coll": "COLLATION 行別",
    "coll_cols": ("章", "folio", "Phase (Lean)", "分類", "注記"),
    "sum_head": "集計",
    "err_head": "\\protect\\ding{46} の行",
    "err_none": "\\ding{46} の行は無い。",
    "disc_head": "考察 (COLLATION と台帳の章頭の記録から)",
    "src": "出どころ",
    "src_ledger": "台帳 #1 章頭の記録「#2」",
    "src_coll": "docs/COLLATION\\_INDEX\\_1921.md",
    "rows_head": "行ごとの式と検証結果",
    "sum": {
        "rows": "台帳の行", "f": "式", "n": "記法", "b": "裸記号 (数えない行)", "r": "参考 (数えない行)",
        "conv": "規則で組んだ行", "over": "上書きした行 (頁の画像のとおり)", "unconv": "未変換の行",
        "ok": "\\ding{51} 印刷形 (式)", "eq": "$\\approx$ 同値形 (式)", "err": "\\ding{46} 修正形 (式)",
        "def": "定 定義対応 (式)", "mi": "未 (式)", "ext": "外 (式)",
    },
    "why": {
        "ref": "参考の行 (台帳の種別; 式として組まない)",
        "barscope": "「(上にバー)」の掛かる範囲が転記に書かれていない",
        "annot": "規則に無い注記がある",
        "char": "規則に無い字がある",
        "word": "英字の並びが語か並置か決められない",
        "collision": "往復で区別できない書き方がある",
    },
    "collkey": {
        "main": "行別の表", "sixc": "6c の表 (T: 前提の補充)", "dagger": "行別の表の下の注", "retract": "撤回",
        "none": "行別の表に、この章の行は無い。",
    },
}
RETRACT_CH = {"(33)": 14}      # 撤回の項目が属する章
DAGGER_CH = (14, 17)           # † の注 ((38.1) と (56)) を引く章


# --------------------------------------------------------------------------------------
# 組み立て
# --------------------------------------------------------------------------------------
def load():
    data = {}
    for ch in CHAPTERS:
        text = read_text(os.path.join(LEDGER_DIR, f"ch{ch}.md"))
        title, records, rows, totals = parse_ledger(text, ch)
        m = re.search(r"^- folio: (\d+)–(\d+)", text, re.M)
        data[ch] = {"title": title, "records": records, "rows": rows, "totals": totals,
                    "folio": (m.group(1), m.group(2))}
    coll = parse_collation(read_text(COLLATION))
    return data, coll


def convert_row(row):
    """('ok', latex) か ('ov', 上書きの latex) か ('un', 理由の鍵, 詳細)"""
    ov = OVERRIDES.get(row[C_ID])
    if row[C_KIND] == KIND_REF:
        if ov is not None:
            raise SystemExit("参考の行は上書きできない: " + row[C_ID])
        return ("un", "ref", "")
    if row[C_KIND] not in KIND_SET:
        raise SystemExit("知らない種別: " + row[C_KIND])
    if ov is not None:
        if row[C_FOLIO] != ov["folio"]:
            raise SystemExit("上書きの一覧の folio が台帳と違う: " + row[C_ID])
        if row[C_T] != ov["ledger"]:
            raise SystemExit("台帳の転記が、上書きの一覧を作ったときから変わった (上書きを見直す): %s\n  台帳: %s\n  一覧: %s"
                             % (row[C_ID], row[C_T], ov["ledger"]))
        return ("ov", ov["tex"])
    try:
        return ("ok", conv_math(row[C_T]))
    except Unconv as e:
        return ("un", e.key, e.detail)


def mark_of(row):
    return row[C_LEAN][:1] if row[C_KIND] == "式" else ""


def chapter_stats(rows, conv):
    st = {"rows": len(rows), "f": 0, "n": 0, "b": 0, "r": 0, "conv": 0, "over": 0, "unconv": 0}
    for m in MARKS:
        st[m] = 0
    for row, cv in zip(rows, conv):
        st[{"式": "f", "記法": "n", "裸記号": "b", "参考": "r"}[row[C_KIND]]] += 1
        st[{"ok": "conv", "ov": "over", "un": "unconv"}[cv[0]]] += 1
        if row[C_KIND] == "式":
            if mark_of(row) not in MARKS:
                raise SystemExit("式の行の判定の記号が読めない: " + row[C_ID])
            st[mark_of(row)] += 1
    return st


def coll_for(coll_main, ch, num):
    return [r for r in coll_main if r[0] == str(ch) and r[1] == num]


def g(*args):
    return "".join("{" + a + "}" for a in args)


def build_chapter(ch, d, coll):
    coll_main, coll_sixc, dagger, retract = coll
    rows = d["rows"]
    conv = [convert_row(r) for r in rows]
    st = chapter_stats(rows, conv)
    out = ["% 道具 tools/latex_part_ii.py が作る。手で直さない。",
           "\\KChapter" + g(str(ch), tex_text(d["title"]), d["folio"][0], d["folio"][1])]
    # 集計
    out.append("\\KSumBegin")
    if st["conv"] + st["over"] + st["unconv"] != st["rows"]:
        raise SystemExit(f"ch{ch}: 組んだ・上書きした・未変換の合計が行数と合わない")
    for key in ("rows", "f", "n", "b", "r", "conv", "over", "unconv") + MARKS:
        if key == "外" and st[key] == 0:
            continue
        out.append("\\KSum" + g(MARK_KEY.get(key, key), str(st[key])))
    out.append("\\KSumEnd")
    errs = [r for r in rows if mark_of(r) == "✎"]
    out.append("\\KErrBegin" + g(str(len(errs))))
    for r in errs:
        out.append("\\KErr" + g(r[C_ID], r[C_FOLIO], tex_text(r[C_NUM])))
    out.append("\\KErrEnd")
    # 考察
    out.append("\\KDiscBegin")
    n_coll = 0
    for r in coll_main:
        if r[0] == str(ch) and (r[4] != "E" or r[5]):
            out.append("\\KSrcColl" + g("main", *[tex_text(x) for x in r]))
            n_coll += 1
    for r in coll_sixc:
        if r[0] == str(ch):
            out.append("\\KSrcColl" + g("sixc", *[tex_text(x) for x in r]))
            n_coll += 1
    if ch in DAGGER_CH:
        for para in dagger:
            out.append("\\KSrcCollText" + g("dagger", tex_text(para)))
            n_coll += 1
    for para in retract:
        key = para.split(":", 1)[0]
        if RETRACT_CH.get(key) == ch:
            out.append("\\KSrcCollText" + g("retract", tex_text(para)))
            n_coll += 1
    if n_coll == 0:
        out.append("\\KNoColl")
    for label, text in pick_excerpts(ch, d["records"]):
        bad = stale_counts(text, st)
        if bad:
            raise SystemExit(f"ch{ch}「{label}」: 抜き書きの中の本数が今の集計と違う (抜く範囲を直す): {bad}")
        out.append("\\KSrcLedger" + g(f"ch{ch}.md", tex_text(label), tex_text(text)))
    out.append("\\KDiscEnd")
    # 行
    out.append("\\KRowsBegin")
    report = {"unconv": [], "over": [], "note_miss": [], "note_skip": [], "notes": 0, "page_notes": 0}
    for row, cv in zip(rows, conv):
        out.append("\\KRow" + g(row[C_ID], row[C_FOLIO], tex_text(row[C_SEC]), tex_text(row[C_POS]),
                                tex_text(row[C_DISP]), tex_text(row[C_NUM]), tex_text(row[C_KIND])))
        if row[C_RE] not in ("—", ""):
            out.append("\\KRestate" + g(tex_text(row[C_RE])))
        if row[C_CITE] not in ("—", ""):
            out.append("\\KCite" + g(tex_text(row[C_CITE])))
        if cv[0] in ("ok", "ov"):
            out.append(("\\KFormD" if row[C_DISP] == "表示" else "\\KFormI") + g(cv[1]))
        else:
            out.append("\\KUnconv" + g(cv[1], tex_text(row[C_T])))
            report["unconv"].append((row[C_ID], cv[1], cv[2], row[C_T]))
        if cv[0] == "ov":
            ov = OVERRIDES[row[C_ID]]
            out.append("\\KOverride" + g(row[C_ID], ov["folio"], tex_text(ov["img"]), tex_text(ov["box"]), ov["kind"]))
            for x in ov["note"]:
                out.append("\\KPrint" + g(x))
            out.append("\\KLedgerT" + g(tex_text(row[C_T])))
            report["over"].append(row[C_ID])
            report["notes"] += len(ov["note"])
        notes, miss, skipped = print_notes(row)
        if row[C_ID] in PAGE_NOTES:
            if cv[0] != "ok" or row[C_FOLIO] != PAGE_NOTES[row[C_ID]]["folio"]:
                raise SystemExit("頁から足す注の表が合わない (規則で組んだ行でない・folio が違う): " + row[C_ID])
            notes = notes + PAGE_NOTES[row[C_ID]]["note"]
            report["page_notes"] += len(PAGE_NOTES[row[C_ID]]["note"])
        for x in notes:
            out.append("\\KPrint" + g(x))
        report["notes"] += len(notes)
        for x in miss:
            report["note_miss"].append((row[C_ID], x))
        for col, key, around in skipped:
            report["note_skip"].append((row[C_ID], col, key, around))
        if row[C_ANCHOR]:
            out.append("\\KAnchor" + g(tex_text(row[C_ANCHOR])))
        out.append("\\KVerdict" + g(tex_text(row[C_LEAN])))
        if row[C_NOTE]:
            out.append("\\KRemark" + g(tex_text(row[C_NOTE])))
        if mark_of(row) == "✎":
            for r in coll_for(coll_main, ch, row[C_NUM]):
                out.append("\\KColl" + g(*[tex_text(x) for x in r]))
        out.append("\\KRowEnd")
    out.append("\\KRowsEnd")
    return "\n".join(out) + "\n", st, report


# \KLine (判定・定理名、備考、照合語などの行) は右を揃えない (\raggedright)。定理名や式の断片のように途中で折れない
# 英字の並びが行末に来ても、行の幅からはみ出さないようにするため (B82。この機械に TeX が無く、組版では確かめていない)。
PREAMBLE = r"""% 道具 tools/latex_part_ii.py が作る。手で直さない。
% 組版: xelatex main.tex または lualatex main.tex (目次のため 2 回)。
\documentclass[autodetect-engine,dvipdfmx-if-dvi,ja=standard,a4paper,10pt]{bxjsarticle}
\usepackage{amsmath,amssymb}
\usepackage{pifont}
\usepackage{newunicodechar}
\setcounter{secnumdepth}{0}
\setlength{\emergencystretch}{3em}
% --- 本文の中の、ASCII でも和文でもない字 ---
\newcommand{\KTbar}[1]{\ensuremath{\bar{\mbox{#1}}}}
\newcommand{\KU}{\_\allowbreak}
%%UNICHARS%%
% --- 式の中の語 (前後で行を折れる) と、注記つきの形 ---
\newcommand{\KT}[1]{\allowbreak\text{#1}\allowbreak}
\newcommand{\KBarOver}[1]{\overline{#1}}
\newcommand{\KFrac}[2]{\frac{#1}{#2}}
\newcommand{\KFracUL}[2]{\frac{#1}{#2}}
\newcommand{\KFracPre}[3]{#1\frac{#2}{#3}}
% --- 章の頭 ---
\newcommand{\KChapter}[4]{\clearpage\section{#2\quad (folio #3--#4)}}
\newcommand{\KSumLabel}[2]{\expandafter\newcommand\csname KSL:#1\endcsname{#2}}
%%SUMLABELS%%
\newcommand{\KSumBegin}{\subsection{%%L:sum_head%%}\noindent\begin{tabular}{@{}lr@{}}}
\newcommand{\KSum}[2]{\csname KSL:#1\endcsname & #2 \\}
\newcommand{\KSumEnd}{\end{tabular}\par}
\newcommand{\KErrBegin}[1]{\subsection{%%L:err_head%% (#1)}\ifnum#1=0 %%L:err_none%%\par\fi\begingroup\small\raggedright\noindent}
\newcommand{\KErr}[3]{\mbox{#1 (f.\,#2, #3)}\quad\allowbreak}
\newcommand{\KErrEnd}{\par\endgroup}
\newcommand{\KDiscBegin}{\subsection{%%L:disc_head%%}\begingroup\small}
\newcommand{\KDiscEnd}{\endgroup}
\newcommand{\KSrcTag}[1]{\par\nobreak\noindent\hfill{\footnotesize [%%L:src%%: #1]}\par\addvspace{0.8ex}}
\newcommand{\KCollKey}[2]{\expandafter\newcommand\csname KCK:#1\endcsname{#2}}
%%COLLKEYS%%
\newcommand{\KSrcColl}[7]{\par\noindent #3 --- %%L:coll_c0%% #2, folio #4, %%L:coll_c2%%: #5, %%L:coll_c3%%: #6\ifx\relax#7\relax\else, %%L:coll_c4%%: #7\fi
  \KSrcTag{%%L:src_coll%% \csname KCK:#1\endcsname}}
\newcommand{\KSrcCollText}[2]{\par\noindent #2\KSrcTag{%%L:src_coll%% \csname KCK:#1\endcsname}}
\newcommand{\KNoColl}{\par\noindent %%L:src_coll%%: \csname KCK:none\endcsname\par\addvspace{0.8ex}}
\newcommand{\KSrcLedger}[3]{\par\noindent #3\KSrcTag{%%L:src_ledger%%}}
% --- 行 ---
\newcommand{\KRowsBegin}{\subsection{%%L:rows_head%%}}
\newcommand{\KRowsEnd}{}
\newcommand{\KRow}[7]{\par\addvspace{2.2ex plus 0.6ex}\noindent
  \textbf{#1}\quad %%L:row_folio%% #2\quad \S\,#3\quad #4 / #5\quad %%L:row_num%% #6\quad [#7]\par\nobreak}
\newcommand{\KLine}[2]{\par\nobreak{\small\raggedright\noindent\hangindent=2em\hangafter=1\relax\textbf{#1}\hspace{0.6em}#2\par}}
\newcommand{\KRestate}[1]{\KLine{%%L:restate%%}{#1}}
\newcommand{\KCite}[1]{\KLine{%%L:cite%%}{#1}}
\newcommand{\KFormBox}[1]{\par\nobreak\vspace{0.6ex}\noindent\hspace{2em}%
  \parbox[t]{\dimexpr\linewidth-2em\relax}{\raggedright\relpenalty=200 \binoppenalty=300 #1}\par\nobreak\vspace{0.6ex}}
\newcommand{\KFormI}[1]{\KFormBox{$#1$}}
\newcommand{\KFormD}[1]{\KFormBox{$\displaystyle #1$}}
\newcommand{\KWhy}[2]{\expandafter\newcommand\csname KWH:#1\endcsname{#2}}
%%WHYS%%
\newcommand{\KUnconv}[2]{\KLine{%%L:unconv%%}{\csname KWH:#1\endcsname}\KLine{%%L:raw%%}{#2}}
\newcommand{\KOvKind}[2]{\expandafter\newcommand\csname KOV:#1\endcsname{#2}}
%%OVKINDS%%
\newcommand{\KOverride}[5]{\KLine{%%L:override%%}{#1 (\csname KOV:#5\endcsname): %%L:ov_text%% %%L:ov_img%% #3 (folio #2), %%L:ov_box%% #4}}
\newcommand{\KLedgerT}[1]{\KLine{%%L:ledger_t%%}{#1}}
\newcommand{\KPrint}[1]{\par\nobreak\noindent\hspace{2em}{\small [#1]\par}}
\newcommand{\KAnchor}[1]{\KLine{%%L:anchor%%}{#1}}
\newcommand{\KVerdict}[1]{\KLine{%%L:verdict%%}{#1}}
\newcommand{\KRemark}[1]{\KLine{%%L:remark%%}{#1}}
\newcommand{\KColl}[6]{\KLine{%%L:coll%%}{%%L:coll_c0%% #1, #2, folio #3, %%L:coll_c2%%: #4, %%L:coll_c3%%: #5\ifx\relax#6\relax\else, %%L:coll_c4%%: #6\fi}}
\newcommand{\KRowEnd}{\par}
% --- 未変換の一覧 ---
\newcommand{\KUnconvItem}[3]{\par\noindent #1 (folio #2)\quad \csname KWH:#3\endcsname\par}
% --- 上書きした行の一覧 ---
\newcommand{\KOverrideItem}[3]{\par\noindent #1 (folio #2)\quad \csname KOV:#3\endcsname\par}
\title{%%L:title%%}
\author{}
\date{}
\begin{document}
\maketitle
"""


def build_main(stats, unconv_all, over_all):
    total = sum(s["rows"] for s in stats.values())
    conv = sum(s["conv"] for s in stats.values())
    over = sum(s["over"] for s in stats.values())
    unconv = sum(s["unconv"] for s in stats.values())
    pre = PREAMBLE
    pre = pre.replace("%%OVKINDS%%", "\n".join("\\KOvKind{%s}{%s}" % kv for kv in L["ovkind"].items()))
    uni = ["\\newunicodechar{%s}{%s}" % (c, TEXT_UNI[c]) for c in sorted(used_uni)]
    pre = pre.replace("%%UNICHARS%%", "\n".join(uni))
    pre = pre.replace("%%SUMLABELS%%", "\n".join("\\KSumLabel{%s}{%s}" % kv for kv in L["sum"].items()))
    pre = pre.replace("%%COLLKEYS%%", "\n".join("\\KCollKey{%s}{%s}" % kv for kv in L["collkey"].items()))
    pre = pre.replace("%%WHYS%%", "\n".join("\\KWhy{%s}{%s}" % kv for kv in L["why"].items()))
    for i, c in enumerate(L["coll_cols"]):
        pre = pre.replace("%%%%L:coll_c%d%%%%" % i, c)
    for k, v in L.items():
        if isinstance(v, str):
            pre = pre.replace("%%L:" + k + "%%", v)
    if "%%" in pre:
        raise SystemExit("前文に埋め残し: " + pre[pre.index("%%"):][:40])
    out = [pre.rstrip("\n"), "\\section{%s}" % L["legend"], "\\begin{enumerate}"]
    compared = "・".join(sorted(PAGE_COMPARE))
    for item in L["legend_items"]:
        out.append("\\item " + item % {"total": total, "conv": conv, "over": over, "unconv": unconv,
                                       "tag": LEDGER_VER, "compared": compared})
    out.append("\\end{enumerate}")
    out.append("\\subsection{%s}" % L["ov_head"])
    if not over_all:
        out.append(L["ov_none"])
    for rid, folio, kind in over_all:
        out.append("\\KOverrideItem" + g(rid, folio, kind))
    out.append("\\subsection{%s}" % L["unconv_head"])
    if not unconv_all:
        out.append(L["unconv_none"])
    for rid, folio, key in unconv_all:
        out.append("\\KUnconvItem" + g(rid, folio, key))
    out.append("\\tableofcontents")
    for ch in CHAPTERS:
        out.append("\\input{ch%d}" % ch)
    out.append("\\end{document}")
    return "\n".join(out) + "\n"


def compare_rows(data):
    """頁との見比べの記録を行ごとに開く。[(folio, [(行 ID, 結果の鍵, 気づいたこと)])]。台帳と合わなければ止まる。"""
    by_folio, order = {}, {}
    for ch in CHAPTERS:
        for r in data[ch]["rows"]:
            by_folio.setdefault(r[C_FOLIO], []).append(r[C_ID])
            order[r[C_ID]] = r[C_FOLIO]
    out = []
    for folio in sorted(PAGE_COMPARE):
        pc = PAGE_COMPARE[folio]
        ids = by_folio.get(folio, [])
        if not ids or (ids[0], ids[-1], len(ids)) != (pc["first"], pc["last"], pc["n"]):
            raise SystemExit("見比べの記録の行の範囲が台帳と違う: folio %s (台帳 %s〜%s %d 行)" % (
                folio, ids[0] if ids else "-", ids[-1] if ids else "-", len(ids)))
        for rid in list(pc["diff"]) + list(pc["remark"]):
            if rid not in ids:
                raise SystemExit("見比べの記録の行 ID がその頁に無い: folio %s %s" % (folio, rid))
        for rid in pc["diff"]:
            if rid not in OVERRIDES:
                raise SystemExit("頁と違った行が上書きの一覧に無い: " + rid)
        for rid in ids:
            if rid in OVERRIDES and rid not in pc["diff"]:
                raise SystemExit("上書きの一覧の行が、見比べの記録では頁と同じになっている: " + rid)
        out.append((folio, [(rid, OVERRIDES[rid]["kind"] if rid in pc["diff"] else "same", pc["remark"].get(rid, ""))
                            for rid in ids]))
    for rid in OVERRIDES:
        if rid not in order:
            raise SystemExit("上書きの一覧の行 ID が台帳に無い: " + rid)
        if order[rid] not in PAGE_COMPARE and rid not in OVERRIDE_SINGLE:
            raise SystemExit("上書きの一覧の行が、見比べの記録にも単独で確かめた行の一覧にも無い: " + rid)
        if not OVERRIDES[rid].get("free") and not override_base_ok(rid):
            raise SystemExit("上書きの LaTeX から上書きの分を取り除いても、台帳の転記の変換と同じにならない: " + rid)
    for rid in OVERRIDE_SINGLE:
        if rid not in order or order[rid] in PAGE_COMPARE:
            raise SystemExit("単独で確かめた行の一覧が合わない: " + rid)
    for folio in PAGE_SCANNED:
        if folio in PAGE_COMPARE or folio not in by_folio:
            raise SystemExit("粗く見た頁の一覧が合わない: folio " + folio)
    for rid, pn in PAGE_NOTES.items():
        if order.get(rid) != pn["folio"] or pn["folio"] not in PAGE_COMPARE or rid in OVERRIDES:
            raise SystemExit("頁から足す注の表の行が合わない (台帳の folio・見比べた頁・上書きの一覧): " + rid)
        if rid not in PAGE_COMPARE[pn["folio"]]["remark"]:
            raise SystemExit("頁から足す注の行に、見比べの記録の「気づいたこと」が無い: " + rid)
    seen_rule = set()
    for rp in RULE_POS:
        if order.get(rp["id"]) != rp["folio"] or rp["folio"] not in PAGE_COMPARE:
            raise SystemExit("長い横線の表の行が合わない (台帳の folio・見比べた頁): " + rp["id"])
        if (rp["id"], rp["n"]) in seen_rule or not rp["x0"] < rp["x1"]:
            raise SystemExit("長い横線の表の行が重なっている・端が逆: %s %d" % (rp["id"], rp["n"]))
        seen_rule.add((rp["id"], rp["n"]))
        if not re.fullmatch(r"\d+ \d+ \d+ \d+ x\d", rp["box"]):
            raise SystemExit("長い横線の表の枠の形: " + rp["id"])
    dot_punct_check(data)
    return out


LONG_BAR = re.compile(r"\\(?:overline|KBarOver)\{")


def rule_pos_mismatch(data):
    """式に長いバー (\\overline・\\KBarOver) のある行と表 RULE_POS の行を突き合わせる。合わない行のリスト。"""
    ns, want = {}, {}
    for rp in RULE_POS:
        ns.setdefault(rp["id"], []).append(rp["n"])
    for rid, v in ns.items():
        want[rid] = len(v) if sorted(v) == list(range(1, len(v) + 1)) else -1
    got = {}
    for ch in CHAPTERS:
        for r in data[ch]["rows"]:
            cv = convert_row(r)
            if cv[0] in ("ok", "ov") and LONG_BAR.search(cv[1]):
                got[r[C_ID]] = len(LONG_BAR.findall(cv[1]))
    return sorted(rid for rid in set(want) | set(got) if want.get(rid) != got.get(rid))


RESULT_JA = {"same": "頁と同じ", "differs": "頁と違う → 上書き",
             "scope": "頁と同じ (長い横線の端を頁のとおりに組むため上書き)",
             "layout": "頁と同じ (分数を積み上げて組むため上書き)"}


def md_cell(s):
    return s.replace("|", "\\|")


def build_readme(data, stats, reports):
    """docs/latex_part_ii/README.md (数は台帳と表から作る)。"""
    tot = {k: sum(s[k] for s in stats.values()) for k in ("rows", "conv", "over", "unconv")}
    o = ["# 第 II 部の式の一覧 (LaTeX)", "",
         "道具 `tools/latex_part_ii.py` が作る。手で直さない (直すのは道具の表)。", "",
         "- `main.tex` と `ch10.tex`〜`ch17.tex`: 全数台帳 ch10〜ch17 の「転記 (印刷どおり)」の欄を LaTeX に組んだ一覧と、"
         "行ごとの判定・定理名・備考。基準は 1921 年版の頁。",
         "- **PDF は別の環境で組む。** ここには PDF を置かない。組版は `xelatex main.tex` か `lualatex main.tex` を 2 回 "
         "(文書クラス bxjsarticle、amsmath・amssymb・pifont・newunicodechar)。",
         "- この道具が確かめるのは静的な検査まで: 波括弧の対応、制御綴りが定義済みの表にあること、上付き・下付きの重なり、"
         "本文の字が `\\newunicodechar` の表にあること。TeX エンジンでの組版は、この道具では確かめていない。",
         "- 作り直し: `python3 -I -B tools/latex_part_ii.py --write`、検査: `--check`、ほかに `--report` `--overrides` "
         "`--compare` `--dots` `--measure DIR` `--rules` `--provenance` `--sample SEED` `--diff-tag TAG`。",
         "- 台帳の版 (タグ): %s。" % LEDGER_VER, "",
         "## 行数", "",
         "| 章 | 台帳の行 | 規則で組んだ行 | 上書きした行 | 未変換の行 |", "| --- | ---: | ---: | ---: | ---: |"]
    for ch in CHAPTERS:
        s = stats[ch]
        o.append("| ch%d | %d | %d | %d | %d |" % (ch, s["rows"], s["conv"], s["over"], s["unconv"]))
    o.append("| 計 | %d | %d | %d | %d |" % (tot["rows"], tot["conv"], tot["over"], tot["unconv"]))
    o += ["", "未変換の行は、台帳の種別が 参考 の行 (語による言明の要約など。式として組まない) だけである。"
          if all(key == "ref" for ch in CHAPTERS for _, key, _, _ in reports[ch]["unconv"])
          else "未変換の行は main.tex の「未変換の行の一覧」にある。", "",
          "## 上書きの一覧 (規則では頁のとおりに組めない行)", "",
          "転記が長い横線を「(上にバー)」と書く行 (scope。範囲は台帳の備考にある) と、1 行の転記では分数の並びを"
          "読み分けられない行 (layout) を、頁の画像のとおりに組んだ。台帳の転記が頁の印刷と違う行 (differs) は、"
          "B82 で台帳を頁に合わせて直したので、今は無い。根拠の画像は、1921 年版の頁を描画した原寸の画像 "
          "(リポジトリの外の、原典照合の画像の置き場) の名前と、切り抜きの枠 (x0 y0 x1 y1、原寸画像の画素) と拡大率。", "",
          "| 行 ID | folio | 種類 | 頁のとおりの LaTeX | 根拠の画像と枠 | 台帳の転記 |", "| --- | --- | --- | --- | --- | --- |"]
    for rid, ov in OVERRIDES.items():
        o.append("| %s | %s | %s | `%s` | %s: %s | %s |" % (
            rid, ov["folio"], ov["kind"], md_cell(ov["tex"]), ov["img"], ov["box"], md_cell(ov["ledger"])))
    n_free = sum(1 for ov in OVERRIDES.values() if ov.get("free"))
    o += ["", "上書きした %d 行のうち %d 行は、上書きの LaTeX から上書きの分 (長いバー・細い空白) を取り除くと、"
          "台帳の転記を規則で変換したものと同じになることを道具が確かめる。残りの %d 行 (%s) は分数を積み上げた形に"
          "組み直したので、この突き合わせをしていない。" % (
              len(OVERRIDES), len(OVERRIDES) - n_free, n_free,
              "・".join(r for r, ov in OVERRIDES.items() if ov.get("free"))),
          "この突き合わせで、scope の行は台帳の転記から「 (上にバー)」を取ってから比べる。"
          + ("そのほかに読み替えを当ててから比べる行は次のとおり。" if any(ov.get("edit") for ov in OVERRIDES.values())
             else "そのほかの読み替えを当てる行は無い。"), ""]
    for rid, ov in OVERRIDES.items():
        for old, new in ov.get("edit", []):
            o.append("- %s: 「%s」 → 「%s」" % (rid, old, new))
    if any(ov.get("edit") for ov in OVERRIDES.values()):
        o.append("")
    o += ["### 台帳を頁に合わせて直し、上書きから外した行 (B82)", "",
          "B80・B81 の見比べで、台帳の転記・備考が頁の印刷と違うと分かった行は、B82 で台帳を直した。直した転記は規則で"
          "頁のとおりに組めるので、次の行は上書きの一覧から外した (頁の画像の名前と枠は、台帳の各章の章頭の B82 の記録)。", "",
          "| 行 ID | folio | 頁の印刷 | 今の転記 |", "| --- | --- | --- | --- |"]
    rows_now = {r[C_ID]: r for ch in CHAPTERS for r in data[ch]["rows"]}
    for rid, what in UNOVERRIDDEN:
        if rid in OVERRIDES:
            raise SystemExit("上書きから外した行の表の行が、上書きの一覧にある: " + rid)
        o.append("| %s | %s | %s | %s |" % (rid, rows_now[rid][C_FOLIO], md_cell(what), md_cell(rows_now[rid][C_T])))
    o += ["", "同じ B82 で、上書きの一覧に残した行の転記も頁に合わせて直した: ch14-227 (分子の点を取った)、ch17-045・046・050・"
          "051・053・054・057 (「 (上にバー)」を横線の下の字の並びの直後に置き直した。046 の a₂ の項は二重のバー ā̄₁ に)、"
          "ch17-058・059・060 (e/ のあとの長い横線を転記に入れた)。ch17-055 は末尾の終止符を取った (上書きの一覧の行ではない)。"]
    o += ["",
          "長い横線は、頁で横線の下にある字だけを `\\overline` の中に入れて組む。folio 190 の横線は、ch17-049 を除いて、"
          "最後の ā の字で終わるので、`\\overline{… \\bar{a}}_{r-1}` の形に組んだ (添字 r−1 には掛からない。ch17-044・045 は、"
          "横線の右端が添字 2 の左端に 2 画素・1 画素かかる)。"
          "横線が隣の字に数画素かかる・全体が数画素ずれている、は式に入れず、英語の注に書いた。", "",
          "## 頁の画像との見比べの記録", "",
          "往復の検査は台帳の転記との一致しか見ない。転記そのものの欠けは、頁との見比べでしか見つからない。",
          "次の頁は、台帳の全行を頁の画像と見比べた。見比べたもの: 字・添字・プライム・バー (1 字のバーと長いバー。"
          "長いバーは始まりと終わりの位置まで)・関係の記号・積の点・括弧・句読点。見比べていないもの: 字体 (立体・斜体)、"
          "字の間隔、分数や根号を 1 行に書くための丸括弧 (台帳の決め)。", ""]
    for folio, rows in compare_rows(data):
        pc = PAGE_COMPARE[folio]
        n_diff = sum(1 for _, res, _ in rows if res != "same")
        o += ["### folio %s (%s〜%s、%d 行: 転記が頁と違う行 %d、頁のとおりに組むため上書きした行 %d)" % (
            folio, pc["first"], pc["last"], pc["n"], sum(1 for _, res, _ in rows if res == "differs"), n_diff), "",
            "見た画像: " + "; ".join(pc["imgs"]), "",
            "| 行 ID | 結果 | 気づいたこと |", "| --- | --- | --- |"]
        for rid, res, rem in rows:
            o.append("| %s | %s | %s |" % (rid, RESULT_JA[res], md_cell(rem)))
        o.append("")
    folio_of = {r[C_ID]: r[C_FOLIO] for ch in CHAPTERS for r in data[ch]["rows"]}
    dots = dot_rows(data)
    n_cmp_rows = sum(pc["n"] for pc in PAGE_COMPARE.values())
    o += ["### 式の末尾の句読点 (B82 r1・r2)", "",
          "式の末尾の句読点 (「,」「.」「;」) は、台帳の転記に入れる (決まりは `docs/全数台帳/README.md`)。"
          "上の %d 頁 (folio %s) の %d 行のうち、式の行の全部 (%d 行) と、記法を名付ける行 %s について、末尾の句読点を"
          "頁と比べた (式の行は B82 r1、%s は B82 r2)。頁と違っていた %d 行 (%s) の転記に、頁の句読点を入れた "
          "(上の表の「気づいたこと」)。比べたほかの行の末尾は転記のとおりだった。"
          "この %d 頁の残りの %d 行 (式でない行) は、頁で見たうえで、決まりの対象にしていない (下の 2 つ目の表)。" % (
              len(PAGE_COMPARE), "・".join(sorted(PAGE_COMPARE)), n_cmp_rows, n_cmp_rows - len(PUNCT_SKIP)
              - len(PUNCT_FIXED_R2), "・".join(PUNCT_FIXED_R2), "・".join(PUNCT_FIXED_R2), len(PUNCT_FIXED),
              "・".join("%s「%s」" % (rid, p) for rid, p in PUNCT_FIXED.items()), len(PAGE_COMPARE), len(PUNCT_SKIP)),
          "**末尾の句読点を頁と比べたのは、この %d 頁だけである。** ほかの頁の行の末尾の句読点は、頁と比べていない。"
          % len(PAGE_COMPARE), "",
          "| folio | 見た枠 (img_all/hires/folio_NNN.png) |", "| --- | --- |"]
    for folio in sorted(PUNCT_IMGS):
        o.append("| %s | %s |" % (folio, PUNCT_IMGS[folio]))
    o += ["",
          "決まりの対象にしていない %d 行 (B82 r2 で頁を見た。「;」でつないだ行の、最後の記法の後ろの句読点を転記に"
          "入れるかどうかは、決まりが無く裁定待ち):" % len(PUNCT_SKIP), "",
          "| 行 ID | folio | なぜ対象にしないか | 頁でその後ろにあるもの | 見た枠 (img_all/hires/) |",
          "| --- | --- | --- | --- | --- |"]
    for rid, (why, page, box) in PUNCT_SKIP.items():
        o.append("| %s | %s | %s | %s | %s |" % (rid, folio_of[rid], md_cell(why), md_cell(page), box))
    o += ["",
          "### 積の点の高さ (B82 r1)", "",
          "積の点は、頁の高さで書き分ける (決まりは `docs/全数台帳/README.md`): 頁で中ほどの高さ (組み上げた分数の横線の"
          "高さ、または字の並び線よりはっきり上) に打った点は、転記で「·」、LaTeX で `\\cdot`。並び線の上に打った点は、"
          "転記で「 . 」、LaTeX で `\\mathbin{.}`。",
          "B82 r1 で、第 II 部の台帳の転記に積の点のある行を全部、原寸の頁画像 (img_all/hires/folio_NNN.png) で点を "
          "1 つずつ測って見た (測った値と判じ方は `docs/全数台帳/ch14.md` の章頭の B82 r1 の記録。見た枠は、図鑑の座標表 "
          "`docs/atlas/chNN/coords.json` のその行の帯)。今の台帳で転記に積の点のある行は %d 行 (folio %s〜%s) で、"
          "そのうち「·」のある行は %d 行。" % (
              len(dots), min(f for _, f, _, _ in dots), max(f for _, f, _, _ in dots),
              sum(1 for _, _, _, nm in dots if nm)), "",
          "| 行 ID | folio | 頁の点 | 転記 |", "| --- | --- | --- | --- |"]
    for rid, (n, what) in DOT_RAISED.items():
        o.append("| %s | %s | %s | 「·」に直した (%d 個) |" % (rid, folio_of[rid], md_cell(what), n))
    for rid, n in DOT_KEPT.items():
        o.append("| %s | %s | 中ほどの高さ (頁で確かめた) | もとから「·」(%d 個) |" % (rid, folio_of[rid], n))
    for rid, what in DOT_OPEN.items():
        o.append("| %s | %s | 判じられない: %s | 直していない (「.」のまま) |" % (rid, folio_of[rid], md_cell(what)))
    for rid, what in DOT_ABSENT.items():
        o.append("| %s | %s | 頁に点が無い: %s | 「 . 」を取った |" % (rid, folio_of[rid], md_cell(what)))
    o += ["",
          "表に無い行の点は、頁で並び線の上にあり、転記は「.」のままである (行 ID は下の「積の点のある行の全部」)。"
          "判じられない行は、点が横線の高さと並び線の間にあるか、同じ行・隣の行の終止符と同じ高さにあって、"
          "どちらとも言えなかった行で、転記は変えず、台帳の備考に「%s」と書いた (B82 r2 の裁定)。" % DOT_OPEN_REMARK, "",
          "#### 積の点のある行の全部 (%d 行)" % len(dots), "",
          "今の台帳で転記に積の点のある行の全部。道具の `--dots` が同じ一覧を、見た枠 (図鑑の座標表の、その行の帯) つきで"
          "出す。「頁での高さ」は、中ほど (「·」)・並び線の上 (「.」)・判じられない、の 3 つ。章ごとの行数: %s。" % (
              "、".join("ch%d %d 行" % (ch, sum(1 for rid, _, _, _ in dots if rid.startswith("ch%d-" % ch)))
                        for ch in CHAPTERS)), "",
          "| 行 ID | folio | 転記の「.」 | 転記の「·」 | 頁での高さ | 直したかどうか |",
          "| --- | --- | ---: | ---: | --- | --- |"]
    tab = dot_table(data)
    for rid, folio, nb, nm, height, fixed in tab:
        o.append("| %s | %s | %d | %d | %s | %s |" % (rid, folio, nb, nm, height, fixed))
    o += ["",
          "頁での高さごとの行数: %s。直した行は %d 行。" % (
              "、".join("%s %d 行" % (k, sum(1 for t in tab if t[4].startswith(k)))
                        for k in ("中ほど", "並び線の上", "判じられない")),
              sum(1 for t in tab if t[5].startswith("直した"))),
          "%s は、頁に点が無く、転記の「 . 」を取ったので、この一覧に無い。" % "・".join(DOT_ABSENT), ""]
    o += ["### 長い横線の始まりと終わりの位置 (folio 135・142・143・144・190)", "",
          "長い横線 (否定の長いバー) %d 本について、横線の左右の端と、その下の字の左右の端を、原寸の頁画像 "
          "(img_all/hires/folio_NNN.png、幅 1445 画素) の画素で測った。横線の端は、横に 30 画素以上続く黒の連なりを"
          "頁ごとに機械で拾い、6 倍の切り抜きで 1 本ずつ目で確かめた (拾った連なりのうち、本文の字の飾りが横に"
          "つながったものは除いた)。字の端は、横線の下の連結成分で測った。「字」は添字を除いた字の本体、括弧の中の数は"
          "左右の端の x 座標。" % len(RULE_POS), "",
          "| 行 ID | 横線 (y; x 始まり–終わり; 長さ) | 横線の下の字 | 始まり | 終わり | 切り抜きの枠 |",
          "| --- | --- | --- | --- | --- | --- |"]
    n_of = {}
    for rp in RULE_POS:
        n_of[rp["id"]] = n_of.get(rp["id"], 0) + 1
    for rp in RULE_POS:
        o.append("| %s%s | y %d; x %d–%d; %d | %s | %s | %s | folio_%s.png: %s |" % (
            rp["id"], (" (%d 本目)" % rp["n"]) if n_of[rp["id"]] > 1 else "", rp["y"], rp["x0"], rp["x1"],
            rp["x1"] - rp["x0"] + 1, md_cell(rp["under"]), md_cell(rp["start"]), md_cell(rp["end"]),
            rp["folio"], rp["box"]))
    o += ["",
          "ch13-117 は、横線が h₁ の字の右 (添字 1 の上) から斜線の上まで延びる (B82 で台帳の転記・備考をこの位置に合わせて"
          "直したので、規則で組める)。"
          "ch17-049 は横線が e の右 3/5 の上から始まる (式は ā₁ … ā_{r−1} の上のバーに組み、注に書いた)。"
          "ch17-057 の左辺は横線が e の右半分の上から始まる。ch13-144・ch17-058 は、横線の全体が左に約 7 画素ずれている。",
          "測り直し: `python3 -I -B tools/latex_part_ii.py --measure <原寸画像の置き場>` (画像はリポジトリの外にあるので、"
          "`--check` には入れていない)。", "",
          "### 頁の画像から足した英語の注 (式は転記のとおり)", "",
          "横線の下の字は台帳の転記と同じだが、横線の位置がずれている行には、式を規則で組んだまま、頁の画像から英語の注を"
          "足した (上書きの一覧には入れていない)。", "",
          "| 行 ID | folio | 英語の注 | 根拠の画像と枠 |", "| --- | --- | --- | --- |"]
    for rid, pn in PAGE_NOTES.items():
        for x in pn["note"]:
            o.append("| %s | %s | %s | %s: %s |" % (rid, pn["folio"], md_cell(x), pn["img"], pn["box"]))
    o += ["",
          "### その行だけを確かめた行", "",
          "%s は、行のある箇所だけを原寸の切り抜きで確かめた (その頁の全行の見比べはしていない)。4 か所とも、活字は"
          "上が <、中が =、下が > で、B82 で直した転記 (⋚) のとおり。見た画像: %s。" % (
              "・".join(OVERRIDE_SINGLE), SINGLE_IMG), "",
          "### 長いバーを探して粗く見た頁", "",
          "転記にバーのある行をもつ残りの頁 (folio %s) は、頁全体の画像で長いバーの有無だけを見た (全行の見比べはしていない)。"
          "長いバーは、上の folio 135・142・143・144・190 のほかには見つからなかった。folio 184 の根号の上の横線 "
          "(ch16-129・ch16-130) は否定のバーではなく、台帳は丸括弧で書いている (規則 R9)。" % "・".join(PAGE_SCANNED), "",
          "上に挙げていない頁は、今回は頁の画像と見比べていない。"]
    return "\n".join(o) + "\n"


def build_all():
    used_uni.clear()
    data, coll = load()
    files, stats, reports = {}, {}, {}
    for ch in CHAPTERS:
        files[f"ch{ch}.tex"], stats[ch], reports[ch] = build_chapter(ch, data[ch], coll)
    # 凡例に出てくる字も数える
    for c in ("".join(L["legend_items"]) + "".join(L["sum"].values()) + "".join(L["why"].values())
              + "".join(L["ovkind"].values())):
        if c in TEXT_UNI:
            used_uni.add(c)
    folio_of = {r[C_ID]: r[C_FOLIO] for ch in CHAPTERS for r in data[ch]["rows"]}
    unconv_all = [(rid, folio_of[rid], key) for ch in CHAPTERS for rid, key, _, _ in reports[ch]["unconv"]]
    over_all = [(rid, folio_of[rid], OVERRIDES[rid]["kind"]) for ch in CHAPTERS for rid in reports[ch]["over"]]
    if len(over_all) != len(OVERRIDES):
        raise SystemExit("上書きの一覧の行のうち、組まれなかった行がある")
    files["main.tex"] = build_main(stats, unconv_all, over_all)
    files["README.md"] = build_readme(data, stats, reports)
    return data, coll, files, stats, reports


# --------------------------------------------------------------------------------------
# 検査
# --------------------------------------------------------------------------------------
def split_groups(line, name):
    """'\\name{a}{b}…' → [a, b, …] (行全体がその形でなければ ValueError)"""
    if not line.startswith("\\" + name + "{"):
        raise ValueError(line[:30])
    args, i = [], len(name) + 1
    while i < len(line):
        a, i = inv_group(line, i)
        args.append(a)
    return args


KNOWN_MATH_CS = set(INV_SYM) | {"bar", "KT", "mathbin", "tfrac", "KBarOver", "KFrac", "KFracUL", "KFracPre"}


def validate_math(tex, extra=()):
    """エンジン無しでも分かる形の誤り (波括弧、知らない制御綴り、上付き・下付きの重なり) を調べる。
    extra: 上書きした行だけに許す制御綴り (その行では細い空白 \\, \\; も許す)。"""
    errs = []
    depth = 0
    i, n = 0, len(tex)
    sup = sub = prime_open = False
    stack = []
    while i < n:
        c = tex[i]
        if c == "\\":
            if tex[i + 1] in "{}" or (extra and tex[i + 1] in ",;"):
                i += 2
                sup = sub = prime_open = False
                continue
            mm = re.match(r"[A-Za-z]+", tex[i + 1:])
            if not mm:
                errs.append("制御綴りの形: " + tex[i:i + 6])
                i += 2
                continue
            name = mm.group(0)
            if name not in KNOWN_MATH_CS and name not in extra:
                errs.append("知らない制御綴り \\" + name)
            i += 1 + len(name)
            if (name in INV_SYM or name in extra) and tex[i:i + 1] == " ":
                i += 1
            if name == "KT":
                _, i = inv_group(tex, i)
            sup = sub = prime_open = False
            continue
        if c == "{":
            depth += 1
            stack.append((sup, sub))
            sup = sub = prime_open = False
        elif c == "}":
            depth -= 1
            if depth < 0:
                errs.append("閉じ波括弧が多い")
                break
            sup, sub = stack.pop()
            prime_open = False
        elif c == "^":
            if sup and not prime_open:
                errs.append("上付きの重なり")
            sup, prime_open = True, False
        elif c == "_":
            if sub:
                errs.append("下付きの重なり")
            sub, prime_open = True, False
        elif c == "'":
            if sup and not prime_open:
                errs.append("上付きの後ろのプライム")
            sup = prime_open = True
        elif c == " ":
            prime_open = False
        elif c in "$#%&~":
            errs.append("裸の " + c)
        else:
            if not (i > 0 and tex[i - 1] in "^_"):
                sup = sub = False
            prime_open = False
        i += 1
    if depth != 0:
        errs.append("波括弧が合わない")
    return errs


KNOWN_TEXT_CS = {"textbackslash", "textasciicircum", "textasciitilde", "textasciigrave", "KU", "KTbar"}


def validate_text(tex):
    errs = []
    for m in re.finditer(r"\\([A-Za-z]+)", tex):
        if m.group(1) not in KNOWN_TEXT_CS:
            errs.append("本文の中の制御綴り \\" + m.group(1))
    bare = re.sub(r"\\[{}#%&$]", "", tex)
    if bare.count("{") != bare.count("}"):
        errs.append("波括弧が合わない")
    if re.search(r"(?<!\\)[#%&$~^_]", re.sub(r"\\\\", "", tex)):
        errs.append("裸の特殊文字")
    return errs


def check(data, coll, files):
    """.tex を読み直して台帳・COLLATION と突き合わせる。(失敗のリスト, 数えた値)"""
    fails = []
    cnt = {"rows": 0, "formula_ok": 0, "formula_override": 0, "override_base": 0, "override_free": 0,
           "unconv": 0, "lean": 0, "note": 0, "anchor": 0, "meta": 0,
           "ledger_excerpt": 0, "coll": 0, "math_checked": 0, "text_checked": 0, "print_notes": 0, "page_notes": 0}
    coll_main, coll_sixc, dagger, retract = coll
    coll_rows = {tuple(r) for r in coll_main} | {tuple(r) for r in coll_sixc}
    coll_paras = set(dagger) | set(retract)
    jp_lines_other = []
    for ch in CHAPTERS:
        rows = {r[C_ID]: r for r in data[ch]["rows"]}
        seen = []
        cur = None
        got = {}
        record_bodies = {}
        for lab, body in data[ch]["records"]:
            record_bodies.setdefault(lab, []).append(body.replace("\n", " "))
        for ln in files[f"ch{ch}.tex"].split("\n"):
            if not ln or ln.startswith("%"):
                continue
            name = re.match(r"\\([A-Za-z]+)", ln).group(1)
            try:
                if name == "KRow":
                    a = split_groups(ln, name)
                    cur = rows.get(a[0])
                    if cur is None:
                        fails.append(f"{a[0]}: 台帳に無い行")
                        continue
                    seen.append(a[0])
                    got = {"form": None}
                    want = [cur[C_ID], cur[C_FOLIO], cur[C_SEC], cur[C_POS], cur[C_DISP], cur[C_NUM], cur[C_KIND]]
                    if [a[0], a[1]] + [untex_text(x) for x in a[2:]] != want:
                        fails.append(f"{a[0]}: 見出しの欄が台帳と違う")
                    cnt["meta"] += 1
                elif name in ("KFormI", "KFormD"):
                    tex = ln[len(name) + 2:-1]
                    if (name == "KFormD") != (cur[C_DISP] == "表示"):
                        fails.append(f"{cur[C_ID]}: 表示・行内が台帳と違う")
                    ov = OVERRIDES.get(cur[C_ID])
                    if ov is not None:
                        # 上書きした行: 往復の検査に入れず、別枠で数える
                        if tex != ov["tex"]:
                            fails.append(f"{cur[C_ID]}: 上書きの式が一覧の LaTeX と違う")
                        elif cur[C_T] != ov["ledger"] or cur[C_FOLIO] != ov["folio"]:
                            fails.append(f"{cur[C_ID]}: 台帳の転記・folio が上書きの一覧と違う")
                        else:
                            cnt["formula_override"] += 1
                        if ov.get("free"):
                            cnt["override_free"] += 1
                        elif override_base_ok(cur[C_ID]):
                            cnt["override_base"] += 1
                        else:
                            fails.append(f"{cur[C_ID]}: 上書きの分を取り除いても台帳の転記の変換と同じにならない")
                        e = validate_math(tex, OVERRIDE_CS)
                        got["ov_form"] = True
                    else:
                        back = inv_math(tex)
                        if back != cur[C_T]:
                            fails.append(f"{cur[C_ID]}: 往復で転記と違う: {back!r} / {cur[C_T]!r}")
                        else:
                            cnt["formula_ok"] += 1
                        e = validate_math(tex)
                    cnt["math_checked"] += 1
                    if e:
                        fails.append(f"{cur[C_ID]}: 式の形: {e}")
                    got["form"] = True
                elif name == "KOverride":
                    a = split_groups(ln, name)
                    ov = OVERRIDES.get(cur[C_ID])
                    if ov is None or [a[0], a[1], untex_text(a[2]), untex_text(a[3]), a[4]] != [
                            cur[C_ID], ov["folio"], ov["img"], ov["box"], ov["kind"]]:
                        fails.append(f"{cur[C_ID]}: 上書きの行 (根拠の画像・枠・種類) が一覧と違う")
                    if not re.fullmatch(r"img_all/hires/folio_\d{3}\.png", untex_text(a[2])) or not re.fullmatch(
                            r"\d+ \d+ \d+ \d+ x\d", untex_text(a[3])):
                        fails.append(f"{cur[C_ID]}: 根拠の画像の名前・枠の形")
                    got["KOverride"] = True
                elif name == "KLedgerT":
                    a = split_groups(ln, name)
                    if untex_text(a[0]) != cur[C_T]:
                        fails.append(f"{cur[C_ID]}: 上書きした行に載せた台帳の転記が台帳と違う")
                    got["KLedgerT"] = True
                    e = validate_text(a[0])
                    cnt["text_checked"] += 1
                    if e:
                        fails.append(f"{cur[C_ID]}: 本文の形 ({name}): {e}")
                elif name == "KUnconv":
                    a = split_groups(ln, name)
                    if untex_text(a[1]) != cur[C_T]:
                        fails.append(f"{cur[C_ID]}: 未変換の転記が台帳と違う")
                    if a[0] not in L["why"]:
                        fails.append(f"{cur[C_ID]}: 未変換の理由の鍵")
                    cnt["unconv"] += 1
                    got["form"] = True
                elif name in ("KVerdict", "KRemark", "KAnchor", "KRestate", "KCite"):
                    a = split_groups(ln, name)
                    col = {"KVerdict": C_LEAN, "KRemark": C_NOTE, "KAnchor": C_ANCHOR, "KRestate": C_RE,
                           "KCite": C_CITE}[name]
                    if untex_text(a[0]) != cur[col]:
                        fails.append(f"{cur[C_ID]}: 「{col}」の欄が台帳と違う")
                    else:
                        cnt[{"KVerdict": "lean", "KRemark": "note", "KAnchor": "anchor"}.get(name, "meta")] += 1
                    got[name] = True
                    e = validate_text(a[0])
                    cnt["text_checked"] += 1
                    if e:
                        fails.append(f"{cur[C_ID]}: 本文の形 ({name}): {e}")
                elif name == "KRowEnd":
                    if not got.get("form"):
                        fails.append(f"{cur[C_ID]}: 式も未変換も無い")
                    if not got.get("KVerdict"):
                        fails.append(f"{cur[C_ID]}: 判定の行が無い")
                    is_ov = cur[C_ID] in OVERRIDES
                    if (bool(got.get("ov_form")), bool(got.get("KOverride")), bool(got.get("KLedgerT"))) != (
                            is_ov, is_ov, is_ov):
                        fails.append(f"{cur[C_ID]}: 上書きの行の 3 点 (式・根拠・台帳の転記) が揃っていない")
                    if is_ov and got.get("n_print", 0) < len(OVERRIDES[cur[C_ID]]["note"]):
                        fails.append(f"{cur[C_ID]}: 上書きの英語の注が無い")
                    if is_ov and any(x not in got.get("prints", []) for x in OVERRIDES[cur[C_ID]]["note"]):
                        fails.append(f"{cur[C_ID]}: 上書きの英語の注が一覧と違う")
                    if cur[C_ID] in PAGE_NOTES:
                        if any(x not in got.get("prints", []) for x in PAGE_NOTES[cur[C_ID]]["note"]):
                            fails.append(f"{cur[C_ID]}: 頁から足す英語の注が表と違う")
                        else:
                            cnt["page_notes"] += len(PAGE_NOTES[cur[C_ID]]["note"])
                    if bool(cur[C_NOTE]) != bool(got.get("KRemark")):
                        fails.append(f"{cur[C_ID]}: 備考の有無が台帳と違う")
                    if bool(cur[C_ANCHOR]) != bool(got.get("KAnchor")):
                        fails.append(f"{cur[C_ID]}: 照合語の有無が台帳と違う")
                    cnt["rows"] += 1
                elif name == "KPrint":
                    a = split_groups(ln, name)
                    cnt["print_notes"] += 1
                    got["n_print"] = got.get("n_print", 0) + 1
                    got.setdefault("prints", []).append(a[0])
                    if CJK.search(a[0]):
                        fails.append(f"{cur[C_ID]}: 英語の注に和文")
                    if a[0].count("$") % 2:
                        fails.append(f"{cur[C_ID]}: 英語の注の $ が合わない")
                elif name == "KSrcLedger":
                    a = split_groups(ln, name)
                    lab, text = untex_text(a[1]), untex_text(a[2])
                    if a[0] != f"ch{ch}.md" or not any(text in b for b in record_bodies.get(lab, [])):
                        fails.append(f"ch{ch}: 章頭の記録「{lab}」に無い文: {text[:30]}")
                    else:
                        cnt["ledger_excerpt"] += 1
                elif name in ("KSrcColl", "KColl"):
                    a = split_groups(ln, name)
                    cells = tuple(untex_text(x) for x in (a[1:] if name == "KSrcColl" else a))
                    if cells not in coll_rows or cells[0] != str(ch):
                        fails.append(f"ch{ch}: COLLATION に無い行: {cells[:2]}")
                    else:
                        cnt["coll"] += 1
                elif name == "KSrcCollText":
                    a = split_groups(ln, name)
                    if untex_text(a[1]) not in coll_paras:
                        fails.append(f"ch{ch}: COLLATION に無い段落")
                    else:
                        cnt["coll"] += 1
                elif name == "KChapter":
                    a = split_groups(ln, name)
                    if untex_text(a[1]) != data[ch]["title"] or tuple(a[2:]) != data[ch]["folio"]:
                        fails.append(f"ch{ch}: 題が台帳と違う")
                elif name in ("KSum", "KErrBegin"):
                    if CJK.search(ln) or not ln.isascii():
                        jp_lines_other.append(ln)
                elif name == "KErr":
                    a = split_groups(ln, name)
                    r = rows.get(a[0])
                    if r is None or [r[C_FOLIO], r[C_NUM]] != [a[1], untex_text(a[2])] or mark_of(r) != "✎":
                        fails.append(f"ch{ch}: ✎ の行の一覧が台帳と違う: {a[0]}")
                elif name in ("KSumBegin", "KSumEnd", "KErrEnd", "KDiscBegin", "KDiscEnd", "KNoColl",
                              "KRowsBegin", "KRowsEnd"):
                    if ln != "\\" + name:
                        fails.append(f"ch{ch}: 行の形: {ln[:40]}")
                else:
                    fails.append(f"ch{ch}: 知らない行: {ln[:40]}")
            except (ValueError, KeyError, IndexError) as e:
                fails.append(f"ch{ch}: 読み直しで失敗 ({name}): {e}")
        if seen != [r[C_ID] for r in data[ch]["rows"]]:
            fails.append(f"ch{ch}: 行の並びが台帳と違う ({len(seen)} / {len(rows)})")
    if jp_lines_other:
        fails.append("出どころの無い和文の行: " + jp_lines_other[0][:40])
    return fails, cnt


def cmd_check():
    data, coll, files, stats, reports = build_all()
    red = 0
    for name, body in sorted(files.items()):
        path = os.path.join(ROOT, OUT_DIR, name)
        try:
            with open(path, encoding="utf-8") as f:
                same = f.read() == body
        except FileNotFoundError:
            same = False
        if not same:
            print(f"DIFF {OUT_DIR}/{name}: 作り直した内容と違う (--write で作り直す)")
            red = 1
    disk = {}
    for name in files:
        try:
            with open(os.path.join(ROOT, OUT_DIR, name), encoding="utf-8") as f:
                disk[name] = f.read()
        except FileNotFoundError:
            disk[name] = ""
    fails, cnt = check(data, coll, disk)
    for x in fails:
        print("FAIL", x)
    total = sum(len(data[ch]["rows"]) for ch in CHAPTERS)
    compared = compare_rows(data)       # 上書きの一覧と見比べの記録が台帳と合わなければ、ここで止まる
    n_cmp = sum(len(rows) for _, rows in compared)
    n_cmp_diff = sum(1 for _, rows in compared for _, res, _ in rows if res != "same")
    for ch in CHAPTERS:
        s = stats[ch]
        if (s["conv"], s["over"], s["unconv"]) != (
                s["rows"] - len(reports[ch]["over"]) - len(reports[ch]["unconv"]), len(reports[ch]["over"]),
                len(reports[ch]["unconv"])):
            fails.append(f"ch{ch}: 組んだ・上書きした・未変換の数が合わない")
            print("FAIL", fails[-1])
    for rid in rule_pos_mismatch(data):
        fails.append(f"{rid}: 式の中の長いバーの本数が、長い横線の表 RULE_POS と合わない")
        print("FAIL", fails[-1])
    n_page_notes = sum(len(pn["note"]) for pn in PAGE_NOTES.values())
    if cnt["page_notes"] != n_page_notes:
        fails.append("頁から足す英語の注の数が表と合わない")
        print("FAIL", fails[-1])
    summed = cnt["formula_ok"] + cnt["formula_override"] + cnt["unconv"]
    print("files=%d same_as_regenerated=%s" % (len(files), "yes" if not red else "no"))
    print("ledger_rows=%d tex_rows=%d formula_roundtrip_ok=%d overridden=%d unconverted=%d (sum=%d)" % (
        total, cnt["rows"], cnt["formula_ok"], cnt["formula_override"], cnt["unconv"], summed))
    print("overrides: table=%d equal_to_table=%d base_check_ok=%d free_form=%d" % (
        len(OVERRIDES), cnt["formula_override"], cnt["override_base"], cnt["override_free"]))
    print("page_compare: folios=%d rows=%d same=%d overridden=%d single_rows=%d scanned_folios=%d" % (
        len(compared), n_cmp, n_cmp - n_cmp_diff, n_cmp_diff, len(OVERRIDE_SINGLE), len(PAGE_SCANNED)))
    print("long_rules: table=%d rows_with_long_bar=%d page_notes=%d" % (
        len(RULE_POS), len({rp["id"] for rp in RULE_POS}), cnt["page_notes"]))
    print("verdict_cells_equal=%d remark_cells_equal=%d anchor_cells_equal=%d row_headers_equal=%d" % (
        cnt["lean"], cnt["note"], cnt["anchor"], cnt["rows"]))
    print("ledger_excerpts_found=%d collation_rows_found=%d print_notes=%d" % (
        cnt["ledger_excerpt"], cnt["coll"], cnt["print_notes"]))
    print("static_tex: math_checked=%d text_checked=%d" % (cnt["math_checked"], cnt["text_checked"]))
    ok = (not fails and not red and cnt["rows"] == total and summed == total and cnt["lean"] == total
          and cnt["formula_override"] == len(OVERRIDES)
          and cnt["override_base"] + cnt["override_free"] == len(OVERRIDES))
    print("=== latex_part_ii --check: %s (fails=%d) ===" % ("GREEN" if ok else "RED", len(fails)))
    return 0 if ok else 1


def cmd_write():
    data, coll, files, stats, reports = build_all()
    os.makedirs(os.path.join(ROOT, OUT_DIR), exist_ok=True)
    for name, body in sorted(files.items()):
        with open(os.path.join(ROOT, OUT_DIR, name), "w", encoding="utf-8", newline="\n") as f:
            f.write(body)
        print("wrote %s/%s (%d bytes)" % (OUT_DIR, name, len(body.encode("utf-8"))))
    return 0


def cmd_report():
    data, coll, files, stats, reports = build_all()
    print("章    行  式 記法 裸記号 参考 | 規則で組んだ 上書き 未変換 (計) | ✓   ≈   ✎  定  未 | 台帳の集計 (式/記法/数えない)")
    tot = {}
    for ch in CHAPTERS:
        s, t = stats[ch], data[ch]["totals"]
        led = (t.get("式 (式行)"), t.get("記法"), t.get("参考・裸記号 (数えない行)"))
        agree = led == (s["f"], s["n"], s["b"] + s["r"])
        print("ch%d %4d %4d %4d %4d %4d | %8d %6d %6d (%4d) | %3d %3d %3d %3d %3d | %s %s" % (
            ch, s["rows"], s["f"], s["n"], s["b"], s["r"], s["conv"], s["over"], s["unconv"],
            s["conv"] + s["over"] + s["unconv"],
            s["✓"], s["≈"], s["✎"], s["定"], s["未"], led, "一致" if agree else "不一致"))
        for k, v in s.items():
            tot[k] = tot.get(k, 0) + v
    print("計   %4d %4d %4d %4d %4d | %8d %6d %6d (%4d) | %3d %3d %3d %3d %3d" % (
        tot["rows"], tot["f"], tot["n"], tot["b"], tot["r"], tot["conv"], tot["over"], tot["unconv"],
        tot["conv"] + tot["over"] + tot["unconv"],
        tot["✓"], tot["≈"], tot["✎"], tot["定"], tot["未"]))
    print("合計と台帳の行数: %s" % ("一致" if tot["conv"] + tot["over"] + tot["unconv"] == tot["rows"] else "不一致"))
    print()
    print("上書きした行 (--overrides に一覧):")
    for ch in CHAPTERS:
        if reports[ch]["over"]:
            print("  ch%d: %s" % (ch, " ".join(reports[ch]["over"])))
    print()
    print("未変換の行:")
    for ch in CHAPTERS:
        for rid, key, detail, t in reports[ch]["unconv"]:
            print("  %s [%s%s] %s" % (rid, L["why"][key], (": " + detail) if detail else "", t))
    print()
    print("英語の注: %d 個 (うち上書きの注 %d 個、頁の画像から足した注 %d 個)" % (
        sum(reports[ch]["notes"] for ch in CHAPTERS), sum(len(ov["note"]) for ov in OVERRIDES.values()),
        sum(reports[ch]["page_notes"] for ch in CHAPTERS)))
    print("英語にしていない注 (引き金の語はあるが、表 PRINT_NOTES にも NOTE_SKIP にも当たらない): %d 個" % sum(
        len(reports[ch]["note_miss"]) for ch in CHAPTERS))
    for ch in CHAPTERS:
        for rid, x in reports[ch]["note_miss"]:
            print("  %s … %s" % (rid, x.replace("\n", " ")))
    print()
    print("飛ばした注 (引き金の語はあるが、印刷の形の注ではないとして NOTE_SKIP で英語にしなかった断片): %d 個" % sum(
        len(reports[ch]["note_skip"]) for ch in CHAPTERS))
    print("  行 ID [欄] ⟦NOTE_SKIP に当たった語⟧ 断片")
    for ch in CHAPTERS:
        for rid, col, key, around in reports[ch]["note_skip"]:
            print("  %s [%s] ⟦%s⟧ %s" % (rid, "備考" if col == C_NOTE else "判定", key, around.replace("\n", " ")))
    return 0


def cmd_overrides():
    data, coll, files, stats, reports = build_all()
    compare_rows(data)
    print("上書きの一覧: %d 行 (%s)" % (len(OVERRIDES), "、".join(
        "%s %d" % (k, sum(1 for ov in OVERRIDES.values() if ov["kind"] == k)) for k in ("scope", "layout", "differs"))))
    for rid, ov in OVERRIDES.items():
        print("%s | folio %s | %s%s" % (rid, ov["folio"], ov["kind"], " | free (突き合わせなし)" if ov.get("free") else ""))
        print("    台帳の転記: " + ov["ledger"])
        print("    頁の LaTeX: " + ov["tex"])
        print("    根拠の画像: %s 枠 %s" % (ov["img"], ov["box"]))
        for x in ov["note"]:
            print("    注        : " + x)
    return 0


def cmd_compare():
    data, coll, files, stats, reports = build_all()
    for folio, rows in compare_rows(data):
        pc = PAGE_COMPARE[folio]
        n_diff = sum(1 for _, res, _ in rows if res != "same")
        print("## folio %s: %s〜%s %d 行 (転記が頁と違う行 %d、頁のとおりに組むため上書きした行 %d)" % (
            folio, pc["first"], pc["last"], pc["n"], sum(1 for _, res, _ in rows if res == "differs"), n_diff))
        print("   見た画像: " + "; ".join(pc["imgs"]))
        for rid, res, rem in rows:
            print("   %s  %s%s" % (rid, RESULT_JA[res], ("  — " + rem) if rem else ""))
    print("## 長い横線の位置 (原寸画像の画素): %d 本" % len(RULE_POS))
    for rp in RULE_POS:
        print("   %s (%d) folio %s  y %d x %d–%d 長さ %d  枠 %s\n      下の字: %s\n      始まり: %s\n      終わり: %s" % (
            rp["id"], rp["n"], rp["folio"], rp["y"], rp["x0"], rp["x1"], rp["x1"] - rp["x0"] + 1, rp["box"],
            rp["under"], rp["start"], rp["end"]))
    print("## 頁の画像から足した英語の注 (式は転記のとおり): " + " ".join(PAGE_NOTES))
    print("## その行だけを確かめた行: " + " ".join(OVERRIDE_SINGLE))
    print("## 長いバーの有無だけを粗く見た頁 (全行の見比べはしていない): folio " + " ".join(PAGE_SCANNED))
    return 0


def cmd_provenance():
    data, coll, files, stats, reports = build_all()
    fails, cnt = check(data, coll, files)
    n = {}
    for ch in CHAPTERS:
        for ln in files[f"ch{ch}.tex"].split("\n"):
            m = re.match(r"\\([A-Za-z]+)", ln)
            if m and CJK.search(ln):
                n[m.group(1)] = n.get(m.group(1), 0) + 1
    src = {"KChapter": "台帳の 1 行目 (章の題)", "KRow": "台帳の欄 §・位置・種別・番号・式/記法",
           "KRestate": "台帳の欄 再掲", "KCite": "台帳の欄 引用元", "KUnconv": "台帳の欄 転記 (未変換の行をそのまま)",
           "KFormI": "台帳の欄 転記 (規則 R7・R8 の注記を LaTeX に直したもの)",
           "KFormD": "台帳の欄 転記 (規則 R7・R8 の注記を LaTeX に直したもの)",
           "KAnchor": "台帳の欄 照合語", "KVerdict": "台帳の欄 既存の Lean (判定・定理名)", "KRemark": "台帳の欄 備考",
           "KColl": "COLLATION_INDEX_1921.md 行別の表の行", "KSrcColl": "COLLATION_INDEX_1921.md 行別・6c の表の行",
           "KSrcCollText": "COLLATION_INDEX_1921.md † の注・撤回の段落", "KSrcLedger": "台帳の章頭の記録からの抜き書き",
           "KErr": "台帳の欄 番号 (✎ の行)", "KLedgerT": "台帳の欄 転記 (上書きした行に、台帳の転記をそのまま)"}
    print("chNN.tex の中で和文を含む行 (行の種類ごと) と出どころ:")
    unknown = 0
    for k in sorted(n):
        print("  \\%-13s %5d 行  ← %s" % (k, n[k], src.get(k, "?? 出どころ不明")))
        unknown += k not in src
    print("  読み直して台帳・COLLATION と 1 字ずつ一致: fails=%d" % len(fails))
    print()
    print("章頭の記録からの抜き書き (%d 個):" % sum(len(PICKS[ch]) for ch in CHAPTERS))
    for ch in CHAPTERS:
        for label, text in pick_excerpts(ch, data[ch]["records"]):
            print("  ch%d.md「%s」: %s … %s (%d 字)" % (ch, label, text[:24], text[-12:], len(text)))
    print()
    print("main.tex の中の和文 = 道具の固定の文言 (表 L)。和文を含む行ごとに、表 L の文言で説明がつくかを調べる:")
    fixed = []

    def walk(v):
        if isinstance(v, str):
            fixed.append(v)
        elif isinstance(v, dict):
            for x in v.values():
                walk(x)
        elif isinstance(v, (list, tuple)):
            for x in v:
                walk(x)
    walk(L)
    fixed.append("道具 tools/latex_part_ii.py が作る。手で直さない。")
    fixed.append("組版: xelatex main.tex または lualatex main.tex (目次のため 2 回)。")
    for c in ("本文の中の、ASCII でも和文でもない字", "式の中の語 (前後で行を折れる) と、注記つきの形", "章の頭", "行", "未変換の一覧",
              "上書きした行の一覧"):
        fixed.append("% --- " + c + " ---")
    bad = 0
    main_jp = [ln for ln in files["main.tex"].split("\n") if CJK.search(ln)]
    for ln in main_jp:
        # 数字は両側とも 0 に均してから、表 L の文言を取り除く
        rest = re.sub(r"\d+", "0", ln)
        for s in sorted(fixed, key=len, reverse=True):
            s2 = re.sub(r"%\((total|conv|over|unconv)\)d", "0", s).replace("%(tag)s", LEDGER_VER).replace(
                "%(compared)s", "・".join(sorted(PAGE_COMPARE))).replace("%s", "")
            for piece in (s2, s.split("%s")[0], s.split("%(")[0]):
                piece = re.sub(r"\d+", "0", piece)
                if piece and CJK.search(piece):
                    rest = rest.replace(piece, "")
        if CJK.search(rest):
            bad += 1
            print("  ?? " + ln[:80])
    print("  和文を含む行 %d、表 L で説明のつかない行 %d" % (len(main_jp), bad))
    print("表 L の文言 (%d 個):" % len(fixed))
    for s in fixed:
        print("  · " + s)
    return 1 if (fails or bad or unknown) else 0


def read_gray_png(path):
    """原寸の頁画像 (8 bit グレー、フィルタ 0 の PNG。地が 0、字が 255) を読む。(幅, 高さ, 行の並び)"""
    import struct
    import zlib
    with open(path, "rb") as f:
        data = f.read()
    if data[:8] != b"\x89PNG\r\n\x1a\n":
        raise SystemExit("PNG でない: " + os.path.basename(path))
    i, idat, w, h = 8, b"", 0, 0
    while i < len(data):
        ln = struct.unpack(">I", data[i:i + 4])[0]
        tag, body = data[i + 4:i + 8], data[i + 8:i + 8 + ln]
        if tag == b"IHDR":
            w, h, bd, ct = struct.unpack(">IIBB", body[:10])
            if (bd, ct) != (8, 0):
                raise SystemExit("8 bit グレーの PNG でない: " + os.path.basename(path))
        elif tag == b"IDAT":
            idat += body
        i += 12 + ln
    raw = zlib.decompress(idat)
    rows = []
    for y in range(h):
        line = raw[y * (w + 1):(y + 1) * (w + 1)]
        if line[0] != 0:
            raise SystemExit("フィルタ 0 の PNG でない: " + os.path.basename(path))
        rows.append(line[1:])
    return w, h, rows


RULE_MINLEN = 30    # 横線として拾う、横に続く黒の連なりの長さ (画素)


def long_runs(rows, w, y):
    """高さ y の行で、RULE_MINLEN 画素以上横に続く黒の連なり [(x0, x1)]。"""
    out, line, x = [], rows[y], 0
    while x < w:
        if line[x] > 127:
            x2 = x
            while x2 < w and line[x2] > 127:
                x2 += 1
            if x2 - x >= RULE_MINLEN:
                out.append((x, x2 - 1))
            x = x2
        else:
            x += 1
    return out


def cmd_measure(dirpath):
    """表 RULE_POS の横線の端を、原寸の頁画像から測り直して比べる。"""
    bad = 0
    for folio in sorted({rp["folio"] for rp in RULE_POS}):
        w, h, rows = read_gray_png(os.path.join(dirpath, "folio_%s.png" % folio))
        entries = [rp for rp in RULE_POS if rp["folio"] == folio]
        for rp in entries:
            xs = [r for y in range(rp["y"] - 3, rp["y"] + 4) for r in long_runs(rows, w, y)
                  if not (r[1] < rp["x0"] or r[0] > rp["x1"])]
            got = (min(r[0] for r in xs), max(r[1] for r in xs)) if xs else None
            same = got == (rp["x0"], rp["x1"])
            bad += 0 if same else 1
            print("%s folio %s %s%s: 表 y %d x %d–%d、画像 %s" % (
                "ok  " if same else "DIFF", folio, rp["id"], " (%d 本目)" % rp["n"] if rp["n"] > 1 else "",
                rp["y"], rp["x0"], rp["x1"], ("x %d–%d" % got) if got else "横線が無い"))
        other = 0
        for y in range(h):
            for r in long_runs(rows, w, y):
                if not any(abs(y - rp["y"]) <= 3 and not (r[1] < rp["x0"] or r[0] > rp["x1"]) for rp in entries):
                    other += 1
        print("     folio %s: 表に無い連なり (本文の字の飾りなど。行ごとに数えた延べの数) %d" % (folio, other))
    print("=== latex_part_ii --measure: %s (横線 %d 本、違い %d) ===" % ("GREEN" if not bad else "RED", len(RULE_POS), bad))
    return 1 if bad else 0


def cmd_sample(seed):
    import random
    data, coll, files, stats, reports = build_all()
    rng = random.Random(int(seed))
    for ch in CHAPTERS:
        rows = data[ch]["rows"]
        k = max(10, -(-len(rows) // 10))
        idx = sorted(rng.sample(range(len(rows)), k))
        print("## ch%d: %d 行のうち %d 行 (seed %s)" % (ch, len(rows), k, seed))
        for i in idx:
            r = rows[i]
            cv = convert_row(r)
            print("%s | folio %s | %s | 照合語: %s\n    転記 : %s\n    LaTeX: %s" % (
                r[C_ID], r[C_FOLIO], r[C_DISP], r[C_ANCHOR], r[C_T],
                cv[1] if cv[0] == "ok" else "(上書き) " + cv[1] if cv[0] == "ov"
                else "(未変換: %s)" % L["why"][cv[1]]))
    return 0


def cmd_diff_tag(tag):
    n_diff = 0
    for ch in CHAPTERS:
        rel = LEDGER_DIR + f"/ch{ch}.md"
        p = subprocess.run(["git", "show", f"{tag}:{rel}"], cwd=ROOT, capture_output=True)
        if p.returncode != 0:
            print(f"ch{ch}: {tag} に {rel} が無い")
            continue
        old_text = p.stdout.decode("utf-8")
        new_text = read_text(rel)
        _, _, old_rows, _ = parse_ledger(old_text, ch)
        _, _, new_rows, _ = parse_ledger(new_text, ch)
        old = {r[C_ID]: r for r in old_rows}
        new = {r[C_ID]: r for r in new_rows}
        only_old = [i for i in old if i not in new]
        only_new = [i for i in new if i not in old]
        diffs = [(i, old[i][C_T], new[i][C_T]) for i in new if i in old and old[i][C_T] != new[i][C_T]]
        print("ch%d: %s の行 %d、今の行 %d、ファイル全体 %s、転記の違う行 %d、片方だけにある行 ID %d/%d" % (
            ch, tag, len(old_rows), len(new_rows), "同じ" if old_text == new_text else "違う",
            len(diffs), len(only_old), len(only_new)))
        for i, a, b in diffs:
            print("  %s\n    %s: %s\n    今  : %s" % (i, tag, a, b))
        for i in only_old:
            print("  %s は %s だけにある: %s" % (i, tag, old[i][C_T]))
        for i in only_new:
            print("  %s は今の台帳だけにある: %s" % (i, new[i][C_T]))
        n_diff += len(diffs) + len(only_old) + len(only_new)
    print("転記の違い・行 ID の違いの合計: %d" % n_diff)
    return 0


def main():
    a = sys.argv[1:]
    if a == ["--write"]:
        return cmd_write()
    if a == ["--check"]:
        return cmd_check()
    if a == ["--report"]:
        return cmd_report()
    if a == ["--provenance"]:
        return cmd_provenance()
    if a == ["--overrides"]:
        return cmd_overrides()
    if a == ["--compare"]:
        return cmd_compare()
    if a == ["--dots"]:
        return cmd_dots()
    if a == ["--rules"]:
        doc = __doc__
        print(doc[doc.index("=== 対象の行の決め方"):].rstrip())
        return 0
    if len(a) == 2 and a[0] == "--sample":
        return cmd_sample(a[1])
    if len(a) == 2 and a[0] == "--diff-tag":
        return cmd_diff_tag(a[1])
    if len(a) == 2 and a[0] == "--measure":
        return cmd_measure(a[1])
    print(__doc__.split("===")[0].rstrip())
    return 2


if __name__ == "__main__":
    sys.exit(main())
