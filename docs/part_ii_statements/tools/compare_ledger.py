#!/usr/bin/env python3
"""Compare the statements with the transcriptions of the full ledgers, row by row.

Usage (from the repository root):
    python3 -I -B docs/part_ii_statements/tools/compare_ledger.py            # write ledger_comparison.md
    python3 -I -B docs/part_ii_statements/tools/compare_ledger.py --check    # compare with the file on disk
    python3 -I -B docs/part_ii_statements/tools/compare_ledger.py --show ID  # print the two forms of one item
    python3 -I -B docs/part_ii_statements/tools/compare_ledger.py --trial    # try what the comparison notices

Both sides are brought to one way of writing (see `Way of writing' in the
output) and compared symbol by symbol:

  (a) every ledger row named by an item must occur in the statement, in order;
  (b) every piece of mathematics in the statement that no row accounts for is listed.

The ledgers are only read.  Nothing in them is changed.
"""
import importlib.util
import re
import sys
import unicodedata
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def load(name):
    spec = importlib.util.spec_from_file_location(name, HERE / f"{name}.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


build = load("build")
li = load("list_items")

MACRON = "\u0304"
NOT = "\u0338"
LETTERS = {"lambda": "\u03bb", "mu": "\u03bc", "nu": "\u03bd", "rho": "\u03c1", "sigma": "\u03c3",
           "tau": "\u03c4", "upsilon": "\u03c5", "epsilon": "\u03b5", "eta": "\u03b7",
           "Pi": "\u03a0", "Sigma": "\u03a3", "sum": "\u03a3", "prod": "\u03a0"}
SIGNS = {"equiv": "\u2261", "supset": "\u2283", "propto": "\u221d", "therefore": "\u2234",
         "pm": "\u00b1", "mp": "\u2213", "lesseqgtr": "\u22da", "leqslant": "\u2a7d",
         "geqslant": "\u2a7e", "nless": "<" + NOT, "neq": "=" + NOT, "ldots": "\u2026",
         "vdots": "\u22ee", "cdot": "\u00b7", "S": "\u00a7"}
SKIP = {"left", "bigl", "bigr", "limits", ",", " ", "quad"}
MINUS, PRIME, DPRIME, HALF, ELLIPSIS = "\u2212", "\u2032", "\u2033", "\u00bd", "\u2026"
FR_OPEN, FR_BAR, FR_CLOSE = "\u27e6", "\u00f7", "\u27e7"      # a printed fraction
OV_OPEN, OV_CLOSE = "\u27ea", "\u27eb"                        # a long bar over several letters
GR_OPEN, GR_CLOSE = "\u2039", "\u203a"                        # an index of more than one symbol
MARK = "\u2020"                                               # a foot-note mark
BREAK = "\u00a6"                                              # a passage left out
EDGE = ("", "T", "")                                          # where a formula begins or ends
SIGN_LEDGER, SIGN_PAGE = "\u22db", "\u22da"
DROP = set("()") | {FR_OPEN, FR_CLOSE, OV_OPEN, OV_CLOSE, MARK}
SAME = {FR_BAR: "/", "\u00b7": ".", SIGN_LEDGER: SIGN_PAGE}
OPERATORS = set("=<>/+:{}") | {MINUS, "\u2261", "\u221d", "\u2283", "\u2234", "\u00b1", "\u2213",
                                "\u2a7d", "\u2a7e", "\u22da", "\u03a3", "\u03a0", FR_BAR, NOT, "\u00b7"}

# Ledger words (Japanese), written with escapes.
L_FORMULA, L_NOTATION = "\u5f0f", "\u8a18\u6cd5"
L_SYMBOLS, L_REFERENCE = "\u88f8\u8a18\u53f7", "\u53c2\u8003"
L_BAR, L_FRACTION = "\u4e0a\u306b\u30d0\u30fc", "\u5206\u6570"
# `(X <the words: bar over>)': the ledger encloses the symbols X that stand under a long bar
BAR_OVER = re.compile(r"\(([^()]*?) \u306e" + L_BAR + r"\)")
CLASS_NAME = {L_FORMULA: "formula", L_NOTATION: "notation", L_SYMBOLS: "symbols", L_REFERENCE: "reference"}
JAPANESE = re.compile("[\u3040-\u30ff\u3400-\u9fff]")
ANNOTATION = re.compile(r"\s*\(([^()]*[\u3040-\u30ff\u3400-\u9fff][^()]*)\)")

SUB = dict(zip("\u2080\u2081\u2082\u2083\u2084\u2085\u2086\u2087\u2088\u2089\u2099\u1d63\u209b\u209c",
               "0123456789nrst"))
SUP = dict(zip("\u2070\u00b9\u00b2\u00b3\u2074\u2075\u2076\u2077\u2078\u2079\u207f\u02b0\u02b3\u1d57\u02e2",
               "0123456789nhrts"))


# ------------------------------------------------------------------ statement side

def parse(s, i, mode, closing):
    """LaTeX of a statement -> list of (symbol, mode, tag).  Tags: F fraction, O long bar,
    A brace list, N foot-note mark, X passage left out."""
    out = []
    arrays = 0
    n = len(s)

    def emit(chars, tag=""):
        for ch in chars:
            out.append((ch, mode, tag))

    def arg(i, m):
        while s[i] in " \n":
            i += 1
        if s[i] == "{":
            return parse(s, i + 1, m, True)
        if s[i] == "\\":
            cm = re.match(r"\\([A-Za-z]+|.)", s[i:], flags=re.S)
            return parse(cm.group(0), 0, m, False)[0], i + len(cm.group(0))
        return parse(s[i], 0, m, False)[0], i + 1

    def script(c, a):
        toks = [(c, mode, "")]
        if len(a) > 1:
            return toks + [(GR_OPEN, mode, "")] + a + [(GR_CLOSE, mode, "")]
        return toks + a

    while i < n:
        c = s[i]
        if c == "}":
            if closing:
                return out, i + 1
            raise SystemExit("unbalanced } in a statement")
        if c == "{":
            fm = re.match(r"\{\}\^\{\d\}", s[i:])
            if fm:
                emit(MARK, "N")
                i += len(fm.group(0))
                continue
            sub, i = parse(s, i + 1, mode, True)
            out.extend(sub)
            continue
        if c == "$":
            out.append(EDGE)
            mode = "M" if mode == "T" else "T"
            i += 1
            continue
        if c in " \n\t~&":
            i += 1
            continue
        if c == "\\":
            cm = re.match(r"\\([A-Za-z]+|.)", s[i:], flags=re.S)
            name = cm.group(1)
            i += len(cm.group(0))
            if name == "[":
                out.append(EDGE)
                mode = "M"
            elif name == "]":
                out.append(EDGE)
                mode = "T"
            elif name in ("begin", "end"):
                em = re.match(r"\{([a-z]+\*?)\}", s[i:])
                i += len(em.group(0))
                if em.group(1) == "array":
                    if name == "begin":
                        i += len(re.match(r"\{[lcr]+\}", s[i:]).group(0))
                        arrays += 1
                    else:
                        arrays -= 1
                        # the full stop of the sentence is printed after the last line of the list
                        stop = out.pop() if out and out[-1][0] == "." else None
                        emit("}", "A")
                        if stop:
                            out.append(stop)
                else:
                    out.append(EDGE)
                    mode = "M" if name == "begin" else "T"
            elif name == "\\":
                if arrays:
                    emit(",", "A")
            elif name in ("frac", "dfrac", "tfrac"):
                a, i = arg(i, mode)
                b, i = arg(i, mode)
                if name == "tfrac" and "".join(t[0] for t in a + b) == "12":
                    emit(HALF)
                else:
                    emit(FR_OPEN, "F")
                    out.extend(a)
                    emit(FR_BAR, "F")
                    out.extend(b)
                    emit(FR_CLOSE, "F")
            elif name == "bar":
                a, i = arg(i, mode)
                out.extend(a)
                emit(MACRON)
            elif name == "overline":
                a, i = arg(i, mode)
                emit(OV_OPEN, "O")
                out.extend(a)
                emit(OV_CLOSE, "O")
            elif name in ("mathrm", "textit", "mathbin"):
                a, i = arg(i, mode)
                out.extend(a)
            elif name == "text":
                a, i = arg(i, "T")
                out.extend(a)
            elif name == "textsuperscript":
                a, i = arg(i, mode)
                emit(MARK, "N")
            elif name == "tag":
                if s[i] == "*":
                    i += 1
                a, i = arg(i, "T")
            elif name == "overset":
                a, i = arg(i, mode)
                b, i = arg(i, mode)
                out.extend(b)
                out.extend(script("^", a))
            elif name == "kOmit":
                out.append((BREAK, "T", "X"))
                if s.startswith("{}", i):
                    i += 2
            elif name == "hfill":
                hm = re.match(r"\s*Def\.", s[i:])
                if hm:
                    i += len(hm.group(0))
            elif name == "right":
                if s[i:i + 1] == ".":
                    i += 1
            elif name in SKIP:
                pass
            elif name in "{}":
                emit(name)
            elif name == "`":
                emit(s[i] + "\u0300")
                i += 1
            elif name in LETTERS:
                emit(LETTERS[name])
            elif name in SIGNS:
                emit(SIGNS[name])
            else:
                raise SystemExit(f"compare_ledger: no rule for \\{name}")
            continue
        if c in "^_":
            a, i = arg(i + 1, mode)
            out.extend(script(c, a))
            continue
        if c == "'" and mode == "M":
            if s[i + 1:i + 2] == "'":
                emit(DPRIME)
                i += 2
            else:
                emit(PRIME)
                i += 1
            continue
        if c == "-":
            k = 3 if s.startswith("---", i) else 2 if s.startswith("--", i) else 1
            emit({3: "\u2014", 2: "\u2013", 1: MINUS}[k])
            i += k
            continue
        emit(c)
        i += 1
    if closing:
        raise SystemExit("unbalanced { in a statement")
    return out, i


def statement_tokens(it):
    toks = []
    if it["lead"]:
        toks = parse(it["lead"], 0, "T", False)[0] + [(BREAK, "T", "X")]
    return toks + parse(it["statement"], 0, "T", False)[0]


# ------------------------------------------------------------------ ledger side

def ledger_groups(t):
    out = []
    i, n = 0, len(t)
    while i < n:
        c = t[i]
        if c in "^_" and t[i + 1:i + 2] == "{":
            depth, j = 1, i + 2
            while depth:
                depth += {"{": 1, "}": -1}.get(t[j], 0)
                j += 1
            inner = ledger_groups(t[i + 2:j - 1])
            out.append(c + (inner if len(inner) == 1 else GR_OPEN + inner + GR_CLOSE))
            i = j
        elif c in SUB or c in SUP:
            table, sign = (SUB, "_") if c in SUB else (SUP, "^")
            j = i
            while j < n and t[j] in table:
                j += 1
            run = "".join(table[x] for x in t[i:j])
            if sign == "^" and run == "1" and i and t[i - 1] in ",.;":
                out.append(MARK)
            else:
                out.append(sign + (run if len(run) == 1 else GR_OPEN + run + GR_CLOSE))
            i = j
        else:
            out.append(c)
            i += 1
    return "".join(out)


def ledger_form(text):
    """Ledger transcription -> (string in the common way of writing, set of notes)."""
    notes = set()
    if BAR_OVER.search(text):
        notes.add("bar marked")
        text = BAR_OVER.sub(lambda m: OV_OPEN + m.group(1) + OV_CLOSE, text)
    for m in ANNOTATION.finditer(text):
        notes.add("bar" if L_BAR in m.group(1) else "fraction" if L_FRACTION in m.group(1) else "words")
    t = ANNOTATION.sub("", text)
    if JAPANESE.search(t):
        raise SystemExit(f"compare_ledger: Japanese text outside an annotation: {text}")
    t = unicodedata.normalize("NFD", t)
    t = re.sub(r"\s+", "", t).replace("-", MINUS)
    return ledger_groups(t), notes


# ------------------------------------------------------------------ comparison

def skeleton(chars):
    sk, idx = [], []
    for k, ch in enumerate(chars):
        if ch == "" or ch in DROP:
            continue
        sk.append(SAME.get(ch, ch))
        idx.append(k)
    return "".join(sk), idx


def fragment_regex(tokens, relax, bars=False):
    """bars: the row marks the symbols under a long bar, so the ends of the bar are compared too."""
    parts = []
    for ch, _mode, tag in tokens:
        if tag == "F":
            parts.append({FR_OPEN: r"\(*", FR_CLOSE: r"\)*", FR_BAR: r"\)*[" + FR_BAR + r"/]\(*"}[ch])
        elif tag == "O":
            if bars:
                parts.append(re.escape(ch))
        elif tag == "N":
            parts.append("" if "mark" in relax else re.escape(ch))
        elif ch == "\u00b7" and "dot" in relax:
            parts.append(r"\.")
        else:
            parts.append(re.escape(ch))
    return "".join(parts)


RELAX = [(), ("dot",), ("sign",), ("mark",), ("dot", "sign"), ("dot", "mark"), ("sign", "mark"),
         ("dot", "sign", "mark")]


def precise(toks, a0, b0, row):
    """Compare the statement tokens a0..b0 (widened over brackets and marks) with the row.
    Returns (relaxations needed or None, a, b)."""
    lo = a0
    while lo > 0 and toks[lo - 1][0] in DROP:
        lo -= 1
    hi = b0
    while hi + 1 < len(toks) and toks[hi + 1][0] in DROP:
        hi += 1
    bars = OV_OPEN in row
    for relax in RELAX:
        r = row
        if "dot" in relax:
            r = r.replace("\u00b7", ".")
        if "sign" in relax:
            r = r.replace(SIGN_LEDGER, SIGN_PAGE)
        if "mark" in relax:
            r = r.replace(MARK, "")
        for a in range(lo, a0 + 1):                 # widest first
            for b in range(hi, b0 - 1, -1):
                if re.fullmatch(fragment_regex(toks[a:b + 1], relax, bars), r):
                    return relax, a, b
    return None, a0, b0


def show(tokens):
    return "".join(t[0] for t in tokens)


def compare_item(it, rows):
    toks = statement_tokens(it)
    chars = [t[0] for t in toks]
    sk, idx = skeleton(chars)
    covered = [False] * len(toks)
    cursor = 0
    results = []

    def find(piece, cursor):
        p = sk.find(piece, cursor)
        if p < 0:
            p = sk.find(piece)
            return p, (p >= 0)
        return p, False

    for rid in it["leadrows"] + it["rows"]:
        r = rows[rid]
        kind = CLASS_NAME.get(r[li.CLASS], "other")
        res = {"row": rid, "kind": kind, "ledger": "", "statement": "", "result": "", "notes": [], "diff": []}
        results.append(res)
        if kind == "reference":
            res["result"] = "not compared"
            res["notes"].append("the ledger gives the statement in its own words")
            continue
        form, notes = ledger_form(r[li.TEXT])
        res["ledger"] = form
        rsk = skeleton(list(form))[0]
        p, back = find(rsk, cursor)
        stop_moved = False
        if p < 0 and form[-1] in ".,;:" and kind == "formula":
            # the stop that ends the row may be printed after a tag at the right of the display
            p, back = find(rsk[:-1], cursor)
            if p >= 0:
                stop_moved = True
                form, rsk = form[:-1], rsk[:-1]
        if stop_moved:
            res["diff"].append(f"the stop `{res['ledger'][-1]}` that ends the ledger row is not printed at this place")
        if p >= 0:
            a0, b0 = idx[p], idx[p + len(rsk) - 1]
            relax, a, b = precise(toks, a0, b0, form)
            frag = toks[a:b + 1]
            res["statement"] = show(frag)
            for k in range(a, b + 1):
                covered[k] = True
            cursor = p + len(rsk)
            tags = {t[2] for t in frag}
            if back:
                res["notes"].append("found before the place of the row above")
            if "F" in tags:
                res["notes"].append("printed fraction, written on one line in the ledger")
            if "A" in tags:
                res["notes"].append("printed brace over several lines, written as a list in the ledger")
            if "fraction" in notes:
                res["notes"].append("the ledger adds in words that this is a fraction")
            if "words" in notes:
                res["notes"].append("the ledger adds a remark in words")
            bar_ends = False
            if relax is None and "bar marked" in notes and "O" in tags:
                # the same symbols, but the long bar does not stand over the same ones?
                relax, a2, b2 = precise(toks, a0, b0, form.replace(OV_OPEN, "").replace(OV_CLOSE, ""))
                bar_ends = relax is not None
            if "O" in tags and "bar marked" in notes:
                res["notes"].append("long bar; the ledger marks the symbols under it, and these are compared")
            elif "O" in tags and "bar" in notes:
                res["notes"].append("long bar, stated in words in the ledger")
            elif "O" in tags:
                res["diff"].append("the statement has a long bar that the ledger transcription does not show")
            elif "bar" in notes or "bar marked" in notes:
                res["diff"].append("the ledger notes a long bar that the statement does not have")
            if bar_ends:
                res["diff"].append("the long bar does not stand over the same symbols on the two sides")
            if relax is None:
                res["diff"].append("brackets or marks differ")
            else:
                if "dot" in relax:
                    res["diff"].append("height of the multiplication point")
                if "sign" in relax:
                    res["diff"].append("the stacked sign is written the other way up in the ledger")
                if "mark" in relax:
                    res["diff"].append("foot-note mark on one side only")
            res["result"] = "differs" if res["diff"] else ("agrees" if not res["notes"] else "agrees (see note)")
            continue
        # not found as a whole: rows of notation and lists of symbols are compared piece by piece
        if kind in ("notation", "symbols"):
            raw = ANNOTATION.sub("", r[li.TEXT])
            pieces = [x for x in re.split(r"[;\u2026,]" if kind == "symbols" else r"[;\u2026]", raw) if x.strip()]
            spans, ok, c2 = [], True, cursor
            for piece in pieces:
                psk = skeleton(list(ledger_form(piece)[0]))[0]
                p, back = find(psk, c2)
                # a symbol of a list must be a symbol of the statement, not a letter of its words
                while kind == "symbols" and p >= 0 and any(
                        toks[k][1] != "M" for k in range(idx[p], idx[p + len(psk) - 1] + 1) if toks[k][0]):
                    p = sk.find(psk, p + 1)
                if p < 0:
                    ok = False
                    res["diff"].append(f"piece not found: {ledger_form(piece)[0]}")
                    continue
                spans.append((idx[p], idx[p + len(psk) - 1]))
                c2 = p + len(psk)
            if ok:
                for a, b in spans:
                    for k in range(a, b + 1):
                        covered[k] = True
                cursor = c2
                res["statement"] = " | ".join(show(toks[a:b + 1]) for a, b in spans)
                res["result"] = "agrees (see note)"
                res["notes"].append("compared piece by piece (the ledger row joins symbols or leaves words out)")
                continue
        if not res["diff"]:
            res["diff"].append("not found in the statement")
        res["result"] = "differs"
    # (b) mathematics of the statement that no row accounts for
    # A piece is listed when it has a sign of relation or operation, or when it stands
    # directly against a compared row (so that a row cut short cannot pass unseen).
    formulas, symbols, run, joined = [], [], [], False
    end = ("", "T", "")
    for k, t in enumerate(toks + [end]):
        loose = k < len(toks) and t[1] == "M" and not covered[k]
        if loose:
            if not run and k and covered[k - 1] and toks[k - 1][1] == "M":
                joined = True
            run.append(t[0])
        elif run:
            if k < len(toks) and covered[k] and t[1] == "M":
                joined = True
            piece = "".join(run)
            if joined:
                formulas.append(piece + "  (joined to a compared row)")
            elif any(ch in OPERATORS for ch in piece):
                formulas.append(piece)
            else:
                symbols.append(piece)
            run, joined = [], False
    return results, formulas, symbols, show(toks)


WAY = """## Way of writing

Both sides are brought to one way of writing before they are compared.

* Spaces are dropped. Italic, upright and bold are not distinguished. A hyphen-minus is read as the minus sign.
* An index is written `_x` or `^x`; an index of more than one symbol is enclosed in `\u2039 \u203a`.
  The ledger's small raised and lowered letters and its `^{..}`, `_{..}` are read in the same way.
  An index printed above a `\u03a0` or `\u03a3` and one printed at its upper right are not distinguished,
  and the large signs of sum and product are not distinguished from the letters.
* A bar over one letter is the letter followed by a combining macron.
* The point printed on the line is `.`; the point printed at mid height is `\u00b7`.
* A printed fraction is `\u27e6numerator\u00f7denominator\u27e7` on the side of the statement. The ledger writes
  fractions on one line with `\u00f7` or `/` and adds round brackets where it needs them. A row
  agrees when it equals the statement after round brackets are allowed (not required) at the
  three places `\u27e6`, `\u00f7`, `\u27e7` and nowhere else. At those places a printed round bracket
  cannot be told from one added by the ledger: the printed ones are required, more are allowed.
* A long bar over several letters is `\u27ea..\u27eb` on the side of the statement. The ledger states such
  a bar in words, in one of two ways. Where it encloses the symbols under the bar in round brackets
  together with the words, the bar is `\u27ea..\u27eb` on the side of the ledger as well, and a row agrees
  only if the bar stands over the same symbols. Where it adds the words after the symbols, how far the
  bar reaches is not compared, and the row is counted as agreeing.
* A brace printed over several lines is `{a,b,c}` on both sides.
* A foot-note mark is `\u2020`. A passage left out of a statement is `\u00a6`; no row can lie across it.
* The tags `Def.`, `(i.)`, `(ii.)`, `(iii.)` printed at the right of a display are not compared.
* Rows that the ledger classes as notation or as a list of symbols are compared as a whole if
  possible, and otherwise piece by piece (cut at `;` and at the ledger's `\u2026`, lists of symbols
  also at `,`).
* Rows that the ledger classes as reference give a statement in the ledger's own words and
  are not compared.
"""


def make_report():
    items = build.load_items()
    rows = {}
    for ch in build.CHAPTERS:
        for r in li.rows(ch):
            rows[r[li.ROW]] = r
    table, diffs, noted, loose_f = [], [], [], []
    n_sym = 0
    counts = {}
    forms = {}
    for it in items:
        results, formulas, symbols, whole = compare_item(it, rows)
        forms[it["id"]] = (whole, results)
        n_sym += len(symbols)
        for f in formulas:
            loose_f.append((it, f))
        for res in results:
            counts[res["result"]] = counts.get(res["result"], 0) + 1
            table.append(f"| {it['id']} | {res['row']} | {res['kind']} | {res['result']} | "
                         f"{'; '.join(res['diff'] + res['notes'])} |")
            if res["diff"]:
                diffs.append((it, res))
            elif res["notes"]:
                noted.append((it, res))
    n_rows = sum(counts.values())
    out = ["# Comparison with the ledger transcriptions",
           "",
           "Generated by `tools/compare_ledger.py` from `source/*.txt` and the ledgers of chapters",
           "XII-XVII. The ledgers are read only.",
           "",
           f"Items: {len(items)}. Ledger rows compared: {n_rows} "
           f"({', '.join(f'{k}: {v}' for k, v in sorted(counts.items()))}).",
           f"Pieces of mathematics in the statements that no listed row accounts for: {len(loose_f)} "
           f"with a sign of relation or operation, {n_sym} single symbols or terms.",
           "",
           WAY,
           "## Differences, one by one",
           ""]
    if not diffs:
        out.append("None.")
    for it, res in diffs:
        out += [f"* **{it['name']}**, row {res['row']} ({res['kind']}): {'; '.join(res['diff'])}.",
                f"  * ledger: `{res['ledger']}`",
                f"  * statement: `{res['statement'] or '(not found)'}`"]
    out += ["", "## Rows that agree in the ledger's way of writing", ""]
    kinds = {}
    for it, res in noted:
        for nt in res["notes"]:
            kinds.setdefault(nt, []).append(res["row"])
    for nt, rs in kinds.items():
        out.append(f"* {nt} ({len(rs)}): {', '.join(rs)}")
    out += ["", "## Mathematics in the statements without a listed ledger row", "",
            "Pieces with a sign of relation or operation. Single symbols and terms named in the",
            "running words (`a`, `h`, `x/h` in a list of symbols, and the like) are counted above and not listed.",
            ""]
    if not loose_f:
        out.append("None.")
    for it, f in loose_f:
        out.append(f"* **{it['name']}**: `{f}`")
    out += ["", "## All rows", "", "| item | row | ledger class | result | remarks |", "|---|---|---|---|---|"]
    out += table
    return "\n".join(out) + "\n", forms, diffs, loose_f


def trial():
    """How much does the comparison notice?  Each symbol of each compared ledger row is in turn
    (1) replaced by a symbol that occurs nowhere and (2) struck out, in a copy held in memory;
    the comparison should then report something it did not report before."""
    items = build.load_items()
    rows = {}
    for ch in build.CHAPTERS:
        for r in li.rows(ch):
            rows[r[li.ROW]] = r
    count = {"replaced": 0, "struck out": 0}
    unseen = {"replaced": [], "struck out": []}
    for it in items:
        base, base_f, _s, _w = compare_item(it, rows)
        for j, rid in enumerate(it["leadrows"] + it["rows"]):
            r = rows[rid]
            if CLASS_NAME.get(r[li.CLASS]) == "reference":
                continue
            text = r[li.TEXT]
            skip = set()
            for m in ANNOTATION.finditer(text):
                bm = BAR_OVER.fullmatch(m.group(0).strip())
                skip.update(range(m.start(), m.end()))
                if bm:
                    inner = m.start() + m.group(0).index("(") + 1
                    skip.difference_update(range(inner, inner + len(bm.group(1))))
            for p, c in enumerate(text):
                if c.isspace() or p in skip:
                    continue
                for how, new in (("replaced", text[:p] + "\u03be" + text[p + 1:]),
                                 ("struck out", text[:p] + text[p + 1:])):
                    changed = list(r)
                    changed[li.TEXT] = new
                    try:
                        res, f, _s, _w = compare_item(it, {**rows, rid: changed})
                        seen = (res[j]["diff"] != base[j]["diff"]) or len(f) > len(base_f)
                    except (SystemExit, IndexError):
                        seen = True
                    count[how] += 1
                    if not seen:
                        unseen[how].append((rid, c))
    for how in count:
        print(f"{how}: {count[how]} trials, not noticed {len(unseen[how])}")
        kinds = {"round bracket": 0, "stop": 0, "other": []}
        for rid, c in unseen[how]:
            if c in "()":
                kinds["round bracket"] += 1
            elif c in ".,;:":
                kinds["stop"] += 1
            else:
                kinds["other"].append(f"{rid} {c}")
        if unseen[how]:
            print(f"  round brackets {kinds['round bracket']}, stops {kinds['stop']}, "
                  f"other {len(kinds['other'])}: {', '.join(kinds['other'])}")


def main():
    if "--trial" in sys.argv:
        trial()
        return
    text, forms, diffs, loose_f = make_report()
    if JAPANESE.search(text):
        raise SystemExit("compare_ledger: Japanese text in the report")
    if "--show" in sys.argv:
        whole, results = forms[sys.argv[sys.argv.index("--show") + 1]]
        print(whole)
        for res in results:
            print(f"  {res['row']} [{res['kind']}] {res['result']}: {res['ledger']}  <=>  {res['statement']}"
                  f"  {res['diff']} {res['notes']}")
        return
    path = ROOT / "ledger_comparison.md"
    if "--check" in sys.argv:
        same = path.exists() and path.read_text(encoding="utf-8") == text
        print(f"ledger_comparison.md: {'up to date' if same else 'DIFFERS'}")
        raise SystemExit(0 if same else 1)
    path.write_text(text, encoding="utf-8")
    print(f"ledger_comparison.md: written; differences {len(diffs)}, "
          f"pieces without a row {len(loose_f)}")
    for it, res in diffs:
        print(f"  DIFF {it['id']} {res['row']}: {'; '.join(res['diff'])}")
        print(f"       ledger    {res['ledger']}")
        print(f"       statement {res['statement']}")


if __name__ == "__main__":
    main()
