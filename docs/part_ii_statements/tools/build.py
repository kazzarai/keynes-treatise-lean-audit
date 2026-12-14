#!/usr/bin/env python3
"""Build statements.tex, statements.json, main.tex and page_check.md from source/*.txt.

Usage (from the repository root):
    python3 -I -B docs/part_ii_statements/tools/build.py            # write the four files
    python3 -I -B docs/part_ii_statements/tools/build.py --check    # compare with the files on disk

The transcription sources (source/ch12.txt .. ch17.txt) are the only hand-written
input.  Before anything is written the script checks

  * the item list: 19 definitions, 9 axioms and the numbered formulae of
    chapters XIII-XVII as listed mechanically from the ledgers (list_items.py);
  * that the ledger rows named by each item exist, carry the item ID of the
    item and lie on the folios named by the item;
  * the LaTeX statically (the script does not run TeX): 7-bit characters only,
    known control sequences only, braces, math delimiters and environments
    balanced, math-only and text-only commands in the right mode, no `[' or
    `*' after `\\\\', no two indices of one kind on one symbol, no `<', `>', `|'
    in text mode.

No TeX engine is called.  See ../README.md.
"""
import importlib.util
import json
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SOURCE = ROOT / "source"
CHAPTERS = (12, 13, 14, 15, 17)
ROMAN = {12: "XII", 13: "XIII", 14: "XIV", 15: "XV", 16: "XVI", 17: "XVII"}
EXPECTED = {"definition": 19, "axiom": 9, "formula": 111}
SINGLE = ("name", "label", "kind", "item", "chapter", "folio", "section", "rows",
          "leadrows", "seen", "check", "unread", "lead")
MULTI = ("cite", "mention", "footnote", "note", "ledger", "examined")
# A citation may name axiom (iv.) as a whole; it is not one of the 139 items.
EXTRA_TARGETS = {"ax-iv": "Ax. (iv.)"}

MATH_ENVS = {"gather*", "align*", "multline*"}
INNER_ENVS = {"array"}
MATH_ONLY = set("""Pi Sigma bar bigl bigr cdot dfrac epsilon equiv eta frac geqslant lambda
left leqslant lesseqgtr limits mathbin mathrm mp mu neq nless nu overline overset pm prod
propto rho right sigma sum supset tau tfrac therefore upsilon vdots""".split())
TEXT_ONLY = set("S hfill kOmit textit textsuperscript `".split())
EITHER = set("ldots quad text tag begin end , \\ { } [ ]".split()) | {" "}
TEXT_ARG = {"text", "tag", "textit"}          # the argument is set in text mode


def load_list_items():
    spec = importlib.util.spec_from_file_location("list_items", HERE / "list_items.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# --------------------------------------------------------------------------- parsing

def parse_source(path):
    items = []
    cur = None
    in_body = False
    for ln, line in enumerate(path.read_text(encoding="ascii").splitlines(), 1):
        where = f"{path.name}:{ln}"
        if line.startswith("=== "):
            cur = {"id": line[4:].strip(), "_where": where, "_body": []}
            for k in MULTI:
                cur[k] = []
            items.append(cur)
            in_body = False
            continue
        if cur is None:
            if line.strip() and not line.startswith("#"):
                raise SystemExit(f"{where}: text before the first item")
            continue
        if in_body:
            cur["_body"].append(line)
            continue
        if line == "---":
            in_body = True
            continue
        m = re.match(r"^([a-z]+): (.*)$", line)
        if not m:
            raise SystemExit(f"{where}: not a 'key: value' line")
        key, val = m.group(1), m.group(2).strip()
        if key in SINGLE:
            if key in cur:
                raise SystemExit(f"{where}: '{key}' given twice")
            cur[key] = val
        elif key in MULTI:
            cur[key].append(val)
        else:
            raise SystemExit(f"{where}: unknown key '{key}'")
    for it in items:
        body = it.pop("_body")
        while body and not body[-1].strip():
            body.pop()
        while body and not body[0].strip():
            body.pop(0)
        it["statement"] = "\n".join(body)
        for k in ("name", "label", "kind", "item", "chapter", "folio", "section", "rows",
                  "seen", "check"):
            if k not in it:
                raise SystemExit(f"{it['_where']}: item {it['id']} lacks '{k}'")
        if not it["statement"]:
            raise SystemExit(f"{it['_where']}: item {it['id']} has no statement")
    return items


def split_fields(val, n, where):
    parts = [p.strip() for p in val.split("||")]
    if len(parts) != n:
        raise SystemExit(f"{where}: expected {n} fields separated by '||': {val}")
    return parts


def load_items():
    items = []
    for ch in CHAPTERS:
        items.extend(parse_source(SOURCE / f"ch{ch}.txt"))
    ids = [it["id"] for it in items]
    if len(set(ids)) != len(ids):
        raise SystemExit("duplicate item id in the sources")
    names = {it["id"]: it["name"] for it in items}
    names.update(EXTRA_TARGETS)
    for it in items:
        w = f"{it['_where']} ({it['id']})"
        it["chapter"] = int(it["chapter"])
        it["folios"] = [int(f) for f in it.pop("folio").split()]
        it["rows"] = it["rows"].split()
        it["leadrows"] = it.get("leadrows", "").split()
        it["lead"] = it.get("lead", "")
        it["unread"] = it.get("unread", "")
        cites = []
        for kind in ("cite", "mention"):
            out = []
            for val in it[kind]:
                phrase, printed, target, folio = split_fields(val, 4, w)
                if target not in names:
                    raise SystemExit(f"{w}: unknown target '{target}'")
                out.append({"phrase": phrase, "printed": printed, "target": target,
                            "target_name": names[target], "folio": int(folio)})
            it[kind] = out
        it["footnote"] = [dict(zip(("mark", "text"), split_fields(v, 2, w))) for v in it["footnote"]]
        led = []
        for val in it["ledger"]:
            rows, text = split_fields(val, 2, w)
            led.append({"rows": rows.split(), "text": text})
        it["ledger"] = led
        # a place looked at again under enlargement: the cuts used, and what was read (plain words)
        it["examined"] = [dict(zip(("images", "result"), split_fields(v, 2, w))) for v in it["examined"]]
        if it["check"] not in ("agrees", "unconfirmed"):
            raise SystemExit(f"{w}: check must be 'agrees' or 'unconfirmed'")
    return items


# --------------------------------------------------------------------------- checks

def check_tex(s, where, errors, start_mode="T"):
    """Static check of one LaTeX fragment (no TeX engine)."""
    if any(ord(c) > 126 or (ord(c) < 32 and c != "\n") for c in s):
        errors.append(f"{where}: character outside printable ASCII")
    mode = start_mode
    stack = []            # (kind, saved mode, brace depth at opening)
    depth = 0
    text_arg_pending = False
    i = 0
    n = len(s)
    while i < n:
        c = s[i]
        if c == "\\":
            m = re.match(r"\\([A-Za-z]+|.)", s[i:], flags=re.S)
            name = m.group(1)
            i += len(m.group(0))
            if name == "[":
                if mode != "T" or stack:
                    errors.append(f"{where}: \\[ inside math or a group")
                stack.append(("[", mode, depth))
                mode = "M"
            elif name == "]":
                if not stack or stack[-1][0] != "[":
                    errors.append(f"{where}: \\] without \\[")
                else:
                    mode = stack.pop()[1]
            elif name in ("begin", "end"):
                em = re.match(r"\{([a-z]+\*?)\}", s[i:])
                if not em:
                    errors.append(f"{where}: \\{name} without environment name")
                    continue
                env = em.group(1)
                i += len(em.group(0))
                if env not in MATH_ENVS | INNER_ENVS:
                    errors.append(f"{where}: unknown environment {env}")
                if name == "begin":
                    if env in MATH_ENVS and (mode != "T" or stack):
                        errors.append(f"{where}: \\begin{{{env}}} inside math or a group")
                    if env in INNER_ENVS and mode != "M":
                        errors.append(f"{where}: \\begin{{{env}}} outside math")
                    stack.append((env, mode, depth))
                    mode = "M"
                    if env == "array":
                        am = re.match(r"\{[lcr]+\}", s[i:])
                        if not am:
                            errors.append(f"{where}: array without column spec")
                        else:
                            i += len(am.group(0))
                else:
                    if not stack or stack[-1][0] != env:
                        errors.append(f"{where}: \\end{{{env}}} does not match")
                    else:
                        if stack[-1][2] != depth:
                            errors.append(f"{where}: braces unbalanced inside {env}")
                        mode = stack.pop()[1]
            else:
                if name in MATH_ONLY:
                    if mode != "M":
                        errors.append(f"{where}: \\{name} in text mode")
                elif name in TEXT_ONLY:
                    if mode != "T":
                        errors.append(f"{where}: \\{name} in math mode")
                elif name not in EITHER:
                    errors.append(f"{where}: unknown control sequence \\{name}")
                if name == "tag" and not any(k[0] == "[" or k[0] in MATH_ENVS for k in stack):
                    errors.append(f"{where}: \\tag outside a display")
                if name == "\\" and re.match(r"\s*[\[*]", s[i:]):
                    # TeX would read the bracket as the optional argument of \\ (or the star as
                    # its starred form); a printed bracket at the head of a row is written {}[
                    errors.append(f"{where}: \\\\ followed by [ or * (write {{}}[ )")
                if name in TEXT_ARG:
                    text_arg_pending = True
                    if s[i:i + 1] == "*":
                        i += 1
                    continue
            text_arg_pending = False
            continue
        if c == "{":
            if text_arg_pending:
                stack.append(("textarg", mode, depth))
                mode = "T"
            depth += 1
        elif c == "}":
            depth -= 1
            if depth < 0:
                errors.append(f"{where}: unbalanced }}")
                depth = 0
            if stack and stack[-1][0] == "textarg" and stack[-1][2] == depth:
                mode = stack.pop()[1]
        elif c == "$":
            if mode == "T":
                stack.append(("$", mode, depth))
                mode = "M"
            elif stack and stack[-1][0] == "$":
                if stack[-1][2] != depth:
                    errors.append(f"{where}: braces unbalanced inside $...$")
                mode = stack.pop()[1]
            else:
                errors.append(f"{where}: $ inside a display")
        elif c in "^_":
            if mode != "M":
                errors.append(f"{where}: {c} in text mode")
        elif c == "&":
            if not any(k[0] in ("align*", "array") for k in stack):
                errors.append(f"{where}: & outside align*/array")
        elif c in "#%":
            errors.append(f"{where}: character {c}")
        elif c in "<>|" and mode == "T":
            # in the default text fonts these three do not print as themselves
            errors.append(f"{where}: {c} in text mode")
        elif c == "\n" and s[i:i + 2] == "\n\n" and mode == "M":
            errors.append(f"{where}: blank line in math mode")
        text_arg_pending = False
        i += 1
    if depth != 0:
        errors.append(f"{where}: unbalanced {{")
    if stack:
        errors.append(f"{where}: unclosed {stack[-1][0]}")
    for disp in re.findall(r"\\\[.*?\\\]|\\begin\{(?:gather|align|multline)\*\}.*?\\end\{(?:gather|align|multline)\*\}",
                           s, flags=re.S):
        if len(re.findall(r"\\left(?![a-z])", disp)) != len(re.findall(r"\\right(?![a-z])", disp)):
            errors.append(f"{where}: \\left and \\right do not pair in a display")
    check_scripts(s, where, errors)


def check_scripts(s, where, errors):
    """Two indices of the same kind on one symbol (`x^a^b', `x'^a', `x_a_b')."""
    toks = re.findall(r"\\[A-Za-z]+|\\.|[^\s]", s, flags=re.S)
    held = [set()]               # per open group: the kinds of index on the symbol at hand
    arg = [False]                # per open group: the next token is the argument of ^ or _
    for t in toks:
        if t == "{":
            if not arg[-1]:
                held[-1] = set()
            arg[-1] = False
            held.append(set())
            arg.append(False)
        elif t == "}":
            if len(held) > 1:
                held.pop()
                arg.pop()
        elif t in ("^", "_", "'"):
            kind = "_" if t == "_" else "^"
            if t == "'" and "'" in held[-1]:
                continue                       # x'' is one index
            if kind in held[-1]:
                errors.append(f"{where}: two indices {kind} on one symbol")
            held[-1].add(kind)
            if t == "'":
                held[-1].add("'")
            else:
                arg[-1] = True
        elif arg[-1]:
            arg[-1] = False                    # a one-token argument of ^ or _
        elif t != "\\limits":
            held[-1] = set()


def check_plain_tex(s, where, errors):
    """Braces and environments of the fixed LaTeX around the statements."""
    depth = 0
    for c in re.sub(r"\\[{}]", "", s):
        depth += (c == "{") - (c == "}")
        if depth < 0:
            errors.append(f"{where}: unbalanced }}")
            return
    if depth:
        errors.append(f"{where}: unbalanced {{")
    envs = []
    for kind, env in re.findall(r"\\(begin|end)\{([a-z]+\*?)\}", s):
        if kind == "begin":
            envs.append(env)
        elif not envs or envs.pop() != env:
            errors.append(f"{where}: \\end{{{env}}} does not match")
    if envs:
        errors.append(f"{where}: unclosed {envs[-1]}")


def check_items(items, errors):
    counts = {}
    for it in items:
        counts[it["kind"]] = counts.get(it["kind"], 0) + 1
    if counts != EXPECTED:
        errors.append(f"item counts {counts}, expected {EXPECTED}")
    for it in items:
        w = it["id"]
        check_tex(it["statement"], f"{w} statement", errors)
        if set_wide(it) != it["statement"]:
            check_tex(set_wide(it), f"{w} statement as set in two lines", errors)
        check_tex(it["label"], f"{w} label", errors)
        if it["lead"]:
            check_tex(it["lead"], f"{w} lead", errors)
        for f in it["footnote"]:
            check_tex(f["text"], f"{w} footnote", errors)
        for nt in it["note"]:
            check_tex(nt, f"{w} note", errors)
        if it["unread"]:
            check_tex(it["unread"], f"{w} place not read", errors)
            if it["check"] != "agrees":
                errors.append(f"{w}: 'unread' goes with 'check: agrees' (otherwise use 'unconfirmed')")
        for led in it["ledger"]:
            check_tex(led["text"], f"{w} ledger note", errors)
        for c in it["cite"] + it["mention"]:
            check_tex(c["printed"], f"{w} cited number", errors)
        marks = re.findall(r"\\textsuperscript\{(\d)\}|\{\}\^\{(\d)\}(?![A-Za-z])", it["statement"])
        marks = sorted(a or b for a, b in marks)
        if marks != sorted(f["mark"] for f in it["footnote"]):
            errors.append(f"{w}: footnote marks {marks} do not match the footnote lines")
        for ex in it["examined"]:
            # these lines go to page_check.md and to the data only; they are plain words, not LaTeX
            for part in (ex["images"], ex["result"]):
                if not part or any(ord(c) > 126 or ord(c) < 32 for c in part) or "|" in part:
                    errors.append(f"{w}: an 'examined' line needs two parts of printable ASCII without '|'")
        if it["kind"] != "formula" and it["cite"]:
            errors.append(f"{w}: a definition or axiom with a derivation citation")
        if (it["lead"] != "") != it["id"].startswith("ax-iv-"):
            errors.append(f"{w}: the lead-in belongs to (iv. a), (iv. b), (iv. c) only")


def check_against_ledger(items, errors, info):
    """Item list and row IDs against the ledgers.  Returns the list of ledger items not set."""
    li = load_list_items()
    listed = li.formula_items()                       # {(chapter, item ID): rows}
    seq, local = li.split_sequence(listed)
    not_set = [(ch, iid, listed[(ch, iid)]) for ch, iid in local]
    mine = [(it["chapter"], it["item"]) for it in items if it["kind"] == "formula"]
    if mine != seq:
        errors.append("formula items differ from the mechanical list: "
                      f"only in sources {sorted(set(mine) - set(seq))}, "
                      f"only in ledger {sorted(set(seq) - set(mine))}"
                      + ("" if set(mine) != set(seq) else " (order differs)"))
    rows = {}
    for ch in CHAPTERS:
        for r in li.rows(ch):
            rows[r[li.ROW]] = r
    for it in items:
        for rid in it["rows"] + it["leadrows"] + [r for led in it["ledger"] for r in led["rows"]]:
            r = rows.get(rid)
            if r is None:
                errors.append(f"{it['id']}: row {rid} is not in the ledger")
                continue
            if rid in it["rows"]:
                if int(r[li.FOLIO]) not in it["folios"]:
                    errors.append(f"{it['id']}: row {rid} is on folio {r[li.FOLIO]}, not in {it['folios']}")
                if r[li.ITEM] != it["item"]:
                    errors.append(f"{it['id']}: row {rid} has item ID '{r[li.ITEM]}', not '{it['item']}'")
        used = [int(rows[r_][li.FOLIO]) for r_ in it["rows"] if r_ in rows]
        for f in it["folios"]:
            if f not in used:
                # words of the statement run on to this folio; the ledger has no row for them
                info.append(f"{it['id']}: folio {f} carries words of the statement only (no ledger row)")
    return listed, not_set


# --------------------------------------------------------------------------- output

def folio_text(folios):
    if len(folios) == 1:
        return f"folio {folios[0]}"
    if folios == list(range(folios[0], folios[-1] + 1)):
        return f"folios {folios[0]}--{folios[-1]}"
    return "folios " + ", ".join(str(f) for f in folios)


def distinct(seq):
    out = []
    for x in seq:
        if x not in out:
            out.append(x)
    return out


TEX_HEAD = r"""% statements.tex -- generated by tools/build.py from source/*.txt.  Do not edit.
% J. M. Keynes, A Treatise on Probability (London: Macmillan, 1921), Part II:
% the numbered definitions, axioms and formulae, set as printed.
% One block per item, delimited by the comment lines `%% BEGIN <id>' and `%% END <id>'.
% Needs amsmath and amssymb.  The macros below are given with \providecommand,
% so a document that \input's this file may define its own before the \input.
\providecommand{\kOmit}{\mbox{\footnotesize\itshape [not transcribed]}}
\providecommand{\kitem}[4]{\par\bigskip\noindent\textbf{#1}\quad{\footnotesize Chapter #2, \S\,#3, #4.}\par\nobreak}
\providecommand{\krows}[1]{\noindent{\footnotesize Ledger rows: #1.}\par\nobreak\smallskip}
\providecommand{\klead}[1]{\noindent #1\par}
\providecommand{\klabel}[1]{\noindent #1\enspace\ignorespaces}
\providecommand{\kfootnote}[2]{\par\smallskip\noindent{\footnotesize\textsuperscript{#1}\,#2\par}}
\providecommand{\kcited}[1]{\par\smallskip\noindent{\footnotesize Cited in the derivation: #1.\par}}
\providecommand{\kledger}[2]{\par\smallskip\noindent{\footnotesize Ledger (#1): #2\par}}
\providecommand{\knote}[1]{\par\smallskip\noindent{\footnotesize Note: #1\par}}
\providecommand{\kenditem}{\par}
"""

MAIN_TEX = r"""% main.tex -- generated by tools/build.py.  Do not edit.
\documentclass[11pt,a4paper]{article}
\usepackage{amsmath}
\usepackage{amssymb}
\setlength{\parindent}{1.2em}
\setlength{\emergencystretch}{3em}
\allowdisplaybreaks
\begin{document}
\begin{center}
{\large J. M. Keynes, \textit{A Treatise on Probability} (London: Macmillan, 1921)}\\[0.5ex]
Part II: the numbered definitions, axioms and formulae, as printed
\end{center}

\noindent Each block gives one numbered item in the words and symbols of the 1921 page.
The line under the name gives the chapter, the section and the folio of the first edition,
and the rows of the ledger that record the item.  The mark
{\footnotesize\itshape [not transcribed]} stands where a
passage of the page between two transcribed parts is left out.  The small lines after a
block give, in this order, the foot-notes of the page that belong to the item, the numbers
cited in the derivation that follows the item on the page, the places where the ledger
reads or judges the print otherwise, and notes on what was transcribed.

\input{statements}
\end{document}
"""


# Displays that are wider than the text block when they are set in one line.  The source
# keeps such a display in one line, as the page has it (the comparison with the ledger
# reads the source); in statements.tex it is set in two lines, broken at the place given
# here: (item, the text at which the display is broken, the same text with the break).
WIDE = [
    ("f-57.3", r"\right.\text{ and the least of }\left\{", r"\right.\\" + "\n" + r"\text{and the least of }\left\{"),
]


def set_wide(it):
    """The statement of an item as it goes to statements.tex."""
    s = it["statement"]
    for iid, at, broken in WIDE:
        if iid != it["id"]:
            continue
        if s.count(at) != 1:
            raise SystemExit(f"{iid}: the place where the wide display is broken occurs {s.count(at)} times")
        p = s.index(at)
        a, b = s.rfind("\\[", 0, p), s.find("\\]", p)
        if a < 0 or b < 0 or "\\]" in s[a:p]:
            raise SystemExit(f"{iid}: the wide display is not a \\[ ... \\] display")
        body = s[a + 2:b].strip().replace(at, broken)
        s = s[:a] + "\\begin{gather*}\n" + body + "\n\\end{gather*}" + s[b + 2:]
    return s


def make_tex(items):
    if {iid for iid, _a, _b in WIDE} - {it["id"] for it in items}:
        raise SystemExit("WIDE names an item that is not in the sources")
    out = [TEX_HEAD]
    for it in items:
        out.append(f"%% BEGIN {it['id']}")
        out.append(f"\\kitem{{{it['name']}}}{{{ROMAN[it['chapter']]}}}{{{it['section']}}}"
                   f"{{{folio_text(it['folios'])}}}")
        out.append(f"\\krows{{{', '.join(it['rows'])}}}")
        if it["lead"]:
            out.append(f"\\klead{{{it['lead']}}}")
        out.append(f"\\klabel{{{it['label']}}}")
        out.append(set_wide(it))
        for f in it["footnote"]:
            out.append(f"\\kfootnote{{{f['mark']}}}{{{f['text']}}}")
        cited = distinct(c["target_name"] for c in it["cite"])
        if cited:
            out.append(f"\\kcited{{{'; '.join(cited)}}}")
        for led in it["ledger"]:
            out.append(f"\\kledger{{{', '.join(led['rows'])}}}{{{led['text']}}}")
        if it["unread"]:
            out.append(f"\\knote{{Not read with certainty: {it['unread']}}}")
        for nt in it["note"]:
            out.append(f"\\knote{{{nt}}}")
        out.append("\\kenditem")
        out.append(f"%% END {it['id']}")
        out.append("")
    return "\n".join(out)


def make_json(items, not_set):
    recs = []
    for it in items:
        recs.append({
            "id": it["id"],
            "name": it["name"],
            "kind": it["kind"],
            "item_id": it["item"],
            "printed_label": it["label"],
            "chapter": it["chapter"],
            "folios": it["folios"],
            "section": it["section"],
            "ledger_rows": it["rows"],
            "lead": it["lead"],
            "lead_ledger_rows": it["leadrows"],
            "statement": it["statement"],
            "footnotes": it["footnote"],
            "cited": distinct(c["target_name"] for c in it["cite"]),
            "cited_ids": distinct(c["target"] for c in it["cite"]),
            "citations": it["cite"],
            "mentions": it["mention"],
            "ledger_notes": it["ledger"],
            "notes": it["note"],
            "page_check": {"images": it["seen"], "result": it["check"],
                           "not_read_with_certainty": it["unread"],
                           "examined_under_enlargement": it["examined"]},
        })
    counts = {}
    for it in items:
        counts[it["kind"]] = counts.get(it["kind"], 0) + 1
    doc = {
        "source": "J. M. Keynes, A Treatise on Probability (London: Macmillan, 1921), Part II",
        "generated_by": "docs/part_ii_statements/tools/build.py",
        "counts": {
            "items": len(items),
            **counts,
            "unconfirmed": sum(it["check"] != "agrees" for it in items),
            "with_a_place_not_read_with_certainty": sum(bool(it["unread"]) for it in items),
            "places_examined_under_enlargement": sum(len(it["examined"]) for it in items),
            "citations": sum(len(it["cite"]) for it in items),
            "distinct_item_cited_pairs": sum(len(distinct(c["target"] for c in it["cite"])) for it in items),
            "mentions": sum(len(it["mention"]) for it in items),
        },
        "ledger_items_not_set": [
            {"chapter": ch, "item_id": iid, "folios": sorted({int(r[1]) for r in rs}),
             "ledger_rows": [r[0] for r in rs]}
            for ch, iid, rs in not_set],
        "items": recs,
    }
    return json.dumps(doc, ensure_ascii=True, indent=1) + "\n"


def make_page_check(items):
    out = ["# Comparison with the page images",
           "",
           "Generated by `tools/build.py` from the `seen:`, `check:`, `unread:` and `examined:` lines",
           "of `source/*.txt`.",
           "",
           "Each item was compared by eye with the image of the 1921 page: the reduced page image",
           "`img_all/folio_NNN.png` and, where listed, an enlarged cut of the full-size image",
           "`hires/folio_NNN.png` (pixel box `(x0,y0)-(x1,y1)`).  `agrees` means that the transcription",
           "was found to agree with the page in every symbol and word, apart from a place named in",
           "the last column: there the print could not be read with certainty, the transcription",
           "gives one reading of it, and the agreement is not claimed for that place.  `unconfirmed`",
           "means that a place could not be read and that the item is not to be relied on.",
           "",
           f"Items: {len(items)}; agrees: {sum(it['check'] == 'agrees' for it in items)} "
           f"(of these, with a place not read with certainty: {sum(bool(it['unread']) for it in items)}); "
           f"unconfirmed: {sum(it['check'] != 'agrees' for it in items)}.",
           "",
           "| item | name | chapter | folio | images compared | result | place not read with certainty |",
           "|---|---|---|---|---|---|---|"]
    for it in items:
        out.append(f"| {it['id']} | {it['name']} | {ROMAN[it['chapter']]} | "
                   f"{', '.join(str(f) for f in it['folios'])} | {it['seen']} | {it['check']} | "
                   f"{it['unread']} |")
    out += ["",
            "## Places examined under enlargement",
            "",
            "A place where the reading was in question was looked at again in enlarged cuts of the",
            "full-size image and, where the shape of a mark had to be settled, pixel by pixel",
            "(`x`, `y` are pixels of `hires/folio_NNN.png`).  Each entry gives the cuts and what was read.",
            ""]
    if not any(it["examined"] for it in items):
        out.append("None.")
    for it in items:
        for ex in it["examined"]:
            out += [f"* **{it['name']}** ({it['id']}), {folio_text(it['folios']).replace('--', '-')}.",
                    f"  * images: {ex['images']}",
                    f"  * read: {ex['result']}"]
    return "\n".join(out) + "\n"


def main():
    items = load_items()
    errors = []
    check_items(items, errors)
    check_plain_tex(TEX_HEAD, "head of statements.tex", errors)
    check_plain_tex(MAIN_TEX, "main.tex", errors)
    info = []
    listed, not_set = check_against_ledger(items, errors, info)
    if errors:
        for e in errors:
            print("ERROR", e)
        raise SystemExit(1)
    outputs = {
        "statements.tex": make_tex(items),
        "statements.json": make_json(items, not_set),
        "main.tex": MAIN_TEX,
        "page_check.md": make_page_check(items),
    }
    for name, text in outputs.items():
        text.encode("ascii")
    # main.tex may use the macros of statements.tex only after the \input
    if re.search(r"\\k[A-Za-z]+", MAIN_TEX.split(r"\input{statements}")[0]):
        raise SystemExit("main.tex uses a macro of statements.tex before the \\input")
    check = "--check" in sys.argv
    bad = 0
    for name, text in outputs.items():
        path = ROOT / name
        if check:
            same = path.exists() and path.read_text(encoding="ascii") == text
            print(f"{name}: {'up to date' if same else 'DIFFERS'}")
            bad += not same
        else:
            path.write_text(text, encoding="ascii")
            print(f"{name}: written ({len(text.splitlines())} lines)")
    kinds = {}
    for it in items:
        kinds[it["kind"]] = kinds.get(it["kind"], 0) + 1
    print(f"items {len(items)} {kinds}; ledger formula items listed {len(listed)}, "
          f"not set {len(not_set)}: {[f'ch{ch} {iid}' for ch, iid, _ in not_set]}")
    print(f"citations {sum(len(it['cite']) for it in items)}, distinct (item, cited) pairs "
          f"{sum(len(distinct(c['target'] for c in it['cite'])) for it in items)}, "
          f"mentions {sum(len(it['mention']) for it in items)}")
    for line in info:
        print("note:", line)
    print("static TeX checks: passed (no TeX engine was run)")
    raise SystemExit(1 if bad else 0)


if __name__ == "__main__":
    main()
