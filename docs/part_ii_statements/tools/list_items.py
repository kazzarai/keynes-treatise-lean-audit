#!/usr/bin/env python3
"""List the numbered formulae of Part II from the full ledgers.

Usage (from the repository root):
    python3 -I -B docs/part_ii_statements/tools/list_items.py [--rows]

Reads the ledgers of chapters XIII-XVII.  A numbered formula is an item ID of
the form (n) or (n.m).  Prints the list in ledger order with the count, the
folios and the number of ledger rows per item.  Nothing is written.

The ledger files and their column heads are in Japanese.  This file is kept in
7-bit characters: the directory name is written with escapes and the columns
are taken by position.
"""
import re
import sys
from pathlib import Path

# docs/<ledger directory>/chNN.md
LEDGER = Path(__file__).resolve().parents[3] / "docs" / "\u5168\u6570\u53f0\u5e33"
NUM = re.compile(r"^\((\d+)(?:\.(\d+))?\)$")
# Columns of the ledger table, by position.
ROW, FOLIO, SECTION, POSITION, KIND, NUMBER, ITEM, TEXT, CLASS, CITED, REPEAT, LEAN, WORDS, REMARK, REAL = range(15)


def rows(ch):
    """Yield the rows of the ledger table of chapter ch as lists of 15 cells."""
    head = None
    for line in (LEDGER / f"ch{ch:02d}.md").read_text(encoding="utf-8").splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if head is None:
            if len(cells) == 15 and cells[FOLIO] == "folio":
                head = cells
            continue
        if not re.match(r"^ch\d\d-\d+$", cells[ROW]):
            continue
        if len(cells) != len(head):
            raise SystemExit(f"ch{ch:02d}: {cells[ROW]}: {len(cells)} cells, header has {len(head)}")
        yield cells
    if head is None:
        raise SystemExit(f"ch{ch:02d}: no ledger table found")


def formula_items():
    """Item IDs (n) / (n.m) of chapters XIII-XVII, in ledger order, with their rows."""
    items = {}
    for ch in range(13, 18):
        for r in rows(ch):
            if NUM.match(r[ITEM]):
                items.setdefault((ch, r[ITEM]), []).append(r)
    return items


def split_sequence(items):
    """Split the listed items into the sequence (1)-(58.3) and the items of chapter XVII
    whose ID repeats an ID of an earlier chapter (a second, local numbering)."""
    earlier = {iid for (ch, iid) in items if ch < 17}
    seq = [(ch, iid) for (ch, iid) in items if not (ch == 17 and iid in earlier)]
    local = [(ch, iid) for (ch, iid) in items if ch == 17 and iid in earlier]
    return seq, local


def main():
    show_rows = "--rows" in sys.argv
    items = formula_items()
    seen = {}
    for (ch, iid), rs in items.items():
        folios = sorted({r[FOLIO] for r in rs})
        print(f"ch{ch} {iid:8s} folio {','.join(folios):10s} rows {len(rs):3d}  {rs[0][ROW]}..{rs[-1][ROW]}")
        if show_rows:
            for r in rs:
                print(f"      {r[ROW]} [{r[KIND]}] {r[TEXT]}   <{r[WORDS]}> <{r[REMARK]}>")
        seen.setdefault(iid, []).append(ch)
    print(f"count = {len(items)}")
    dup = {k: v for k, v in seen.items() if len(v) > 1}
    print(f"item IDs in more than one chapter: {dup if dup else 'none'}")
    seq, local = split_sequence(items)
    print(f"sequence (1)-(58.3): {len(seq)}; chapter XVII items that repeat an earlier ID: {len(local)}")
    other = {}
    for ch in range(13, 18):
        for r in rows(ch):
            if not NUM.match(r[ITEM]):
                other[(ch, r[ITEM])] = other.get((ch, r[ITEM]), 0) + 1
    print("item IDs of other shapes in ch13-17 (not listed above):")
    for (ch, iid), n in other.items():
        print(f"  ch{ch} {iid!r} rows {n}")


if __name__ == "__main__":
    main()
