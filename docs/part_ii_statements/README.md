# Part II: the numbered definitions, axioms and formulae, as printed

J. M. Keynes, *A Treatise on Probability* (London: Macmillan, 1921), Part II,
chapters XII-XVII. This directory holds the statements of the numbered items of
Part II in the words and symbols of the 1921 page, set in LaTeX:

* the definitions I.-XIX. (19),
* the axioms (i.)-(vii.), with (iv.) taken as (iv. a), (iv. b), (iv. c) (9),
* the numbered formulae (1)-(58.3) (111).

The standard is the page of the first edition. Nothing here is taken from a
later edition, a transcription or a translation, and nothing is corrected:
where the print is faulty, or where the full ledger of the chapter reads or
judges the print otherwise, the statement stands as printed and a line after
the block says what the ledger reads, with the row of the ledger.

## Files

| file | made by | content |
|---|---|---|
| `source/ch12.txt` ... `source/ch17.txt` | hand | the transcriptions, one block per item (the only hand-written input) |
| `statements.tex` | `tools/build.py` | one block per item; can be read with `\input` |
| `statements.json` | `tools/build.py` | the same items as data (see below) |
| `main.tex` | `tools/build.py` | a document that reads `statements.tex` |
| `page_check.md` | `tools/build.py` | the record of the comparison with the page images |
| `ledger_comparison.md` | `tools/compare_ledger.py` | the record of the comparison with the ledger transcriptions |
| `tools/list_items.py` | hand | lists the numbered formulae from the ledgers |

Run from the repository root:

    python3 -I -B docs/part_ii_statements/tools/list_items.py
    python3 -I -B docs/part_ii_statements/tools/build.py
    python3 -I -B docs/part_ii_statements/tools/compare_ledger.py
    python3 -I -B docs/part_ii_statements/tools/build.py --check
    python3 -I -B docs/part_ii_statements/tools/compare_ledger.py --check

The two `--check` runs write nothing and fail if a generated file differs
from what the sources give.

`main.tex` has not been run through a TeX engine: none was available where
these files were made, and no PDF is included. `build.py` checks the LaTeX
without running TeX (7-bit characters only, a fixed list of control sequences,
braces, math delimiters and environments balanced, math-only and text-only
commands in the right mode, no `[` or `*` directly after `\\`, no two indices of
one kind on one symbol, no `<`, `>`, `|` in text mode). That is not a
substitute for a run of TeX.
`main.tex` needs only `amsmath` and `amssymb`.

## The list of items

`tools/list_items.py` lists the item IDs of the form `(n)` or `(n.m)` in the
ledgers of chapters XIII-XVII. The list has 123 entries: the 111 of the
sequence (1)-(58.3), and 12 entries `(1)`-`(12)` of chapter XVII (folios
204-205), a second, local numbering whose IDs repeat those of chapter XIII.
The 12 are not set here; `statements.json` names them under
`ledger_items_not_set`. `build.py` stops if the items of the sources are not
exactly the 19 + 9 + 111 above, or if the formulae differ from the sequence
taken from the ledgers.

## What a block contains

* **Definitions**: the definition as printed, up to the word `Def.` at its
  right.
* **Axioms**: the whole paragraph that the page puts under the number. For
  (iv. a), (iv. b), (iv. c) the sentence that introduces (iv.) as a whole is
  given as a lead-in (`lead` in the data, `\klead` in the LaTeX).
* **Formulae**: the statement that the page puts against the number. The
  derivation that follows it on the page (`For ... by IX.` and the like) is
  not transcribed. The numbers that the derivation cites are listed apart.
* Where the item is a chain of lines or a problem with its solution, so that
  the statement is not one sentence against the number ((43), (46), (49.1),
  (55) and the items of chapter XVII), the block gives the parts that state
  the item and marks each passage left out between them with `\kOmit`. A note
  after the block says what stands at each such place. These choices are the
  transcriber's and are open to revision.
* Formulae are in LaTeX mathematics; words, spelling and punctuation are as
  printed, including the space that the page sets before `:` and `;`.

Conventions of the LaTeX:

* `\mathbin{.}` is the multiplication point printed on the line; `\cdot` is
  the point printed at mid height.
* `\bar{a}` is the bar over one letter; `\overline{...}` is a long bar over
  several.
* `\{a^{h}b\}` is the coefficient written with braces on the page.
* `\tag*{Def.}` and `\hfill Def.` give the word `Def.` at the right of a
  definition; `\tag*{(i.)}` and the like give a tag printed at the right of a
  display.
* `\textsuperscript{1}` (in a display `{}^{1}`) is a foot-note mark of the
  page; the foot-note itself follows the block.
* A row of a display that begins with a printed square bracket is written
  `{}[`, so that TeX does not read the bracket as an argument of the `\\`
  before it.
* `\kOmit` marks a passage left out (see above). It is the only macro in the
  statements that is not standard LaTeX; `statements.tex` gives a default for
  it and for the macros of the block (`\kitem`, `\krows`, `\klead`,
  `\klabel`, `\kfootnote`, `\kcited`, `\kledger`, `\knote`, `\kenditem`) with
  `\providecommand`.

## The source format

    === <id>                     def-I ... def-XIX, ax-i ... ax-vii, f-1 ... f-58.3
    name: <name>                 Def. I | Ax. (iv. a) | (12.1)
    label: <printed number>      as printed, e.g. (46.1). or (41$\cdot$1)
    kind: definition | axiom | formula
    item: <item ID of the ledger>
    chapter: <12 ... 17>
    folio: <folio> [<folio> ...] the 1921 folios on which the statement stands
    section: <section of the chapter>
    rows: <ledger rows of the statement>
    leadrows: <ledger rows of the lead-in>          (iv. a), (iv. b), (iv. c) only
    seen: <page images compared>
    check: agrees | unconfirmed
    unread: <a place that could not be read with certainty>   optional
    examined: <cuts and pixel boxes> || <what was looked for, what was read>   optional
    lead: <lead-in>                                 (iv. a), (iv. b), (iv. c) only
    cite: <printed phrase> || <printed number> || <id cited> || <folio>
    mention: <printed phrase> || <printed number> || <id named> || <folio>
    footnote: <mark> || <text of the foot-note>
    ledger: <rows> || <what the ledger reads or judges>
    note: <what was transcribed, what the page has at a place left out>
    ---
    <the statement in LaTeX>

`cite` lines are the numbers that the derivation of the item cites (`by IX.`,
`by (iv. b)`, `it follows from (57.1) that`), one line per number, in the
order of the page and with repetitions. They are read from the page alone.
`mention` lines are numbers named for another purpose (`the converse of
(15)`, `We may write (16) :`, `(see XIV.)`); they are kept apart and are not
counted as citations. They are taken from the statement of the item, from its
derivation and from the words that follow the item on the page up to the next
item of the same section, foot-notes included: `In virtue of it and of axiom
(ii.),` after the derivation of (12.1); `IX. may be read :` and `X. may be
read :` after X. (the second names the item under which it stands); the
foot-note `The substance of propositions (41) to (49) below ...` to the
paragraph after (40.1), entered once for each of the two numbers. The tags
(i.)-(vi.) inside (55) and (i.), (ii.), (iii.) inside (57) and (57.2) belong
to those items and are not the axioms; `equation (i.)` and `equation (ii.)`
in the statement of (57.2) are the equations so tagged in (57) and are
entered neither as citations nor as mentions.

Not entered, because the words belong to no item: `the Addition Theorem
(24.1)` in section 1 of chapter XV (folio 158), `it follows from (32) that`
in section 4 of chapter XV (folio 160), and the numbers named in chapter XVI
and in the appendix to chapter XIV, which were not gone through. Not entered,
because the number is not that of an item of Part II: Boole's problems
(`problems I.-VI.`, folio 186; `Boole's problem VI.`, folio 189; `IX.`, folio
191; `X.`, folio 192), the `(1)` and `(2)` of an enumeration in the comment
on (46) (folio 152), and references to chapters, sections and pages.

## The data (`statements.json`)

Each entry of `items` has `id`, `name`, `kind`, `item_id`, `printed_label`,
`chapter`, `folios`, `section`, `ledger_rows`, `lead`, `lead_ledger_rows`,
`statement` (LaTeX), `footnotes`, `cited` (the names of the items cited in the
derivation, each once, in the order of first citation), `cited_ids`,
`citations` (every citation with its printed phrase, printed number and
folio), `mentions`, `ledger_notes`, `notes` and `page_check` (the images, the result,
where there is one the place not read with certainty, and the places examined
under enlargement). `counts` gives the totals; `counts.citations` is the number
of `cite` lines and `counts.mentions` the number of `mention` lines.

## The two comparisons

**With the page.** Every item was compared by eye with the image of the 1921
page; `page_check.md` gives, for each item, the folio, the images used and the
result. An item that could not be read would be marked `unconfirmed`; the
counts are at the head of that file. Where one mark of the page could not be
read with certainty and the rest of the item could, the item is marked
`agrees`, the place is described in an `unread:` line, and the description is
given in the last column of `page_check.md` and in a note after the block;
the agreement is not claimed for that place. There is one such place, the
mark that ends the first formula of (58.2). A place where the reading was in
question and was looked at again is entered in an `examined:` line
with the cuts used and what was read; `page_check.md` lists these under
`Places examined under enlargement`. There is one such place, the end of the
equation tagged (iii.) in (57), where no stop is read after the index of
`n_r`. (The ledger row ended with a stop when the item was set; the ledger
has since been corrected to the page.) What decides that reading is that no
terminal of the letter `r` is left over, the gap between the mark and the
letter, and the size of the mark; the height of the mark does not decide it.
The comparison was made by one reader.

One display is not set as the page arranges it: the last display of (57.3)
is wider than the text block in one line, so `build.py` (table `WIDE`) sets
its second list on a line of its own in `statements.tex`. The source and
`statements.json` keep the display in one line.

**With the ledger.** `tools/compare_ledger.py` brings the statements and the
ledger transcriptions of the rows named by each item to one way of writing and
compares them symbol by symbol. `ledger_comparison.md` lists every difference,
the rows that agree only in the ledger's way of writing (fractions written on
one line, a long bar stated in words, a brace written as a list), the pieces
of mathematics in the statements that no row accounts for, and the result for
every row. Where the ledger marks the symbols that stand under a long bar, a
row agrees only if the bar stands over the same symbols in the statement;
where the ledger only adds that there is a bar, how far it reaches is not
compared. The ledgers are only read. What the comparison can and cannot
notice may be tried with `--trial`: each symbol of each compared row is in
turn replaced, and then struck out, in a copy held in memory. A replaced
symbol is always noticed. A symbol struck out is not noticed where the
comparison is loose by design: a round bracket at a fraction written on one
line, a stop or a word at the edge of a row, an entry of a list of symbols.
