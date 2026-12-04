# Formula census of the 1921 first edition (docs/全数台帳)

**Every printed formula of *A Treatise on Probability* (Macmillan, 1921; Cornell copy), all 33 chapters plus the Notes on Part III, counted one by one from the page images.** No transcription, OCR layer or translation was used as evidence; where a glyph could not be read it is marked `[?]`.

- `chNN.md` — one table per chapter, one row per printed formula or notation. `notes_III.md` — the Notes on Part III. `summary.csv` — one row per chapter (machine-readable). `external_axioms.md` — the external axioms and the 外 rows that lean on them, with the necessity theorem of each axiom where there is one (written by `tools/external_axioms.py` from the 外 rows and `phases/`; gate [9] runs it with `--check`). `axiom_ii_usage.md` — how many `#print axioms` lines of each phase file depend on Ax. (ii) (written by `tools/axiom_ii_usage.py` from a `check_all` log).
- Counting rule (`materials/原典照合1921/全数台帳/数え方の規則.md`, summarised here): a **formula line** is any printed expression containing a relation symbol (=, ≠, <, ≤, ≡, ⊃, …); one printed line = one row (a five-line proof is five rows, each tied to its item). A **notation** is a compound expression without a relation symbol (`a/h`, `g(φ, f)`, `A_{a₁…aₙ}(φ)`); bare single symbols, even with subscripts or bars, are not counted. Footnotes, figures, tables and quoted formulae of other authors (Boole, Laplace, Czuber, …) are counted; re-statements are counted again and linked to the first occurrence. An **item** is a numbered theorem/definition/axiom, or a single un-numbered row.
- Columns: row id (`chNN-NNN`), folio, §, position (text / footnote n / figure / table), kind (display / inline), number, item id, transcription as printed (subscripts, bars, dashes, the inequality glyphs of the period), formula/notation, source author if quoted, re-statement link, **Lean status**, anchor words (3–6 printed words next to the formula, for locating it on the page image), remarks.
- Lean status, decided mechanically by one rule: **✓** the printed relation appears in a theorem statement (only bound-variable names, Lean notation and subscript layout may differ); **≈** the theorem states an algebraically equivalent form (denominators cleared, a definition substituted, hypotheses re-parametrised); **✎** the printed form is refuted and a corrected form is the theorem; **not yet** — nothing in the statement of any theorem (lines inside a proof, values absorbed by substitution, sums only); **外** (external) — depends on a named external axiom (e.g. independence, equal chance) that Keynes's own axioms do not yield; the theorem is proved, the premise is not; **定** (definition) — the line defines, names, fixes a notation, or states a premise of an example (not a claim to be derived); it is carried as a hypothesis, and the Lean definition, or the theorem whose hypothesis carries it, is cited; there is no theorem statement to compare. (日本語: 定義・名付け・記法の約束・例の中で置かれた仮定 — 印刷が主張ではなく前提として置いている行。定理の前提として写す。) A reprint of a hypothesis copies the status of the line it reprints. At item level, an item counts as covered if any of its lines is ✓/≈/✎ (外 and 定 do not count).
- The names in the Lean column (`file/theorem`) are checked mechanically: stage [4] of `tools/check_all.sh` (`tools/check_ledger_refs.py`) fails if a name cited for a ✓/≈/✎/外/定 formula row or a notation row is not declared anywhere in `phases/` (every name in a list separated by `・`, `,`, `;` or `、` is checked, not only the first; a later name may start with a Latin or Greek letter or `_` and must be followed by a separator or the end of the cell, so a later item followed by prose, as in `; h = 0 の場合は`, is not checked); a 定 row that cites no name is also reported. The gate prints `[4] ok ledger refs: rows=… decls=… refs=… names=… missing=0`, or `[4] RED ledger refs: …` followed by one `MISSING <row ID> → <name>` line per missing name.
- A formula line that stays **not yet** carries its reason in the Lean column, in the form `未 (<class>: <reason>)`, and the class is one of five (since B51; a bare `未` is not allowed): **他の著者の式** (another author's formula, quoted or criticised by Keynes; a theorem refuting it, if any, is named; ✎ is not used, since ✎ is reserved for Keynes's own printed errors); **Keynes が却下** (a rule or a simplified form that Keynes himself rejects as invalid, or says does not follow); **境界: 外から公理が要る** (boundary: the line becomes a theorem only if an axiom Keynes does not state is added, e.g. an application of the Principle of Indifference such as φ(x)/h = φ(y)/h, or a probability value assigned in an example; the contrast is `phase12b_underdetermination/underdetermined`, where the axioms leave a/h undetermined); **近似・実測値** (an equation printed as approximate, or a value from a table of measurements); **一般の証明なし** (no proof of the general form: only numerical checks, finite-model values, or steps inside a proof). (日本語: 未の 5 分類 — 他の著者の式・Keynes が却下・境界: 外から公理が要る・近似・実測値・一般の証明なし。) Stage [4] also checks this: a formula row whose Lean column is a bare `未`, or whose `未 (…)` does not start with one of the five classes followed by a non-empty reason, is reported as `MISSING <row ID> → (…)`, and the gate line carries `mi=… bare=0 unclassified=0`.

## Totals
Formula lines **1,175**; notations 731; items 698 (numbered 202). Lines whose relation appears in a theorem statement (✓+≈+✎, proved): 954 (✓ 593 / ≈ 319 / ✎ 42); lines that depend on a named external axiom (外): 15; lines whose Lean counterpart is a definition or a named premise (定): 164; lines in Lean in all (✓+≈+✎+外+定): **1,133 / 1,175**; not yet 42 (by part: I 17; II 9; III 10; IV 5; V 1). Items covered by at least one theorem (✓/≈/✎ only; 外 and 定 are not counted): 498 / 698; numbered items 188 / 202. By part (items covered / items): I 52/102, II 328/358, III 48/62, IV 20/35, V 50/141. Part II (Chapters X–XVII) has 825 formula lines: ✓ 475 / ≈ 271 / ✎ 28 / 定 42 / not yet 9.
Formula lines **1,175**; notations 731; items 698 (numbered 202). Lines whose relation appears in a theorem statement (✓+≈+✎, proved): 954 (✓ 602 / ≈ 307 / ✎ 45); lines that depend on a named external axiom (外): 15; lines whose Lean counterpart is a definition or a named premise (定): 164; lines in Lean in all (✓+≈+✎+外+定): **1,133 / 1,175**; not yet 42 (by part: I 17; II 9; III 10; IV 5; V 1). Items covered by at least one theorem (✓/≈/✎ only; 外 and 定 are not counted): 498 / 698; numbered items 188 / 202. By part (items covered / items): I 52/102, II 328/358, III 48/62, IV 20/35, V 50/141. Part II (Chapters X–XVII) has 825 formula lines: ✓ 487 / ≈ 256 / ✎ 31 / 定 42 / not yet 9.
Formula lines **1,175**; notations 731; items 698 (numbered 202). Lines whose relation appears in a theorem statement (✓+≈+✎, proved): 954 (✓ 601 / ≈ 311 / ✎ 42); lines that depend on a named external axiom (外): 15; lines whose Lean counterpart is a definition or a named premise (定): 164; lines in Lean in all (✓+≈+✎+外+定): **1,133 / 1,175**; not yet 42 (by part: I 17; II 9; III 10; IV 5; V 1). Items covered by at least one theorem (✓/≈/✎ only; 外 and 定 are not counted): 498 / 698; numbered items 188 / 202. By part (items covered / items): I 52/102, II 328/358, III 48/62, IV 20/35, V 50/141. Part II (Chapters X–XVII) has 825 formula lines: ✓ 486 / ≈ 260 / ✎ 28 / 定 42 / not yet 9.
Formula lines **1,175**; notations 731; items 698 (numbered 202). Lines whose relation appears in a theorem statement (✓+≈+✎, proved): 954 (✓ 591 / ≈ 321 / ✎ 42); lines that depend on a named external axiom (外): 15; lines whose Lean counterpart is a definition or a named premise (定): 164; lines in Lean in all (✓+≈+✎+外+定): **1,133 / 1,175**; not yet 42 (by part: I 17; II 9; III 10; IV 5; V 1). Items covered by at least one theorem (✓/≈/✎ only; 外 and 定 are not counted): 498 / 698; numbered items 188 / 202. By part (items covered / items): I 52/102, II 328/358, III 48/62, IV 20/35, V 50/141. Part II (Chapters X–XVII) has 825 formula lines: ✓ 476 / ≈ 270 / ✎ 28 / 定 42 / not yet 9.
Formula lines **1,175**; notations 731; items 698 (numbered 202). Lines whose relation appears in a theorem statement (✓+≈+✎, proved): 954 (✓ 593 / ≈ 319 / ✎ 42); lines that depend on a named external axiom (外): 15; lines whose Lean counterpart is a definition or a named premise (定): 164; lines in Lean in all (✓+≈+✎+外+定): **1,133 / 1,175**; not yet 42 (by part: I 17; II 9; III 10; IV 5; V 1). Items covered by at least one theorem (✓/≈/✎ only; 外 and 定 are not counted): 498 / 698; numbered items 188 / 202. By part (items covered / items): I 52/102, II 328/358, III 48/62, IV 20/35, V 50/141. Part II (Chapters X–XVII) has 825 formula lines: ✓ 478 / ≈ 268 / ✎ 28 / 定 42 / not yet 9.

The per-chapter figures below are the counts of the ledger rows (`chNN.md`, formula rows by Lean status) and agree with each chapter's own 集計 table; `summary.csv` is recomputed from the same rows for every chapter by `tools/atlas/gen_summary.py` (all columns but the title and 'numbered'; 外 and 定 are its last two columns), and its 'numbered' column is not uniform across parts (some chapters count numbered lines, some numbered items) — the table below is the one to cite. The Totals paragraph and the table (the **all** row included) are written by `tools/atlas/gen_readme_totals.py` from the same ledger rows, never typed; gate [9] runs it with `--check`. "In Lean" counts ✓+≈+✎+外+定, as the atlas index does; the first three alone are the lines proved.

## Per chapter
| Part | Ch. | Title | Formula lines | Items | Items covered | Numbered (covered/total) | ✓ / ≈ / ✎ / 外 / 定 / not yet (lines) | In Lean (✓+≈+✎+外+定) | Notations |
|---|---|---|---|---|---|---|---|---|---|
| I | 1 | The Meaning of Probability | 1 | 1 | 0 | 0/0 | 0 / 0 / 0 / 0 / 1 / 0 | 1 | 0 |
| I | 2 | Probability in Relation to the Theory of Knowledge | 0 | 0 | 0 | 0/0 | 0 / 0 / 0 / 0 / 0 / 0 | 0 | 0 |
| I | 3 | The Measurement of Probabilities | 8 | 8 | 4 | 1/2 | 0 / 3 / 1 / 0 / 4 / 0 | 8 | 19 |
| I | 4 | The Principle of Indifference | 31 | 31 | 16 | 3/3 | 15 / 1 / 0 / 0 / 9 / 6 | 25 | 95 |
| I | 5 | Other Methods of Determining Probabilities | 16 | 16 | 6 | 3/3 | 3 / 3 / 0 / 0 / 10 / 0 | 16 | 22 |
| I | 6 | The Weight of Arguments | 32 | 32 | 19 | 3/5 | 16 / 3 / 0 / 0 / 2 / 11 | 21 | 26 |
| I | 7 | Historical Retrospect | 0 | 0 | 0 | 0/0 | 0 / 0 / 0 / 0 / 0 / 0 | 0 | 5 |
| I | 8 | The Frequency Theory of Probability | 14 | 14 | 7 | 0/0 | 3 / 4 / 0 / 1 / 6 / 0 | 14 | 14 |
| I | 9 | The Constructive Theory of Part I Summarised | 0 | 0 | 0 | 0/0 | 0 / 0 / 0 / 0 / 0 / 0 | 0 | 1 |
| II | 10 | Introductory | 29 | 26 | 22 | 5/9 | 21 / 4 / 0 / 0 / 4 / 0 | 29 | 13 |
| II | 11 | The Theory of Groups | 30 | 30 | 29 | 0/0 | 25 / 4 / 0 / 0 / 1 / 0 | 30 | 2 |
| II | 12 | The Definitions and Axioms of Inference and Probability | 56 | 30 | 23 | 16/21 | 39 / 10 / 0 / 0 / 5 / 2 | 54 | 16 |
| II | 13 | The Fundamental Theorems of Necessary Inference | 169 | 36 | 36 | 34/34 | 91 / 78 / 0 / 0 / 0 / 0 | 169 | 0 |
| II | 12 | The Definitions and Axioms of Inference and Probability | 56 | 30 | 23 | 16/21 | 40 / 9 / 0 / 0 / 5 / 2 | 54 | 16 |
| II | 13 | The Fundamental Theorems of Necessary Inference | 169 | 36 | 36 | 34/34 | 90 / 79 / 0 / 0 / 0 / 0 | 169 | 0 |
| II | 14 | The Fundamental Theorems of Probable Inference | 188 | 70 | 66 | 55/55 | 125 / 50 / 6 / 0 / 6 / 1 | 187 | 37 |
| II | 15 | Numerical Measurement and Approximation of Probabilities | 62 | 23 | 23 | 10/10 | 49 / 8 / 5 / 0 / 0 / 0 | 62 | 6 |
| II | 16 | Observations on the Theorems of Chapter XIV | 89 | 89 | 76 | 0/0 | 59 / 16 / 1 / 0 / 7 / 6 | 83 | 41 |
| II | 17 | Some Problems in Inverse Probability, including Averages | 202 | 54 | 53 | 49/49 | 92 / 72 / 19 / 0 / 19 / 0 | 202 | 20 |
| III | 18 | Introduction | 0 | 0 | 0 | 0/0 | 0 / 0 / 0 / 0 / 0 / 0 | 0 | 1 |
| III | 19 | The Nature of Argument by Analogy | 16 | 16 | 8 | 0/0 | 3 / 3 / 2 / 0 / 4 / 4 | 12 | 49 |
| III | 20 | The Value of Multiplication of Instances, or Pure Induction | 30 | 30 | 24 | 0/0 | 15 / 7 / 2 / 0 / 0 / 6 | 24 | 10 |
| III | 21 | The Nature of Inductive Argument Continued | 3 | 3 | 3 | 0/0 | 1 / 2 / 0 / 0 / 0 / 0 | 3 | 4 |
| III | 22 | The Justification of These Methods | 3 | 3 | 3 | 0/0 | 3 / 0 / 0 / 0 / 0 / 0 | 3 | 25 |
| III | 23 | Some Historical Notes on Induction | 0 | 0 | 0 | 0/0 | 0 / 0 / 0 / 0 / 0 / 0 | 0 | 0 |
| IV | 24 | The Meanings of Objective Chance, and of Randomness | 0 | 0 | 0 | 0/0 | 0 / 0 / 0 / 0 / 0 / 0 | 0 | 18 |
| IV | 25 | Some Problems arising out of the Discussion of Chance | 4 | 4 | 1 | 0/0 | 1 / 0 / 0 / 0 / 0 / 3 | 1 | 6 |
| IV | 26 | The Application of Probability to Conduct | 31 | 31 | 19 | 0/0 | 6 / 11 / 2 / 0 / 10 / 2 | 29 | 11 |
| V | 27 | The Nature of Statistical Inference | 0 | 0 | 0 | 0/0 | 0 / 0 / 0 / 0 / 0 / 0 | 0 | 0 |
| V | 28 | The Law of Great Numbers | 0 | 0 | 0 | 0/0 | 0 / 0 / 0 / 0 / 0 / 0 | 0 | 0 |
| V | 29 | The Use of A Priori Probabilities for the Prediction of Statistical Frequency | 83 | 83 | 33 | 0/2 | 26 / 5 / 2 / 10 / 39 / 1 | 82 | 106 |
| V | 30 | The Mathematical Use of Statistical Frequencies | 12 | 12 | 4 | 0/0 | 0 / 1 / 3 / 1 / 7 / 0 | 12 | 52 |
| V | 31 | The Inversion of Bernoulli's Theorem | 2 | 2 | 1 | 0/0 | 0 / 0 / 1 / 0 / 1 / 0 | 2 | 44 |
| V | 32 | The Inductive Use of Statistical Frequencies | 26 | 26 | 10 | 0/0 | 5 / 5 / 0 / 0 / 16 / 0 | 26 | 7 |
| V | 33 | Outline of a Constructive Theory | 18 | 18 | 2 | 0/0 | 1 / 0 / 1 / 3 / 13 / 0 | 18 | 79 |
| III | N3 | Notes on Part III | 20 | 10 | 10 | 9/9 | 20 / 0 / 0 / 0 / 0 / 0 | 20 | 2 |
| **all** | | | **1,175** | **698** | **498** | **188/202** | **602 / 307 / 45 / 15 / 164 / 42** | **1,133** | **731** |
| **all** | | | **1,175** | **698** | **498** | **188/202** | **601 / 311 / 42 / 15 / 164 / 42** | **1,133** | **731** |
| **all** | | | **1,175** | **698** | **498** | **188/202** | **591 / 321 / 42 / 15 / 164 / 42** | **1,133** | **731** |
| **all** | | | **1,175** | **698** | **498** | **188/202** | **593 / 319 / 42 / 15 / 164 / 42** | **1,133** | **731** |

## ℝ 依存 A〜E の本数 (第II部)

`tools/real_dependence.py` が `phases/keynes_part_ii_*.lean` の theorem・lemma・example 1,258 本を分類した値 (洗い出しのみ、判定ではない)。複数に当たるときは C > D > E > A′ > B > A (A′ = 順序付き環、比較可能性は不要)。台帳 ch12–ch17 の各行の「ℝ 依存」列は、その行の Lean 欄が指す定理・公理の class_trans (呼び先と公理の使用まで辿った最強値) で、定義のみ・境界の記録・数えない行・未対応は「—」。定義と内訳は `real_dependence.md`・`real_dependence.csv`。

表の数字は `python3 -I tools/real_dependence.py --write-ledger --write-readme` の出力を写したもの (手で直さない)。

| 単位 | A 順序のみ | A′ 順序付き環 | B 加法・乗法 | C 線形順序 | D 体の構造 | E 数値 | — | 計 |
|---|---|---|---|---|---|---|---|---|
| 定理・例 (第II部 38 ファイル、class: 字面のみ) | 385 | 14 | 125 | 495 | 128 | 111 | — | 1,258 |
| 定理・例 (同、class_trans: 呼び先・公理まで) | 170 | 15 | 130 | 705 | 146 | 92 | — | 1,258 |
| 台帳の行 (ch12–ch17、class_trans) | 49 | 5 | 91 | 464 | 117 | 23 | 158 | 907 |

✎ 行は反例 (数値模型) の E を含むため強めに出る。
