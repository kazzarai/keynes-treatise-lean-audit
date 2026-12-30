/-
# others/tp15x17/derive_from_listed_items_10l.lean — 第 15 章 (51) と第 17 章 (57.4) を、挙げた項目の言明だけを前提にして導く (B96)

**比較用。台帳 docs/全数台帳 に対応する行は無く、判定数にも数えない。** Keynes の式の検証そのものでは
なく、報告者が足した定理である。

## 問い
phase10l は (51) (folio 162、台帳 ch15-031・032; `KeynesI.th_15_51_i`) と (57.4) (folio 191、台帳
ch17-071 の修正形; `KeynesI.th_17_r071`) を、公理 (`def_IX_i`・`def_X_left_i`・`def_X_right_i`・
`ax_range_lo_i`・`ax_range_hi_i`・`ax_iii_taut`・`cons_true`・`cons_of_pos`) から証明している。ここでは
目標の型をそのままにして、**項目の言明を定理の仮定に置き**、仮定・Lean の論理・実数の算術・定義の展開・
記号の宣言 (`IProp`・`iand`・`ior`・`inot`・`iiff`・`itrue`・`PrI`・`Cons`) だけで導けるかを調べる。
phase10l の法則の公理と、それに依る補題・定理は証明に使わない (末尾の run_cmd が、置いた定理の依存公理
から Lean の標準の 3 つと記号の宣言を除いた残りが空であることを検査する)。

## 仮定の置き方
- phase10l に宣言がある項目は、型を写さずに `type_of% @名前` で取る (定義 X = `def_X_left_i`・
  `def_X_right_i`、(1) = `th_13_1_i`、(57.1) = `th_17_r061`、(57.3) = `th_17_r066`、(57) (ii.) =
  `th_17_r053`、定義 IX = `def_IX_i`、定義 VI の逆向き = `cons_of_pos`、補題 `term57_4_i`)。
- phase10l に無い項目は、言明の文字を写して `abbrev` に置く (§ 1。写した元のファイルと行は各 docstring)。
  写しの型の構造のハッシュ値は末尾の run_cmd が定数と突き合わせる。同じ定数を、付属の
  statement_check_10j_listed.lean・statement_check_10k_listed.lean が phase10j・phase10k の定理の型に
  ついて突き合わせる (phase10j・10k・10l は同じ名前の公理を宣言するので同時に import できない。
  ハッシュ値でつなぐやり方は、構文上の一致そのものの検査ではない)。

## 結果 (定理の名前は式番号と前提の項目)
### (51)
- 頁が導出で挙げる番号 (定義 X・(2)・(3)・(24.2)) だけから (51) の言明の全体が出る
  (`th_15_51_of_X_2_3_24_2`)。司令塔の読みの候補 (それに (32) を足した組) からも出るが、(32) は証明項に
  現れない (`th_15_51_of_X_2_3_24_2_32`)。
- ただし頁の段の順どおりではない。頁の「i.e.」の段 (ch15-037) は ȳ/h = 1 − y/h、つまり (1) を使う形で、
  (1) は頁の引用にも候補の組にも無い。(1) を仮定に足せば段の順どおりに閉じる
  (`th_15_51_page_of_X_2_3_24_2_1`; 行ごとの定理 `row033`〜`row037_of_1`)。(1) を足さない導出は、
  (1) の代わりに不等式 y/h + ȳ/h ⩽ 1 (h は整合) を定義 X・(2)・(3)・(24.2) から出す
  (`sum_neg_le_one`)。その証明は、(24.2) に a := a, b := a を入れて a/h の半分以下の値をもつ命題を
  作ることを繰り返し、和 a/h + ā/h が a によらないこと (`sum_neg_const`) と合わせて、どの k についても
  和が 1 + 1/2ᵏ 以下であることから結論する。頁にこの議論は無い。(1) の等式そのものは、頁が挙げる
  番号からは出ない (`Model.not_1_of_X_2_3_24_2_32`)。
- (24.2) を (24.1) に替えた組からは出ない (`Model.not_51_of_X_2_3_24_1_32`)。
- 一つずつ外した版: (32) は外せる。定義 X の左の形・右の形・(2)・(3)・(24.2) は、どれを外しても
  出ない (モデル `Model.not_51_without_Xleft`・`not_51_without_Xright`・`not_51_without_2`・
  `not_51_without_3`・`not_51_of_X_2_3_24_1_32`)。
- (1) を足した場合には少ない組でも出る: 定義 X の右の形・(2)・(24.2)・(1)
  (`th_15_51_of_Xright_2_24_2_1`)、定義 IX・定義 X の左の形・(2)・(3)・(1)
  (`th_15_51_of_IX_Xleft_2_3_1`; phase10e の行の定理と同じ道)。

### (57.4) (目標は修正形 `th_17_r071` の型のまま)
- (57.3) だけからは、等式の半分 e/h ⩾ 1 − Π(1 − cᵣ) と、第 2 行の代数の等式までが出る
  (`th_17_57_4_ge_of_57_3`)。等式 e/h = 1 − Π(1 − cᵣ) は出ない (`Model.not_57_4_of_57_3_9_1_VI`)。
- 頁の道 (「Then mᵣ = 1 ; so that」): (57.1)・(9)・(1)・定義 VI の逆向きから出る
  (`th_17_57_4_of_57_1_9_1_VI`)。このとき (57.3) は証明項に現れない
  (`th_17_57_4_of_57_3_57_1_9_1_VI`)。
- phase10l の証明の道: (57) (ii.) と補題 `term57_4_i` の言明から出る (`th_17_57_4_of_57_ii_term`)。
- 仮定なしで出るのは第 2 行の代数の等式だけ (`th_17_57_4_alg`; phase10l の `telescope57` は法則の公理に
  依らない)。

## 示していないこと
- (51): (1) を足さずに、頁の段の順だけで (`sum_neg_le_one` の議論なしに) 閉じる導出があるかどうか。
- (57.4): (9)・(1)・定義 VI の逆向きのそれぞれを外した組から出るかどうか。印刷の形 (対独立だけ)。
- モデルは「残りの仮定を満たして式を満たさない構造がある」ことの証明で、記号の組 `KeynesI_model.Ops` の
  上で述べる。同じ文を KeynesI の記号に当てはめたものが仮定・目標の型と一致することは § 7 の定理
  (`Model.*_keynes`) で示す。

## 実行方法
  bash tools/check_all.sh others/tp15x17/derive_from_listed_items_10l.lean
-/

import phases.keynes_part_ii_phase10l

open Finset

namespace TP15x17.Listed

open KeynesI

/-! ## § 1 phase10l に宣言が無い項目の言明の写し -/

/-- **(2)** (folio 139、台帳 ch13-021) a/h < 1 or a/h = 1。
写した元: phases/keynes_part_ii_phase10j.lean 226 行 `th_13_r021` の型。 -/
abbrev St_2 : Prop := ∀ (a h : IProp), PrI a h < 1 ∨ PrI a h = 1

/-- **(3)** (folio 139、台帳 ch13-022) a/h > 0 or a/h = 0。
写した元: phases/keynes_part_ii_phase10j.lean 230 行 `th_13_r022` の型。 -/
abbrev St_3 : Prop := ∀ (a h : IProp), PrI a h > 0 ∨ PrI a h = 0

/-- **(9)** (folio 140、台帳 ch13-056・057) If a/h = 1, a/bh = 1 if bh is not inconsistent。
写した元: phases/keynes_part_ii_phase10j.lean 296 行 `th_13_r057` の型。 -/
abbrev St_9 : Prop := ∀ (a b h : IProp), Cons h → PrI a h = 1 → Cons (iand b h) →
    PrI a (iand b h) = 1

/-- **(24.1)** (folio 144、台帳 ch14-009・010) If ab/h = 0, (a + b)/h = a/h + b/h。
写した元: phases/keynes_part_ii_phase10k.lean 643 行 `th_14_r010` の型。 -/
abbrev St_24_1 : Prop := ∀ (a b h : IProp), Cons h → PrI (iand a b) h = 0 →
    PrI (ior a b) h = PrI a h + PrI b h

/-- **(24.2)** (folio 144、台帳 ch14-011) ab/h + āb/h = b/h。
写した元: phases/keynes_part_ii_phase10k.lean 648 行 `th_14_r011` の型。 -/
abbrev St_24_2 : Prop := ∀ (a b h : IProp), Cons h →
    PrI (iand a b) h + PrI (iand (inot a) b) h = PrI b h

/-- **(32)** (folio 147、台帳 ch14-080・081) If a/hh₁ > a/h, h₁/ah > h₁/h。
写した元: phases/keynes_part_ii_phase10k.lean 824 行 `th_14_r081` の型。 -/
abbrev St_32 : Prop := ∀ (a h₁ h : IProp), Cons (iand h₁ h) →
    PrI a (iand h₁ h) > PrI a h → PrI h₁ (iand a h) > PrI h₁ h

/-! ## § 2 (51) (folio 162): 補題 (仮定だけから) -/

/-- (3) から 0 ⩽ a/h。 -/
theorem nonneg_of_3 (h3 : St_3) (a h : IProp) : 0 ≤ PrI a h := by
  rcases h3 a h with hp | hp
  · exact le_of_lt hp
  · exact le_of_eq hp.symm

/-- (2) から a/h ⩽ 1。 -/
theorem le_one_of_2 (h2 : St_2) (a h : IProp) : PrI a h ≤ 1 := by
  rcases h2 a h with hp | hp
  · exact le_of_lt hp
  · exact le_of_eq hp

/-- 定義 X の二つの形から、結論の側の連言の交換 pq/h = qp/h。 -/
theorem comm_of_X (hXl : type_of% @def_X_left_i) (hXr : type_of% @def_X_right_i)
    (p q h : IProp) : PrI (iand p q) h = PrI (iand q p) h := by
  rw [hXl p q h, hXr q p h]

/-- 定義 X の二つの形と (24.2) から: h が整合なら、和 a/h + ā/h は a によらない。 -/
theorem sum_neg_const (hXl : type_of% @def_X_left_i) (hXr : type_of% @def_X_right_i)
    (h242 : St_24_2) (a b h : IProp) (hc : Cons h) :
    PrI a h + PrI (inot a) h = PrI b h + PrI (inot b) h := by
  have c1 := comm_of_X hXl hXr a b h
  have c2 := comm_of_X hXl hXr (inot a) b h
  have c3 := comm_of_X hXl hXr a (inot b) h
  have c4 := comm_of_X hXl hXr (inot a) (inot b) h
  have e1 := h242 a b h hc
  have e2 := h242 a (inot b) h hc
  have e3 := h242 b a h hc
  have e4 := h242 b (inot a) h hc
  linarith

/-- (2)・(3)・(24.2) から: h が整合なら、どの k についても a/h ⩽ 1/2ᵏ となる命題 a がある
((24.2) に a := a, b := a を入れると aa/h + āa/h = a/h で、二つの項はどちらも 0 以上)。 -/
theorem small_exists (h2 : St_2) (h3 : St_3) (h242 : St_24_2) (a₀ h : IProp) (hc : Cons h)
    (k : ℕ) : ∃ a, PrI a h ≤ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => exact ⟨a₀, by simpa using le_one_of_2 h2 a₀ h⟩
  | succ k ih =>
      obtain ⟨a, ha⟩ := ih
      have e := h242 a a h hc
      have n1 := nonneg_of_3 h3 (iand a a) h
      have n2 := nonneg_of_3 h3 (iand (inot a) a) h
      by_cases hle : PrI (iand a a) h ≤ PrI (iand (inot a) a) h
      · exact ⟨iand a a, by rw [pow_succ]; linarith⟩
      · exact ⟨iand (inot a) a, by rw [pow_succ]; linarith [not_le.mp hle]⟩

/-- **定義 X・(2)・(3)・(24.2) から: h が整合なら a/h + ā/h ⩽ 1。**
(1) a/h + ā/h = 1 の片側。和は a によらず (`sum_neg_const`)、a/h ⩽ 1/2ᵏ となる a では
和 ⩽ 1/2ᵏ + 1 ((2)) なので、和が 1 を超えることはない。頁にこの議論は無い。 -/
theorem sum_neg_le_one (hXl : type_of% @def_X_left_i) (hXr : type_of% @def_X_right_i)
    (h2 : St_2) (h3 : St_3) (h242 : St_24_2) (a h : IProp) (hc : Cons h) :
    PrI a h + PrI (inot a) h ≤ 1 := by
  by_contra hgt
  have hgt' : 0 < PrI a h + PrI (inot a) h - 1 := by linarith [not_le.mp hgt]
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hgt' (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨b, hb⟩ := small_exists h2 h3 h242 a h hc k
  have s := sum_neg_const hXl hXr h242 a b h hc
  have u := le_one_of_2 h2 (inot b) h
  linarith

/-! ## § 3 (51): 言明の全体 -/

/-- **(51) を、頁が導出で挙げる番号 (定義 X・(2)・(3)・(24.2)) だけから。**
目標の型は `KeynesI.th_15_51_i` の型そのまま。下限は (24.2) (a := x, b := y) と定義 X の右の形
x̄y/h = y/x̄h . x̄/h、(2)・(3)、`sum_neg_le_one` から。上限は定義 X の二つの形と (2)・(3) から。 -/
theorem th_15_51_of_X_2_3_24_2 (hXl : type_of% @def_X_left_i) (hXr : type_of% @def_X_right_i)
    (h2 : St_2) (h3 : St_3) (h242 : St_24_2) : type_of% @th_15_51_i := by
  intro x y h hc
  have lo : PrI x h + PrI y h - 1 ≤ PrI (iand x y) h := by
    have e := h242 x y h hc
    have m := hXr (inot x) y h
    have s := sum_neg_le_one hXl hXr h2 h3 h242 x h hc
    have t : PrI y (iand (inot x) h) * PrI (inot x) h ≤ PrI (inot x) h :=
      mul_le_of_le_one_left (nonneg_of_3 h3 (inot x) h) (le_one_of_2 h2 y (iand (inot x) h))
    linarith
  have ux : PrI (iand x y) h ≤ PrI x h := by
    have m := hXr x y h
    have t : PrI y (iand x h) * PrI x h ≤ PrI x h :=
      mul_le_of_le_one_left (nonneg_of_3 h3 x h) (le_one_of_2 h2 y (iand x h))
    linarith
  have uy : PrI (iand x y) h ≤ PrI y h := by
    have m := hXl x y h
    have t : PrI x (iand y h) * PrI y h ≤ PrI y h :=
      mul_le_of_le_one_left (nonneg_of_3 h3 y h) (le_one_of_2 h2 x (iand y h))
    linarith
  exact ⟨⟨lo, ux⟩, ⟨lo, uy⟩⟩

set_option linter.unusedVariables false in
/-- **(51) を、司令塔の読みの候補の組 (定義 X・(2)・(3)・(24.2)・(32)) から。**
(32) (仮定 `h32`) は証明項に現れない (末尾の run_cmd が数える)。 -/
theorem th_15_51_of_X_2_3_24_2_32 (hXl : type_of% @def_X_left_i)
    (hXr : type_of% @def_X_right_i) (h2 : St_2) (h3 : St_3) (h242 : St_24_2) (h32 : St_32) :
    type_of% @th_15_51_i :=
  th_15_51_of_X_2_3_24_2 hXl hXr h2 h3 h242

set_option linter.unusedVariables false in
/-- **(24.2) を (24.1) に替えた組に、(24.2) を足した版。** 定義 X・(2)・(3)・(24.1)・(32) だけからは
出ない (`Model.not_51_of_X_2_3_24_1_32`)。(24.2) を足せば出て、(24.1)・(32) は証明項に現れない。 -/
theorem th_15_51_of_X_2_3_24_1_32_and_24_2 (hXl : type_of% @def_X_left_i)
    (hXr : type_of% @def_X_right_i) (h2 : St_2) (h3 : St_3) (h241 : St_24_1) (h32 : St_32)
    (h242 : St_24_2) : type_of% @th_15_51_i :=
  th_15_51_of_X_2_3_24_2 hXl hXr h2 h3 h242

/-! ## § 4 (51): 頁の段の順 (folio 162、台帳 ch15-033〜037)

行の文は phases/keynes_part_ii_phase10e.lean の行の定理 (498 行 `th_15_51_r033`、505 行
`th_15_51_r034`、514 行 `th_15_51_r035`、519 行 `th_15_51_r036`、530 行 `th_15_51_r037`) の結論と同じ形に
書く。違い: phase10e の 033・034・036 は但し書き `Cons h` を取らない (定義 IX の公理から出すので)。
ここでは 033 を (24.2) の宣言の型から出すので、(24.2) の宣言が取る `Cons h` が 033・034・036 にも付く。 -/

/-- ch15-033: xy/h = x/h − xȳ/h — 頁は「by (24.2)」。(24.2) の宣言 (ab/h + āb/h = b/h) に
a := y, b := x を入れると yx/h + ȳx/h = x/h で、積の文字の順が頁の行と逆になる。二つの積を
入れ替えるのに定義 X の二つの形を使う。 -/
theorem row033 (hXl : type_of% @def_X_left_i) (hXr : type_of% @def_X_right_i) (h242 : St_24_2)
    (x y h : IProp) (hc : Cons h) :
    PrI (iand x y) h = PrI x h - PrI (iand x (inot y)) h := by
  have e := h242 y x h hc
  have c1 := comm_of_X hXl hXr x y h
  have c2 := comm_of_X hXl hXr x (inot y) h
  linarith

/-- ch15-034: = x/h − ȳ/h . x/ȳh — 頁は「by X.」(定義 X の左の形 xȳ/h = x/ȳh . ȳ/h)。
直前の項との等式と、先頭 xy/h との等式。 -/
theorem row034 (hXl : type_of% @def_X_left_i) (hXr : type_of% @def_X_right_i) (h242 : St_24_2)
    (x y h : IProp) (hc : Cons h) :
    PrI x h - PrI (iand x (inot y)) h = PrI x h - PrI (inot y) h * PrI x (iand (inot y) h) ∧
    PrI (iand x y) h = PrI x h - PrI (inot y) h * PrI x (iand (inot y) h) := by
  have e : PrI x h - PrI (iand x (inot y)) h
      = PrI x h - PrI (inot y) h * PrI x (iand (inot y) h) := by
    rw [hXl x (inot y) h, mul_comm]
  exact ⟨e, (row033 hXl hXr h242 x y h hc).trans e⟩

/-- ch15-035: Now x/ȳh lies between 0 and 1 — 頁は「by (2) and (3)」。 -/
theorem row035 (h2 : St_2) (h3 : St_3) (x y h : IProp) :
    0 ≤ PrI x (iand (inot y) h) ∧ PrI x (iand (inot y) h) ≤ 1 :=
  ⟨nonneg_of_3 h3 x (iand (inot y) h), le_one_of_2 h2 x (iand (inot y) h)⟩

/-- ch15-036: ∴ xy/h lies between x/h and x/h − ȳ/h (034・035 と、(3) による 0 ⩽ ȳ/h)。 -/
theorem row036 (hXl : type_of% @def_X_left_i) (hXr : type_of% @def_X_right_i) (h2 : St_2)
    (h3 : St_3) (h242 : St_24_2) (x y h : IProp) (hc : Cons h) :
    PrI x h - PrI (inot y) h ≤ PrI (iand x y) h ∧ PrI (iand x y) h ≤ PrI x h := by
  have e := (row034 hXl hXr h242 x y h hc).2
  obtain ⟨t0, t1⟩ := row035 h2 h3 x y h
  have hy0 := nonneg_of_3 h3 (inot y) h
  have p1 : 0 ≤ PrI (inot y) h * PrI x (iand (inot y) h) := mul_nonneg hy0 t0
  have p2 : PrI (inot y) h * PrI x (iand (inot y) h) ≤ PrI (inot y) h :=
    mul_le_of_le_one_right hy0 t1
  constructor <;> linarith

/-- ch15-037: i.e. between x/h and x/h + y/h − 1 — **(1) を仮定に足した版**。
頁の「i.e.」は x/h − ȳ/h を x/h + y/h − 1 に書き換える段で、ȳ/h = 1 − y/h、つまり (1) (folio 139、
台帳 ch13-001; phase10l 136 行 `th_13_1_i`) を使う。(1) は頁のこの導出の引用に無い。 -/
theorem row037_of_1 (hXl : type_of% @def_X_left_i) (hXr : type_of% @def_X_right_i) (h2 : St_2)
    (h3 : St_3) (h242 : St_24_2) (h1 : type_of% @th_13_1_i) (x y h : IProp) (hc : Cons h) :
    PrI x h + PrI y h - 1 ≤ PrI (iand x y) h ∧ PrI (iand x y) h ≤ PrI x h := by
  have b := row036 hXl hXr h2 h3 h242 x y h hc
  have c := h1 y h hc
  constructor <;> linarith [b.1, b.2]

/-- ch15-037 を **(1) なしで**: 頁が挙げる番号だけからは、等式 ȳ/h = 1 − y/h ではなく不等式
ȳ/h ⩽ 1 − y/h (`sum_neg_le_one`) が出る。「lies between」の結論にはこの向きで足りる。 -/
theorem row037 (hXl : type_of% @def_X_left_i) (hXr : type_of% @def_X_right_i) (h2 : St_2)
    (h3 : St_3) (h242 : St_24_2) (x y h : IProp) (hc : Cons h) :
    PrI x h + PrI y h - 1 ≤ PrI (iand x y) h ∧ PrI (iand x y) h ≤ PrI x h := by
  have b := row036 hXl hXr h2 h3 h242 x y h hc
  have c := sum_neg_le_one hXl hXr h2 h3 h242 y h hc
  constructor <;> linarith [b.1, b.2]

/-- **(51) を頁の段の順に、定義 X・(2)・(3)・(24.2) と (1) から。** 前半 (x/h の側) は 033〜037。
後半 (y/h の側; 頁は導出を書いていない) は x と y を入れ替えた 037 と、連言の交換から。
この導出は `sum_neg_le_one` を使わない。 -/
theorem th_15_51_page_of_X_2_3_24_2_1 (hXl : type_of% @def_X_left_i)
    (hXr : type_of% @def_X_right_i) (h2 : St_2) (h3 : St_3) (h242 : St_24_2)
    (h1 : type_of% @th_13_1_i) : type_of% @th_15_51_i := by
  intro x y h hc
  have a := row037_of_1 hXl hXr h2 h3 h242 h1 x y h hc
  have b := row037_of_1 hXl hXr h2 h3 h242 h1 y x h hc
  have c := comm_of_X hXl hXr x y h
  exact ⟨a, ⟨a.1, by linarith [b.2]⟩⟩

/-- **(51) を頁の段の順に、頁が挙げる番号だけから** (037 を `row037` で)。 -/
theorem th_15_51_page_of_X_2_3_24_2 (hXl : type_of% @def_X_left_i)
    (hXr : type_of% @def_X_right_i) (h2 : St_2) (h3 : St_3) (h242 : St_24_2) :
    type_of% @th_15_51_i := by
  intro x y h hc
  have a := row037 hXl hXr h2 h3 h242 x y h hc
  have b := row037 hXl hXr h2 h3 h242 y x h hc
  have c := comm_of_X hXl hXr x y h
  exact ⟨a, ⟨a.1, by linarith [b.2]⟩⟩

/-! ## § 5 (51): (1) を足した場合の、より少ない組 -/

/-- (1) と (2) から: h が整合なら 0 ⩽ a/h ((3) を使わない)。 -/
theorem nonneg_of_1_2 (h2 : St_2) (h1 : type_of% @th_13_1_i) (a h : IProp) (hc : Cons h) :
    0 ≤ PrI a h := by
  have c := h1 a h hc
  have u := le_one_of_2 h2 (inot a) h
  linarith

/-- **(51) を、定義 X の右の形・(2)・(24.2)・(1) から** (定義 X の左の形と (3) を使わない)。 -/
theorem th_15_51_of_Xright_2_24_2_1 (hXr : type_of% @def_X_right_i) (h2 : St_2)
    (h242 : St_24_2) (h1 : type_of% @th_13_1_i) : type_of% @th_15_51_i := by
  intro x y h hc
  have e := h242 x y h hc
  have lo : PrI x h + PrI y h - 1 ≤ PrI (iand x y) h := by
    have m := hXr (inot x) y h
    have c := h1 x h hc
    have t : PrI y (iand (inot x) h) * PrI (inot x) h ≤ PrI (inot x) h :=
      mul_le_of_le_one_left (nonneg_of_1_2 h2 h1 (inot x) h hc)
        (le_one_of_2 h2 y (iand (inot x) h))
    linarith
  have ux : PrI (iand x y) h ≤ PrI x h := by
    have m := hXr x y h
    have t : PrI y (iand x h) * PrI x h ≤ PrI x h :=
      mul_le_of_le_one_left (nonneg_of_1_2 h2 h1 x h hc) (le_one_of_2 h2 y (iand x h))
    linarith
  have uy : PrI (iand x y) h ≤ PrI y h := by
    have n := nonneg_of_1_2 h2 h1 (iand (inot x) y) h hc
    linarith
  exact ⟨⟨lo, ux⟩, ⟨lo, uy⟩⟩

/-- **(51) を、定義 IX・定義 X の左の形・(2)・(3)・(1) から** ((24.2) と定義 X の右の形を使わない)。
定義 IX の宣言 (pq̄/h + pq/h = p/h) は頁の第 1 行 xy/h = x/h − xȳ/h と文字の順が同じなので、積の
入れ替えが要らない。phase10e の行の定理 (`def_IX_i`・`def_X_left_i`・範囲・`th_13_1_i`) と同じ道。 -/
theorem th_15_51_of_IX_Xleft_2_3_1 (hIX : type_of% @def_IX_i) (hXl : type_of% @def_X_left_i)
    (h2 : St_2) (h3 : St_3) (h1 : type_of% @th_13_1_i) : type_of% @th_15_51_i := by
  intro x y h hc
  have lo : PrI x h + PrI y h - 1 ≤ PrI (iand x y) h := by
    have e := hIX x y h
    have m := hXl x (inot y) h
    have c := h1 y h hc
    have t : PrI x (iand (inot y) h) * PrI (inot y) h ≤ PrI (inot y) h :=
      mul_le_of_le_one_left (nonneg_of_3 h3 (inot y) h) (le_one_of_2 h2 x (iand (inot y) h))
    linarith
  have ux : PrI (iand x y) h ≤ PrI x h := by
    have e := hIX x y h
    have n := nonneg_of_3 h3 (iand x (inot y)) h
    linarith
  have uy : PrI (iand x y) h ≤ PrI y h := by
    have m := hXl x y h
    have t : PrI x (iand y h) * PrI y h ≤ PrI y h :=
      mul_le_of_le_one_left (nonneg_of_3 h3 y h) (le_one_of_2 h2 x (iand y h))
    linarith
  exact ⟨⟨lo, ux⟩, ⟨lo, uy⟩⟩

/-! ## § 6 (57.4) (folio 191、台帳 ch17-068〜071; 目標は修正形 `th_17_r071` の型) -/

/-- **仮定なしで出る部分**: 第 2 行の代数の等式 (th_17_r071 の結論の第 1 成分)。phase10l の
`telescope57` は法則の公理に依らない (末尾の run_cmd が検査)。 -/
theorem th_17_57_4_alg (c : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ r ∈ Icc 1 n, c r - ∑ r ∈ Icc 2 n, c r * (1 - ∏ s ∈ Ico 1 r, (1 - c s))
      = 1 - ∏ r ∈ Icc 1 n, (1 - c r) :=
  telescope57 c n hn

/-- **(57.3) だけから出る所まで**: `th_17_r071` と同じ前提のもとで、第 2 行の代数の等式と、
e/h ⩾ 1 − (1 − c₁)(1 − c₂) … (1 − cₙ)。(57.3) の言明は不等式なので、pᵣ = 1 を入れて出るのは
等式の片側だけである (等式が出ないことは `Model.not_57_4_of_57_3_9_1_VI`)。 -/
theorem th_17_57_4_ge_of_57_3 (h573 : type_of% @th_17_r066)
    (a : ℕ → IProp) (c p : ℕ → ℝ) (e h : IProp) (hc : Cons h)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r)
    (n : ℕ) (hn : 1 ≤ n) (hexh : PrI (iand e (nb a n)) h = 0)
    (hmut : ∀ r ∈ Icc 2 n, PrI (nb a (r - 1)) (iand (a r) h) = ∏ s ∈ Ico 1 r, (1 - c s))
    (h068 : ∀ r ∈ Icc 1 n, p r = 1) :
    (∑ r ∈ Icc 1 n, c r - ∑ r ∈ Icc 2 n, c r * (1 - ∏ s ∈ Ico 1 r, (1 - c s))
        = 1 - ∏ r ∈ Icc 1 n, (1 - c r))
      ∧ PrI e h ≥ 1 - ∏ r ∈ Icc 1 n, (1 - c r) := by
  have alg := telescope57 c n hn
  have g := h573 a c p e h hc hcr hpr n hn hexh hmut
  have e1 : ∑ r ∈ Icc 1 n, c r * p r = ∑ r ∈ Icc 1 n, c r :=
    sum_congr rfl (fun r hr => by rw [h068 r hr, mul_one])
  rw [e1, alg] at g
  exact ⟨alg, g⟩

/-- **(57.4) を、(57.1)・(9)・(1)・定義 VI の逆向きから** (頁の道「Then mᵣ = 1 ; so that」)。
- (57.1) (`th_17_r061` の型; 修正形、相互独立 hmut) に mᵣ := e/‾(ā₁…ā_{r−1})aᵣh を入れる。
- mᵣ = 1 (ch17-069) は (9) に a := e、h := aᵣh、b := ‾(ā₁…ā_{r−1}) を入れたもの。(9) の但し書き
  「bh is not inconsistent」と前提 aᵣh の整合は、定義 VI の逆向き (`cons_of_pos` の型) を 2 回使って
  aᵣ/h ≠ 0、‾(ā₁…ā_{r−1})/aᵣh ≠ 0 から出す。後者が 0 でないことは (1) (前提 aᵣh) と hmut から。
- cᵣ[1 − Π(1 − c_s)] = 0 の項は mᵣ の値によらず 0。 -/
theorem th_17_57_4_of_57_1_9_1_VI (h571 : type_of% @th_17_r061) (h9 : St_9)
    (h1 : type_of% @th_13_1_i) (hVI : type_of% @cons_of_pos) : type_of% @th_17_r071 := by
  intro a c p e h hc hcr hpr n hn hexh hmut h068
  have alg := telescope57 c n hn
  refine ⟨alg, ?_⟩
  have l := h571 a c p (fun r => PrI e (iand (inot (nb a (r - 1))) (iand (a r) h))) e h hc hcr
    hpr n hn hexh hmut (fun _ => rfl)
  beta_reduce at l
  have e1 : ∑ r ∈ Icc 1 n, c r * p r = ∑ r ∈ Icc 1 n, c r :=
    sum_congr rfl (fun r hr => by rw [h068 r hr, mul_one])
  have e2 : ∑ r ∈ Icc 2 n, c r * (1 - ∏ s ∈ Ico 1 r, (1 - c s))
        * PrI e (iand (inot (nb a (r - 1))) (iand (a r) h))
      = ∑ r ∈ Icc 2 n, c r * (1 - ∏ s ∈ Ico 1 r, (1 - c s)) := by
    refine sum_congr rfl (fun r hr => ?_)
    have hr1 : r ∈ Icc 1 n := by simp only [mem_Icc] at hr ⊢; omega
    by_cases h0 : c r * (1 - ∏ s ∈ Ico 1 r, (1 - c s)) = 0
    · rw [h0, zero_mul]
    · have hc0 : c r ≠ 0 := left_ne_zero_of_mul h0
      have hP : 1 - ∏ s ∈ Ico 1 r, (1 - c s) ≠ 0 := right_ne_zero_of_mul h0
      have hca : Cons (iand (a r) h) := hVI (a r) h (by rw [hcr r]; exact hc0) hc
      have hN : PrI (inot (nb a (r - 1))) (iand (a r) h) ≠ 0 := by
        have c1 := h1 (nb a (r - 1)) (iand (a r) h) hca
        rw [hmut r hr] at c1
        intro hz
        apply hP
        linarith
      have hcN : Cons (iand (inot (nb a (r - 1))) (iand (a r) h)) := hVI _ _ hN hca
      have hp1 : PrI e (iand (a r) h) = 1 := by rw [hpr r, h068 r hr1]
      rw [h9 e (inot (nb a (r - 1))) (iand (a r) h) hca hp1 hcN, mul_one]
  rw [l, e1, e2, alg]

set_option linter.unusedVariables false in
/-- **(57.3) に (57.1)・(9)・(1)・定義 VI の逆向きを足した版。** (57.3) (仮定 `h573`) は証明項に
現れない (末尾の run_cmd が数える)。 -/
theorem th_17_57_4_of_57_3_57_1_9_1_VI (h573 : type_of% @th_17_r066)
    (h571 : type_of% @th_17_r061) (h9 : St_9) (h1 : type_of% @th_13_1_i)
    (hVI : type_of% @cons_of_pos) : type_of% @th_17_r071 :=
  th_17_57_4_of_57_1_9_1_VI h571 h9 h1 hVI

/-- **(57.4) を、(57) (ii.) と補題 `term57_4_i` の言明から** (phase10l の `line57_4` の道)。
`term57_4_i` は台帳の行の定理ではない補題 (phase10l 607 行): e/aᵣh = 1 なら
e N̄ aᵣ/h = cᵣ . (1 − N/aᵣh)。その依存公理は末尾の `#print axioms` (`def_IX_i`・`def_X_left_i`・
`def_X_right_i`・`ax_iii_taut`・`cons_of_pos`)。 -/
theorem th_17_57_4_of_57_ii_term (h57ii : type_of% @th_17_r053)
    (hterm : type_of% @term57_4_i) : type_of% @th_17_r071 := by
  intro a c p e h hc hcr hpr n hn hexh hmut h068
  have alg := telescope57 c n hn
  refine ⟨alg, ?_⟩
  have l := h57ii a c p e h hc hcr hpr n hn hexh
  have e1 : ∑ r ∈ Icc 1 n, c r * p r = ∑ r ∈ Icc 1 n, c r :=
    sum_congr rfl (fun r hr => by rw [h068 r hr, mul_one])
  have e2 : ∑ r ∈ Icc 2 n, PrI (iand (iand e (inot (nb a (r - 1)))) (a r)) h
      = ∑ r ∈ Icc 2 n, c r * (1 - ∏ s ∈ Ico 1 r, (1 - c s)) := by
    refine sum_congr rfl (fun r hr => ?_)
    have hr1 : r ∈ Icc 1 n := by simp only [mem_Icc] at hr ⊢; omega
    have hp1 : PrI e (iand (a r) h) = 1 := by rw [hpr r, h068 r hr1]
    rw [hterm (nb a (r - 1)) (a r) e h (c r) hc (hcr r) hp1, hmut r hr]
  rw [l, e1, e2, alg]

/-! ## § 8 写した言明は偽でない (こちらは phase10l の公理を使ってよい; 依存公理の検査の外)

(2)・(3)・(24.1)・(24.2) は phase10l の公理から証明できる。(9)・(32) は、phase10j・phase10k では公理
`cons_of_pos_src` (定義 VI の印刷の向き: ah が整合なら a/h ≠ 0) を使って証明されている。phase10l は
この公理を写していないので、その文を仮定 `hsrc` に取った形で証明する。 -/

theorem st_2_holds : St_2 := fun a h => (ax_range_hi_i a h).lt_or_eq

theorem st_3_holds : St_3 := fun a h => by
  rcases (ax_range_lo_i a h).lt_or_eq with hp | hp
  · left; exact hp
  · right; exact hp.symm

theorem st_24_2_holds : St_24_2 := by
  intro a b h hc
  have e := def_IX_i b a h
  rw [conj_comm_i b (inot a) h hc, conj_comm_i b a h hc] at e
  linarith

theorem st_24_1_holds : St_24_1 := by
  intro a b h hc hexcl
  have s := def_IX_i (ior a b) a h
  have t1 : PrI (iand (ior a b) a) h = PrI a h :=
    subst_taut (Form.conj (Form.disj (.var 0) (.var 1)) (.var 0)) (.var 0)
      (fun n => match n with | 0 => a | _ => b) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])
  have t2 : PrI (iand (ior a b) (inot a)) h = PrI (iand b (inot a)) h :=
    subst_taut (Form.conj (Form.disj (.var 0) (.var 1)) (Form.neg (.var 0)))
      (Form.conj (.var 1) (Form.neg (.var 0)))
      (fun n => match n with | 0 => a | _ => b) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])
  have s2 := def_IX_i b a h
  have cm := conj_comm_i b a h hc
  linarith

/-- (9) は、phase10l の公理と `cons_of_pos_src` の文 (仮定 `hsrc`) から出る。 -/
theorem st_9_of_VI_src (hsrc : ∀ a h : IProp, Cons (iand a h) → PrI a h ≠ 0) : St_9 := by
  intro a b h hc h1 hcb
  have c1 := th_13_1_i a h hc
  have hle := conj_le_left_i (inot a) b h
  have hlo := ax_range_lo_i (iand (inot a) b) h
  have x := def_X_left_i (inot a) b h
  have hz : PrI (inot a) (iand b h) * PrI b h = 0 := by linarith
  have c2 := th_13_1_i a (iand b h) hcb
  rcases mul_eq_zero.mp hz with h0 | h0
  · linarith
  · exact absurd h0 (hsrc b h hcb)

/-- (32) は、phase10l の公理と `cons_of_pos_src` の文 (仮定 `hsrc`) から出る (phase10k の証明と同じ道)。 -/
theorem st_32_of_VI_src (hsrc : ∀ a h : IProp, Cons (iand a h) → PrI a h ≠ 0) : St_32 := by
  intro a h₁ h hc1 hfav
  have hh1 : 0 < PrI h₁ h := lt_of_le_of_ne (ax_range_lo_i h₁ h) (Ne.symm (hsrc h₁ h hc1))
  have el := def_X_left_i a h₁ h
  have er := def_X_right_i a h₁ h
  have hpos : 0 < PrI a h := by
    rcases lt_or_eq_of_le (ax_range_lo_i a h) with hp | hz
    · exact hp
    · exfalso
      rw [← hz, mul_zero] at er
      rw [er] at el
      have hz' : PrI a (iand h₁ h) = 0 := by
        rcases mul_eq_zero.mp el.symm with h0 | h0
        · exact h0
        · exact absurd h0 (ne_of_gt hh1)
      rw [hz', ← hz] at hfav
      exact lt_irrefl _ hfav
  have key : PrI a h * PrI h₁ h < PrI h₁ (iand a h) * PrI a h := by
    rw [← er, el]
    exact mul_lt_mul_of_pos_right hfav hh1
  have key' : PrI a h * PrI h₁ h < PrI a h * PrI h₁ (iand a h) := by
    rw [mul_comm (PrI a h) (PrI h₁ (iand a h))]
    exact key
  exact lt_of_mul_lt_mul_left key' hpos.le

end TP15x17.Listed

/-! ## § 7 残りの仮定を満たして式を満たさない構造 (モデル)

記号の組は phase10l 第 III 部の `KeynesI_model.Ops` (結合子・確率関係・整合性述語の組; 公理は
含まない) を使う。仮定・目標と同じ文を `Ops` の上に書き (`OXl` ほか)、KeynesI の記号を束ねた
`keynesOps` に当てはめると仮定・目標の型になることを `*_keynes` で示す。 -/

namespace TP15x17.Listed.Model

abbrev Ops := KeynesI_model.Ops

/-- KeynesI の記号の宣言を束ねた組。 -/
noncomputable abbrev keynesOps : Ops :=
  { IProp := KeynesI.IProp, iand := KeynesI.iand, ior := KeynesI.ior, inot := KeynesI.inot,
    iiff := KeynesI.iiff, itrue := KeynesI.itrue, PrI := KeynesI.PrI, Cons := KeynesI.Cons }

/-! ### 言明の、記号の組の上への写し -/

/-- 定義 X の左の形 (`KeynesI.def_X_left_i` の文)。 -/
def OXl (S : Ops) : Prop :=
  ∀ p q h : S.IProp, S.PrI (S.iand p q) h = S.PrI p (S.iand q h) * S.PrI q h
/-- 定義 X の右の形 (`KeynesI.def_X_right_i` の文)。 -/
def OXr (S : Ops) : Prop :=
  ∀ p q h : S.IProp, S.PrI (S.iand p q) h = S.PrI q (S.iand p h) * S.PrI p h
/-- (1) (`KeynesI.th_13_1_i` の文)。 -/
def O1 (S : Ops) : Prop :=
  ∀ a h : S.IProp, S.Cons h → S.PrI a h + S.PrI (S.inot a) h = 1
/-- (2) (`St_2`)。 -/
def O2 (S : Ops) : Prop := ∀ a h : S.IProp, S.PrI a h < 1 ∨ S.PrI a h = 1
/-- (3) (`St_3`)。 -/
def O3 (S : Ops) : Prop := ∀ a h : S.IProp, S.PrI a h > 0 ∨ S.PrI a h = 0
/-- (9) (`St_9`)。 -/
def O9 (S : Ops) : Prop := ∀ a b h : S.IProp, S.Cons h → S.PrI a h = 1 → S.Cons (S.iand b h) →
    S.PrI a (S.iand b h) = 1
/-- 定義 VI の逆向き (`KeynesI.cons_of_pos` の文)。 -/
def OVI (S : Ops) : Prop := ∀ a h : S.IProp, S.PrI a h ≠ 0 → S.Cons h → S.Cons (S.iand a h)
/-- (24.1) (`St_24_1`)。 -/
def O241 (S : Ops) : Prop := ∀ a b h : S.IProp, S.Cons h → S.PrI (S.iand a b) h = 0 →
    S.PrI (S.ior a b) h = S.PrI a h + S.PrI b h
/-- (24.2) (`St_24_2`)。 -/
def O242 (S : Ops) : Prop := ∀ a b h : S.IProp, S.Cons h →
    S.PrI (S.iand a b) h + S.PrI (S.iand (S.inot a) b) h = S.PrI b h
/-- (32) (`St_32`)。 -/
def O32 (S : Ops) : Prop := ∀ a h₁ h : S.IProp, S.Cons (S.iand h₁ h) →
    S.PrI a (S.iand h₁ h) > S.PrI a h → S.PrI h₁ (S.iand a h) > S.PrI h₁ h
/-- (51) (`KeynesI.th_15_51_i` の文)。 -/
def O51 (S : Ops) : Prop := ∀ x y h : S.IProp, S.Cons h →
    (S.PrI x h + S.PrI y h - 1 ≤ S.PrI (S.iand x y) h ∧ S.PrI (S.iand x y) h ≤ S.PrI x h) ∧
    (S.PrI x h + S.PrI y h - 1 ≤ S.PrI (S.iand x y) h ∧ S.PrI (S.iand x y) h ≤ S.PrI y h)

/-- ā₁ā₂ … ā_k (`KeynesI.nb` と同じ形)。 -/
def onb (S : Ops) (a : ℕ → S.IProp) : ℕ → S.IProp
  | 0 => S.itrue
  | 1 => S.inot (a 1)
  | (k + 2) => S.iand (onb S a (k + 1)) (S.inot (a (k + 2)))

/-- (57.3) の修正形 (`KeynesI.th_17_r066` の文)。 -/
def O57_3 (S : Ops) : Prop :=
  ∀ (a : ℕ → S.IProp) (c p : ℕ → ℝ) (e h : S.IProp), S.Cons h →
    (∀ r, S.PrI (a r) h = c r) → (∀ r, S.PrI e (S.iand (a r) h) = p r) →
    ∀ n : ℕ, 1 ≤ n → S.PrI (S.iand e (onb S a n)) h = 0 →
    (∀ r ∈ Icc 2 n, S.PrI (onb S a (r - 1)) (S.iand (a r) h) = ∏ s ∈ Ico 1 r, (1 - c s)) →
    S.PrI e h ≥ ∑ r ∈ Icc 1 n, c r * p r
      - ∑ r ∈ Icc 2 n, c r * (1 - ∏ s ∈ Ico 1 r, (1 - c s))

/-- (57.4) の修正形 (`KeynesI.th_17_r071` の文)。 -/
def O57_4 (S : Ops) : Prop :=
  ∀ (a : ℕ → S.IProp) (c p : ℕ → ℝ) (e h : S.IProp), S.Cons h →
    (∀ r, S.PrI (a r) h = c r) → (∀ r, S.PrI e (S.iand (a r) h) = p r) →
    ∀ n : ℕ, 1 ≤ n → S.PrI (S.iand e (onb S a n)) h = 0 →
    (∀ r ∈ Icc 2 n, S.PrI (onb S a (r - 1)) (S.iand (a r) h) = ∏ s ∈ Ico 1 r, (1 - c s)) →
    (∀ r ∈ Icc 1 n, p r = 1) →
    (∑ r ∈ Icc 1 n, c r - ∑ r ∈ Icc 2 n, c r * (1 - ∏ s ∈ Ico 1 r, (1 - c s))
        = 1 - ∏ r ∈ Icc 1 n, (1 - c r))
      ∧ S.PrI e h = 1 - ∏ r ∈ Icc 1 n, (1 - c r)

/-! ### KeynesI の記号に当てはめると、仮定・目標の型になる -/

theorem oXl_keynes : OXl keynesOps ↔ type_of% @KeynesI.def_X_left_i := Iff.rfl
theorem oXr_keynes : OXr keynesOps ↔ type_of% @KeynesI.def_X_right_i := Iff.rfl
theorem o1_keynes : O1 keynesOps ↔ type_of% @KeynesI.th_13_1_i := Iff.rfl
theorem o2_keynes : O2 keynesOps ↔ St_2 := Iff.rfl
theorem o3_keynes : O3 keynesOps ↔ St_3 := Iff.rfl
theorem o9_keynes : O9 keynesOps ↔ St_9 := Iff.rfl
theorem oVI_keynes : OVI keynesOps ↔ type_of% @KeynesI.cons_of_pos := Iff.rfl
theorem o241_keynes : O241 keynesOps ↔ St_24_1 := Iff.rfl
theorem o242_keynes : O242 keynesOps ↔ St_24_2 := Iff.rfl
theorem o32_keynes : O32 keynesOps ↔ St_32 := Iff.rfl
theorem o51_keynes : O51 keynesOps ↔ type_of% @KeynesI.th_15_51_i := Iff.rfl

theorem onb_keynes (a : ℕ → KeynesI.IProp) : ∀ k, onb keynesOps a k = KeynesI.nb a k
  | 0 => rfl
  | 1 => rfl
  | (k + 2) => by
      show KeynesI.iand (onb keynesOps a (k + 1)) (KeynesI.inot (a (k + 2)))
        = KeynesI.iand (KeynesI.nb a (k + 1)) (KeynesI.inot (a (k + 2)))
      rw [onb_keynes a (k + 1)]

theorem o57_3_keynes : O57_3 keynesOps ↔ type_of% @KeynesI.th_17_r066 := by
  constructor
  · intro H a c p e h hc hcr hpr n hn hexh hmut
    exact H a c p e h hc hcr hpr n hn (by rw [onb_keynes]; exact hexh)
      (fun r hr => by rw [onb_keynes]; exact hmut r hr)
  · intro H a c p e h hc hcr hpr n hn hexh hmut
    exact H a c p e h hc hcr hpr n hn (by rw [← onb_keynes]; exact hexh)
      (fun r hr => by rw [← onb_keynes]; exact hmut r hr)

theorem o57_4_keynes : O57_4 keynesOps ↔ type_of% @KeynesI.th_17_r071 := by
  constructor
  · intro H a c p e h hc hcr hpr n hn hexh hmut h068
    exact H a c p e h hc hcr hpr n hn (by rw [onb_keynes]; exact hexh)
      (fun r hr => by rw [onb_keynes]; exact hmut r hr) h068
  · intro H a c p e h hc hcr hpr n hn hexh hmut h068
    exact H a c p e h hc hcr hpr n hn (by rw [← onb_keynes]; exact hexh)
      (fun r hr => by rw [← onb_keynes]; exact hmut r hr) h068

/-! ### モデル 1: 整合な前提 ★ の上だけ値を c 倍にした構造 ((2) か (3) を外した組)

命題は 3 つ: `f` (偽)、`t` (真)、`s` (★; 結論としては真と同じに扱い、前提としては別)。前提 `t` の上の
値は 0 か 1、前提 `f` の上の値は 0、前提 ★ の上の値は 0 か c。整合なのは ★ だけ。定義 X の二つの形・
(24.2)・(32) は c によらず成り立つ。c = 2 では (2) が、c = −1 では (3) が成り立たない。 -/

inductive T3 : Type
  | f | t | s
  deriving DecidableEq

def T3.std : T3 → Bool
  | .f => false
  | _ => true

noncomputable def scaled (c : ℝ) : Ops where
  IProp := T3
  iand a b := if a.std && b.std then T3.t else T3.f
  ior a b := if a.std || b.std then T3.t else T3.f
  inot a := if a.std then T3.f else T3.t
  iiff a b := if a.std == b.std then T3.t else T3.f
  itrue := T3.t
  PrI a h := match h with
    | T3.s => if a.std then c else 0
    | T3.t => if a.std then 1 else 0
    | T3.f => 0
  Cons h := h = T3.s

theorem scaled_PrI (c : ℝ) (a h : T3) : (scaled c).PrI a h = (match h with
    | T3.s => if a.std then c else 0
    | T3.t => if a.std then 1 else 0
    | T3.f => 0) := rfl

theorem scaled_iand (c : ℝ) (a b : T3) :
    (scaled c).iand a b = if a.std && b.std then T3.t else T3.f := rfl

theorem scaled_Xl (c : ℝ) : OXl (scaled c) := by
  intro (p : T3) (q : T3) (h : T3)
  cases p <;> cases q <;> cases h <;> simp [scaled, T3.std]

theorem scaled_Xr (c : ℝ) : OXr (scaled c) := by
  intro (p : T3) (q : T3) (h : T3)
  cases p <;> cases q <;> cases h <;> simp [scaled, T3.std]

theorem scaled_242 (c : ℝ) : O242 (scaled c) := by
  intro (a : T3) (b : T3) (h : T3) (hc : h = T3.s)
  subst hc
  cases a <;> cases b <;> simp [scaled, T3.std]

theorem scaled_32 (c : ℝ) : O32 (scaled c) := by
  intro (a : T3) (h₁ : T3) (h : T3) hc
  exfalso
  revert hc
  cases h₁ <;> cases h <;> simp [scaled, T3.std]

theorem scaled_two_3 : O3 (scaled 2) := by
  intro (a : T3) (h : T3)
  cases a <;> cases h <;> simp [scaled, T3.std]

theorem scaled_neg_2 : O2 (scaled (-1)) := by
  intro (a : T3) (h : T3)
  cases a <;> cases h <;> norm_num [scaled_PrI, T3.std]

theorem scaled_two_not_51 : ¬ O51 (scaled 2) := by
  intro H
  have k := (H T3.t T3.t T3.s rfl).1.1
  norm_num [scaled_PrI, scaled_iand, T3.std] at k

theorem scaled_neg_not_51 : ¬ O51 (scaled (-1)) := by
  intro H
  have k := (H T3.t T3.f T3.s rfl).1.2
  norm_num [scaled_PrI, scaled_iand, T3.std] at k

/-- **(2) を外した組からは (51) が出ない**: 定義 X の二つの形・(3)・(24.2)・(32) を満たし、(51) を
満たさない構造がある (★ の上で値を 2 倍にした構造; x = y = 真 で x/h + y/h − 1 = 3 > 2 = xy/h)。 -/
theorem not_51_without_2 :
    ∃ S : Ops, OXl S ∧ OXr S ∧ O3 S ∧ O242 S ∧ O32 S ∧ ¬ O51 S :=
  ⟨scaled 2, scaled_Xl 2, scaled_Xr 2, scaled_two_3, scaled_242 2, scaled_32 2,
    scaled_two_not_51⟩

/-- **(3) を外した組からは (51) が出ない**: 定義 X の二つの形・(2)・(24.2)・(32) を満たし、(51) を
満たさない構造がある (★ の上で値を −1 倍にした構造; x = 真、y = 偽 で xy/h = 0 > −1 = x/h)。 -/
theorem not_51_without_3 :
    ∃ S : Ops, OXl S ∧ OXr S ∧ O2 S ∧ O242 S ∧ O32 S ∧ ¬ O51 S :=
  ⟨scaled (-1), scaled_Xl (-1), scaled_Xr (-1), scaled_neg_2, scaled_242 (-1), scaled_32 (-1),
    scaled_neg_not_51⟩

theorem scaled_zero_2 : O2 (scaled 0) := by
  intro (a : T3) (h : T3)
  cases a <;> cases h <;> norm_num [scaled_PrI, T3.std]

theorem scaled_zero_3 : O3 (scaled 0) := by
  intro (a : T3) (h : T3)
  cases a <;> cases h <;> norm_num [scaled_PrI, T3.std]

theorem scaled_zero_not_1 : ¬ O1 (scaled 0) := by
  intro H
  have k := H T3.t T3.s rfl
  norm_num [scaled_PrI, T3.std] at k

/-- **頁が挙げる番号 (定義 X・(2)・(3)・(24.2)) と (32) からは、(1) の等式 a/h + ā/h = 1 は出ない**:
それらを満たし、(1) を満たさない構造がある (★ の上の値がすべて 0 の構造)。出るのは不等式
a/h + ā/h ⩽ 1 (`sum_neg_le_one`) まで。 -/
theorem not_1_of_X_2_3_24_2_32 :
    ∃ S : Ops, OXl S ∧ OXr S ∧ O2 S ∧ O3 S ∧ O242 S ∧ O32 S ∧ ¬ O1 S :=
  ⟨scaled 0, scaled_Xl 0, scaled_Xr 0, scaled_zero_2, scaled_zero_3, scaled_242 0, scaled_32 0,
    scaled_zero_not_1⟩

/-! ### モデル 2: (24.2) を外した組、(24.2) を (24.1) に替えた組

命題は {0, 1, 2} の部分集合のうち 0 を含むもの 4 つ (`(u, v)` は「1 を含むか」「2 を含むか」)。連言は
共通部分。前提が全体 `(true, true)` でないときの値は個数の比 |a ∩ h| / |h|、前提が全体のときの値は
|a| / 2 (全体では 1)。整合なのは全体だけ。定義 X の二つの形・(2)・(3)・(24.1)・(32) を満たす
((24.1) は前件 ab/h = 0 が起こらないので成り立つ) が、x = {0, 1}、y = {0, 2}、h = 全体 で
x/h + y/h − 1 = 1 > 1/2 = xy/h。 -/

noncomputable def capped : Ops where
  IProp := Bool × Bool
  iand a b := (a.1 && b.1, a.2 && b.2)
  ior a _ := a
  inot a := a
  iiff a _ := a
  itrue := (true, true)
  PrI a h :=
    if h = (true, true) then (if a = (false, false) then 1 / 2 else 1)
    else (1 + (if a.1 && h.1 then 1 else 0) + (if a.2 && h.2 then 1 else 0))
      / (1 + (if h.1 then 1 else 0) + (if h.2 then 1 else 0))
  Cons h := h = (true, true)

theorem capped_PrI (a h : Bool × Bool) : capped.PrI a h =
    if h = (true, true) then (if a = (false, false) then 1 / 2 else 1)
    else (1 + (if a.1 && h.1 then 1 else 0) + (if a.2 && h.2 then 1 else 0))
      / (1 + (if h.1 then 1 else 0) + (if h.2 then 1 else 0)) := rfl

theorem capped_iand (a b : Bool × Bool) : capped.iand a b = (a.1 && b.1, a.2 && b.2) := rfl

theorem capped_Xl : OXl capped := by
  rintro ⟨p1, p2⟩ ⟨q1, q2⟩ ⟨h1, h2⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> cases h1 <;> cases h2 <;>
    norm_num [capped_PrI, capped_iand]

theorem capped_Xr : OXr capped := by
  rintro ⟨p1, p2⟩ ⟨q1, q2⟩ ⟨h1, h2⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> cases h1 <;> cases h2 <;>
    norm_num [capped_PrI, capped_iand]

theorem capped_2 : O2 capped := by
  rintro ⟨a1, a2⟩ ⟨h1, h2⟩
  cases a1 <;> cases a2 <;> cases h1 <;> cases h2 <;> norm_num [capped_PrI, capped_iand]

theorem capped_3 : O3 capped := by
  rintro ⟨a1, a2⟩ ⟨h1, h2⟩
  cases a1 <;> cases a2 <;> cases h1 <;> cases h2 <;> norm_num [capped_PrI, capped_iand]

theorem capped_241 : O241 capped := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h (hc : h = (true, true)) h0
  subst hc
  exfalso
  revert h0
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> norm_num [capped_PrI, capped_iand]

theorem capped_32 : O32 capped := by
  rintro a ⟨u1, u2⟩ ⟨v1, v2⟩ hc hfav
  have hh : ((u1, u2) : Bool × Bool) = (true, true) ∧ ((v1, v2) : Bool × Bool) = (true, true) := by
    revert hc
    cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> simp [capped]
  obtain ⟨hu, hv⟩ := hh
  rw [hu, hv] at hfav
  exact absurd hfav (lt_irrefl _)

theorem capped_not_51 : ¬ O51 capped := by
  intro H
  have k := (H (true, false) (false, true) (true, true) rfl).1.1
  norm_num [capped_PrI, capped_iand] at k

/-- **(24.2) を (24.1) に替えた組からは (51) が出ない** (したがって、(24.2) を外した組からも出ない):
定義 X の二つの形・(2)・(3)・(24.1)・(32) を満たし、(51) を満たさない構造がある。 -/
theorem not_51_of_X_2_3_24_1_32 :
    ∃ S : Ops, OXl S ∧ OXr S ∧ O2 S ∧ O3 S ∧ O241 S ∧ O32 S ∧ ¬ O51 S :=
  ⟨capped, capped_Xl, capped_Xr, capped_2, capped_3, capped_241, capped_32, capped_not_51⟩

/-! ### モデル 4・5: 定義 X の片方の形を外した組

台 3 点 (`k0`・`k1`・`k2`)、値は 0 か 1、整合な前提は `k0` だけ。表は探索で見つけたもの
(探索は検査ではない; 下の定理が検査)。
- `onlyXl`: 定義 X の左の形・(2)・(3)・(24.2)・(32) を満たし、右の形と (51) を満たさない
  (x = k0、y = k1 で xy/h = 1 > 0 = x/h)。
- `onlyXr`: 定義 X の右の形・(2)・(3)・(24.2)・(32) を満たし、左の形と (51) を満たさない
  (x = k2、y = k0 で x/h + y/h − 1 = 1 > 0 = xy/h)。 -/

inductive K3 : Type
  | k0 | k1 | k2
  deriving DecidableEq

noncomputable def onlyXl : Ops where
  IProp := K3
  iand a b := match a with
    | K3.k0 => b
    | _ => K3.k2
  ior a _ := a
  inot a := match a with
    | K3.k0 => K3.k1
    | _ => K3.k0
  iiff a _ := a
  itrue := K3.k0
  PrI a h := match a, h with
    | K3.k0, K3.k2 => 1
    | K3.k1, K3.k0 => 1
    | _, _ => 0
  Cons h := h = K3.k0

theorem onlyXl_PrI (a h : K3) : onlyXl.PrI a h = (match a, h with
    | K3.k0, K3.k2 => 1
    | K3.k1, K3.k0 => 1
    | _, _ => 0) := rfl

theorem onlyXl_iand (a b : K3) : onlyXl.iand a b = (match a with
    | K3.k0 => b
    | _ => K3.k2) := rfl

theorem onlyXl_inot (a : K3) : onlyXl.inot a = (match a with
    | K3.k0 => K3.k1
    | _ => K3.k0) := rfl

theorem onlyXl_Xl : OXl onlyXl := by
  intro (p : K3) (q : K3) (h : K3)
  cases p <;> cases q <;> cases h <;> simp [onlyXl_PrI, onlyXl_iand]

theorem onlyXl_not_Xr : ¬ OXr onlyXl := by
  intro H
  have k := H K3.k0 K3.k1 K3.k0
  simp [onlyXl_PrI, onlyXl_iand] at k

theorem onlyXl_2 : O2 onlyXl := by
  intro (a : K3) (h : K3)
  cases a <;> cases h <;> simp [onlyXl_PrI]

theorem onlyXl_3 : O3 onlyXl := by
  intro (a : K3) (h : K3)
  cases a <;> cases h <;> simp [onlyXl_PrI]

theorem onlyXl_242 : O242 onlyXl := by
  intro (a : K3) (b : K3) (h : K3) (hc : h = K3.k0)
  subst hc
  cases a <;> cases b <;> simp [onlyXl_PrI, onlyXl_iand, onlyXl_inot]

theorem onlyXl_32 : O32 onlyXl := by
  intro (a : K3) (h₁ : K3) (h : K3) (hc : onlyXl.iand h₁ h = K3.k0) hfav
  have hh : h₁ = K3.k0 ∧ h = K3.k0 := by
    revert hc
    cases h₁ <;> cases h <;> simp [onlyXl_iand]
  obtain ⟨hu, hv⟩ := hh
  rw [hu, hv] at hfav
  exact absurd hfav (lt_irrefl _)

theorem onlyXl_not_51 : ¬ O51 onlyXl := by
  intro H
  have k := (H K3.k0 K3.k1 K3.k0 rfl).1.2
  norm_num [onlyXl_PrI, onlyXl_iand] at k

/-- **定義 X の右の形を外した組からは (51) が出ない**: 定義 X の左の形・(2)・(3)・(24.2)・(32) を
満たし、(51) を満たさない構造がある。 -/
theorem not_51_without_Xright :
    ∃ S : Ops, OXl S ∧ O2 S ∧ O3 S ∧ O242 S ∧ O32 S ∧ ¬ O51 S :=
  ⟨onlyXl, onlyXl_Xl, onlyXl_2, onlyXl_3, onlyXl_242, onlyXl_32, onlyXl_not_51⟩

noncomputable def onlyXr : Ops where
  IProp := K3
  iand a b := match a with
    | K3.k0 => b
    | _ => K3.k1
  ior a _ := a
  inot a := match a with
    | K3.k0 => K3.k1
    | _ => K3.k0
  iiff a _ := a
  itrue := K3.k0
  PrI a h := match a, h with
    | K3.k0, K3.k0 => 1
    | K3.k2, K3.k0 => 1
    | _, _ => 0
  Cons h := h = K3.k0

theorem onlyXr_PrI (a h : K3) : onlyXr.PrI a h = (match a, h with
    | K3.k0, K3.k0 => 1
    | K3.k2, K3.k0 => 1
    | _, _ => 0) := rfl

theorem onlyXr_iand (a b : K3) : onlyXr.iand a b = (match a with
    | K3.k0 => b
    | _ => K3.k1) := rfl

theorem onlyXr_inot (a : K3) : onlyXr.inot a = (match a with
    | K3.k0 => K3.k1
    | _ => K3.k0) := rfl

theorem onlyXr_Xr : OXr onlyXr := by
  intro (p : K3) (q : K3) (h : K3)
  cases p <;> cases q <;> cases h <;> simp [onlyXr_PrI, onlyXr_iand]

theorem onlyXr_not_Xl : ¬ OXl onlyXr := by
  intro H
  have k := H K3.k0 K3.k2 K3.k0
  simp [onlyXr_PrI, onlyXr_iand] at k

theorem onlyXr_2 : O2 onlyXr := by
  intro (a : K3) (h : K3)
  cases a <;> cases h <;> simp [onlyXr_PrI]

theorem onlyXr_3 : O3 onlyXr := by
  intro (a : K3) (h : K3)
  cases a <;> cases h <;> simp [onlyXr_PrI]

theorem onlyXr_242 : O242 onlyXr := by
  intro (a : K3) (b : K3) (h : K3) (hc : h = K3.k0)
  subst hc
  cases a <;> cases b <;> simp [onlyXr_PrI, onlyXr_iand, onlyXr_inot]

theorem onlyXr_32 : O32 onlyXr := by
  intro (a : K3) (h₁ : K3) (h : K3) (hc : onlyXr.iand h₁ h = K3.k0) hfav
  have hh : h₁ = K3.k0 ∧ h = K3.k0 := by
    revert hc
    cases h₁ <;> cases h <;> simp [onlyXr_iand]
  obtain ⟨hu, hv⟩ := hh
  rw [hu, hv] at hfav
  exact absurd hfav (lt_irrefl _)

theorem onlyXr_not_51 : ¬ O51 onlyXr := by
  intro H
  have k := (H K3.k2 K3.k0 K3.k0 rfl).1.1
  norm_num [onlyXr_PrI, onlyXr_iand] at k

/-- **定義 X の左の形を外した組からは (51) が出ない**: 定義 X の右の形・(2)・(3)・(24.2)・(32) を
満たし、(51) を満たさない構造がある。 -/
theorem not_51_without_Xleft :
    ∃ S : Ops, OXr S ∧ O2 S ∧ O3 S ∧ O242 S ∧ O32 S ∧ ¬ O51 S :=
  ⟨onlyXr, onlyXr_Xr, onlyXr_2, onlyXr_3, onlyXr_242, onlyXr_32, onlyXr_not_51⟩

/-! ### モデル 3: (57.3)・(9)・(1)・定義 VI の逆向き・(2)・(3) を満たし、(57.4) を満たさない構造

命題は 3 つで、値 0・1/2・1 をもつ。a/h は前提 h によらず a の値。否定は値 v を 1 − v に移す。連言
ab は、a の値が 1 なら値 0 の命題、そうでなければ値 1 の命題。どの前提も整合。この構造では (57.3) の
前提 eā₁…āₙ/h = 0 が成り立つのは e の値が 1 のときだけで、そのとき (57.3) の右辺は
1 − Π(1 − cᵣ) ⩽ 1。一方 n = 1、c₁ = 1/2、p₁ = 1 で e/h = 1 ≠ 1/2 = 1 − (1 − c₁)。 -/

inductive V3 : Type
  | z | m | o
  deriving DecidableEq

noncomputable def V3.val : V3 → ℝ
  | .z => 0
  | .m => 1 / 2
  | .o => 1

theorem V3.val_nonneg (v : V3) : 0 ≤ v.val := by cases v <;> norm_num [V3.val]
theorem V3.val_le_one (v : V3) : v.val ≤ 1 := by cases v <;> norm_num [V3.val]

noncomputable def flat : Ops where
  IProp := V3
  iand a _ := if a = V3.o then V3.z else V3.o
  ior a _ := a
  inot a := match a with
    | V3.z => V3.o
    | V3.m => V3.m
    | V3.o => V3.z
  iiff a _ := a
  itrue := V3.o
  PrI a _ := a.val
  Cons _ := True

theorem flat_PrI (a h : V3) : flat.PrI a h = a.val := rfl

theorem flat_inot (a : V3) : flat.inot a = (match a with
    | V3.z => V3.o
    | V3.m => V3.m
    | V3.o => V3.z) := rfl

theorem flat_57_3 : O57_3 flat := by
  intro a c p (e : V3) h _ hcr hpr n hn hexh _
  have he : e = V3.o := by
    revert hexh
    cases e <;> simp [flat, V3.val]
  subst he
  have hp : ∀ r, p r = 1 := fun r => (hpr r).symm
  have hc1 : ∀ r, 0 ≤ 1 - c r := fun r => by
    have h1 : V3.val (a r) = c r := hcr r
    have h2 := V3.val_le_one (a r)
    linarith
  have e1 : ∑ r ∈ Icc 1 n, c r * p r = ∑ r ∈ Icc 1 n, c r :=
    sum_congr rfl (fun r _ => by rw [hp r, mul_one])
  have hP : 0 ≤ ∏ r ∈ Icc 1 n, (1 - c r) := prod_nonneg (fun r _ => hc1 r)
  have alg := KeynesI.telescope57 c n hn
  show (1 : ℝ) ≥ _
  rw [e1, alg]
  linarith

theorem flat_1 : O1 flat := by
  intro (a : V3) h _
  cases a <;> norm_num [flat_PrI, flat_inot, V3.val]

theorem flat_9 : O9 flat := fun _ _ _ _ h1 _ => h1

theorem flat_VI : OVI flat := fun _ _ _ _ => trivial

theorem flat_2 : O2 flat := by
  intro (a : V3) h
  cases a <;> norm_num [flat_PrI, V3.val]

theorem flat_3 : O3 flat := by
  intro (a : V3) h
  cases a <;> norm_num [flat_PrI, V3.val]

theorem flat_not_57_4 : ¬ O57_4 flat := by
  intro H
  have k := (H (fun _ => V3.m) (fun _ => 1 / 2) (fun _ => 1) V3.o V3.o trivial (fun _ => rfl)
    (fun _ => rfl) 1 le_rfl (by simp [flat, V3.val])
    (by intro r hr; simp only [mem_Icc] at hr; omega) (fun _ _ => rfl)).2
  norm_num [flat_PrI, V3.val] at k

/-- **(57.3) だけからは (57.4) の等式が出ない。(57.3) に (9)・(1)・定義 VI の逆向き・(2)・(3) を
足しても出ない** ((57.1) を外した組): それらを満たし、(57.4) を満たさない構造がある。 -/
theorem not_57_4_of_57_3_9_1_VI :
    ∃ S : Ops, O57_3 S ∧ O9 S ∧ O1 S ∧ OVI S ∧ O2 S ∧ O3 S ∧ ¬ O57_4 S :=
  ⟨flat, flat_57_3, flat_9, flat_1, flat_VI, flat_2, flat_3, flat_not_57_4⟩

end TP15x17.Listed.Model

/-! ## § 9 検査 (外れればコンパイルが落ちる) -/

open Lean in
/-- 定数 n の依存公理から、Lean の標準の 3 つと KeynesI の記号の宣言 8 つを除いた残り。 -/
def TP15x17.Listed.restAxioms (n : Name) : CoreM (List Name) := do
  let axs ← collectAxioms n
  let symbols : List Name := [``KeynesI.IProp, ``KeynesI.iand, ``KeynesI.ior, ``KeynesI.inot,
    ``KeynesI.iiff, ``KeynesI.itrue, ``KeynesI.PrI, ``KeynesI.Cons]
  return axs.toList.filter (fun a =>
    !(a == ``propext || a == ``Classical.choice || a == ``Quot.sound || symbols.contains a))

open Lean in
/-- 定理 n の証明項の先頭 k 個の λ (仮定) について、束縛変数が本体に現れるかどうか。 -/
def TP15x17.Listed.usedHyps (n : Name) (k : Nat) : CoreM (List (Name × Bool)) := do
  let env ← getEnv
  let some ci := env.find? n | throwError "{n} が無い"
  let some v := ci.value? | throwError "{n} に証明項が無い"
  let mut e := v
  let mut names : Array Name := #[]
  for _ in [0:k] do
    match e with
    | .lam nm _ body _ =>
        names := names.push nm
        e := body
    | _ => throwError "{n} の証明項の先頭が {k} 個の λ でない"
  return (List.range k).map (fun j => (names[j]!, e.hasLooseBVar (k - 1 - j)))

open Lean Elab Command in
run_cmd liftCoreM do
  -- (1) 置いた定理と補題の依存公理は、Lean の標準の 3 つと記号の宣言だけ
  for n in [``TP15x17.Listed.nonneg_of_3, ``TP15x17.Listed.le_one_of_2,
      ``TP15x17.Listed.comm_of_X, ``TP15x17.Listed.sum_neg_const,
      ``TP15x17.Listed.small_exists, ``TP15x17.Listed.sum_neg_le_one,
      ``TP15x17.Listed.th_15_51_of_X_2_3_24_2, ``TP15x17.Listed.th_15_51_of_X_2_3_24_2_32,
      ``TP15x17.Listed.th_15_51_of_X_2_3_24_1_32_and_24_2,
      ``TP15x17.Listed.row033, ``TP15x17.Listed.row034, ``TP15x17.Listed.row035,
      ``TP15x17.Listed.row036, ``TP15x17.Listed.row037_of_1, ``TP15x17.Listed.row037,
      ``TP15x17.Listed.th_15_51_page_of_X_2_3_24_2_1,
      ``TP15x17.Listed.th_15_51_page_of_X_2_3_24_2,
      ``TP15x17.Listed.nonneg_of_1_2, ``TP15x17.Listed.th_15_51_of_Xright_2_24_2_1,
      ``TP15x17.Listed.th_15_51_of_IX_Xleft_2_3_1,
      ``TP15x17.Listed.th_17_57_4_alg, ``TP15x17.Listed.th_17_57_4_ge_of_57_3,
      ``TP15x17.Listed.th_17_57_4_of_57_1_9_1_VI,
      ``TP15x17.Listed.th_17_57_4_of_57_3_57_1_9_1_VI,
      ``TP15x17.Listed.th_17_57_4_of_57_ii_term,
      ``KeynesI.telescope57] do
    let rest ← TP15x17.Listed.restAxioms n
    unless rest.isEmpty do
      throwError "{n} が Lean の標準の 3 つと記号の宣言のほかの公理に依存している: {rest}"
  -- (2) モデルの定理は Lean の標準の公理だけに依る (記号の宣言にも依らない)
  for n in [``TP15x17.Listed.Model.not_51_without_2, ``TP15x17.Listed.Model.not_51_without_3,
      ``TP15x17.Listed.Model.not_51_without_Xleft, ``TP15x17.Listed.Model.not_51_without_Xright,
      ``TP15x17.Listed.Model.onlyXl_not_Xr, ``TP15x17.Listed.Model.onlyXr_not_Xl,
      ``TP15x17.Listed.Model.not_1_of_X_2_3_24_2_32,
      ``TP15x17.Listed.Model.not_51_of_X_2_3_24_1_32,
      ``TP15x17.Listed.Model.not_57_4_of_57_3_9_1_VI] do
    let axs ← collectAxioms n
    unless axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound) do
      throwError "{n} が Lean の標準のほかの公理に依存している: {axs}"

open Lean Elab Command in
run_cmd liftCoreM do
  -- (3) 証明項にどの仮定が現れるか (仮定の束縛変数が証明項の本体に現れるかを数える)。
  --     表の真偽と違えばコンパイルが落ちる。
  let table : List (Name × List Bool) := [
    (``TP15x17.Listed.nonneg_of_3, [true]),
    (``TP15x17.Listed.le_one_of_2, [true]),
    (``TP15x17.Listed.comm_of_X, [true, true]),
    (``TP15x17.Listed.sum_neg_const, [true, true, true]),
    (``TP15x17.Listed.small_exists, [true, true, true]),
    (``TP15x17.Listed.sum_neg_le_one, [true, true, true, true, true]),
    -- (51): 定義 X 左・右、(2)、(3)、(24.2)
    (``TP15x17.Listed.th_15_51_of_X_2_3_24_2, [true, true, true, true, true]),
    -- (51): 定義 X 左・右、(2)、(3)、(24.2)、(32) — (32) は現れない
    (``TP15x17.Listed.th_15_51_of_X_2_3_24_2_32, [true, true, true, true, true, false]),
    -- (51): 定義 X 左・右、(2)、(3)、(24.1)、(32)、(24.2) — (24.1)・(32) は現れない
    (``TP15x17.Listed.th_15_51_of_X_2_3_24_1_32_and_24_2,
      [true, true, true, true, false, false, true]),
    (``TP15x17.Listed.row033, [true, true, true]),
    (``TP15x17.Listed.row034, [true, true, true]),
    (``TP15x17.Listed.row035, [true, true]),
    (``TP15x17.Listed.row036, [true, true, true, true, true]),
    (``TP15x17.Listed.row037_of_1, [true, true, true, true, true, true]),
    (``TP15x17.Listed.row037, [true, true, true, true, true]),
    (``TP15x17.Listed.th_15_51_page_of_X_2_3_24_2_1, [true, true, true, true, true, true]),
    (``TP15x17.Listed.th_15_51_page_of_X_2_3_24_2, [true, true, true, true, true]),
    (``TP15x17.Listed.nonneg_of_1_2, [true, true]),
    (``TP15x17.Listed.th_15_51_of_Xright_2_24_2_1, [true, true, true, true]),
    (``TP15x17.Listed.th_15_51_of_IX_Xleft_2_3_1, [true, true, true, true, true]),
    -- (57.4)
    (``TP15x17.Listed.th_17_57_4_ge_of_57_3, [true]),
    (``TP15x17.Listed.th_17_57_4_of_57_1_9_1_VI, [true, true, true, true]),
    -- (57.3)、(57.1)、(9)、(1)、定義 VI の逆向き — (57.3) は現れない
    (``TP15x17.Listed.th_17_57_4_of_57_3_57_1_9_1_VI, [false, true, true, true, true]),
    (``TP15x17.Listed.th_17_57_4_of_57_ii_term, [true, true])]
  for (n, want) in table do
    let got ← TP15x17.Listed.usedHyps n want.length
    logInfo m!"{n}: 証明項に現れる仮定 {got}"
    unless got.map (·.2) == want do
      throwError "{n}: 証明項に現れる仮定が表と違う: {got}"

open Lean Elab Command in
run_cmd liftCoreM do
  -- (4) 写した言明の型の構造のハッシュ値 (付属の statement_check_10j_listed.lean・
  --     statement_check_10k_listed.lean が、写した元の定理の型について同じ定数と突き合わせる)
  let env ← getEnv
  for (n, hsh) in [(``TP15x17.Listed.St_2, (3293845538 : UInt64)),
      (``TP15x17.Listed.St_3, 3148093735), (``TP15x17.Listed.St_9, 185583572),
      (``TP15x17.Listed.St_24_1, 2530197356), (``TP15x17.Listed.St_24_2, 710152737),
      (``TP15x17.Listed.St_32, 2998387705)] do
    let some ci := env.find? n | throwError "{n} が無い"
    let some v := ci.value? | throwError "{n} に値が無い"
    logInfo m!"{n}: 型の構造のハッシュ値 {v.hash}"
    unless v.hash == hsh do
      throwError "{n} のハッシュ値 {v.hash} が定数 {hsh} と違う"

/-! # 監査クエリ (判定数には数えない) -/

-- phase10l の、目標と仮定の元の宣言
#print axioms KeynesI.th_15_51_i
#print axioms KeynesI.th_17_r071
#print axioms KeynesI.th_13_1_i
#print axioms KeynesI.th_17_r053
#print axioms KeynesI.th_17_r061
#print axioms KeynesI.th_17_r066
#print axioms KeynesI.term57_4_i
#print axioms KeynesI.telescope57
-- (51)
#print axioms TP15x17.Listed.sum_neg_le_one
#print axioms TP15x17.Listed.th_15_51_of_X_2_3_24_2
#print axioms TP15x17.Listed.th_15_51_of_X_2_3_24_2_32
#print axioms TP15x17.Listed.th_15_51_of_X_2_3_24_1_32_and_24_2
#print axioms TP15x17.Listed.row033
#print axioms TP15x17.Listed.row034
#print axioms TP15x17.Listed.row035
#print axioms TP15x17.Listed.row036
#print axioms TP15x17.Listed.row037_of_1
#print axioms TP15x17.Listed.row037
#print axioms TP15x17.Listed.th_15_51_page_of_X_2_3_24_2_1
#print axioms TP15x17.Listed.th_15_51_page_of_X_2_3_24_2
#print axioms TP15x17.Listed.th_15_51_of_Xright_2_24_2_1
#print axioms TP15x17.Listed.th_15_51_of_IX_Xleft_2_3_1
-- (57.4)
#print axioms TP15x17.Listed.th_17_57_4_alg
#print axioms TP15x17.Listed.th_17_57_4_ge_of_57_3
#print axioms TP15x17.Listed.th_17_57_4_of_57_1_9_1_VI
#print axioms TP15x17.Listed.th_17_57_4_of_57_3_57_1_9_1_VI
#print axioms TP15x17.Listed.th_17_57_4_of_57_ii_term
-- 写した言明が偽でないこと (phase10l の公理を使う; 依存公理の検査の外)
#print axioms TP15x17.Listed.st_2_holds
#print axioms TP15x17.Listed.st_3_holds
#print axioms TP15x17.Listed.st_24_1_holds
#print axioms TP15x17.Listed.st_24_2_holds
#print axioms TP15x17.Listed.st_9_of_VI_src
#print axioms TP15x17.Listed.st_32_of_VI_src
-- モデル
#print axioms TP15x17.Listed.Model.not_51_without_2
#print axioms TP15x17.Listed.Model.not_51_without_3
#print axioms TP15x17.Listed.Model.not_1_of_X_2_3_24_2_32
#print axioms TP15x17.Listed.Model.not_51_without_Xleft
#print axioms TP15x17.Listed.Model.not_51_without_Xright
#print axioms TP15x17.Listed.Model.not_51_of_X_2_3_24_1_32
#print axioms TP15x17.Listed.Model.not_57_4_of_57_3_9_1_VI
