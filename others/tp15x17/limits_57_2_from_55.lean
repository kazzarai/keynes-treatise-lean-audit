/-
# others/tp15x17/limits_57_2_from_55.lean — 原因が n 個の場合の限界 (57.2) を、第15章 (55) の方法で出す

**比較用。docs/全数台帳 に対応する行は無く、判定数 (check_all の [3]) にも数えない。**
『確率論』の印刷行そのものの検証ではなく、同じ本の二つの箇所 (第15章 (55) の方法と第17章 (57)–(57.6))
を結ぶ比較である (B85)。2 個の場合 ((55) の例に挑戦問題の与件を入れると (56.1) が出る) は B68 の
interval_from_ch15_55.lean にある。本ファイルはその n 個版である。

**Keynes は (57.2) で (55) を引いていない (引くのは (i.) と (ii.))。(57) の (i.)–(iii.) と (1) から
一次式の組を立てること、その組から (57.2) が出ることは、報告者が定理にしたものである。**

## 原文 (1921 年版の頁画像 img_all/folio_163・189・190・191 で照合)
  (A) folio 163 (第15章 (55)): "A general method of solving these problems when we can throw our
      equations into a linear shape so far as all symbols of probability are concerned, is best shown
      in the following example … λ, μ, etc., must all lie between 0 and 1."
  (B) folio 189 (第17章 (57)): "(57) We may now generalise (56) and discuss the case of n causes. If an
      event can only happen as a consequence of one or more of certain causes A₁, A₂, … Aₙ, and if c₁
      is the à priori probability of the cause A₁ and p₁ the probability that, if the cause A₁ be
      known to exist, the event E will occur : required the probability of E. This is Boole's problem
      VI. … The solution is as follows : e/h = eā₁/h + ea₁/h = eā₁/h + e/a₁h . a₁/h = eā₁/h + c₁p₁ (i.)"
  (C) folio 190: "But since the n causes are supposed to be exhaustive eā₁ … āₙ/h = 0,
      ∴ e/h = Σ₁ⁿ cᵣpᵣ − Σ₂ⁿ e‾(ā₁ … ā_{r−1})aᵣ/h (ii.). Let e‾(ā₁ … ā_{r−1})aᵣ/h = nᵣ ; then
      e/h = Σ₁ⁿ cᵣpᵣ − Σ₂ⁿ nᵣ (iii.)."
      **(57) の与件は eā₁ … āₙ/h = 0 (台帳 ch17-052) で、前提は h である。(56) の与件
      e/ā₁ā₂h = 0 (folio 188、台帳 ch17-013) は前提が ā₁ā₂h で、形が違う。** (56) の形からは
      Def. X で (57) の形が出る (exh_57_of_56)。逆向きは、ā₁…āₙ/h ≠ 0 のとき Def. X から出る
      (limits_57_2_addenda.lean の exh_56_of_57_i・exh_56_of_57_s。B86。どちらも phase16a の側に
      置いた定理)。ā₁…āₙ/h = 0 のときは、phase16a の側 (公理 13 本を場に写した構造) で、ā₁…āₙh が
      整合でない (同 premiss_not_cons_of_zero; 定義 VI の印刷の向き `pos_src` を使う。本ファイルが
      import する phase10l は、その向きの公理 cons_of_pos_src を写していないので、phase10l の側では
      この結論は出していない)。ā₁…āₙ/h = 0 のとき、Def. X は e/ā₁…āₙh の値を定めない。
      そのとき (56) の形が成り立たない構造があるかどうかは示していない (limits_57_2_sharp.lean の
      モデルでは約定の 0 で成り立つ)。
  (D) folio 191 (57.2): "From equation (i.) it follows that e/h ⩾ c₁p₁ and e/h ⩽ 1 − c₁(1 − p₁) ; and
      from equation (ii.) that e/h ⩽ Σ₁ⁿ cᵣpᵣ ; ∴ e/h lies between the greatest of {c₁p₁, ⋮, cₙpₙ}
      and the least of {Σ₁ⁿ cᵣpᵣ, 1 − c₁(1 − p₁), ⋮, 1 − cₙ(1 − pₙ)}."
  (E) folio 191 (57.5): "Let c₁, c₂ … cₙ be small quantities so that their squares and products may be
      neglected. Then e/h = Σcᵣpᵣ, i.e. the smaller the probabilities of the causes the more do they
      approach the condition of being mutually exclusive.¹" 脚注 1: "Boole arrives at this result,
      Laws of Thought, p. 345, but I doubt his proof."
  (F) folio 191 (57.6): "The à posteriori probability of a particular cause aᵣ after the event has been
      observed is aᵣ/eh = e/aᵣh . aᵣ/h ÷ e/h = pᵣcᵣ ÷ e/h. (This is Boole's problem IX., p. 357)."

## 設定 (phase10l の th_17_r065 と同じ前提)
  担体は KeynesI (IProp, PrI, Cons; 修復版 = 公理 (i) の但し書き付き)。a : ℕ → IProp、
  aᵣ/h = c r、e/aᵣh = p r、eā₁…āₙ/h = 0 (ā₁…āₙ は phase10l の nb a n)、Cons h、1 ⩽ n。

## 消去する文字と命題の対応 (報告者の対応)
  | 文字 (算術ファイル) | 命題 | Lean | 個数 |
  |---|---|---|---|
  | x r | e āᵣ | PrI (iand e (inot (a r))) h | n |
  | w r | ē āᵣ | PrI (iand (inot e) (inot (a r))) h | n |
  | nn r (Keynes の nᵣ) | e ‾(ā₁…ā_{r−1}) aᵣ | PrI (iand (iand e (inot (nb a (r − 1)))) (a r)) h | n − 1 (r = 2, …, n) |
  n = 2 では x₁ = σ、x₂ = ν、w₁ = τ + υ、w₂ = ρ + υ、n₂ = λ ((55) の七つの文字; B68 の対応。算術の
  水準で limits_57_2_arith.lean の eqs57_two_of_55)。

## 対応表: 依頼の項目と定理
  | 項目 | 定理 | 言明 | 使った行・公理 |
  |---|---|---|---|
  | 1 (i.) | eq_i | e/h = eāᵣ/h + cᵣpᵣ | phase10l decomp57_base (ch17-039 の両端) を aᵣ に |
  | 1 (1) | eq_one | eāᵣ/h + ēāᵣ/h = 1 − cᵣ | (1) th_13_1_i、Def. IX、連言の交換 conj_comm_i |
  | 1 (iii.) | eq_iii | e/h = Σ₁ⁿ cᵣpᵣ − Σ₂ⁿ nᵣ | phase10l th_17_r055 (ch17-055) |
  | 1 組と範囲 | eqs57, range57 | `Eqs57`・`Range57` が成り立つ | 上の三つ、範囲の公理の 0 の側 |
  | 1 消去 | limits_57_2_from_55, letters_57 | (57.2) (th_17_r065 と同じ文)、文字の値 | 算術 elimination57・rows57 |
  | 2 n = 2 | interval_56_1_from_57_2, exh_57_of_56 | (56.1) (th_17_56_1_i と同じ文) | limits_57_2_from_55 に n := 2、Def. X 左形、lim57_2_two_iff |
  | 4 (57.5) | eq_57_5_iff | e/h = Σcᵣpᵣ ⇔ nᵣ = 0 (r = 2, …, n) | (iii.)、範囲 |
  | 4 (57.5) | diff_57_5_range | 0 ⩽ Σcᵣpᵣ − e/h ⩽ Σcᵣpᵣ − c_sp_s | (57.2) |
  | 4 (57.5) | eq_57_5_of_exclusive, not_nb_le_sum | a_s aᵣ/h = 0 (s < r) ならば e/h = Σcᵣpᵣ | 公理 (iii) と (12)、Def. IX |
  | 4 (57.5) | sum_least_of_small | Σcᵣ ⩽ 1 ならば和が上限のうち最小 | 範囲、算術 |
  | 4 (57.6) | post_57_6_limits | cᵣpᵣ ÷ Σc_sp_s ⩽ aᵣ/eh、cᵣpᵣ ÷ (1 − c_s(1 − p_s)) ⩽ aᵣ/eh、aᵣ/eh ⩽ cᵣpᵣ ÷ c_sp_s | th_17_r074、(57.2) |
  | 4 (57.6) | post_57_6_at_57_5 | e/h = Σc_sp_s ならば aᵣ/eh = pᵣcᵣ ÷ Σc_sp_s | th_17_r074 |
  | 前提の束 | Model.premises57_satisfiable, Model.premises57_exclusive_satisfiable | 公理群 13 本と前提の束を満たす 4 世界モデル | phase10l の finOps 4・finSys |

## (57.5)・(57.6) の位置 (項目 4)
  (57.5) の値 Σcᵣpᵣ は、(57.2) の上限のうち (ii.) から出るもの (ch17-064) である。等式
  e/h = Σcᵣpᵣ が成り立つのは消去する文字 nᵣ がすべて 0 のとき、かつそのときに限る (eq_57_5_iff)。
  a_s aᵣ/h = 0 (s < r) ならばそうなる (eq_57_5_of_exclusive; Keynes の「the condition of being
  mutually exclusive」)。Σcᵣ ⩽ 1 ならば和は 1 − cᵣ(1 − pᵣ) のどれよりも大きくなく、上限のうち最小の
  ものになる (sum_least_of_small)。与件だけからは等式は出ない: 限界のなかのどの値も起こる
  (limits_57_2_sharp.lean の realized57_iff・eq_57_5_not_forced)。台帳 ch17-072 の修正形 (phase10d
  th_17_57_l072: 相互独立のもとで 0 ⩽ Σcᵣpᵣ − e/h ⩽ Σ₂ⁿ cᵣ Σ_{s<r} c_s) は独立を仮定した評価で、
  本ファイルの diff_57_5_range は独立を仮定しない評価である。
  (57.6) は等式 (台帳 ch17-073・074 は ✓) で、e/h の限界 (57.2) を aᵣ/eh の限界に移す
  (post_57_6_limits)。(57.5) の等式が成り立つとき、aᵣ/eh は下限 cᵣpᵣ ÷ Σc_sp_s に等しい
  (post_57_6_at_57_5)。2 個の場合の同じ形は others/tp14x17/inverse_probability.lean の
  inverse_limits_i (COLLATION_INDEX_1921 の F-B77.2) に既にある。

## import と文の照合
  (57) の行の定理 (decomp57_base、th_17_r055、th_17_r065、th_17_r074) は phase10l にあり、(56.1) の
  th_17_56_1_i は phase16a にある。両ファイルは同時に import できない。本ファイルは phase10l を
  import する。limits_57_2_from_55 の型が th_17_r065 の型と構文上一致することは末尾の run_cmd が
  直接確かめる。interval_56_1_from_57_2 の文が th_17_56_1_i の文と同じであることは、付属ファイル
  statement_check_16a_from57_2.lean (phase16a を import) が、同じ文を phase16a の上で書いて型の
  構文上の一致を確かめ、型のハッシュ値を同じ定数 3584983811 と両側で突き合わせる (B77 のやり方。
  ハッシュ値でつなぐのは構文上の一致そのものの検査ではない)。phase16a の側では、同じ特殊化を構造の
  上で直接示してある (limits_57_2_sharp.lean の stmt56_1_from_57_2)。

## 依存公理と必要性の記録
  limits_57_2_from_55 の依存公理: KeynesI の担体の定数と def_IX_i、def_X_left_i、def_X_right_i、
  ax_range_lo_i、ax_iii_taut、cons_of_pos、Lean 標準 (propext, Classical.choice, Quot.sound)。
  **ax_range_hi_i は出ない** (phase10l の th_17_r065 には出る): (55) の方法の道では、上限
  1 − cᵣ(1 − pᵣ) を ēāᵣ/h ⩾ 0 から出すので、範囲の 1 の側が要らない (run_cmd が検査)。
  必要性 (RED の記録; phase10l・算術ファイル・本ファイルをつないだ写しを lake env lean で検査、
  写しは残していない):
  - `axiom def_X_left_i` を除いた写し: phase10l の側 13 か所と本ファイルの exh_57_of_56 で
    「Unknown identifier `def_X_left_i`」。本ファイルの定理で #print axioms に sorryAx が出るのは
    14 本 (eq_i, eq_one, eq_iii, eqs57, limits_57_2_from_55, letters_57, exh_57_of_56,
    interval_56_1_from_57_2, eq_57_5_iff, diff_57_5_range, not_nb_le_sum, eq_57_5_of_exclusive,
    post_57_6_limits, post_57_6_at_57_5)。残るのは range57 と sum_least_of_small。
  - `axiom ax_range_lo_i` を除いた写し: 本ファイルの range57・eq_57_5_iff・eq_57_5_of_exclusive・
    sum_least_of_small・post_57_6_limits で「Unknown identifier `ax_range_lo_i`」。sorryAx が出るのは
    9 本 (range57, limits_57_2_from_55, interval_56_1_from_57_2, eq_57_5_iff, diff_57_5_range,
    not_nb_le_sum, eq_57_5_of_exclusive, sum_least_of_small, post_57_6_limits)。残るのは eq_i,
    eq_one, eq_iii, eqs57, letters_57, exh_57_of_56, post_57_6_at_57_5 (等式だけの定理) とモデル。
  これは「この証明が落ちる」ことの記録である。Def. X を外した 11 本から (56.1) が導けないことの
  証明は phase16a の model_56_1_fails にある。
  (B86 の追記) 同じ構造で (57) の形の与件のもとで (57.2) が偽になること (e/h = 1/2 > Σcᵣpᵣ = 8/21)
  は limits_57_2_addenda.lean の lim57_2_needs_def_X。範囲の 0 の側については、phase16a の側
  (公理 13 本を場に写した構造) で、外して (57.2) が偽になる構造は無い: 13 本から範囲の 0 の側を
  除いた 12 本から、整合な前提の上の 0 ⩽ x/h が補完律と範囲の 1 の側から出て (同 range_lo_of_cons)、
  その 12 本を満たすどの構造でも (57.2) が成り立つ (同 lim57_2_of_data_noLo; 構造の上の定理)。
  本ファイルが import する phase10l の公理は 13 本のうちの 8 本 (def_XI_i・def_VIII_i・
  def_VIII_i_src・cons_of_pos_src・cons_iff_taut を写していない) で、phase10l の側では同じことを
  定理にしていない。上の「`axiom ax_range_lo_i` を除いた写し」は、本ファイルの証明が落ちる記録に
  とどまる。

## 実行方法
  bash tools/check_all.sh others/tp15x17/limits_57_2_arith.lean \
    others/tp15x17/limits_57_2_from_55.lean others/tp15x17/statement_check_16a_from57_2.lean
-/

import phases.keynes_part_ii_phase10l
import others.tp15x17.limits_57_2_arith

namespace TP15x17.Lim57.From55

open KeynesI TP15x17.Lim57 Finset

/-! ## § 1 一次式の組が (57) の行と公理から出る (項目 1) -/

/-- **(i.) を aᵣ について**: e/h = eāᵣ/h + cᵣpᵣ。印刷の (i.) (ch17-039) は r = 1 の場合で、(57.2) の
限界の「⋮」は各 r について同じ式を使う。phase10l の decomp57_base ((i.) の両端) を aᵣ に当てる。 -/
theorem eq_i (a : ℕ → IProp) (c p : ℕ → ℝ) (e h : IProp)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r) (r : ℕ) :
    PrI e h = PrI (iand e (inot (a r))) h + c r * p r :=
  decomp57_base (a r) e h (c r) (p r) (hcr r) (hpr r)

/-- **(1) を e で分ける**: eāᵣ/h + ēāᵣ/h = 1 − cᵣ。(1) aᵣ/h + āᵣ/h = 1 (th_13_1_i)、Def. IX
(p := āᵣ, q := e)、連言の交換 (conj_comm_i)。 -/
theorem eq_one (a : ℕ → IProp) (c : ℕ → ℝ) (e h : IProp) (hc : Cons h)
    (hcr : ∀ r, PrI (a r) h = c r) (r : ℕ) :
    PrI (iand e (inot (a r))) h + PrI (iand (inot e) (inot (a r))) h = 1 - c r := by
  have one := th_13_1_i (a r) h hc
  have s := def_IX_i (inot (a r)) e h
  have k1 := conj_comm_i (inot (a r)) e h hc
  have k2 := conj_comm_i (inot (a r)) (inot e) h hc
  rw [hcr r] at one
  linarith

/-- **(iii.)**: e/h = Σ₁ⁿ cᵣpᵣ − Σ₂ⁿ nᵣ、nᵣ = e‾(ā₁…ā_{r−1})aᵣ/h。phase10l の th_17_r055
(ch17-055) に nᵣ の約束を入れる。 -/
theorem eq_iii (a : ℕ → IProp) (c p : ℕ → ℝ) (e h : IProp) (hc : Cons h)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r)
    (n : ℕ) (hn : 1 ≤ n) (hexh : PrI (iand e (nb a n)) h = 0) :
    PrI e h = ∑ r ∈ Icc 1 n, c r * p r
      - ∑ r ∈ Icc 2 n, PrI (iand (iand e (inot (nb a (r - 1)))) (a r)) h :=
  th_17_r055 a c p (fun r => PrI (iand (iand e (inot (nb a (r - 1)))) (a r)) h) e h hc hcr hpr
    (fun _ => rfl) n hn hexh

/-- **一次式の組**: 消去する文字を x r := eāᵣ/h、w r := ēāᵣ/h、nn r := nᵣ と置くと、`Eqs57` が
成り立つ。 -/
theorem eqs57 (a : ℕ → IProp) (c p : ℕ → ℝ) (e h : IProp) (hc : Cons h)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r)
    (n : ℕ) (hn : 1 ≤ n) (hexh : PrI (iand e (nb a n)) h = 0) :
    Eqs57 n c p (PrI e h) (fun r => PrI (iand e (inot (a r))) h)
      (fun r => PrI (iand (inot e) (inot (a r))) h)
      (fun r => PrI (iand (iand e (inot (nb a (r - 1)))) (a r)) h) :=
  ⟨fun r _ => eq_i a c p e h hcr hpr r, fun r _ => eq_one a c e h hc hcr r,
    eq_iii a c p e h hc hcr hpr n hn hexh⟩

/-- **文字の範囲**: 三種の文字はどれも 0 以上 (範囲の公理)。 -/
theorem range57 (a : ℕ → IProp) (e h : IProp) (n : ℕ) :
    Range57 n (fun r => PrI (iand e (inot (a r))) h)
      (fun r => PrI (iand (inot e) (inot (a r))) h)
      (fun r => PrI (iand (iand e (inot (nb a (r - 1)))) (a r)) h) :=
  ⟨fun _ _ => ax_range_lo_i _ _, fun _ _ => ax_range_lo_i _ _, fun _ _ => ax_range_lo_i _ _⟩

/-! ## § 2 消去して (57.2) の限界を出す (項目 1) -/

/-- **(57.2) を (55) の方法で**: phase10l の th_17_r065 (ch17-065) と同じ文。証明は一次式の組
`eqs57` と範囲 `range57` を算術の消去 `elimination57` に入れるだけで、th_17_r062〜r065・
bound57_lo・bound57_hi を使わない (末尾の run_cmd が検査する)。 -/
theorem limits_57_2_from_55 (a : ℕ → IProp) (c p : ℕ → ℝ) (e h : IProp) (hc : Cons h)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r)
    (n : ℕ) (hn : 1 ≤ n) (hexh : PrI (iand e (nb a n)) h = 0) :
    (∀ r ∈ Icc 1 n, c r * p r ≤ PrI e h)
      ∧ PrI e h ≤ ∑ r ∈ Icc 1 n, c r * p r
      ∧ (∀ r ∈ Icc 1 n, PrI e h ≤ 1 - c r * (1 - p r)) :=
  elimination57 (eqs57 a c p e h hc hcr hpr n hn hexh) (range57 a e h n)

/-- 消去の途中の段 ((55) の「σ = c − a」に当たる): 文字の値。 -/
theorem letters_57 (a : ℕ → IProp) (c p : ℕ → ℝ) (e h : IProp) (hc : Cons h)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r)
    (n : ℕ) (hn : 1 ≤ n) (hexh : PrI (iand e (nb a n)) h = 0) :
    (∀ r ∈ Icc 1 n, PrI (iand e (inot (a r))) h = PrI e h - c r * p r)
      ∧ (∀ r ∈ Icc 1 n, PrI (iand (inot e) (inot (a r))) h = 1 - c r - PrI e h + c r * p r)
      ∧ ∑ r ∈ Icc 2 n, PrI (iand (iand e (inot (nb a (r - 1)))) (a r)) h
          = ∑ r ∈ Icc 1 n, c r * p r - PrI e h :=
  rows57 (eqs57 a c p e h hc hcr hpr n hn hexh)

/-! ## § 3 n = 2 を入れると (56.1) の文が出る (項目 2) -/

/-- (56) の形の与件 e/Nh = 0 から、(57) の形の与件 eN/h = 0 が出る (Def. X 左形)。 -/
theorem exh_57_of_56 (N e h : IProp) (hexh : PrI e (iand N h) = 0) :
    PrI (iand e N) h = 0 := by
  rw [def_X_left_i, hexh, zero_mul]

/-- **n = 2 への特殊化**: phase16a の th_17_56_1_i (および interval_from_ch15_55.lean の
interval_56_1_from_55) と同じ文。証明は limits_57_2_from_55 に n := 2、a 1 := a₁、a 2 := a₂ を
入れ、(56) の形の与件を exh_57_of_56 で (57) の形に直し、lim57_2_two_iff で max・min の形に
書き直すだけ。文の一致は付属ファイル statement_check_16a_from57_2.lean (phase16a を import) が
確かめる。 -/
theorem interval_56_1_from_57_2 (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    max (c₁ * p₁) (c₂ * p₂) ≤ u
      ∧ u ≤ min (c₁ * p₁ + c₂ * p₂) (min (1 - c₁ * (1 - p₁)) (1 - c₂ * (1 - p₂))) := by
  have ha1 : (fun r : ℕ => if r = 1 then a₁ else a₂) 1 = a₁ := if_pos rfl
  have ha2 : (fun r : ℕ => if r = 1 then a₁ else a₂) 2 = a₂ := if_neg (by norm_num)
  have hex : PrI (iand e (nb (fun r : ℕ => if r = 1 then a₁ else a₂) 2)) h = 0 := by
    show PrI (iand e (iand (inot ((fun r : ℕ => if r = 1 then a₁ else a₂) 1))
      (inot ((fun r : ℕ => if r = 1 then a₁ else a₂) 2)))) h = 0
    rw [ha1, ha2]
    exact exh_57_of_56 _ e h hexh
  have L := limits_57_2_from_55 (fun r : ℕ => if r = 1 then a₁ else a₂)
    (fun r => PrI ((fun r : ℕ => if r = 1 then a₁ else a₂) r) h)
    (fun r => PrI e (iand ((fun r : ℕ => if r = 1 then a₁ else a₂) r) h)) e h hc
    (fun _ => rfl) (fun _ => rfl) 2 (by norm_num) hex
  have L' := (lim57_2_two_iff _ _ _).mp L
  rw [ha1, ha2, hc₁, hc₂, hp₁, hp₂, hu] at L'
  exact L'

/-! ## § 4 (57.5) の位置 (項目 4) -/

/-- **(57.5) の等式が成り立つ場合**: e/h = Σ₁ⁿ cᵣpᵣ ⇔ r = 2, …, n のすべてで nᵣ = 0。
(57.5) の値は (57.2) の上限のうち (ii.) から出るもの (ch17-064) で、等号は消去する文字 nᵣ が
すべて 0 の場合である。 -/
theorem eq_57_5_iff (a : ℕ → IProp) (c p : ℕ → ℝ) (e h : IProp) (hc : Cons h)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r)
    (n : ℕ) (hn : 1 ≤ n) (hexh : PrI (iand e (nb a n)) h = 0) :
    PrI e h = ∑ r ∈ Icc 1 n, c r * p r
      ↔ ∀ r ∈ Icc 2 n, PrI (iand (iand e (inot (nb a (r - 1)))) (a r)) h = 0 := by
  have l := eq_iii a c p e h hc hcr hpr n hn hexh
  constructor
  · intro H
    have z : ∑ r ∈ Icc 2 n, PrI (iand (iand e (inot (nb a (r - 1)))) (a r)) h = 0 := by linarith
    exact (sum_eq_zero_iff_of_nonneg (fun r _ => ax_range_lo_i _ _)).mp z
  · intro H
    rw [l, sum_eq_zero H, sub_zero]

/-- **(57.5) の差の範囲 (独立を仮定しない形)**: 0 ⩽ Σ₁ⁿ cᵣpᵣ − e/h、かつどの s についても
Σ₁ⁿ cᵣpᵣ − e/h ⩽ Σ₁ⁿ cᵣpᵣ − c_sp_s。(57.2) の限界の言い直しで、phase10d の th_17_57_l072
(相互独立のもとでの評価 Σ₂ⁿ cᵣ Σ_{s<r} c_s) とは別の評価である。 -/
theorem diff_57_5_range (a : ℕ → IProp) (c p : ℕ → ℝ) (e h : IProp) (hc : Cons h)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r)
    (n : ℕ) (hn : 1 ≤ n) (hexh : PrI (iand e (nb a n)) h = 0) :
    0 ≤ ∑ r ∈ Icc 1 n, c r * p r - PrI e h
      ∧ ∀ s ∈ Icc 1 n, ∑ r ∈ Icc 1 n, c r * p r - PrI e h
          ≤ ∑ r ∈ Icc 1 n, c r * p r - c s * p s := by
  obtain ⟨l1, l2, -⟩ := limits_57_2_from_55 a c p e h hc hcr hpr n hn hexh
  exact ⟨by linarith, fun s hs => by linarith [l1 s hs]⟩

/-- ‾(ā₁…ā_k) x /h ⩽ Σ_{s=1}^{k} a_s x /h (k ⩾ 1)。公理 (iii) と (12) (subst_taut)、Def. IX、範囲。 -/
theorem not_nb_le_sum (a : ℕ → IProp) (x h : IProp) (hc : Cons h) (k : ℕ) (hk : 1 ≤ k) :
    PrI (iand (inot (nb a k)) x) h ≤ ∑ s ∈ Icc 1 k, PrI (iand (a s) x) h := by
  induction k, hk using Nat.le_induction with
  | base =>
      rw [Icc_self, sum_singleton]
      have e1 : PrI (iand (inot (inot (a 1))) x) h = PrI (iand (a 1) x) h :=
        subst_taut (Form.conj (Form.neg (Form.neg (.var 0))) (.var 1))
          (Form.conj (.var 0) (.var 1))
          (fun n => match n with | 0 => a 1 | _ => x) h hc
          (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])
      exact le_of_eq e1
  | succ k hk ih =>
      rw [sum_Icc_succ_top (by omega), nb_succ a k hk]
      have s := def_IX_i (iand (inot (iand (nb a k) (inot (a (k + 1))))) x) (a (k + 1)) h
      have e1 : PrI (iand (iand (inot (iand (nb a k) (inot (a (k + 1))))) x) (a (k + 1))) h
          = PrI (iand (a (k + 1)) x) h :=
        subst_taut
          (Form.conj (Form.conj (Form.neg (Form.conj (.var 0) (Form.neg (.var 1)))) (.var 2))
            (.var 1))
          (Form.conj (.var 1) (.var 2))
          (fun n => match n with | 0 => nb a k | 1 => a (k + 1) | _ => x) h hc
          (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
                simp [evalB, h0, h1, h2])
      have e2 : PrI (iand (iand (inot (iand (nb a k) (inot (a (k + 1))))) x)
            (inot (a (k + 1)))) h
          = PrI (iand (iand (inot (nb a k)) x) (inot (a (k + 1)))) h :=
        subst_taut
          (Form.conj (Form.conj (Form.neg (Form.conj (.var 0) (Form.neg (.var 1)))) (.var 2))
            (Form.neg (.var 1)))
          (Form.conj (Form.conj (Form.neg (.var 0)) (.var 2)) (Form.neg (.var 1)))
          (fun n => match n with | 0 => nb a k | 1 => a (k + 1) | _ => x) h hc
          (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
                simp [evalB, h0, h1, h2])
      have le := conj_le_left_i (iand (inot (nb a k)) x) (inot (a (k + 1))) h
      linarith

/-- **原因がどの二つも同時には成り立たない場合**: s < r ⩽ n のすべてで a_s aᵣ/h = 0 ならば
nᵣ = 0 (r = 2, …, n) で、e/h = Σ₁ⁿ cᵣpᵣ ((57.5) の等式がそのまま成り立つ)。Keynes の
「the condition of being mutually exclusive」(folio 191) を a_s aᵣ/h = 0 と書いた。n = 2 では
phase16a の th_17_56_l004_i (u = c₁p₁ + c₂p₂) に当たる。 -/
theorem eq_57_5_of_exclusive (a : ℕ → IProp) (c p : ℕ → ℝ) (e h : IProp) (hc : Cons h)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r)
    (n : ℕ) (hn : 1 ≤ n) (hexh : PrI (iand e (nb a n)) h = 0)
    (hexcl : ∀ r ∈ Icc 2 n, ∀ s ∈ Icc 1 (r - 1), PrI (iand (a s) (a r)) h = 0) :
    PrI e h = ∑ r ∈ Icc 1 n, c r * p r := by
  rw [eq_57_5_iff a c p e h hc hcr hpr n hn hexh]
  intro r hr
  have hr2 : 2 ≤ r := (mem_Icc.mp hr).1
  have b := not_nb_le_sum a (a r) h hc (r - 1) (by omega)
  rw [sum_eq_zero (hexcl r hr)] at b
  have k := conj_assoc_i e (inot (nb a (r - 1))) (a r) h hc
  have le := conj_le_right_i e (iand (inot (nb a (r - 1))) (a r)) h hc
  have lo := ax_range_lo_i (iand (iand e (inot (nb a (r - 1)))) (a r)) h
  linarith

/-- **和が上限のうち最小になる場合**: Σ₁ⁿ cᵣ ⩽ 1 ならば、Σ₁ⁿ cᵣpᵣ は 1 − cᵣ(1 − pᵣ) のどれよりも
大きくない。(57.5) の「c₁, …, cₙ が小さい」とき、(57.2) の上限の最小は和 Σcᵣpᵣ である。 -/
theorem sum_least_of_small (a : ℕ → IProp) (c p : ℕ → ℝ) (e h : IProp)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r)
    (n : ℕ) (hs : ∑ r ∈ Icc 1 n, c r ≤ 1) :
    ∀ r ∈ Icc 1 n, ∑ s ∈ Icc 1 n, c s * p s ≤ 1 - c r * (1 - p r) :=
  sum_le_each_of_sum_le_one (fun r _ => hcr r ▸ ax_range_lo_i _ _)
    (fun r _ => ⟨hpr r ▸ ax_range_lo_i _ _, hpr r ▸ ax_range_hi_i _ _⟩) hs

/-! ## § 5 (57.6) の位置 (項目 4) -/

/-- **(57.6) が (57.2) の限界を移す**: e/h ≠ 0 のとき、aᵣ/eh = pᵣcᵣ ÷ e/h (th_17_r074) と (57.2) の
限界から、aᵣ/eh の限界が出る: 下限 cᵣpᵣ ÷ Σ₁ⁿ c_sp_s と cᵣpᵣ ÷ (1 − c_s(1 − p_s))、上限
cᵣpᵣ ÷ c_sp_s (c_sp_s > 0 の s について)。 -/
theorem post_57_6_limits (a : ℕ → IProp) (c p : ℕ → ℝ) (e h : IProp) (hc : Cons h)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r)
    (n : ℕ) (hn : 1 ≤ n) (hexh : PrI (iand e (nb a n)) h = 0) (hE : PrI e h ≠ 0) (r : ℕ) :
    c r * p r / (∑ s ∈ Icc 1 n, c s * p s) ≤ PrI (a r) (iand e h)
      ∧ (∀ s ∈ Icc 1 n, c r * p r / (1 - c s * (1 - p s)) ≤ PrI (a r) (iand e h))
      ∧ (∀ s ∈ Icc 1 n, 0 < c s * p s → PrI (a r) (iand e h) ≤ c r * p r / (c s * p s)) := by
  obtain ⟨l1, l2, l3⟩ := limits_57_2_from_55 a c p e h hc hcr hpr n hn hexh
  have e6 := (th_17_r074 (a r) e h (c r) (p r) hE (hcr r) (hpr r)).2
  have upos : 0 < PrI e h := lt_of_le_of_ne (ax_range_lo_i e h) (Ne.symm hE)
  have x0 : 0 ≤ c r * p r :=
    mul_nonneg (hcr r ▸ ax_range_lo_i _ _) (hpr r ▸ ax_range_lo_i _ _)
  rw [e6, mul_comm (p r) (c r)]
  refine ⟨?_, fun s hs => ?_, fun s hs hpos => ?_⟩
  · exact div_le_div_of_nonneg_left x0 upos l2
  · exact div_le_div_of_nonneg_left x0 upos (l3 s hs)
  · exact div_le_div_of_nonneg_left x0 hpos (l1 s hs)

/-- **(57.5) の等式のもとでの (57.6)**: e/h = Σ₁ⁿ c_sp_s ならば aᵣ/eh = pᵣcᵣ ÷ Σ₁ⁿ c_sp_s。
このとき aᵣ/eh は上の下限のうち和から出るものに等しい。 -/
theorem post_57_6_at_57_5 (a : ℕ → IProp) (c p : ℕ → ℝ) (e h : IProp) (n : ℕ) (r : ℕ)
    (hcr : PrI (a r) h = c r) (hpr : PrI e (iand (a r) h) = p r) (hE : PrI e h ≠ 0)
    (h575 : PrI e h = ∑ s ∈ Icc 1 n, c s * p s) :
    PrI (a r) (iand e h) = p r * c r / ∑ s ∈ Icc 1 n, c s * p s := by
  rw [(th_17_r074 (a r) e h (c r) (p r) hE hcr hpr).2, h575]

end TP15x17.Lim57.From55

/-! ## § 6 前提の束を満たすモデル (phase10l の第 III 部の 4 世界モデル)

上の定理の前提の束 (Cons h、aᵣ/h = cᵣ、e/aᵣh = pᵣ、eā₁…āₙ/h = 0; (57.5)・(57.6) の定理では
さらに a_s aᵣ/h = 0、e/h ≠ 0、Σcᵣ ⩽ 1) が、修復版の公理群 13 本 (`KeynesI_model.Sys`) を満たす
モデルで同時に成り立つことを示す。一般の n と一般の与件については limits_57_2_sharp.lean の
model_exists57_iff・realized57_iff (0 以上の重みのモデル) が示す。 -/

namespace TP15x17.Lim57.From55.Model

open KeynesI_model Finset

/-- ā₁ā₂ … ā_k の場への写し (KeynesI.nb と同じ形)。 -/
def nbO (S : Ops) (a : ℕ → S.IProp) : ℕ → S.IProp
  | 0 => S.itrue
  | 1 => S.inot (a 1)
  | (k + 2) => S.iand (nbO S a (k + 1)) (S.inot (a (k + 2)))

/-- limits_57_2_from_55 の前提の束を場 S の上で書いたもの。 -/
def Premises57 (S : Ops) (n : ℕ) (a : ℕ → S.IProp) (e h : S.IProp) (c p : ℕ → ℝ) : Prop :=
  S.Cons h ∧ (∀ r, S.PrI (a r) h = c r) ∧ (∀ r, S.PrI e (S.iand (a r) h) = p r)
    ∧ S.PrI (S.iand e (nbO S a n)) h = 0

/-- phase10l の a₁ = {2, 3}、a₂ = {1, 3}、a₃ = {1, 2}。 -/
def aA : ℕ → M 4
  | 1 => A1
  | 2 => A2
  | _ => A3

/-- **前提の束は充足可能 (三つの原因)**: phase10l の 4 世界モデル (e = a₁ ∨ a₂ ∨ a₃、h = ⊤) は
公理群 13 本と前提の束を満たし、c₁ = c₂ = c₃ = 1/2、p₁ = p₂ = p₃ = 1、e/h = 3/4。このとき
(57.2) の限界は 1/2 ⩽ e/h ⩽ 1 (和は 3/2) で、(57.5) の等式 e/h = Σcᵣpᵣ は成り立たない。 -/
theorem premises57_satisfiable :
    ∃ (S : Ops) (a : ℕ → S.IProp) (e h : S.IProp) (c p : ℕ → ℝ),
      Sys S ∧ Premises57 S 3 a e h c p
        ∧ (c 1 = 1 / 2 ∧ c 2 = 1 / 2 ∧ c 3 = 1 / 2) ∧ (p 1 = 1 ∧ p 2 = 1 ∧ p 3 = 1)
        ∧ S.PrI e h = 3 / 4 :=
  ⟨finOps 4, aA, E57, mtrue, fun r => pr (aA r) mtrue, fun r => pr E57 (mand (aA r) mtrue),
    finSys 4, ⟨model_cons_true, fun _ => rfl, fun _ => rfl, vEN3⟩, ⟨vA1, vA2, vA3⟩,
    ⟨vEA1, vEA2, vEA3⟩, vE⟩

/-- 原因がどの二つも同時には成り立たないモデルの世界: a₁ = {0}、a₂ = {1}、a₃ = {2}、e = {0, 1}。 -/
def B1 : M 4 := {0}
def B2 : M 4 := {1}
def B3 : M 4 := {2}
def EB : M 4 := {0, 1}

def aB : ℕ → M 4
  | 1 => B1
  | 2 => B2
  | _ => B3

theorem vB1 : pr B1 mtrue = 1 / 4 := by
  rw [pr_eq B1 mtrue 1 4 (by decide) (by decide) (by norm_num)]; norm_num
theorem vB2 : pr B2 mtrue = 1 / 4 := by
  rw [pr_eq B2 mtrue 1 4 (by decide) (by decide) (by norm_num)]; norm_num
theorem vB3 : pr B3 mtrue = 1 / 4 := by
  rw [pr_eq B3 mtrue 1 4 (by decide) (by decide) (by norm_num)]; norm_num
theorem vEB1 : pr EB (mand B1 mtrue) = 1 := by
  rw [pr_eq EB (mand B1 mtrue) 1 1 (by decide) (by decide) (by norm_num)]; norm_num
theorem vEB2 : pr EB (mand B2 mtrue) = 1 := by
  rw [pr_eq EB (mand B2 mtrue) 1 1 (by decide) (by decide) (by norm_num)]; norm_num
theorem vEB3 : pr EB (mand B3 mtrue) = 0 := by
  rw [pr_eq EB (mand B3 mtrue) 0 1 (by decide) (by decide) (by norm_num)]; norm_num
theorem vEB : pr EB mtrue = 1 / 2 := by
  rw [pr_eq EB mtrue 2 4 (by decide) (by decide) (by norm_num)]; norm_num
theorem vEBN : pr (mand EB (mand (mand (mnot B1) (mnot B2)) (mnot B3))) mtrue = 0 := by
  rw [pr_eq (mand EB (mand (mand (mnot B1) (mnot B2)) (mnot B3))) mtrue 0 4 (by decide)
    (by decide) (by norm_num)]; norm_num
theorem vB12 : pr (mand B1 B2) mtrue = 0 := by
  rw [pr_eq (mand B1 B2) mtrue 0 4 (by decide) (by decide) (by norm_num)]; norm_num
theorem vB13 : pr (mand B1 B3) mtrue = 0 := by
  rw [pr_eq (mand B1 B3) mtrue 0 4 (by decide) (by decide) (by norm_num)]; norm_num
theorem vB23 : pr (mand B2 B3) mtrue = 0 := by
  rw [pr_eq (mand B2 B3) mtrue 0 4 (by decide) (by decide) (by norm_num)]; norm_num

/-- **(57.5)・(57.6) の定理の前提の束は充足可能**: 上のモデルは公理群 13 本と前提の束を満たし、
a_s aᵣ/h = 0 (s < r ⩽ 3)、c₁ = c₂ = c₃ = 1/4 (Σcᵣ ⩽ 1)、p₁ = p₂ = 1、p₃ = 0、e/h = 1/2 ≠ 0 で、
e/h = Σ₁³ cᵣpᵣ ((57.5) の等式が成り立つ場合)。 -/
theorem premises57_exclusive_satisfiable :
    ∃ (S : Ops) (a : ℕ → S.IProp) (e h : S.IProp) (c p : ℕ → ℝ),
      Sys S ∧ Premises57 S 3 a e h c p
        ∧ (∀ r ∈ Icc 2 3, ∀ s ∈ Icc 1 (r - 1), S.PrI (S.iand (a s) (a r)) h = 0)
        ∧ (c 1 = 1 / 4 ∧ c 2 = 1 / 4 ∧ c 3 = 1 / 4) ∧ (p 1 = 1 ∧ p 2 = 1 ∧ p 3 = 0)
        ∧ S.PrI e h = 1 / 2 ∧ S.PrI e h = ∑ r ∈ Icc 1 3, c r * p r := by
  refine ⟨finOps 4, aB, EB, mtrue, fun r => pr (aB r) mtrue, fun r => pr EB (mand (aB r) mtrue),
    finSys 4, ⟨model_cons_true, fun _ => rfl, fun _ => rfl, vEBN⟩, ?_, ⟨vB1, vB2, vB3⟩,
    ⟨vEB1, vEB2, vEB3⟩, vEB, ?_⟩
  · intro r hr s hs
    rw [mem_Icc] at hr hs
    obtain ⟨hr1, hr2⟩ := hr
    obtain ⟨hs1, hs2⟩ := hs
    have hr' : r = 2 ∨ r = 3 := by omega
    rcases hr' with rfl | rfl
    · have hs' : s = 1 := by omega
      subst hs'
      exact vB12
    · have hs' : s = 1 ∨ s = 2 := by omega
      rcases hs' with rfl | rfl
      · exact vB13
      · exact vB23
  · have hI : Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
    rw [hI, sum_insert (by decide), sum_pair (by decide)]
    show pr EB mtrue = pr B1 mtrue * pr EB (mand B1 mtrue) + (pr B2 mtrue * pr EB (mand B2 mtrue)
      + pr B3 mtrue * pr EB (mand B3 mtrue))
    rw [vEB, vB1, vB2, vB3, vEB1, vEB2, vEB3]
    norm_num

end TP15x17.Lim57.From55.Model

/-! ## § 7 文の照合と、証明に現れる定理名・依存公理の検査 (外れればコンパイルが落ちる) -/

open Lean in
/-- 作業リスト todo から、推移的に到達する KeynesI の定理をすべて集める (TP15x17.Lim57.* の補題は
中へたどり、KeynesI.* はそこで止めて名前だけ記録する)。 -/
partial def TP15x17.Lim57.From55.collectThms (todo : List Name) (seen acc : NameSet) :
    CoreM NameSet := do
  match todo with
  | [] => return acc
  | m :: rest =>
    if seen.contains m then TP15x17.Lim57.From55.collectThms rest seen acc else
    let seen := seen.insert m
    let env ← getEnv
    let isThm := match env.find? m with
      | some (.thmInfo _) => true
      | _ => false
    let acc := if (`KeynesI).isPrefixOf m && isThm && !(`KeynesI.evalB).isPrefixOf m then
      acc.insert m else acc
    let next : List Name :=
      if (`TP15x17.Lim57).isPrefixOf m then
        match env.find? m with
        | some ci => match ci.value? with
          | some v => v.getUsedConstants.toList
          | none => []
        | none => []
      else []
    TP15x17.Lim57.From55.collectThms (next ++ rest) seen acc

open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  -- (1) limits_57_2_from_55 の文は phase10l の th_17_r065 の型と構文上 (定義の展開なしに) 一致する
  let some a := env.find? ``TP15x17.Lim57.From55.limits_57_2_from_55 | throwError "not found"
  let some b := env.find? ``KeynesI.th_17_r065 | throwError "not found"
  unless a.type == b.type do
    throwError "limits_57_2_from_55 の文が th_17_r065 の型と構文上一致しない"
  -- (2) その証明に現れる KeynesI の定理は、(i.) の decomp57_base、(iii.) の th_17_r055、
  --     (1) の th_13_1_i、連言の交換 conj_comm_i だけ。(57.2) の行の定理は現れない。
  let allowed : List Name := [``KeynesI.decomp57_base, ``KeynesI.th_17_r055,
    ``KeynesI.th_13_1_i, ``KeynesI.conj_comm_i]
  let rows572 : List Name := [``KeynesI.th_17_r062, ``KeynesI.th_17_r063, ``KeynesI.th_17_r064,
    ``KeynesI.th_17_r065, ``KeynesI.bound57_lo, ``KeynesI.bound57_hi]
  let used ← TP15x17.Lim57.From55.collectThms [``TP15x17.Lim57.From55.limits_57_2_from_55] {} {}
  for m in used.toList do
    unless allowed.contains m do
      throwError "limits_57_2_from_55 が申告していない定理 {m} を使っている"
  for m in allowed do
    unless used.contains m do
      throwError "limits_57_2_from_55 が {m} を使っていない"
  for m in rows572 do
    if used.contains m then
      throwError "limits_57_2_from_55 が (57.2) の行の定理 {m} を使っている"
  logInfo m!"limits_57_2_from_55 の証明に現れる KeynesI の定理: {used.toList}"
  -- (3) n = 2 の定理の証明は limits_57_2_from_55 を通る
  let some c := env.find? ``TP15x17.Lim57.From55.interval_56_1_from_57_2 | throwError "not found"
  let some v := c.value? | throwError "no value"
  unless v.getUsedConstants.contains ``TP15x17.Lim57.From55.limits_57_2_from_55 do
    throwError "interval_56_1_from_57_2 の証明が limits_57_2_from_55 を使っていない"
  -- (4) n = 2 の定理の型のハッシュ値 (付属ファイル statement_check_16a_from57_2.lean が、phase16a の
  --     th_17_56_1_i の型について同じ定数と突き合わせる)
  unless c.type.hash == (3584983811 : UInt64) do
    throwError "interval_56_1_from_57_2 の型のハッシュ値 {c.type.hash} が定数と違う"
  -- (5) どの定理も Lean 標準の公理と KeynesI の公理だけに依る (新しい公理を置いていない)
  for n in [``TP15x17.Lim57.From55.eq_i, ``TP15x17.Lim57.From55.eq_one,
      ``TP15x17.Lim57.From55.eq_iii, ``TP15x17.Lim57.From55.eqs57,
      ``TP15x17.Lim57.From55.range57, ``TP15x17.Lim57.From55.limits_57_2_from_55,
      ``TP15x17.Lim57.From55.letters_57, ``TP15x17.Lim57.From55.exh_57_of_56,
      ``TP15x17.Lim57.From55.interval_56_1_from_57_2, ``TP15x17.Lim57.From55.eq_57_5_iff,
      ``TP15x17.Lim57.From55.diff_57_5_range, ``TP15x17.Lim57.From55.not_nb_le_sum,
      ``TP15x17.Lim57.From55.eq_57_5_of_exclusive, ``TP15x17.Lim57.From55.sum_least_of_small,
      ``TP15x17.Lim57.From55.post_57_6_limits, ``TP15x17.Lim57.From55.post_57_6_at_57_5] do
    unless ← TP15x17.Lim57.onlyStdAnd `KeynesI n do
      throwError "{n} が Lean 標準と KeynesI 以外の公理に依存している"
  -- (6) (55) の方法の道は範囲の公理の 1 の側 ax_range_hi_i を使わない (phase10l の th_17_r065 は使う)
  let axNew ← collectAxioms ``TP15x17.Lim57.From55.limits_57_2_from_55
  if axNew.contains ``KeynesI.ax_range_hi_i then
    throwError "limits_57_2_from_55 が ax_range_hi_i に依存している"
  let axOld ← collectAxioms ``KeynesI.th_17_r065
  unless axOld.contains ``KeynesI.ax_range_hi_i do
    throwError "th_17_r065 が ax_range_hi_i に依存していない (記録と違う)"

open Lean Elab Command in
run_cmd liftCoreM do
  -- モデルの定理は Lean 標準の公理だけに依る
  for n in [``TP15x17.Lim57.From55.Model.premises57_satisfiable,
      ``TP15x17.Lim57.From55.Model.premises57_exclusive_satisfiable] do
    unless ← TP15x17.Lim57.onlyStd n do
      throwError "{n} が Lean 標準以外の公理に依存している"

/-! # 監査クエリ (判定数には数えない) -/

-- phase10l の行の定理
#print axioms KeynesI.decomp57_base
#print axioms KeynesI.th_17_r055
#print axioms KeynesI.th_17_r065
#print axioms KeynesI.th_17_r074
-- § 1 一次式の組
#print axioms TP15x17.Lim57.From55.eq_i
#print axioms TP15x17.Lim57.From55.eq_one
#print axioms TP15x17.Lim57.From55.eq_iii
#print axioms TP15x17.Lim57.From55.eqs57
#print axioms TP15x17.Lim57.From55.range57
-- § 2 消去
#print axioms TP15x17.Lim57.From55.limits_57_2_from_55
#print axioms TP15x17.Lim57.From55.letters_57
-- § 3 n = 2
#print axioms TP15x17.Lim57.From55.exh_57_of_56
#print axioms TP15x17.Lim57.From55.interval_56_1_from_57_2
-- § 4 (57.5)
#print axioms TP15x17.Lim57.From55.eq_57_5_iff
#print axioms TP15x17.Lim57.From55.diff_57_5_range
#print axioms TP15x17.Lim57.From55.not_nb_le_sum
#print axioms TP15x17.Lim57.From55.eq_57_5_of_exclusive
#print axioms TP15x17.Lim57.From55.sum_least_of_small
-- § 5 (57.6)
#print axioms TP15x17.Lim57.From55.post_57_6_limits
#print axioms TP15x17.Lim57.From55.post_57_6_at_57_5
-- § 6 前提の束を満たすモデル
#print axioms TP15x17.Lim57.From55.Model.premises57_satisfiable
#print axioms TP15x17.Lim57.From55.Model.premises57_exclusive_satisfiable
