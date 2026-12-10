/-
# others/tp15x17/variants_56_sharp.lean — (56.2)〜(56.5) の限界は狭められるか、端に届くか

**比較用。docs/全数台帳 に対応する行は無く、判定数 (check_all の [3]) にも数えない。**
**ここに置くのは Keynes の式ではなく、報告者が足した定理である (B76)。** B69・B74
(limits_55_sharp.lean) は (56.1) について「限界はこれ以上狭められない」「どの端が ā₁ā₂h の整合な
構造で届くか」を定理にした。本ファイルは同じ二つの問いを (56.2)〜(56.5) (folio 189) のそれぞれに
立てる (問い 2・問い 3)。問い 1 ((55) の方法から出るか) と等号の条件は variants_56_2_to_56_5.lean、
両方が使う実数の算術は variants_56_arith.lean。原文の写しと「何が与件で何が消去されるか」の表は
variants_56_2_to_56_5.lean の冒頭にある (folio 188・189 の頁画像で照合)。

## import について
  構造の上の存在定理は limits_55_sharp (phase6c_model・phase16a の側) の七つの世界のモデルと
  realized_iff・realized_cons_iff を使う。(55) の行は phase10e の側にあり、phase16a と同時には
  import できない (同じ名前の公理を宣言する; B57・B68 と同じ事情)。そこで問い 1 を
  variants_56_2_to_56_5.lean (phase10e の側) に、問い 2・3 を本ファイル (phase16a の側) に分けた。

## 「与件を満たす構造」の読み (B69・B74 と同じ)
  構造 = Keynes の公理 13 本を満たす `Boole.SysK S` (phase6c_model の `Sys` との欄の対応は
  limits_55_sharp の sys_of_sysK)。与件 = `GT12.DataS` (Cons h、a₁/h = c₁、a₂/h = c₂、e/a₁h = p₁、
  e/a₂h = p₂、e/ā₁ā₂h = 0)。消去される量は「ある値がある」と読む:
  | 式 | 述語 | 中身 |
  |---|---|---|
  | (56.1) | `Realized c₁ c₂ p₁ p₂ u` | 与件を満たし e/h = u の構造がある (B69 realized_iff の左辺) |
  | (56.2) | `Real2 p₁ p₂ u` | ある c₁ > 0、c₂ > 0 について `Realized` |
  | (56.3) 読み A | `Real3A c₁ p₁ u` | ある c₂ > 0 と p₂ について `Realized` (c₂ も p₂ も未知; 依頼文の読み) |
  | (56.3) 読み B | `Real3B c₁ p₁ p₂ u` | ある c₂ > 0 について `Realized` (c₂ だけ未知; 頁の文) |
  | (56.4) | `Real4 c₁ p₁ c₂ u` | ある p₂ について `Realized` |
  | (56.5) | `Real5 c₁ c₂ p₁ p₂ u` | 与件と a₁/a₂h = a₁/h を満たし e/h = u の構造がある |
  末尾に `Cons` の付く述語は、さらに ā₁ā₂h が整合な構造に限ったもの (B69 の `RealizedCons`)。
  **消去される c_r にも 0 < c_r を置く。** これは与件 e/a_r h = p_r の前提 a_r h が整合であることと
  同じである (limits_55_sharp の cause_cons_iff_pos)。c_r = 0 の場合は B69・B74 と同じく扱って
  いない (a_r h が整合でなく、e/a_r h = p_r という与件が中身を持たない)。

## 答えの一覧
  ### 問い 2: 限界は狭められるか
  | 式 | 印刷の限界 | 与件だけから言える最も狭い限界 (定理) | 差 |
  |---|---|---|---|
  | (56.2) | u < p₁ + p₂ | 0 < u ⩽ M2 = (p₁ + p₂ − 2p₁p₂)/(1 − p₁p₂) (real2_iff; 0 ⩽ p_r < 1、p₁ + p₂ > 0) | 狭められる。0 < p₁、0 < p₂ なら M2 < p₁ + p₂ (M2_lt_sum、printed_56_2_not_reached)。印刷の「The only limit」は唯一の限界ではない |
  | (56.3) 読み A | c₁p₁ ⩽ u ⩽ 1 − c₁ + c₁p₁ | 同じ (real3A_iff) | 無い。限界のあいだのどの値も起こる |
  | (56.3) 読み B | 同上 | c₁p₁ ⩽ u ⩽ min(1 − c₁ + c₁p₁, p₂ + c₁p₁(1 − p₂))、0 < u < 1 (real3B_iff; 0 < p₂ < 1) | 狭められる (p₂ が小さいとき; printed_56_3_narrowed_example)。p₁ = 0 のとき下端 0 は届かない (lower_56_3B_not_reached) |
  | (56.4) | c₁p₁ ⩽ u ⩽ c₁p₁ + c₂、⩽ c₁p₁ + 1 − c₁ | c₁p₁ ⩽ u ⩽ min(c₁p₁ + c₂, 1 − c₁ + c₁p₁) (real4_iff) | 無い (二行目を u の上界と読むとき)。限界のあいだのどの値も起こる |
  | (56.5) | u > c₁p₁ + c₂p₂ − c₁c₂ | `Lim5`: max(c₁p₁, c₂p₂, c₁p₁ + c₂p₂ − c₁c₂) ⩽ u ⩽ min(c₁p₁ + c₂p₂, c₂p₂ + c₁(1 − c₂), c₁p₁ + c₂(1 − c₁)) (real5_iff) | 狭められる。印刷に無い上限が二つ出て、(56.1) の上限 1 − c_r(1 − p_r) より狭い |
  ### 等号 (印刷が狭義の (56.2)・(56.5))
  | 式 | 定理 | 言明 |
  |---|---|---|
  | (56.2) | real2_eq_iff | u = p₁ + p₂ となる構造がある ⇔ (p₁ = 0 かつ p₂ < 1) または (p₂ = 0 かつ p₁ < 1) |
  | (56.5) | real5_eq_iff | u = c₁p₁ + c₂p₂ − c₁c₂ となる構造がある ⇔ c₁ ⩽ p₂ ⩽ 1 かつ c₂ ⩽ p₁ ⩽ 1 |
  一つの構造のなかでの等号の条件 (どの c_r・p_r・e/a₁a₂h のとき等号か) は
  variants_56_2_to_56_5.lean の eq_56_2_iff・eq_56_5_iff。
  ### 問い 3: ā₁ā₂h が整合な構造で端に届くか
  | 式 | 端 | 答え (定理) |
  |---|---|---|
  | (56.2) | 上端 M2 | 届かない: ā₁ā₂h が整合なら u < M2 (real2_cons_iff)。(56.1) の届かない上端と同じ仕組み |
  | (56.2) | 下端 0 | a_r h が整合 (0 < c_r) なら届かない: 0 < u (real2_iff)。ā₁ā₂h の整合とは無関係 |
  | (56.3) 読み A | 上端 1 − c₁(1 − p₁) | 届かない (real3A_cons_iff)。(56.1) と同じ値、同じ仕組み |
  | (56.3) 読み A | 下端 c₁p₁ | 届く ⇔ c₁ < 1 (lower_56_3A_cons_iff) |
  | (56.3) 読み B | 上端の二つ | どちらも届かない (real3B_cons_iff) |
  | (56.4) | 上端 1 − c₁(1 − p₁) | 届かない (real4_cons_iff) |
  | (56.4) | 上端 c₁p₁ + c₂ | 届く ⇔ c₁ + c₂ < 1 (upper_56_4_cons_iff) |
  | (56.4) | 下端 c₁p₁ | 届く ⇔ c₁ < 1 かつ c₂ < 1 (lower_56_4_cons_iff) |
  | (56.5) | すべての端 | ā₁ā₂h が整合 ⇔ c₁ < 1 かつ c₂ < 1 で、u によらない (real5_cons_iff)。届かない端は生じない |
  どの構造でも成り立つ向き (c の符号を問わない): ā₁ā₂h が整合なら u < 1 − c₁(1 − p₁) は
  limits_55_sharp の strict_of_cons_absent そのもので、(56.3)・(56.4) の上限 1 − c₁ + c₁p₁ に
  そのまま当てはまる (与件が少ない場合にも同じことが起こる)。

## 仮定の一覧 (落とすと偽になる与件)
  | 仮定 | 置いた定理 | 落とすと |
  |---|---|---|
  | 0 < c₁ (、0 < c₂) | すべての同値 | B69 の realized_iff の仮定。c_r = 0 は扱っていない |
  | p₁ < 1、p₂ < 1 | real2_iff, real2_cons_iff | p₁ = 1、p₂ = 1/2 では u = M2 = 1 が起こらない (real2_edge_one) |
  | p₁ + p₂ > 0 | real2_iff, real2_cons_iff | p₁ = p₂ = 0 では u = 0 が起こり、「0 < u」が偽 (real2_edge_zero) |
  | 0 ⩽ p₁ ⩽ 1 | real3A_iff, real3B_iff, real4_iff | 範囲の公理。範囲の外では構造が無いのに右辺が成り立ちうる |
  | 0 < p₂ < 1 | real3B_iff, real3B_cons_iff | p₂ = 0 なら u = c₁p₁ に決まり (real3B_p2_zero)、p₂ = 1 なら u = 1 も起こりうる (real3B_p2_one) |
  | 与件 e/ā₁ā₂h = 0 | `GT12.DataS` の成分 | (56.2) u ⩽ p₁ + p₂ と (56.4) u ⩽ c₁p₁ + c₂ が偽になる構造がある (needs_exh) |
  | 独立 | `Real5` | 独立を外すと下限 c₁p₁ + c₂p₂ − c₁c₂ は成り立たない (indep_needed) |

## 数値例 (c₁ = c₂ = 4/5、p₁ = p₂ = 9/10)
  | 式 | 印刷の限界の値 | 最も狭い限界 (定理) |
  |---|---|---|
  | (56.1) | 18/25 ⩽ u ⩽ 23/25 | 同じ (numeric_56_1) |
  | (56.2) | u < 9/5 (1 を超えるので何も制限しない) | 0 < u ⩽ 18/19 (numeric_56_2) |
  | (56.3) | 18/25 ⩽ u ⩽ 23/25 | 同じ (numeric_56_3A・numeric_56_3B; 読み B で加わる上限 243/250 はここでは働かない) |
  | (56.4) | 18/25 ⩽ u ⩽ 38/25、⩽ 23/25 | 18/25 ⩽ u ⩽ 23/25 (numeric_56_4) |
  | (56.5) | u > 4/5 | 4/5 ⩽ u ⩽ 22/25 (numeric_56_5) |
  ā₁ā₂h が整合な構造では、(56.2) は u < 18/19、(56.3)・(56.4) は u < 23/25、(56.5) は変わらない
  (numeric_cons)。

## 依存公理
  どの定理も Lean 標準の公理だけに依る (構造の上の命題で、KeynesI の公理を使わない)。
  公理 (iii.) の恒真式の図式は、構造の欄 `SysNoX.iii_taut` として使う (letters_of_dataS が
  limits_55_sharp の subst_taut_s・compl_law を通して使う)。末尾の run_cmd が検査する。

## 実行方法
  bash tools/check_all.sh others/tp15x17/variants_56_sharp.lean
-/

import others.tp15x17.limits_55_sharp
import others.tp15x17.variants_56_arith

namespace TP15x17.VarSharp

open KeynesI KeynesI.NoX TP15x17.Sharp TP15x17.Variants

/-! ## § 0 B69 の同値を五つの不等式の形に -/

/-- 公理 13 本と (56) の与件を値 c₁, c₂, p₁, p₂ で満たし、e/h = u となる構造がある
(B69 realized_iff の左辺と同じ文)。 -/
def Realized (c₁ c₂ p₁ p₂ u : ℝ) : Prop :=
  ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂
    ∧ S.pr e h = u

theorem five_iff_LU (c₁ c₂ p₁ p₂ u : ℝ) :
    Five c₁ c₂ p₁ p₂ u ↔ (GT12.L c₁ c₂ p₁ p₂ ≤ u ∧ u ≤ GT12.U c₁ c₂ p₁ p₂) := by
  unfold Five GT12.L GT12.U
  rw [max_le_iff, le_min_iff, le_min_iff]

/-- B69 realized_iff を五つの不等式で。 -/
theorem realized_iff_five {c₁ c₂ p₁ p₂ u : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Realized c₁ c₂ p₁ p₂ u ↔ (p₁ ≤ 1 ∧ p₂ ≤ 1 ∧ Five c₁ c₂ p₁ p₂ u) := by
  rw [five_iff_LU]
  exact realized_iff hc₁ hc₂

/-- B69 realized_cons_iff を五つの不等式と `StrictTwo` で。 -/
theorem realizedCons_iff_five {c₁ c₂ p₁ p₂ u : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    RealizedCons c₁ c₂ p₁ p₂ u
      ↔ (p₁ ≤ 1 ∧ p₂ ≤ 1 ∧ Five c₁ c₂ p₁ p₂ u ∧ StrictTwo c₁ c₂ p₁ p₂ u) := by
  rw [five_iff_LU, realizedCons_iff hc₁ hc₂]
  unfold StrictTwo
  tauto

/-- 0 < c₁、0 < c₂ で五つの不等式が成り立てば 0 ⩽ p₁、0 ⩽ p₂。 -/
theorem p_nonneg_of_five {c₁ c₂ p₁ p₂ u : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Five c₁ c₂ p₁ p₂ u) : 0 ≤ p₁ ∧ 0 ≤ p₂ := by
  obtain ⟨⟨h1, h2⟩, h3, -, -⟩ := h
  have q1 : 0 ≤ c₁ * p₁ := by linarith
  have q2 : 0 ≤ c₂ * p₂ := by linarith
  exact ⟨nonneg_of_mul_nonneg_right q1 hc₁, nonneg_of_mul_nonneg_right q2 hc₂⟩

/-! ## § 1 (56.2): c₁, c₂ を消去する -/

/-- (56.2) の与件 (p₁, p₂、e/ā₁ā₂h = 0; a₁h, a₂h は整合) を満たし e/h = u の構造がある。 -/
def Real2 (p₁ p₂ u : ℝ) : Prop := ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ Realized c₁ c₂ p₁ p₂ u

/-- 同じく、ā₁ā₂h も整合な構造がある。 -/
def Real2Cons (p₁ p₂ u : ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ RealizedCons c₁ c₂ p₁ p₂ u

/-- **(56.2) 問い 2**: 0 ⩽ p_r < 1、p₁ + p₂ > 0 のとき、(56.2) の与件を満たし e/h = u の構造が
ある ⇔ 0 < u ⩽ M2 = (p₁ + p₂ − 2p₁p₂)/(1 − p₁p₂)。印刷の限界 u < p₁ + p₂ より狭い。 -/
theorem real2_iff {p₁ p₂ u : ℝ} (hp₁ : 0 ≤ p₁) (hp₁' : p₁ < 1) (hp₂ : 0 ≤ p₂) (hp₂' : p₂ < 1)
    (hpos : 0 < p₁ + p₂) : Real2 p₁ p₂ u ↔ (0 < u ∧ u ≤ M2 p₁ p₂) := by
  rw [le_M2_iff (prod_lt_one hp₁ hp₁' hp₂'.le)]
  constructor
  · rintro ⟨c₁, c₂, hc₁, hc₂, hR⟩
    obtain ⟨-, -, hF⟩ := (realized_iff_five hc₁ hc₂).mp hR
    refine ⟨?_, narrow_56_2 hp₁ hp₁'.le hp₂ hp₂'.le hF⟩
    obtain ⟨⟨h1, h2⟩, -⟩ := hF
    rcases hp₁.eq_or_lt with k | k
    · have k2 : 0 < p₂ := by linarith
      have := mul_pos hc₂ k2
      linarith
    · have := mul_pos hc₁ k
      linarith
  · rintro ⟨hu, hM⟩
    obtain ⟨c₁, c₂, hc₁, hc₂, hF, -⟩ := exists_c_56_2 hp₁ hp₁' hp₂ hp₂' hpos hu hM
    exact ⟨c₁, c₂, hc₁, hc₂, (realized_iff_five hc₁ hc₂).mpr ⟨hp₁'.le, hp₂'.le, hF⟩⟩

/-- **(56.2) 問い 3**: 同じ仮定で、ā₁ā₂h も整合な構造がある ⇔ 0 < u < M2。上端 M2 は ā₁ā₂h が
整合な構造では届かない。 -/
theorem real2_cons_iff {p₁ p₂ u : ℝ} (hp₁ : 0 ≤ p₁) (hp₁' : p₁ < 1) (hp₂ : 0 ≤ p₂)
    (hp₂' : p₂ < 1) (hpos : 0 < p₁ + p₂) : Real2Cons p₁ p₂ u ↔ (0 < u ∧ u < M2 p₁ p₂) := by
  rw [lt_M2_iff (prod_lt_one hp₁ hp₁' hp₂'.le)]
  constructor
  · rintro ⟨c₁, c₂, hc₁, hc₂, hR⟩
    obtain ⟨-, -, hF, hs1, hs2⟩ := (realizedCons_iff_five hc₁ hc₂).mp hR
    have hu : 0 < u := by
      obtain ⟨⟨h1, h2⟩, -⟩ := hF
      rcases hp₁.eq_or_lt with k | k
      · have k2 : 0 < p₂ := by linarith
        have := mul_pos hc₂ k2
        linarith
      · have := mul_pos hc₁ k
        linarith
    refine ⟨hu, ?_⟩
    rcases hp₁.eq_or_lt with k | k
    · have k2 : 0 < p₂ := by linarith
      exact narrow_56_2_strict' hp₁ hp₁' k2 hp₂'.le hF hs2
    · exact narrow_56_2_strict k hp₁'.le hp₂ hp₂' hF hs1
  · rintro ⟨hu, hM⟩
    obtain ⟨c₁, c₂, hc₁, hc₂, hF, hS⟩ := exists_c_56_2 hp₁ hp₁' hp₂ hp₂' hpos hu hM.le
    exact ⟨c₁, c₂, hc₁, hc₂,
      (realizedCons_iff_five hc₁ hc₂).mpr ⟨hp₁'.le, hp₂'.le, hF, hS hM⟩⟩

/-- **(56.2) 等号が起こる与件**: 0 ⩽ p₁、0 ⩽ p₂ のとき、u = p₁ + p₂ となる構造がある ⇔
(p₁ = 0 かつ p₂ < 1) または (p₂ = 0 かつ p₁ < 1)。 -/
theorem real2_eq_iff {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    Real2 p₁ p₂ (p₁ + p₂) ↔ ((p₁ = 0 ∧ p₂ < 1) ∨ (p₂ = 0 ∧ p₁ < 1)) := by
  rw [← eq_56_2_exists_iff hp₁ hp₂]
  constructor
  · rintro ⟨c₁, c₂, hc₁, hc₂, hR⟩
    exact ⟨c₁, c₂, hc₁, hc₂, ((realized_iff_five hc₁ hc₂).mp hR).2.2⟩
  · intro H
    obtain ⟨c₁, c₂, hc₁, hc₂, hF⟩ := H
    have hq : p₁ ≤ 1 ∧ p₂ ≤ 1 := by
      rcases (eq_56_2_exists_iff hp₁ hp₂).mp ⟨c₁, c₂, hc₁, hc₂, hF⟩ with ⟨e, hlt⟩ | ⟨e, hlt⟩
      · exact ⟨by linarith, hlt.le⟩
      · exact ⟨hlt.le, by linarith⟩
    exact ⟨c₁, c₂, hc₁, hc₂, (realized_iff_five hc₁ hc₂).mpr ⟨hq.1, hq.2, hF⟩⟩

/-- **(56.2) 0 < p₁、0 < p₂ のとき印刷の限界 p₁ + p₂ は届かない** (どの構造でも u ≠ p₁ + p₂)。 -/
theorem printed_56_2_not_reached {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    ¬ Real2 p₁ p₂ (p₁ + p₂) := by
  rw [real2_eq_iff hp₁.le hp₂.le]
  rintro (⟨e, -⟩ | ⟨e, -⟩) <;> linarith

/-- 仮定 p₁ < 1 は落とせない: p₁ = 1、p₂ = 1/2 では M2 = 1 だが、u = 1 となる構造は無い
(a₂h が整合で e/a₂h = 1/2 なら e は確実でない)。 -/
theorem real2_edge_one : M2 1 (1/2) = 1 ∧ ¬ Real2 1 (1/2) 1 := by
  constructor
  · unfold M2; norm_num
  · rintro ⟨c₁, c₂, hc₁, hc₂, hR⟩
    obtain ⟨-, -, -, -, -, h5⟩ := (realized_iff_five hc₁ hc₂).mp hR
    linarith

/-- 仮定 p₁ + p₂ > 0 は落とせない: p₁ = p₂ = 0 では u = 0 となる構造がある (「0 < u」が偽)。 -/
theorem real2_edge_zero : Real2 0 0 0 := by
  refine ⟨1/2, 1/2, by norm_num, by norm_num,
    (realized_iff_five (by norm_num) (by norm_num)).mpr ⟨by norm_num, by norm_num, ?_⟩⟩
  unfold Five
  norm_num

/-! ## § 2 (56.3): c₂ を消去する -/

/-- (56.3) 読み A (c₂ も p₂ も未知): c₁, p₁ と e/ā₁ā₂h = 0 を満たし e/h = u の構造がある。 -/
def Real3A (c₁ p₁ u : ℝ) : Prop := ∃ c₂ p₂ : ℝ, 0 < c₂ ∧ Realized c₁ c₂ p₁ p₂ u

def Real3ACons (c₁ p₁ u : ℝ) : Prop := ∃ c₂ p₂ : ℝ, 0 < c₂ ∧ RealizedCons c₁ c₂ p₁ p₂ u

/-- (56.3) 読み B (頁の文: c₂ だけ未知): c₁, p₁, p₂ と e/ā₁ā₂h = 0 を満たし e/h = u の構造がある。 -/
def Real3B (c₁ p₁ p₂ u : ℝ) : Prop := ∃ c₂ : ℝ, 0 < c₂ ∧ Realized c₁ c₂ p₁ p₂ u

def Real3BCons (c₁ p₁ p₂ u : ℝ) : Prop := ∃ c₂ : ℝ, 0 < c₂ ∧ RealizedCons c₁ c₂ p₁ p₂ u

/-- **(56.3) 問い 2 (読み A)**: 0 < c₁、0 ⩽ p₁ ⩽ 1 のとき、構造がある ⇔ c₁p₁ ⩽ u ⩽ 1 − c₁(1 − p₁)。
印刷の限界ちょうどで、これ以上狭められない。 -/
theorem real3A_iff {c₁ p₁ u : ℝ} (hc₁ : 0 < c₁) (hp₁ : 0 ≤ p₁) (hp₁' : p₁ ≤ 1) :
    Real3A c₁ p₁ u ↔ (c₁ * p₁ ≤ u ∧ u ≤ 1 - c₁ * (1 - p₁)) := by
  constructor
  · rintro ⟨c₂, p₂, hc₂, hR⟩
    obtain ⟨-, -, ⟨h1, -⟩, -, h4, -⟩ := (realized_iff_five hc₁ hc₂).mp hR
    exact ⟨h1, h4⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨c₂, p₂, hc₂, hp₂, hF, -⟩ := exists_56_3A hc₁.le hp₁ hp₁' h1 h2
    exact ⟨c₂, p₂, hc₂, (realized_iff_five hc₁ hc₂).mpr ⟨hp₁', hp₂, hF⟩⟩

/-- **(56.3) 問い 3 (読み A)**: ā₁ā₂h も整合な構造がある ⇔ c₁p₁ ⩽ u < 1 − c₁(1 − p₁)。上限
1 − c₁ + c₁p₁ は、与件が c₁, p₁ だけの場合にも、ā₁ā₂h が整合な構造では届かない。 -/
theorem real3A_cons_iff {c₁ p₁ u : ℝ} (hc₁ : 0 < c₁) (hp₁ : 0 ≤ p₁) (hp₁' : p₁ ≤ 1) :
    Real3ACons c₁ p₁ u ↔ (c₁ * p₁ ≤ u ∧ u < 1 - c₁ * (1 - p₁)) := by
  constructor
  · rintro ⟨c₂, p₂, hc₂, hR⟩
    obtain ⟨-, -, ⟨⟨h1, -⟩, -⟩, hs1, -⟩ := (realizedCons_iff_five hc₁ hc₂).mp hR
    exact ⟨h1, hs1⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨c₂, p₂, hc₂, hp₂, hF, hS⟩ := exists_56_3A hc₁.le hp₁ hp₁' h1 h2.le
    exact ⟨c₂, p₂, hc₂, (realizedCons_iff_five hc₁ hc₂).mpr ⟨hp₁', hp₂, hF, hS h2⟩⟩

/-- (56.3) 読み A の下端: ā₁ā₂h が整合な構造で e/h = c₁p₁ となる ⇔ c₁ < 1。 -/
theorem lower_56_3A_cons_iff {c₁ p₁ : ℝ} (hc₁ : 0 < c₁) (hp₁ : 0 ≤ p₁) (hp₁' : p₁ ≤ 1) :
    Real3ACons c₁ p₁ (c₁ * p₁) ↔ c₁ < 1 := by
  rw [real3A_cons_iff hc₁ hp₁ hp₁']
  constructor
  · rintro ⟨-, h⟩
    linarith
  · intro h
    exact ⟨le_refl _, by linarith⟩

/-- **(56.3) 問い 2 (読み B; 頁の文)**: 0 < c₁、0 ⩽ p₁ ⩽ 1、0 < p₂ < 1 のとき、構造がある ⇔
c₁p₁ ⩽ u ⩽ 1 − c₁(1 − p₁)、u ⩽ p₂ + c₁p₁(1 − p₂)、0 < u < 1。三つ目の上限は印刷に無い。 -/
theorem real3B_iff {c₁ p₁ p₂ u : ℝ} (hc₁ : 0 < c₁) (hp₁ : 0 ≤ p₁) (hp₁' : p₁ ≤ 1)
    (hp₂ : 0 < p₂) (hp₂' : p₂ < 1) :
    Real3B c₁ p₁ p₂ u ↔ (c₁ * p₁ ≤ u ∧ u ≤ 1 - c₁ * (1 - p₁)
      ∧ u ≤ p₂ + c₁ * p₁ * (1 - p₂) ∧ 0 < u ∧ u < 1) := by
  constructor
  · rintro ⟨c₂, hc₂, hR⟩
    obtain ⟨-, -, hF⟩ := (realized_iff_five hc₁ hc₂).mp hR
    obtain ⟨k1, k2⟩ := pos_lt_one_56_3B hc₂ hp₂ hp₂' hF
    have k3 := narrow_56_3B hp₂.le hp₂'.le hF
    obtain ⟨⟨h1, -⟩, -, h4, -⟩ := hF
    exact ⟨h1, h4, k3, k1, k2⟩
  · rintro ⟨h1, h2, h3, hu, hu'⟩
    obtain ⟨c₂, hc₂, hF, -⟩ :=
      exists_c2_56_3B (mul_nonneg hc₁.le hp₁) hp₂ h1 h2 h3 hu hu'
    exact ⟨c₂, hc₂, (realized_iff_five hc₁ hc₂).mpr ⟨hp₁', hp₂'.le, hF⟩⟩

/-- **(56.3) 問い 3 (読み B)**: ā₁ā₂h も整合な構造がある ⇔ c₁p₁ ⩽ u、u < 1 − c₁(1 − p₁)、
u < p₂ + c₁p₁(1 − p₂)、0 < u。二つの上限はどちらも届かない。 -/
theorem real3B_cons_iff {c₁ p₁ p₂ u : ℝ} (hc₁ : 0 < c₁) (hp₁ : 0 ≤ p₁) (hp₁' : p₁ ≤ 1)
    (hp₂ : 0 < p₂) (hp₂' : p₂ < 1) :
    Real3BCons c₁ p₁ p₂ u ↔ (c₁ * p₁ ≤ u ∧ u < 1 - c₁ * (1 - p₁)
      ∧ u < p₂ + c₁ * p₁ * (1 - p₂) ∧ 0 < u) := by
  constructor
  · rintro ⟨c₂, hc₂, hR⟩
    obtain ⟨-, -, hF, hs1, hs2⟩ := (realizedCons_iff_five hc₁ hc₂).mp hR
    obtain ⟨k1, -⟩ := pos_lt_one_56_3B hc₂ hp₂ hp₂' hF
    have k3 := narrow_56_3B_strict hp₂ hp₂'.le hF hs2
    exact ⟨hF.1.1, hs1, k3, k1⟩
  · rintro ⟨h1, h2, h3, hu⟩
    have hB : 0 ≤ c₁ * (1 - p₁) := mul_nonneg hc₁.le (by linarith)
    obtain ⟨c₂, hc₂, hF, hS⟩ :=
      exists_c2_56_3B (mul_nonneg hc₁.le hp₁) hp₂ h1 h2.le h3.le hu (by linarith)
    exact ⟨c₂, hc₂, (realizedCons_iff_five hc₁ hc₂).mpr ⟨hp₁', hp₂'.le, hF, hS h2 h3⟩⟩

/-- **読み B では印刷の限界 (56.3) が狭められる例**: c₁ = p₁ = 1/2、p₂ = 1/10。印刷の上限
1 − c₁ + c₁p₁ = 3/4 は、p₂ を問わなければ起こる (読み A) が、p₂ = 1/10 が与件なら起こらない
(加わる上限は p₂ + c₁p₁(1 − p₂) = 13/40)。 -/
theorem printed_56_3_narrowed_example :
    Real3A (1/2) (1/2) (3/4) ∧ ¬ Real3B (1/2) (1/2) (1/10) (3/4)
      ∧ ((1/10 : ℝ) + 1/2 * (1/2) * (1 - 1/10) = 13/40) := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [real3A_iff (by norm_num) (by norm_num) (by norm_num)]
    constructor <;> norm_num
  · rw [real3B_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rintro ⟨-, -, h3, -, -⟩
    norm_num at h3

/-- 読み B で p₁ = 0 のとき、印刷の下限 c₁p₁ = 0 は届かない (a₂h が整合で p₂ > 0 なら u > 0)。 -/
theorem lower_56_3B_not_reached {c₁ p₂ : ℝ} (hc₁ : 0 < c₁) (hp₂ : 0 < p₂) (hp₂' : p₂ < 1) :
    ¬ Real3B c₁ 0 p₂ (c₁ * 0) := by
  rw [real3B_iff hc₁ (le_refl _) zero_le_one hp₂ hp₂']
  rintro ⟨-, -, -, hu, -⟩
  simp at hu

/-- 仮定 0 < p₂ は落とせない: p₂ = 0 なら u = c₁p₁ に決まる (限界は一点になる)。 -/
theorem real3B_p2_zero {c₁ p₁ u : ℝ} (hc₁ : 0 < c₁) (h : Real3B c₁ p₁ 0 u) : u = c₁ * p₁ := by
  obtain ⟨c₂, hc₂, hR⟩ := h
  obtain ⟨-, -, ⟨h1, -⟩, h3, -, -⟩ := (realized_iff_five hc₁ hc₂).mp hR
  linarith

/-- 仮定 p₂ < 1 は落とせない: p₂ = 1 では u = 1 となる構造がある (c₁ = 1/2、p₁ = 1、c₂ = 1)。 -/
theorem real3B_p2_one : Real3B (1/2) 1 1 1 := by
  refine ⟨1, one_pos, (realized_iff_five (by norm_num) one_pos).mpr ⟨le_refl _, le_refl _, ?_⟩⟩
  unfold Five
  norm_num

/-! ## § 3 (56.4): p₂ を消去する -/

/-- (56.4) の与件 (c₁, p₁, c₂、e/ā₁ā₂h = 0) を満たし e/h = u の構造がある。 -/
def Real4 (c₁ p₁ c₂ u : ℝ) : Prop := ∃ p₂ : ℝ, Realized c₁ c₂ p₁ p₂ u

def Real4Cons (c₁ p₁ c₂ u : ℝ) : Prop := ∃ p₂ : ℝ, RealizedCons c₁ c₂ p₁ p₂ u

/-- **(56.4) 問い 2**: 0 < c₁、0 < c₂、0 ⩽ p₁ ⩽ 1 のとき、構造がある ⇔ c₂ ⩽ 1、
c₁p₁ ⩽ u ⩽ c₁p₁ + c₂、u ⩽ 1 − c₁(1 − p₁)。印刷の限界 (二行目を u の上界と読む) ちょうどで、
これ以上狭められない。 -/
theorem real4_iff {c₁ c₂ p₁ u : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp₁ : 0 ≤ p₁)
    (hp₁' : p₁ ≤ 1) :
    Real4 c₁ p₁ c₂ u
      ↔ (c₂ ≤ 1 ∧ c₁ * p₁ ≤ u ∧ u ≤ c₁ * p₁ + c₂ ∧ u ≤ 1 - c₁ * (1 - p₁)) := by
  constructor
  · rintro ⟨p₂, hR⟩
    obtain ⟨-, k2, hF⟩ := (realized_iff_five hc₁ hc₂).mp hR
    exact forward_56_4 hc₂.le k2 hF
  · rintro ⟨k, h1, h2, h3⟩
    obtain ⟨p₂, hp₂, hF, -⟩ := exists_p2_56_4 (mul_nonneg hc₁.le hp₁)
      (mul_nonneg hc₁.le (by linarith)) hc₂ k h1 h2 h3
    exact ⟨p₂, (realized_iff_five hc₁ hc₂).mpr ⟨hp₁', hp₂, hF⟩⟩

/-- **(56.4) 問い 3**: ā₁ā₂h も整合な構造がある ⇔ c₂ < 1、c₁p₁ ⩽ u ⩽ c₁p₁ + c₂、
u < 1 − c₁(1 − p₁)。上限 1 − c₁ + c₁p₁ は届かない。 -/
theorem real4_cons_iff {c₁ c₂ p₁ u : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp₁ : 0 ≤ p₁)
    (hp₁' : p₁ ≤ 1) :
    Real4Cons c₁ p₁ c₂ u
      ↔ (c₂ < 1 ∧ c₁ * p₁ ≤ u ∧ u ≤ c₁ * p₁ + c₂ ∧ u < 1 - c₁ * (1 - p₁)) := by
  constructor
  · rintro ⟨p₂, hR⟩
    obtain ⟨-, k2, hF, hs1, hs2⟩ := (realizedCons_iff_five hc₁ hc₂).mp hR
    obtain ⟨-, h1, h2, -⟩ := forward_56_4 hc₂.le k2 hF
    obtain ⟨⟨-, g2⟩, -⟩ := hF
    exact ⟨by linarith, h1, h2, hs1⟩
  · rintro ⟨k, h1, h2, h3⟩
    obtain ⟨p₂, hp₂, hF, hS⟩ := exists_p2_56_4 (mul_nonneg hc₁.le hp₁)
      (mul_nonneg hc₁.le (by linarith)) hc₂ k.le h1 h2 h3.le
    exact ⟨p₂, (realizedCons_iff_five hc₁ hc₂).mpr ⟨hp₁', hp₂, hF, hS k h3⟩⟩

/-- (56.4) の上端 c₁p₁ + c₂: ā₁ā₂h が整合な構造で届く ⇔ c₁ + c₂ < 1 (B74 の和の上限と同じ形)。 -/
theorem upper_56_4_cons_iff {c₁ c₂ p₁ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp₁ : 0 ≤ p₁)
    (hp₁' : p₁ ≤ 1) : Real4Cons c₁ p₁ c₂ (c₁ * p₁ + c₂) ↔ c₁ + c₂ < 1 := by
  rw [real4_cons_iff hc₁ hc₂ hp₁ hp₁']
  constructor
  · rintro ⟨-, -, -, h⟩
    linarith
  · intro h
    exact ⟨by linarith, by linarith, le_refl _, by linarith⟩

/-- (56.4) の下端 c₁p₁: ā₁ā₂h が整合な構造で届く ⇔ c₁ < 1 かつ c₂ < 1。 -/
theorem lower_56_4_cons_iff {c₁ c₂ p₁ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp₁ : 0 ≤ p₁)
    (hp₁' : p₁ ≤ 1) : Real4Cons c₁ p₁ c₂ (c₁ * p₁) ↔ (c₁ < 1 ∧ c₂ < 1) := by
  rw [real4_cons_iff hc₁ hc₂ hp₁ hp₁']
  constructor
  · rintro ⟨k, -, -, h⟩
    exact ⟨by linarith, k⟩
  · rintro ⟨k1, k2⟩
    exact ⟨k2, le_refl _, by linarith, by linarith⟩

/-! ## § 4 構造の上の七つの文字 (B68 の eq_i〜eq_vi を構造の欄で書き直したもの) -/

section Letters

variable {S : Ops}

/-- 連言の結合 (xy)z ≡ x(yz) (公理 (iii) と (12): subst_taut_s)。 -/
theorem assoc3_s (hS : Boole.SysK S) (x y z h : S.P) (hc : S.cons h) :
    S.pr (S.and_ (S.and_ x y) z) h = S.pr (S.and_ x (S.and_ y z)) h :=
  subst_taut_s hS (Form.conj (Form.conj (.var 0) (.var 1)) (.var 2))
    (Form.conj (.var 0) (Form.conj (.var 1) (.var 2)))
    (fun n => match n with | 0 => x | 1 => y | _ => z) h hc
    (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
          simp [evalB, h0, h1, h2])

/-- 連言の結合と交換 (xz)y ≡ x(yz)。 -/
theorem swap23_s (hS : Boole.SysK S) (x y z h : S.P) (hc : S.cons h) :
    S.pr (S.and_ (S.and_ x z) y) h = S.pr (S.and_ x (S.and_ y z)) h :=
  subst_taut_s hS (Form.conj (Form.conj (.var 0) (.var 2)) (.var 1))
    (Form.conj (.var 0) (Form.conj (.var 1) (.var 2)))
    (fun n => match n with | 0 => x | 1 => y | _ => z) h hc
    (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
          simp [evalB, h0, h1, h2])

/-- 三つ組の第三項で分ける: x(yz)/h + x(yz̄)/h = xy/h。 -/
theorem split_third_s (hS : Boole.SysK S) (x y z h : S.P) (hc : S.cons h) :
    S.pr (S.and_ x (S.and_ y z)) h + S.pr (S.and_ x (S.and_ y (S.not_ z))) h
      = S.pr (S.and_ x y) h := by
  have e := (noX_of_sysK hS).def_IX (S.and_ x y) z h
  rw [assoc3_s hS x y (S.not_ z) h hc, assoc3_s hS x y z h hc] at e
  linarith

/-- 三つ組の第二項で分ける: x(yz)/h + x(ȳz)/h = xz/h。 -/
theorem split_second_s (hS : Boole.SysK S) (x y z h : S.P) (hc : S.cons h) :
    S.pr (S.and_ x (S.and_ y z)) h + S.pr (S.and_ x (S.and_ (S.not_ y) z)) h
      = S.pr (S.and_ x z) h := by
  have e := (noX_of_sysK hS).def_IX (S.and_ x z) y h
  rw [swap23_s hS x (S.not_ y) z h hc, swap23_s hS x y z h hc] at e
  linarith

/-- 第一項で分ける: xw/h + x̄w/h = w/h (Def. IX と Def. X の両形)。 -/
theorem split_first_s (hS : Boole.SysK S) (x w h : S.P) :
    S.pr (S.and_ x w) h + S.pr (S.and_ (S.not_ x) w) h = S.pr w h := by
  have e := (noX_of_sysK hS).def_IX w x h
  rw [conj_comm_s hS w (S.not_ x) h, conj_comm_s hS w x h] at e
  linarith

/-- **構造の上の七つの文字**: 公理 13 本と (56) の与件を満たすどの構造でも、
λ = ea₁a₂/h, μ = ēa₁a₂/h, ν = ea₁ā₂/h, ρ = ēa₁ā₂/h, σ = eā₁a₂/h, τ = ēā₁a₂/h, υ = ēā₁ā₂/h は
0 以上で、a := c₁p₁, b := c₂p₂, c := e/h, d := c₁, e := c₂ の (i.)–(vi.) を満たす。
さらに λ + μ = a₁a₂/h、υ = ā₁ā₂/h。 -/
theorem letters_of_dataS (hS : Boole.SysK S) {a₁ a₂ e h : S.P} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂) :
    ∃ lam mu nu rho sig tau ups : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧ 0 ≤ nu ∧ 0 ≤ rho ∧ 0 ≤ sig ∧ 0 ≤ tau
      ∧ 0 ≤ ups ∧ Eqs lam mu nu rho sig tau ups (c₁ * p₁) (c₂ * p₂) (S.pr e h) c₁ c₂
      ∧ lam + mu = S.pr (S.and_ a₁ a₂) h
      ∧ ups = S.pr (S.and_ (S.not_ a₁) (S.not_ a₂)) h := by
  have hN := noX_of_sysK hS
  have hXl := xl_of_sysK hS
  obtain ⟨hc, rfl, rfl, rfl, rfl, hx⟩ := hd
  have z : S.pr (S.and_ e (S.and_ (S.not_ a₁) (S.not_ a₂))) h = 0 := by
    rw [hXl, hx, zero_mul]
  have d1 := hN.def_IX e a₁ h
  have x1 := hXl e a₁ h
  have x2 := hXl e a₂ h
  have t1 := split_third_s hS e a₁ a₂ h hc
  have t2 := split_second_s hS e a₁ a₂ h hc
  have t3 := split_third_s hS e (S.not_ a₁) a₂ h hc
  have f1 := split_first_s hS e a₁ h
  have t4 := split_third_s hS (S.not_ e) a₁ a₂ h hc
  have f2 := split_first_s hS e a₂ h
  have t5 := split_second_s hS (S.not_ e) a₁ a₂ h hc
  have one := compl_law hS a₁ h hc
  have f3 := split_first_s hS e (S.not_ a₁) h
  have t6 := split_third_s hS (S.not_ e) (S.not_ a₁) a₂ h hc
  have f4 := split_first_s hS e (S.and_ a₁ a₂) h
  have f5 := split_first_s hS e (S.and_ (S.not_ a₁) (S.not_ a₂)) h
  have hE : Eqs (S.pr (S.and_ e (S.and_ a₁ a₂)) h) (S.pr (S.and_ (S.not_ e) (S.and_ a₁ a₂)) h)
      (S.pr (S.and_ e (S.and_ a₁ (S.not_ a₂))) h)
      (S.pr (S.and_ (S.not_ e) (S.and_ a₁ (S.not_ a₂))) h)
      (S.pr (S.and_ e (S.and_ (S.not_ a₁) a₂)) h)
      (S.pr (S.and_ (S.not_ e) (S.and_ (S.not_ a₁) a₂)) h)
      (S.pr (S.and_ (S.not_ e) (S.and_ (S.not_ a₁) (S.not_ a₂))) h)
      (S.pr a₁ h * S.pr e (S.and_ a₁ h)) (S.pr a₂ h * S.pr e (S.and_ a₂ h)) (S.pr e h)
      (S.pr a₁ h) (S.pr a₂ h) := by
    unfold Eqs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  exact ⟨_, _, _, _, _, _, _, hN.range_lo _ _, hN.range_lo _ _, hN.range_lo _ _,
    hN.range_lo _ _, hN.range_lo _ _, hN.range_lo _ _, hN.range_lo _ _, hE, f4, by linarith⟩

end Letters

/-! ## § 5 (56.5): 独立 a₁/a₂h = a₁/h -/

/-- (56.5) の与件 (四つの与件、e/ā₁ā₂h = 0、独立 a₁/a₂h = a₁/h) を満たし e/h = u の構造がある。 -/
def Real5 (c₁ c₂ p₁ p₂ u : ℝ) : Prop :=
  ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂
    ∧ S.pr a₁ (S.and_ a₂ h) = S.pr a₁ h ∧ S.pr e h = u

/-- 同じく、ā₁ā₂h も整合な構造がある。 -/
def Real5Cons (c₁ c₂ p₁ p₂ u : ℝ) : Prop :=
  ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂
    ∧ S.pr a₁ (S.and_ a₂ h) = S.pr a₁ h ∧ S.pr e h = u
    ∧ S.cons (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h)

/-- 世界 0・1 (λ・μ) が a₁a₂。 -/
theorem s_A₁A₂ (lam mu nu rho sig tau ups : ℝ) :
    wsum (w7 lam mu nu rho sig tau ups) (A₁ ∩ (A₂ ∩ Finset.univ)) = lam + mu := by
  rw [wsum7]; simp [w7, A₁, A₂]

/-- **独立のもとで、どの構造でも `Lim5`**: 公理 13 本と与件と a₁/a₂h = a₁/h を満たす構造では、
u = e/h は六つの不等式を満たし、υ = ā₁ā₂/h = (1 − c₁)(1 − c₂)。 -/
theorem lim5_of_indep {S : Ops} (hS : Boole.SysK S) {a₁ a₂ e h : S.P} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂)
    (hind : S.pr a₁ (S.and_ a₂ h) = S.pr a₁ h) :
    Lim5 c₁ c₂ p₁ p₂ (S.pr e h)
      ∧ S.pr (S.and_ (S.not_ a₁) (S.not_ a₂)) h = (1 - c₁) * (1 - c₂) := by
  obtain ⟨lam, mu, nu, rho, sig, tau, ups, n1, n2, n3, n4, n5, n6, -, hE, h7, hups⟩ :=
    letters_of_dataS hS hd
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hE
  have x := xl_of_sysK hS a₁ a₂ h
  rw [hind, hd.2.1, hd.2.2.1] at x
  rw [x] at h7
  refine ⟨lim5_of_letters h1 h2 h3 h4 h5 h7 n1 n2 n3 n4 n5 n6, ?_⟩
  rw [← hups]
  linarith

/-- **(56.5) 問い 2**: 0 < c₁、0 < c₂ のとき、(56.5) の与件を満たし e/h = u の構造がある ⇔ `Lim5`
(max(c₁p₁, c₂p₂, c₁p₁ + c₂p₂ − c₁c₂) ⩽ u ⩽ min(c₁p₁ + c₂p₂, c₂p₂ + c₁(1 − c₂), c₁p₁ + c₂(1 − c₁)))。 -/
theorem real5_iff {c₁ c₂ p₁ p₂ u : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Real5 c₁ c₂ p₁ p₂ u ↔ Lim5 c₁ c₂ p₁ p₂ u := by
  constructor
  · rintro ⟨S, a₁, a₂, e, h, hS, hD, hind, rfl⟩
    exact (lim5_of_indep hS hD hind).1
  · intro hL
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, -, -⟩ := letters_of_lim5 hc₁ hc₂ hL
    have hE : Eqs (c₁ * p₁ + c₂ * p₂ - u) (c₁ * c₂ - c₁ * p₁ - c₂ * p₂ + u) (u - c₂ * p₂)
        (c₁ - c₁ * c₂ + c₂ * p₂ - u) (u - c₁ * p₁) (c₂ - c₁ * c₂ + c₁ * p₁ - u)
        ((1 - c₁) * (1 - c₂)) (c₁ * p₁) (c₂ * p₂) u c₁ c₂ := by
      rw [eqs_iff_param]
      refine ⟨rfl, rfl, rfl, by ring, by ring, by ring⟩
    obtain ⟨hS, hD, hu, -⟩ := seven_model n1 n2 n3 n4 n5 n6 n7 hE hc₁.ne' hc₂.ne'
    refine ⟨_, A₁, A₂, Ev, Finset.univ, hS, hD, ?_, hu⟩
    have e1 : wpr (w7 (c₁ * p₁ + c₂ * p₂ - u) (c₁ * c₂ - c₁ * p₁ - c₂ * p₂ + u) (u - c₂ * p₂)
        (c₁ - c₁ * c₂ + c₂ * p₂ - u) (u - c₁ * p₁) (c₂ - c₁ * c₂ + c₁ * p₁ - u)
        ((1 - c₁) * (1 - c₂))) A₁ Finset.univ = c₁ := hD.2.1
    show wpr _ A₁ (A₂ ∩ Finset.univ) = wpr _ A₁ Finset.univ
    rw [e1]
    unfold wpr
    rw [s_A₁A₂, s_A₂]
    have hnum : c₁ * p₁ + c₂ * p₂ - u + (c₁ * c₂ - c₁ * p₁ - c₂ * p₂ + u) = c₁ * c₂ := by ring
    have hden : c₁ * p₁ + c₂ * p₂ - u + (c₁ * c₂ - c₁ * p₁ - c₂ * p₂ + u) + (u - c₁ * p₁)
        + (c₂ - c₁ * c₂ + c₁ * p₁ - u) = c₂ := by ring
    rw [hden, hnum]
    exact mul_div_cancel_right₀ c₁ hc₂.ne'

/-- **(56.5) 問い 3**: 0 < c₁、0 < c₂ のとき、ā₁ā₂h も整合な構造がある ⇔ `Lim5` かつ c₁ < 1、
c₂ < 1。ā₁ā₂h の整合は与件 c₁, c₂ だけで決まり、u によらない (届かない端は生じない)。 -/
theorem real5_cons_iff {c₁ c₂ p₁ p₂ u : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Real5Cons c₁ c₂ p₁ p₂ u ↔ (Lim5 c₁ c₂ p₁ p₂ u ∧ c₁ < 1 ∧ c₂ < 1) := by
  constructor
  · rintro ⟨S, a₁, a₂, e, h, hS, hD, hind, rfl, hcq⟩
    obtain ⟨hL, hups⟩ := lim5_of_indep hS hD hind
    have hN := noX_of_sysK hS
    have hq0 := hN.pos_src _ _ hcq
    have hqpos : 0 < S.pr (S.and_ (S.not_ a₁) (S.not_ a₂)) h :=
      lt_of_le_of_ne (hN.range_lo _ _) (Ne.symm hq0)
    rw [hups] at hqpos
    obtain ⟨-, -, -, -, -, -, -, k1, k2⟩ := letters_of_lim5 hc₁ hc₂ hL
    refine ⟨hL, ?_, ?_⟩
    · by_contra hn
      have e0 : 1 - c₁ = 0 := by linarith [not_lt.mp hn]
      rw [e0, zero_mul] at hqpos
      exact lt_irrefl _ hqpos
    · by_contra hn
      have e0 : 1 - c₂ = 0 := by linarith [not_lt.mp hn]
      rw [e0, mul_zero] at hqpos
      exact lt_irrefl _ hqpos
  · rintro ⟨hL, k1, k2⟩
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, -, -⟩ := letters_of_lim5 hc₁ hc₂ hL
    have hE : Eqs (c₁ * p₁ + c₂ * p₂ - u) (c₁ * c₂ - c₁ * p₁ - c₂ * p₂ + u) (u - c₂ * p₂)
        (c₁ - c₁ * c₂ + c₂ * p₂ - u) (u - c₁ * p₁) (c₂ - c₁ * c₂ + c₁ * p₁ - u)
        ((1 - c₁) * (1 - c₂)) (c₁ * p₁) (c₂ * p₂) u c₁ c₂ := by
      rw [eqs_iff_param]
      refine ⟨rfl, rfl, rfl, by ring, by ring, by ring⟩
    obtain ⟨hS, hD, hu, hcons⟩ := seven_model n1 n2 n3 n4 n5 n6 n7 hE hc₁.ne' hc₂.ne'
    refine ⟨_, A₁, A₂, Ev, Finset.univ, hS, hD, ?_, hu, ?_⟩
    swap
    · exact hcons.mpr (mul_pos (by linarith) (by linarith))
    have e1 : wpr (w7 (c₁ * p₁ + c₂ * p₂ - u) (c₁ * c₂ - c₁ * p₁ - c₂ * p₂ + u) (u - c₂ * p₂)
        (c₁ - c₁ * c₂ + c₂ * p₂ - u) (u - c₁ * p₁) (c₂ - c₁ * c₂ + c₁ * p₁ - u)
        ((1 - c₁) * (1 - c₂))) A₁ Finset.univ = c₁ := hD.2.1
    show wpr _ A₁ (A₂ ∩ Finset.univ) = wpr _ A₁ Finset.univ
    rw [e1]
    unfold wpr
    rw [s_A₁A₂, s_A₂]
    have hnum : c₁ * p₁ + c₂ * p₂ - u + (c₁ * c₂ - c₁ * p₁ - c₂ * p₂ + u) = c₁ * c₂ := by ring
    have hden : c₁ * p₁ + c₂ * p₂ - u + (c₁ * c₂ - c₁ * p₁ - c₂ * p₂ + u) + (u - c₁ * p₁)
        + (c₂ - c₁ * c₂ + c₁ * p₁ - u) = c₂ := by ring
    rw [hden, hnum]
    exact mul_div_cancel_right₀ c₁ hc₂.ne'

/-- **(56.5) 等号が起こる与件**: 0 < c₁、0 < c₂ のとき、独立のもとで
u = c₁p₁ + c₂p₂ − c₁c₂ となる構造がある ⇔ c₁ ⩽ p₂ ⩽ 1 かつ c₂ ⩽ p₁ ⩽ 1。 -/
theorem real5_eq_iff {c₁ c₂ p₁ p₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Real5 c₁ c₂ p₁ p₂ (c₁ * p₁ + c₂ * p₂ - c₁ * c₂)
      ↔ (c₁ ≤ p₂ ∧ p₂ ≤ 1 ∧ c₂ ≤ p₁ ∧ p₁ ≤ 1) := by
  rw [real5_iff hc₁ hc₂, lim5_lower_iff hc₁ hc₂]

/-- 独立を外すと (56.5) の下限は成り立たない: c₁ = c₂ = 4/5、p₁ = p₂ = 9/10 で、与件を満たし
u = 18/25 の構造があるが、c₁p₁ + c₂p₂ − c₁c₂ = 4/5 > 18/25。 -/
theorem indep_needed :
    Realized (4/5) (4/5) (9/10) (9/10) (18/25)
      ∧ ¬ ((4/5 : ℝ) * (9/10) + 4/5 * (9/10) - 4/5 * (4/5) ≤ 18/25) := by
  refine ⟨?_, by norm_num⟩
  rw [realized_iff_five (by norm_num) (by norm_num), five_numeric]
  norm_num

/-! ## § 6 与件 e/ā₁ā₂h = 0 を外した構造 -/

/-- 結果 e が「原因が二つとも無い」世界 6 でも起こる構造の e。 -/
def EvX : Finset W7 := {0, 2, 4, 6}

/-- **与件 e/ā₁ā₂h = 0 を外すと (56.2) と (56.4) は偽になる**: 公理 13 本を満たす構造で、Cons h、
a₁/h = a₂/h = 1/4、e/a₁h = e/a₂h = 0、e/ā₁ā₂h = 1、e/h = 1/2 のものがある。ここでは
u = 1/2 > p₁ + p₂ = 0、u = 1/2 > c₁p₁ + c₂ = 1/4。(56.3) の c₁p₁ ⩽ u ⩽ 1 − c₁ + c₁p₁
(0 ⩽ 1/2 ⩽ 3/4) は成り立っている。 -/
theorem needs_exh :
    ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ S.cons h ∧ S.pr a₁ h = 1/4 ∧ S.pr a₂ h = 1/4
      ∧ S.pr e (S.and_ a₁ h) = 0 ∧ S.pr e (S.and_ a₂ h) = 0
      ∧ S.pr e (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h) = 1 ∧ S.pr e h = 1/2 := by
  have hω : ∀ w, 0 ≤ w7 0 0 0 (1/4) 0 (1/4) (1/2) w := by
    intro w
    fin_cases w <;> simp [w7]
  have tot : wsum (w7 0 0 0 (1/4) 0 (1/4) (1/2)) Finset.univ = 1 := by
    rw [s_univ]; norm_num
  have htot : 0 < wsum (w7 0 0 0 (1/4) 0 (1/4) (1/2)) Finset.univ := by
    rw [tot]; exact one_pos
  refine ⟨M7 0 0 0 (1/4) 0 (1/4) (1/2), A₁, A₂, EvX, Finset.univ, sysK_nn hω htot, htot,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show wpr (w7 0 0 0 (1/4) 0 (1/4) (1/2)) A₁ Finset.univ = 1/4
    unfold wpr
    rw [s_A₁, tot]; norm_num
  · show wpr (w7 0 0 0 (1/4) 0 (1/4) (1/2)) A₂ Finset.univ = 1/4
    unfold wpr
    rw [s_A₂, tot]; norm_num
  · show wpr (w7 0 0 0 (1/4) 0 (1/4) (1/2)) EvX (A₁ ∩ Finset.univ) = 0
    unfold wpr
    rw [wsum7]; simp [w7, A₁, EvX]
  · show wpr (w7 0 0 0 (1/4) 0 (1/4) (1/2)) EvX (A₂ ∩ Finset.univ) = 0
    unfold wpr
    rw [wsum7]; simp [w7, A₂, EvX]
  · show wpr (w7 0 0 0 (1/4) 0 (1/4) (1/2)) EvX ((A₁ᶜ ∩ A₂ᶜ) ∩ Finset.univ) = 1
    unfold wpr
    rw [s_absent, wsum7]; simp [w7, A₁, A₂, EvX]
  · show wpr (w7 0 0 0 (1/4) 0 (1/4) (1/2)) EvX Finset.univ = 1/2
    unfold wpr
    rw [tot, wsum7]; simp [w7, EvX]

/-! ## § 7 数値例: c₁ = c₂ = 4/5、p₁ = p₂ = 9/10 -/

/-- (56.1): 構造がある ⇔ 18/25 ⩽ u ⩽ 23/25。 -/
theorem numeric_56_1 (u : ℝ) :
    Realized (4/5) (4/5) (9/10) (9/10) u ↔ (18/25 ≤ u ∧ u ≤ 23/25) := by
  rw [realized_iff_five (by norm_num) (by norm_num), five_numeric]
  constructor
  · rintro ⟨-, -, h⟩
    exact h
  · intro h
    exact ⟨by norm_num, by norm_num, h⟩

/-- (56.2): 構造がある ⇔ 0 < u ⩽ 18/19 (印刷の限界は u < 9/5)。 -/
theorem numeric_56_2 (u : ℝ) : Real2 (9/10) (9/10) u ↔ (0 < u ∧ u ≤ 18/19) := by
  rw [real2_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    M2_numeric.2]

/-- (56.3) 読み A: 構造がある ⇔ 18/25 ⩽ u ⩽ 23/25 (印刷の限界と同じ)。 -/
theorem numeric_56_3A (u : ℝ) : Real3A (4/5) (9/10) u ↔ (18/25 ≤ u ∧ u ≤ 23/25) := by
  rw [real3A_iff (by norm_num) (by norm_num) (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- (56.3) 読み B (p₂ = 9/10 も与件): 同じ 18/25 ⩽ u ⩽ 23/25 (加わる上限 243/250 は働かない)。 -/
theorem numeric_56_3B (u : ℝ) : Real3B (4/5) (9/10) (9/10) u ↔ (18/25 ≤ u ∧ u ≤ 23/25) := by
  rw [real3B_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  constructor
  · rintro ⟨h1, h2, -, -, -⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- (56.4): 構造がある ⇔ 18/25 ⩽ u ⩽ 23/25 (印刷の一行目の上限 38/25 は働かない)。 -/
theorem numeric_56_4 (u : ℝ) : Real4 (4/5) (9/10) (4/5) u ↔ (18/25 ≤ u ∧ u ≤ 23/25) := by
  rw [real4_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  constructor
  · rintro ⟨-, h1, -, h3⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- (56.5): 独立のもとで構造がある ⇔ 4/5 ⩽ u ⩽ 22/25 (印刷の限界は u > 4/5 だけ)。 -/
theorem numeric_56_5 (u : ℝ) : Real5 (4/5) (4/5) (9/10) (9/10) u ↔ (4/5 ≤ u ∧ u ≤ 22/25) := by
  rw [real5_iff (by norm_num) (by norm_num), lim5_numeric]

/-- ā₁ā₂h も整合な構造: (56.2) は u < 18/19、(56.3)・(56.4) は u < 23/25、(56.5) は変わらない。 -/
theorem numeric_cons (u : ℝ) :
    (Real2Cons (9/10) (9/10) u ↔ (0 < u ∧ u < 18/19))
      ∧ (Real3ACons (4/5) (9/10) u ↔ (18/25 ≤ u ∧ u < 23/25))
      ∧ (Real4Cons (4/5) (9/10) (4/5) u ↔ (18/25 ≤ u ∧ u < 23/25))
      ∧ (Real5Cons (4/5) (4/5) (9/10) (9/10) u ↔ (4/5 ≤ u ∧ u ≤ 22/25)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [real2_cons_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      M2_numeric.2]
  · rw [real3A_cons_iff (by norm_num) (by norm_num) (by norm_num)]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
  · rw [real4_cons_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    constructor
    · rintro ⟨-, h1, -, h3⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [real5_cons_iff (by norm_num) (by norm_num), lim5_numeric]
    constructor
    · rintro ⟨h, -, -⟩
      exact h
    · intro h
      exact ⟨h, by norm_num, by norm_num⟩

end TP15x17.VarSharp

/-! ## § 8 依存公理の検査 (外れればコンパイルが落ちる) -/

open Lean Elab Command in
run_cmd liftCoreM do
  for n in [``TP15x17.VarSharp.five_iff_LU, ``TP15x17.VarSharp.realized_iff_five,
      ``TP15x17.VarSharp.realizedCons_iff_five, ``TP15x17.VarSharp.p_nonneg_of_five,
      ``TP15x17.VarSharp.real2_iff, ``TP15x17.VarSharp.real2_cons_iff,
      ``TP15x17.VarSharp.real2_eq_iff, ``TP15x17.VarSharp.printed_56_2_not_reached,
      ``TP15x17.VarSharp.real2_edge_one, ``TP15x17.VarSharp.real2_edge_zero,
      ``TP15x17.VarSharp.real3A_iff, ``TP15x17.VarSharp.real3A_cons_iff,
      ``TP15x17.VarSharp.lower_56_3A_cons_iff, ``TP15x17.VarSharp.real3B_iff,
      ``TP15x17.VarSharp.real3B_cons_iff, ``TP15x17.VarSharp.printed_56_3_narrowed_example,
      ``TP15x17.VarSharp.lower_56_3B_not_reached, ``TP15x17.VarSharp.real3B_p2_zero,
      ``TP15x17.VarSharp.real3B_p2_one, ``TP15x17.VarSharp.real4_iff,
      ``TP15x17.VarSharp.real4_cons_iff, ``TP15x17.VarSharp.upper_56_4_cons_iff,
      ``TP15x17.VarSharp.lower_56_4_cons_iff, ``TP15x17.VarSharp.assoc3_s,
      ``TP15x17.VarSharp.swap23_s, ``TP15x17.VarSharp.split_third_s,
      ``TP15x17.VarSharp.split_second_s, ``TP15x17.VarSharp.split_first_s,
      ``TP15x17.VarSharp.letters_of_dataS, ``TP15x17.VarSharp.s_A₁A₂,
      ``TP15x17.VarSharp.lim5_of_indep, ``TP15x17.VarSharp.real5_iff,
      ``TP15x17.VarSharp.real5_cons_iff, ``TP15x17.VarSharp.real5_eq_iff,
      ``TP15x17.VarSharp.indep_needed, ``TP15x17.VarSharp.needs_exh,
      ``TP15x17.VarSharp.numeric_56_1, ``TP15x17.VarSharp.numeric_56_2,
      ``TP15x17.VarSharp.numeric_56_3A, ``TP15x17.VarSharp.numeric_56_3B,
      ``TP15x17.VarSharp.numeric_56_4, ``TP15x17.VarSharp.numeric_56_5,
      ``TP15x17.VarSharp.numeric_cons] do
    unless ← TP15x17.Variants.onlyStd n do
      throwError "{n} が Lean 標準以外の公理に依存している"

/-! # 監査クエリ (判定数には数えない) -/

#print axioms TP15x17.VarSharp.realized_iff_five
#print axioms TP15x17.VarSharp.realizedCons_iff_five
-- (56.2)
#print axioms TP15x17.VarSharp.real2_iff
#print axioms TP15x17.VarSharp.real2_cons_iff
#print axioms TP15x17.VarSharp.real2_eq_iff
#print axioms TP15x17.VarSharp.printed_56_2_not_reached
#print axioms TP15x17.VarSharp.real2_edge_one
#print axioms TP15x17.VarSharp.real2_edge_zero
-- (56.3)
#print axioms TP15x17.VarSharp.real3A_iff
#print axioms TP15x17.VarSharp.real3A_cons_iff
#print axioms TP15x17.VarSharp.lower_56_3A_cons_iff
#print axioms TP15x17.VarSharp.real3B_iff
#print axioms TP15x17.VarSharp.real3B_cons_iff
#print axioms TP15x17.VarSharp.printed_56_3_narrowed_example
#print axioms TP15x17.VarSharp.lower_56_3B_not_reached
#print axioms TP15x17.VarSharp.real3B_p2_zero
#print axioms TP15x17.VarSharp.real3B_p2_one
-- (56.4)
#print axioms TP15x17.VarSharp.real4_iff
#print axioms TP15x17.VarSharp.real4_cons_iff
#print axioms TP15x17.VarSharp.upper_56_4_cons_iff
#print axioms TP15x17.VarSharp.lower_56_4_cons_iff
-- (56.5)
#print axioms TP15x17.VarSharp.letters_of_dataS
#print axioms TP15x17.VarSharp.lim5_of_indep
#print axioms TP15x17.VarSharp.real5_iff
#print axioms TP15x17.VarSharp.real5_cons_iff
#print axioms TP15x17.VarSharp.real5_eq_iff
#print axioms TP15x17.VarSharp.indep_needed
-- 与件 e/ā₁ā₂h = 0 を外した構造
#print axioms TP15x17.VarSharp.needs_exh
-- 数値例
#print axioms TP15x17.VarSharp.numeric_56_1
#print axioms TP15x17.VarSharp.numeric_56_2
#print axioms TP15x17.VarSharp.numeric_56_3A
#print axioms TP15x17.VarSharp.numeric_56_3B
#print axioms TP15x17.VarSharp.numeric_56_4
#print axioms TP15x17.VarSharp.numeric_56_5
#print axioms TP15x17.VarSharp.numeric_cons
