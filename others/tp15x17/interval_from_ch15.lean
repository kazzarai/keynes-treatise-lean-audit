/-
# others/tp15x17/interval_from_ch15.lean — 第17章 (56.1) の区間は第15章 (51) の当てはめで出る

**比較用。docs/全数台帳 に対応する行は無く、判定数 (check_all の [3]) にも数えない。**
『確率論』の印刷行そのものではなく、同じ本の二つの印刷行 (第15章 (51) と第17章 (56.1)) を
結ぶ比較である。

## 原文 (1921 年版の頁画像 img_all/folio_160・162・163・188・189 で照合)
  第3章 §21 (i) は確率の系列を「between」という関係で順序づける。本ファイルはその順序の公理
  (Part I の phase) を引かず、「between」を脚注 1 (folio 162) どおり ≤ 2 本で読むだけにする。

  (A) folio 160 (第15章 §5): "Many probabilities, which are incapable of numerical
      measurement, can be placed nevertheless *between* numerical limits."
  (B) folio 162 (第15章 (51)): "xy/h always lies between¹ x/h and x/h + y/h − 1 and between
      y/h and x/h + y/h − 1. For xy/h = x/h − xȳ/h by (24.2), = x/h − ȳ/h . x/ȳh by X.
      Now x/ȳh lies between 0 and 1 by (2) and (3), ∴ xy/h lies between x/h and x/h − ȳ/h,
      i.e. between x/h and x/h + y/h − 1. As xy/h ≮ 0, the above limits may be replaced by
      x/h and 0, if x/h + y/h − 1 < 0."
      脚注 1: "In this and the following theorems the term 'between' includes the limits."
  (C) folio 163 (第15章 §7): "If, for instance, we are to obtain numerical limits within which
      our probability must lie, we must eliminate from the result those probabilities which
      are non-numerical. This is the general problem for solution."
  (D) folio 188–189 (第17章 (56.1)): folio 188 "(56.1). Suppose that we wish to find limits
      for the solution which are independent of y and z: then, since y ⩾ 0,
      u ⩽ c₁p₁ + c₂p₂. Again e/h = eā₁/h + ea₁/h ⩽ ā₁/h + ea₁/h ⩽ 1 − c₁ + c₁p₁ by (24.2)
      and (4). Similarly e/h ⩽ 1 − c₂ + c₂p₂. From the same equations it appears that
      e/h ⩾ c₁p₁ and ⩾ c₂p₂." folio 189 "∴ u lies between the greatest of {c₁p₁, c₂p₂}
      and the least of {c₁p₁ + c₂p₂, 1 − c₁(1 − p₁), 1 − c₂(1 − p₂)}."

  **Keynes は (56.1) で (51) を引いていない (引用は「by (24.2) and (4)」だけ)。(56.1) の
  区間が (51) から出ることは、報告者が定理にしたものである。**

## 設定 (phase16a と同じ data)
  担体は KeynesI (IProp, PrI, Cons)。a₁/h = c₁, a₂/h = c₂, e/a₁h = p₁, e/a₂h = p₂,
  e/ā₁ā₂h = 0, Cons h。u := e/h, y := ea₁a₂/h (Lean では iand e (iand a₁ a₂))。

## import について
  (51) の行 th_15_51_r033〜r037・th_15_r038・r039 は phases/keynes_part_ii_phase10e に、
  (56.1) の th_17_56_1_i は phases/keynes_part_ii_phase16a_boole_challenge にある。両ファイルは
  それぞれ自分の公理として `KeynesI.IProp` … を宣言するので、同時には import できない
  (「environment already contains 'KeynesI.itrue'」)。本ファイルは phase10e だけを import し、
  th_17_56_1_i と**同じ文**の言明 (定理 interval_56_1) を phase10e の公理の上で証明する。
  - 二つの phase の公理の宣言 (phase10e 54–123 行、phase16a 122–191 行) は注釈を除いて同一
    (phase10e は第15章の公理 (vii.) ax_vii_i を 1 本余分に持つが、本ファイルの定理は使わない:
    #print axioms に出ない)。
  - 言明の文が th_17_56_1_i の型そのものであることは、phase16a を import する付属ファイル
    others/tp15x17/statement_check_16a.lean が同じ文を `th_17_56_1_i` で閉じて確かめる。
  - phase16a を import していないので、interval_56_1 の証明が phase16a の
    th_17_56_l024_i〜l028 (l025_i・l026_i・l027_i) を使うことは構造上ありえない。加えて § 7 の
    run_cmd が、証明に現れる KeynesI の定理が (51) の行 (r033・r036・r038) と、(51) の外の段と
    して申告したもの ((1) th_13_1_i、(24) th_24_i、交換 conj_comm_i、代入原理 subst_taut) だけで
    あること、(51) の下側 r037 が現れないことを検査し、現れた定理の一覧を出力する。

## 対応表 1: 依頼の項目と定理
  | 項目 | 定理 | 言明 |
  |---|---|---|
  | 1 下限 | lower_ea_le_e, lower_cp_le_u | ea_r/h ⩽ e/h ((51) 上側 x := e, y := a_r)、c_r p_r ⩽ u |
  | 2 上限 1 − c(1 − p) | upper_eabar_le_abar, upper_split, upper_one_minus | eā_r/h ⩽ ā_r/h ((51) 上側 x := ā_r, y := e と連言の交換)、e/h = ea_r/h + eā_r/h (r033)、u ⩽ 1 − c_r + c_r p_r |
  | 3 上限 c₁p₁ + c₂p₂ | overlap_nonneg, upper_sum | y ⩾ 0 (r038, x := e, y := a₁a₂)、u = c₁p₁ + c₂p₂ − y から u ⩽ c₁p₁ + c₂p₂ |
  | 4 まとめ | interval_56_1_cited, interval_56_1 | 1〜3 の不等式だけから (56.1) (th_17_56_1_i と同じ言明) |
  | 5 (51) 下側・重なりの上限 | lower_side_a1a2, interval_56_1_without_lower_side, overlap_le_min | a₁a₂/h ⩾ c₁ + c₂ − 1 は (56.1) に要らない、y ⩽ min(c₁p₁, c₂p₂) |
  | 6 数値例 | numeric_half, numeric_half_i | c₁ = c₂ = p₁ = p₂ = 1/2 で 1/4 ⩽ u, u ⩽ 3/4, u ⩽ 1/2 |

## 対応表 2: (56.1) の五つの不等式と (51) の成分
  | (56.1) の不等式 | 台帳行 | (51) の成分 | 代入 | (51) の外で要るもの |
  |---|---|---|---|---|
  | u ⩾ c₁p₁ | ch17-027 | 上側 xy/h ⩽ x/h (r036.2) | x := e, y := a₁ | ea₁/h = c₁p₁ (Def. X 左形) |
  | u ⩾ c₂p₂ | ch17-028 | 上側 (r036.2) | x := e, y := a₂ | ea₂/h = c₂p₂ (Def. X 左形) |
  | u ⩽ 1 − c₁(1 − p₁) | ch17-025 | 上側 (r036.2) と証明の第一行 r033 | r036: x := ā₁, y := e; r033: x := e, y := a₁ | 連言の交換 ā₁e ≡ eā₁ (公理 (iii) と (12); conj_comm_i)、(1) a₁/h + ā₁/h = 1、Def. X 左形 |
  | u ⩽ 1 − c₂(1 − p₂) | ch17-026 | 同上 | a₁ を a₂ に | 同上 |
  | u ⩽ c₁p₁ + c₂p₂ | ch17-024 | r038 (xy/h ≮ 0) | x := e, y := a₁a₂ | u = c₁p₁ + c₂p₂ − y (ch17-022: (24)・代入原理・e/ā₁ā₂h = 0・Def. X 左形) |
  (51) の下側 x/h + y/h − 1 ⩽ xy/h はどの不等式にも使わない (lower_side_a1a2 は区間の外の言明)。
  重なり y の上限 y ⩽ c_r p_r は (51) 上側 x := ea_r, y := a_s ((s ≠ r)) と連言の結合・交換から。

## 依存公理 (各定理の #print axioms の全文はファイル末尾の出力)
  KeynesI の担体の定数 (IProp, PrI, iand, inot, ior, iiff, itrue, Cons) と公理
  def_IX_i, def_X_left_i, def_X_right_i, ax_range_lo_i, ax_range_hi_i, ax_iii_taut, cons_of_pos、
  Lean 標準 (propext, Classical.choice, Quot.sound) のほかは出ない。ax_vii_i・def_XI_i・
  def_VIII_i・def_VIII_i_src・cons_true・cons_of_pos_src・cons_iff_taut は出ない。
  def_X_left_i は (51) の証明の第二行 r034「by X.」から (51) の行そのものに入っている。

## 実行方法
  check_all は phase10e (と付属ファイル用の phase16a) を -R . -o で一時ディレクトリに olean に
  し、LEAN_PATH に足してから lake env lean で本ファイルを検査する。
-/

import phases.keynes_part_ii_phase10e

namespace TP15x17

open KeynesI

/-! ## § 1 下限: (51) の上側 xy/h ⩽ x/h (x := e, y := a_r) -/

/-- **項目 1 (前半)**: ea/h ⩽ e/h。(51) の上側 (th_15_51_r036 の第二成分) に x := e, y := a を
入れたもの。a := a₁, a₂ の両方に使う。 -/
theorem lower_ea_le_e (a e h : IProp) : PrI (iand e a) h ≤ PrI e h :=
  (th_15_51_r036 e a h).2

/-- 乗法 (Def. X 左形) による書き換え ea/h = e/ah . a/h。(51) の外の段。 -/
theorem mult_ea (a e h : IProp) (c p : ℝ) (hc : PrI a h = c) (hp : PrI e (iand a h) = p) :
    PrI (iand e a) h = c * p := by
  rw [def_X_left_i e a h, hp, hc, mul_comm]

/-- **項目 1**: c₁p₁ ⩽ u と c₂p₂ ⩽ u。(51) 上側 (x := e, y := a_r) と乗法 mult_ea から。
乗法で ea_r/h = c_r p_r と書き換える段は (51) の外 (Keynes の「From the same equations」も
この段を引かない)。 -/
theorem lower_cp_le_u (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u) :
    c₁ * p₁ ≤ u ∧ c₂ * p₂ ≤ u := by
  have l1 := lower_ea_le_e a₁ e h
  have l2 := lower_ea_le_e a₂ e h
  rw [mult_ea a₁ e h c₁ p₁ hc₁ hp₁, hu] at l1
  rw [mult_ea a₂ e h c₂ p₂ hc₂ hp₂, hu] at l2
  exact ⟨l1, l2⟩

/-! ## § 2 上限 1 − c(1 − p): (51) の上側 (x := ā, y := e) と (51) の第一行 r033 -/

/-- **項目 2 (前半)**: eā/h ⩽ ā/h。(51) の上側に x := ā, y := e を入れた āe/h ⩽ ā/h と、
連言の交換 eā/h = āe/h (conj_comm_i: 公理 (iii) と (12); (51) の外)。Keynes の「(4)」の場合。 -/
theorem upper_eabar_le_abar (a e h : IProp) (hc : Cons h) :
    PrI (iand e (inot a)) h ≤ PrI (inot a) h := by
  rw [conj_comm_i e (inot a) h hc]
  exact (th_15_51_r036 (inot a) e h).2

/-- e/h = ea/h + eā/h。(51) の証明の第一行 th_15_51_r033 (xy/h = x/h − xȳ/h, 「by (24.2)」) に
x := e, y := a を入れたもの。Keynes の (56.1) の「e/h = eā₁/h + ea₁/h … by (24.2)」と同じ式。 -/
theorem upper_split (a e h : IProp) :
    PrI e h = PrI (iand e a) h + PrI (iand e (inot a)) h := by
  have r := th_15_51_r033 e a h
  linarith

/-- **項目 2**: u ⩽ 1 − c + cp (a := a₁ で 1 − c₁ + c₁p₁、a := a₂ で 1 − c₂ + c₂p₂)。
upper_split (r033)・upper_eabar_le_abar ((51) 上側)・乗法 mult_ea・(1) a/h + ā/h = 1 から。 -/
theorem upper_one_minus (a e h : IProp) (c p u : ℝ) (hc : Cons h)
    (hca : PrI a h = c) (hp : PrI e (iand a h) = p) (hu : PrI e h = u) :
    u ≤ 1 - c + c * p := by
  have s := upper_split a e h
  have b := upper_eabar_le_abar a e h hc
  have m := mult_ea a e h c p hca hp
  have one := th_13_1_i a h hc
  rw [hca] at one
  rw [← hu]
  linarith

/-! ## § 3 上限 c₁p₁ + c₂p₂: 重なり y は負にならない (r038) -/

/-- **項目 3 (前半)**: y = ea₁a₂/h ⩾ 0。th_15_r038 (xy/h ≮ 0) に x := e, y := a₁a₂ を入れたもの。 -/
theorem overlap_nonneg (a₁ a₂ e h : IProp) : 0 ≤ PrI (iand e (iand a₁ a₂)) h :=
  not_lt.mp (th_15_r038 e (iand a₁ a₂) h)

/-- (56) の生の分解 e/h = ea₁/h + ea₂/h − ea₁a₂/h (phase16a th_17_56_raw_i と同じ証明の写し;
phase16a は import できないので写す)。(24)・代入原理・e/ā₁ā₂h = 0・Def. X 左形。(51) の外。 -/
theorem raw_split (a₁ a₂ e h : IProp) (hc : Cons h)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    PrI e h = PrI (iand e a₁) h + PrI (iand e a₂) h - PrI (iand e (iand a₁ a₂)) h := by
  have s1 := def_IX_i e (ior a₁ a₂) h
  have e1 : PrI (iand e (inot (ior a₁ a₂))) h = PrI (iand e (iand (inot a₁) (inot a₂))) h :=
    subst_taut (Form.conj (.var 0) (Form.neg (Form.disj (.var 1) (.var 2))))
      (Form.conj (.var 0) (Form.conj (Form.neg (.var 1)) (Form.neg (.var 2))))
      (fun n => match n with | 0 => e | 1 => a₁ | _ => a₂) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
            simp [evalB, h0, h1, h2])
  have z1 : PrI (iand e (iand (inot a₁) (inot a₂))) h = 0 := by
    rw [def_X_left_i, hexh, zero_mul]
  have e2 : PrI (iand e (ior a₁ a₂)) h = PrI (ior (iand e a₁) (iand e a₂)) h :=
    subst_taut (Form.conj (.var 0) (Form.disj (.var 1) (.var 2)))
      (Form.disj (Form.conj (.var 0) (.var 1)) (Form.conj (.var 0) (.var 2)))
      (fun n => match n with | 0 => e | 1 => a₁ | _ => a₂) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
            simp [evalB, h0, h1, h2])
  have t24 := th_24_i (iand e a₁) (iand e a₂) h hc
  have e3 : PrI (iand (iand e a₁) (iand e a₂)) h = PrI (iand e (iand a₁ a₂)) h :=
    subst_taut (Form.conj (Form.conj (.var 0) (.var 1)) (Form.conj (.var 0) (.var 2)))
      (Form.conj (.var 0) (Form.conj (.var 1) (.var 2)))
      (fun n => match n with | 0 => e | 1 => a₁ | _ => a₂) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
            simp [evalB, h0, h1, h2])
  linarith

/-- u = c₁p₁ + c₂p₂ − y (phase16a th_17_56_l022_i, ch17-022 の式; 証明は同じ経路の写し)。
raw_split と乗法 mult_ea から。(51) の外。 -/
theorem u_eq_sum_minus_overlap (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    u = c₁ * p₁ + c₂ * p₂ - PrI (iand e (iand a₁ a₂)) h := by
  have raw := raw_split a₁ a₂ e h hc hexh
  rw [mult_ea a₁ e h c₁ p₁ hc₁ hp₁, mult_ea a₂ e h c₂ p₂ hc₂ hp₂, hu] at raw
  exact raw

/-- **項目 3**: u ⩽ c₁p₁ + c₂p₂。u = c₁p₁ + c₂p₂ − y と overlap_nonneg (r038) から。 -/
theorem upper_sum (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    u ≤ c₁ * p₁ + c₂ * p₂ := by
  have h022 := u_eq_sum_minus_overlap a₁ a₂ e h c₁ c₂ p₁ p₂ u hc hc₁ hc₂ hp₁ hp₂ hu hexh
  have y0 := overlap_nonneg a₁ a₂ e h
  linarith

/-! ## § 4 まとめ: 1〜3 だけから (56.1) -/

/-- **項目 4 (算術の段)**: 1〜3 の五つの不等式から (56.1) の max/min 形。公理を使わない
(phase16a th_17_56_1_cited と同じ段を、本ファイルの 1〜3 の結論の形で)。 -/
theorem interval_56_1_cited (c₁ c₂ p₁ p₂ u : ℝ)
    (h1 : c₁ * p₁ ≤ u ∧ c₂ * p₂ ≤ u)
    (h2₁ : u ≤ 1 - c₁ + c₁ * p₁) (h2₂ : u ≤ 1 - c₂ + c₂ * p₂)
    (h3 : u ≤ c₁ * p₁ + c₂ * p₂) :
    max (c₁ * p₁) (c₂ * p₂) ≤ u
      ∧ u ≤ min (c₁ * p₁ + c₂ * p₂) (min (1 - c₁ * (1 - p₁)) (1 - c₂ * (1 - p₂))) :=
  ⟨max_le h1.1 h1.2, le_min h3 (le_min (by linarith) (by linarith))⟩

/-- **項目 4 (56.1)**: th_17_56_1_i と同じ言明 (前提・結論とも同じ文; statement_check_16a で
照合)。証明は本ファイルの lower_cp_le_u (項目 1)・upper_one_minus (項目 2)・upper_sum (項目 3)
だけを使い、phase16a の th_17_56_l024_i〜l028 は使わない (import していない)。 -/
theorem interval_56_1 (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    max (c₁ * p₁) (c₂ * p₂) ≤ u
      ∧ u ≤ min (c₁ * p₁ + c₂ * p₂) (min (1 - c₁ * (1 - p₁)) (1 - c₂ * (1 - p₂))) :=
  interval_56_1_cited c₁ c₂ p₁ p₂ u
    (lower_cp_le_u a₁ a₂ e h c₁ c₂ p₁ p₂ u hc₁ hc₂ hp₁ hp₂ hu)
    (upper_one_minus a₁ e h c₁ p₁ u hc hc₁ hp₁ hu)
    (upper_one_minus a₂ e h c₂ p₂ u hc hc₂ hp₂ hu)
    (upper_sum a₁ a₂ e h c₁ c₂ p₁ p₂ u hc hc₁ hc₂ hp₁ hp₂ hu hexh)

/-! ## § 5 (51) の下側と、重なり y の上限 -/

/-- **項目 5 (前半)**: (51) の下側 x/h + y/h − 1 ⩽ xy/h (th_15_51_r037 の第一成分) に
x := a₁, y := a₂ を入れると a₁a₂/h ⩾ c₁ + c₂ − 1。 -/
theorem lower_side_a1a2 (a₁ a₂ h : IProp) (c₁ c₂ : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂) :
    c₁ + c₂ - 1 ≤ PrI (iand a₁ a₂) h := by
  have r := (th_15_51_r037 a₁ a₂ h hc).1
  rw [hc₁, hc₂] at r
  exact r

/-- **項目 5 (下側は要らない)**: (56.1) の算術の段 interval_56_1_cited は、(51) 下側のどの
代入 (a₁a₂/h ⩾ c₁ + c₂ − 1 を含む) も仮定に取らない。ここでは五つの不等式の各々を
(51) の上側・r038 の代入と (51) の外の段 (乗法・(1)・交換・ch17-022 の式) だけに分けて
仮定に取り、(56.1) を出す。仮定に a₁a₂/h も、x/h + y/h − 1 の形の下限も現れない。 -/
theorem interval_56_1_without_lower_side (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂) (hu : PrI e h = u)
    -- (51) 上側の代入
    (up_e_a₁ : PrI (iand e a₁) h ≤ PrI e h) (up_e_a₂ : PrI (iand e a₂) h ≤ PrI e h)
    (up_a₁bar_e : PrI (iand (inot a₁) e) h ≤ PrI (inot a₁) h)
    (up_a₂bar_e : PrI (iand (inot a₂) e) h ≤ PrI (inot a₂) h)
    -- (51) 証明の第一行 r033 の代入
    (r033₁ : PrI (iand e a₁) h = PrI e h - PrI (iand e (inot a₁)) h)
    (r033₂ : PrI (iand e a₂) h = PrI e h - PrI (iand e (inot a₂)) h)
    -- r038 の代入
    (r038 : ¬ PrI (iand e (iand a₁ a₂)) h < 0)
    -- (51) の外: 乗法、交換、(1)、ch17-022 の式
    (x₁ : PrI (iand e a₁) h = c₁ * p₁) (x₂ : PrI (iand e a₂) h = c₂ * p₂)
    (com₁ : PrI (iand e (inot a₁)) h = PrI (iand (inot a₁) e) h)
    (com₂ : PrI (iand e (inot a₂)) h = PrI (iand (inot a₂) e) h)
    (one₁ : PrI a₁ h + PrI (inot a₁) h = 1) (one₂ : PrI a₂ h + PrI (inot a₂) h = 1)
    (h022 : u = c₁ * p₁ + c₂ * p₂ - PrI (iand e (iand a₁ a₂)) h) :
    max (c₁ * p₁) (c₂ * p₂) ≤ u
      ∧ u ≤ min (c₁ * p₁ + c₂ * p₂) (min (1 - c₁ * (1 - p₁)) (1 - c₂ * (1 - p₂))) := by
  rw [hu] at up_e_a₁ up_e_a₂ r033₁ r033₂
  rw [hc₁] at one₁
  rw [hc₂] at one₂
  have y0 := not_lt.mp r038
  refine interval_56_1_cited c₁ c₂ p₁ p₂ u ⟨by linarith, by linarith⟩ ?_ ?_ (by linarith)
  · linarith
  · linarith

/-- 連言の結合と交換 (ea)b ≡ e(ab) と (eb)a ≡ e(ab) (公理 (iii) と (12); (51) の外)。 -/
theorem assoc_overlap (a b e h : IProp) (hc : Cons h) :
    PrI (iand (iand e a) b) h = PrI (iand e (iand a b)) h
      ∧ PrI (iand (iand e b) a) h = PrI (iand e (iand a b)) h := by
  constructor
  · exact subst_taut (Form.conj (Form.conj (.var 0) (.var 1)) (.var 2))
      (Form.conj (.var 0) (Form.conj (.var 1) (.var 2)))
      (fun n => match n with | 0 => e | 1 => a | _ => b) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
            simp [evalB, h0, h1, h2])
  · exact subst_taut (Form.conj (Form.conj (.var 0) (.var 2)) (.var 1))
      (Form.conj (.var 0) (Form.conj (.var 1) (.var 2)))
      (fun n => match n with | 0 => e | 1 => a | _ => b) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
            simp [evalB, h0, h1, h2])

/-- **項目 5 (後半)**: 重なり y = ea₁a₂/h ⩽ min(c₁p₁, c₂p₂)。(51) の上側に x := ea₁, y := a₂
(と x := ea₂, y := a₁) を入れ、連言の結合・交換 (assoc_overlap) と乗法 (mult_ea) で書き換える。
(folio 187 脚注 3 の Wilbraham の形 z ⩽ c₁p₁, c₂p₂ と同じ不等式。) -/
theorem overlap_le_min (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) :
    PrI (iand e (iand a₁ a₂)) h ≤ min (c₁ * p₁) (c₂ * p₂) := by
  obtain ⟨s1, s2⟩ := assoc_overlap a₁ a₂ e h hc
  have u1 := (th_15_51_r036 (iand e a₁) a₂ h).2
  have u2 := (th_15_51_r036 (iand e a₂) a₁ h).2
  rw [s1, mult_ea a₁ e h c₁ p₁ hc₁ hp₁] at u1
  rw [s2, mult_ea a₂ e h c₂ p₂ hc₂ hp₂] at u2
  exact le_min u1 u2

/-! ## § 6 数値例 c₁ = c₂ = p₁ = p₂ = 1/2 -/

/-- **項目 6 (値の算術)**: c₁ = c₂ = p₁ = p₂ = 1/2 のとき、項目 1〜3 の各限界は
c₁p₁ = 1/4、1 − c₁(1 − p₁) = 3/4、c₁p₁ + c₂p₂ = 1/2。 -/
theorem numeric_half :
    (1/2 : ℝ) * (1/2) = 1/4 ∧ 1 - (1/2 : ℝ) + (1/2) * (1/2) = 3/4
      ∧ (1/2 : ℝ) * (1/2) + (1/2) * (1/2) = 1/2 := by
  norm_num

/-- **項目 6**: data c₁ = c₂ = p₁ = p₂ = 1/2 の下で、項目 1 から 1/4 ⩽ u、項目 2 から u ⩽ 3/4、
項目 3 から u ⩽ 1/2。 -/
theorem numeric_half_i (a₁ a₂ e h : IProp) (hc : Cons h)
    (hc₁ : PrI a₁ h = 1/2) (hc₂ : PrI a₂ h = 1/2)
    (hp₁ : PrI e (iand a₁ h) = 1/2) (hp₂ : PrI e (iand a₂ h) = 1/2)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    1/4 ≤ PrI e h ∧ PrI e h ≤ 3/4 ∧ PrI e h ≤ 1/2 := by
  have l := (lower_cp_le_u a₁ a₂ e h _ _ _ _ _ hc₁ hc₂ hp₁ hp₂ rfl).1
  have u2 := upper_one_minus a₁ e h _ _ _ hc hc₁ hp₁ rfl
  have u3 := upper_sum a₁ a₂ e h _ _ _ _ _ hc hc₁ hc₂ hp₁ hp₂ rfl hexh
  refine ⟨?_, ?_, ?_⟩ <;> norm_num at l u2 u3 ⊢ <;> assumption

end TP15x17

/-! ## § 7 証明に現れる定理名の検査 (外れればコンパイルが落ちる) -/

open Lean in
/-- 作業リスト todo から、推移的に到達する KeynesI の定理をすべて集める。 -/
partial def TP15x17.collectThms (todo : List Name) (seen acc : NameSet) : CoreM NameSet := do
  match todo with
  | [] => return acc
  | m :: rest =>
    if seen.contains m then TP15x17.collectThms rest seen acc else
    let seen := seen.insert m
    let env ← getEnv
    -- KeynesI.* の定理 (公理・定義・自動生成の等式補題 evalB.eq_* は除く) を記録する
    let isThm := match env.find? m with
      | some (.thmInfo _) => true
      | _ => false
    let acc := if (`KeynesI).isPrefixOf m && isThm && !(`KeynesI.evalB).isPrefixOf m then
      acc.insert m else acc
    -- TP15x17.* の中へはたどる。KeynesI.* はそこで止める (名前だけ記録)。
    let next : List Name :=
      if (`TP15x17).isPrefixOf m then
        match env.find? m with
        | some ci => match ci.value? with
          | some v => v.getUsedConstants.toList
          | none => []
        | none => []
      else []
    TP15x17.collectThms (next ++ rest) seen acc

open Lean in
/-- 定数 n の証明項から推移的に到達する KeynesI の定理 (TP15x17.* の補題は中へたどる)。 -/
def TP15x17.thmsUsed (n : Name) : CoreM NameSet :=
  TP15x17.collectThms [n] {} {}

open Lean Elab Command in
run_cmd liftCoreM do
  -- 項目 4 の証明に現れる KeynesI.* の定理は (51) の行 (r033・r036・r038) と、(51) の外の段として
  -- 申告した (1) th_13_1_i・(24) th_24_i・連言の交換 conj_comm_i・代入原理 subst_taut だけ。
  -- phase16a の th_17_56_* は現れない (import もしていない)。
  let allowed : List Name := [``KeynesI.th_15_51_r033, ``KeynesI.th_15_51_r036,
    ``KeynesI.th_15_r038, ``KeynesI.th_13_1_i, ``KeynesI.th_24_i,
    ``KeynesI.conj_comm_i, ``KeynesI.subst_taut]
  let used ← TP15x17.thmsUsed ``TP15x17.interval_56_1
  for m in used.toList do
    unless allowed.contains m do
      throwError "interval_56_1 が許されていない定理 {m} を使っている"
    if (m.toString.startsWith "KeynesI.th_17_56") then
      throwError "interval_56_1 が第17章の定理 {m} を使っている"
  -- (51) の上側 r036 と r038 は実際に使われている
  for m in [``KeynesI.th_15_51_r036, ``KeynesI.th_15_r038, ``KeynesI.th_15_51_r033] do
    unless used.contains m do
      throwError "interval_56_1 が (51) の行 {m} を使っていない"
  -- (51) の下側 r037 は (56.1) の証明に現れない (項目 5)
  if used.contains ``KeynesI.th_15_51_r037 then
    throwError "interval_56_1 が (51) の下側 th_15_51_r037 を使っている"
  logInfo m!"interval_56_1 の証明に現れる KeynesI の定理: {used.toList}"

/-! # 監査クエリ (判定数には数えない) -/

-- (51) の行 (phase10e)
#print axioms KeynesI.th_15_51_r033
#print axioms KeynesI.th_15_51_r036
#print axioms KeynesI.th_15_51_r037
#print axioms KeynesI.th_15_r038
-- § 1 下限 (項目 1)
#print axioms TP15x17.lower_ea_le_e
#print axioms TP15x17.mult_ea
#print axioms TP15x17.lower_cp_le_u
-- § 2 上限 1 − c(1 − p) (項目 2)
#print axioms TP15x17.upper_eabar_le_abar
#print axioms TP15x17.upper_split
#print axioms TP15x17.upper_one_minus
-- § 3 上限 c₁p₁ + c₂p₂ (項目 3)
#print axioms TP15x17.overlap_nonneg
#print axioms TP15x17.raw_split
#print axioms TP15x17.u_eq_sum_minus_overlap
#print axioms TP15x17.upper_sum
-- § 4 まとめ (項目 4)
#print axioms TP15x17.interval_56_1_cited
#print axioms TP15x17.interval_56_1
-- § 5 (51) の下側と重なりの上限 (項目 5)
#print axioms TP15x17.lower_side_a1a2
#print axioms TP15x17.interval_56_1_without_lower_side
#print axioms TP15x17.assoc_overlap
#print axioms TP15x17.overlap_le_min
-- § 6 数値例 (項目 6)
#print axioms TP15x17.numeric_half
#print axioms TP15x17.numeric_half_i
