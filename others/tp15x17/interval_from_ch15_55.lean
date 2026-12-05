/-
# others/tp15x17/interval_from_ch15_55.lean — 第15章 (55) の例に挑戦問題の与件を入れると第17章 (56.1) の区間が出る

**比較用。docs/全数台帳 に対応する行は無く、判定数 (check_all の [3]) にも数えない。**
『確率論』の印刷行そのものではなく、同じ本の二つの印刷行 (第15章 (55) と第17章 (56.1)) を
結ぶ比較である (B68)。B57 (interval_from_ch15.lean) は「(56.1) は (51) の当てはめで出る」を
定理にした。本ファイルは別の道、「(56.1) は (55) の例に与件を入れると出る」を定理にする。

**Keynes は (56.1) で (55) を引いていない。(55) の例の文字を挑戦問題の与件に対応させること、
その対応で (56.1) が出ることは、報告者が定理にしたものである。**

## 原文 (1921 年版の頁画像 img_all/folio_162・163・188・189 で照合)
  (A) folio 162 (第15章 §7 冒頭): "7. It is not worth while to work out more of these results
      here. Some less systematic approximations of the same kind are given in the course of the
      solutions in Chapter XVII. In seeking to compare the degree of one probability with that
      of another we may desire to get rid of one of the terms, on account" — folio 163 に続く:
      "of its not being comparable with any of our standard probabilities. Thus our object in
      general is to eliminate a given symbol of quantity from a set of equations or inequations.
      If, for instance, we are to obtain numerical limits within which our probability must lie,
      we must eliminate from the result those probabilities which are non-numerical. This is the
      general problem for solution."
  (B) folio 163 (第15章 (55)): "(55) A general method of solving these problems when we can throw
      our equations into a linear shape so far as all symbols of probability are concerned, is
      best shown in the following example :— Suppose we have λ + ν = a (i.), λ + σ = b (ii.),
      λ + ν + σ = c (iii.), λ + μ + ν + ρ = d (iv.), λ + μ + σ + τ = e (v.),
      λ + μ + ν + ρ + σ + τ + υ = 1 (vi.) where λ, μ, ν, ρ, σ, τ, υ represent probabilities
      which are to be eliminated, and limits are to be found for c in terms of the standard
      probabilities a, b, d, e, and 1. λ, μ, etc., must all lie between 0 and 1."
      消去の行 (ch15-057〜066) は phase10e の th_15_55_r057〜r066 の docstring のとおり。
      結び: "Hence we have : Upper limits of c :— b + 1 − e, a + 1 − d, a + b (whichever is
      least); Lower limits of c :— a, b (whichever is greatest). This example, which is only
      slightly modified from one given by Boole, represents the actual conditions of a well-known
      problem in probability."
      活字 (原寸画像で確認): ch15-060・063 の「≥ 0」は > の下に =、ch15-064 の「μ ⩽ d − a,
      μ ⩽ e − b」は < の下に =、ch15-065 の「μ ⩾ c + d + e − a − b − 1」と ch15-066 は > の下に =。
      消去の行 (ch15-064〜066) は μ ⩾ 0 を使っていない (μ の下限は ch15-065 だけ)。
  (C) folio 188 (第17章 (56)): "Let a₁, a₂, e assert the occurrences of the two causes and the
      event respectively, and let h be the data of the problem. Then we have a₁/h = c₁,
      a₂/h = c₂, e/a₁h = p₁, e/a₂h = p₂: we require e/h. Let e/h = u … Since the event cannot
      occur in the absence of both the causes, e/ā₁ā₂h = 0."
  (D) folio 188–189 (第17章 (56.1)): "(56.1). Suppose that we wish to find limits for the solution
      which are independent of y and z: then, since y ⩾ 0, u ⩽ c₁p₁ + c₂p₂. Again
      e/h = eā₁/h + ea₁/h ⩽ ā₁/h + ea₁/h ⩽ 1 − c₁ + c₁p₁ by (24.2) and (4). Similarly
      e/h ⩽ 1 − c₂ + c₂p₂. From the same equations it appears that e/h ⩾ c₁p₁ and ⩾ c₂p₂."
      folio 189: "∴ u lies between the greatest of {c₁p₁, c₂p₂} and the least of
      {c₁p₁ + c₂p₂, 1 − c₁(1 − p₁), 1 − c₂(1 − p₂)}. It will be seen that these numerical
      limits are the same as the limits obtained by Boole for the roots of his equations."
      Keynes の引用は「by (24.2) and (4)」で、(55) は引いていない。

## 設定 (phase16a・B57 と同じ data)
  担体は KeynesI (IProp, PrI, Cons; 修復版 = 公理 (i) の但し書き付き)。a₁/h = c₁, a₂/h = c₂,
  e/a₁h = p₁, e/a₂h = p₂, e/ā₁ā₂h = 0, Cons h。u := e/h。

## (55) の七つの文字と、結果 e・原因 a₁, a₂ の組み合わせの対応 (報告者の対応)
  八通りのうち eā₁ā₂ は与件で 0 なので、残る七つを (55) の文字に当てる。
  | (55) の文字 | 命題 | Lean | 第17章での名前 |
  |---|---|---|---|
  | λ | e a₁ a₂ | PrI (iand e (iand a₁ a₂)) h | y |
  | μ | ē a₁ a₂ | PrI (iand (inot e) (iand a₁ a₂)) h | — |
  | ν | e a₁ ā₂ | PrI (iand e (iand a₁ (inot a₂))) h | — |
  | ρ | ē a₁ ā₂ | PrI (iand (inot e) (iand a₁ (inot a₂))) h | — |
  | σ | e ā₁ a₂ | PrI (iand e (iand (inot a₁) a₂)) h | — |
  | τ | ē ā₁ a₂ | PrI (iand (inot e) (iand (inot a₁) a₂)) h | — |
  | υ | ē ā₁ ā₂ | PrI (iand (inot e) (iand (inot a₁) (inot a₂))) h | — |
  (55) の与件の文字: a := c₁p₁ (= ea₁/h), b := c₂p₂ (= ea₂/h), c := u (= e/h), d := c₁ (= a₁/h),
  e := c₂ (= a₂/h)。(55) の文字 e (ℝ) と結果の命題 e (IProp) は別の変数 (ℝ の方は
  elimination_rows の中だけに現れる)。

## import について
  (55) の行 th_15_55_r056〜r066 は phases/keynes_part_ii_phase10e に、(56.1) の th_17_56_1_i は
  phases/keynes_part_ii_phase16a_boole_challenge にある。両ファイルは同じ名前 `KeynesI.IProp` …
  を公理として宣言するので同時には import できない (B57 と同じ事情)。本ファイルは phase10e
  だけを import し、th_17_56_1_i と**同じ文**の言明 (定理 interval_56_1_from_55) を phase10e の
  公理の上で証明する。文の一致は付属ファイル statement_check_16a_from55.lean (phase16a を
  import) が確かめる。phase7g (th_15_55_worked、名前空間 Keynes) と phase10e (名前空間 KeynesI)
  は同時に import できる: 付属ファイル worked_check_7g.lean が両方を import し、本ファイルの
  消去の連鎖 (elimination_rows) の結論から th_15_55_worked の結論が出ることを確かめる。

## 対応表 1: 依頼の項目と定理
  | 項目 | 定理 | 言明 | 使った公理・定義 |
  |---|---|---|---|
  | 1 (i.) | eq_i | λ + ν = c₁p₁ | Def. IX (p := ea₁, q := a₂)、連言の結合 (公理 (iii) と (12): subst_taut)、Def. X 左形 |
  | 1 (ii.) | eq_ii | λ + σ = c₂p₂ | Def. IX (p := ea₂, q := a₁)、結合と交換 (subst_taut)、Def. X 左形 |
  | 1 (iii.) | eq_iii | λ + ν + σ = u | Def. IX (p := e, q := a₁)、(i.) の分け方、Def. IX (p := eā₁, q := a₂)、結合、e/ā₁ā₂h = 0 と Def. X 左形 |
  | 1 (iv.) | eq_iv | λ + μ + ν + ρ = c₁ | Def. IX (p := a₁, q := e) と交換 (conj_comm_i)、Def. IX (p := ea₁ と ēa₁, q := a₂)、結合 |
  | 1 (v.) | eq_v | λ + μ + σ + τ = c₂ | Def. IX (p := a₂, q := e) と交換、Def. IX (p := ea₂ と ēa₂, q := a₁)、結合と交換 |
  | 1 (vi.) | eq_vi | λ + μ + ν + ρ + σ + τ + υ = 1 | (1) a₁/h + ā₁/h = 1 (th_13_1_i)、(iv.) の分け方、Def. IX (p := ā₁, q := e) と交換、Def. IX (p := eā₁ と ēā₁, q := a₂)、結合、e/ā₁ā₂h = 0 と Def. X 左形 |
  | 2 範囲 | range_seven | 七つの文字が 0 以上 1 以下 | th_15_55_r056 (範囲の公理) |
  | 3 消去 | elimination_rows, five_from_55 | r057 → … → r066 の順に行の定理を呼び、r060 の三つ・r064 の二つ・r065・r066 の二つを出す | (55) の行 th_15_55_r057〜r066 だけ (Keynes の公理を使わない) |
  | 4 まとめ | interval_56_1_from_55 | max(c₁p₁, c₂p₂) ⩽ u ⩽ min(c₁p₁ + c₂p₂, 1 − c₁(1 − p₁), 1 − c₂(1 − p₂)) (th_17_56_1_i と同じ文) | 1〜3 |
  | 5 検査 | run_cmd (§ 6) | 証明に現れる KeynesI の定理の列挙 | — |
  | 6 対応表 | 下の対応表 2 | — | — |
  | 7 μ の範囲 | mu_range | max(0, u + c₁ + c₂ − c₁p₁ − c₂p₂ − 1) ⩽ μ ⩽ min(c₁(1 − p₁), c₂(1 − p₂)) | r064・r065 (消去の連鎖) と r056 (μ ⩾ 0) |
  | 8 数値例 | numeric_half_limits, numeric_half_i | c₁ = c₂ = p₁ = p₂ = 1/2 で a = b = 1/4, d = e = 1/2、限界 1/4 ⩽ u ⩽ 1/2 | norm_num |

## 対応表 2: (56.1) の五つの不等式と (55) の行 (司令塔の見立てどおり、証明の `linarith only` で機械検査)
  | (56.1) の不等式 | 台帳行 | (55) の行 | (55) の成分 | 代入後 |
  |---|---|---|---|---|
  | u ⩾ c₁p₁ | ch17-027 | r060 | c − a ⩾ 0 | u − c₁p₁ ⩾ 0 |
  | u ⩾ c₂p₂ | ch17-028 | r060 | c − b ⩾ 0 | u − c₂p₂ ⩾ 0 |
  | u ⩽ c₁p₁ + c₂p₂ | ch17-024 | r060 | a + b − c ⩾ 0 | c₁p₁ + c₂p₂ − u ⩾ 0 |
  | u ⩽ 1 − c₁(1 − p₁) | ch17-025 | r066 | e − b ⩾ c + d + e − a − b − 1 (= c ⩽ a + 1 − d) | c₂ − c₂p₂ ⩾ u + c₁ + c₂ − c₁p₁ − c₂p₂ − 1 |
  | u ⩽ 1 − c₂(1 − p₂) | ch17-026 | r066 | d − a ⩾ c + d + e − a − b − 1 (= c ⩽ b + 1 − e) | c₁ − c₁p₁ ⩾ u + c₁ + c₂ − c₁p₁ − c₂p₂ − 1 |
  (55) の行だけでは出ない段: 方程式 (i.)–(vi.) を与件から出す段 (対応表 1 の項目 1) で
  Def. IX・Def. X 左形・連言の結合と交換 (subst_taut, conj_comm_i)・(1) th_13_1_i を使う。
  範囲は r056 (ax_range_lo_i・ax_range_hi_i) そのもの。(51) の行 (r033〜r039) は使わない。

## 依存公理 (各定理の #print axioms の全文はファイル末尾の出力)
  KeynesI の担体の定数 (IProp, PrI, iand, inot, ior, iiff, itrue, Cons) と公理 def_IX_i,
  def_X_left_i, def_X_right_i, ax_range_lo_i, ax_range_hi_i, ax_iii_taut, cons_of_pos、
  Lean 標準 (propext, Classical.choice, Quot.sound) のほかは出ない。elimination_rows は Keynes の
  公理を使わない (ℝ の線形算術だけ)。ax_vii_i・def_XI_i・def_VIII_i・def_VIII_i_src・cons_true・
  cons_of_pos_src・cons_iff_taut は出ない。

## 実行方法
  check_all は phase10e を -R . -o で一時ディレクトリに olean にし、LEAN_PATH に足してから
  lake env lean で本ファイルを検査する。単体: bash tools/check_all.sh others/tp15x17/interval_from_ch15_55.lean
-/

import phases.keynes_part_ii_phase10e

namespace TP15x17.From55

open KeynesI

/-! ## § 0 連言の付け替え (公理 (iii) と (12): 認証代入 subst_taut) と Def. IX による分け方 -/

/-- 連言の結合 (xy)z ≡ x(yz)。公理 (iii) と (12) (subst_taut)。 -/
theorem assoc3 (x y z h : IProp) (hc : Cons h) :
    PrI (iand (iand x y) z) h = PrI (iand x (iand y z)) h :=
  subst_taut (Form.conj (Form.conj (.var 0) (.var 1)) (.var 2))
    (Form.conj (.var 0) (Form.conj (.var 1) (.var 2)))
    (fun n => match n with | 0 => x | 1 => y | _ => z) h hc
    (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
          simp [evalB, h0, h1, h2])

/-- 連言の結合と交換 (xz)y ≡ x(yz)。公理 (iii) と (12) (subst_taut)。 -/
theorem swap23 (x y z h : IProp) (hc : Cons h) :
    PrI (iand (iand x z) y) h = PrI (iand x (iand y z)) h :=
  subst_taut (Form.conj (Form.conj (.var 0) (.var 2)) (.var 1))
    (Form.conj (.var 0) (Form.conj (.var 1) (.var 2)))
    (fun n => match n with | 0 => x | 1 => y | _ => z) h hc
    (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
          simp [evalB, h0, h1, h2])

/-- 三つ組の第三項で分ける: x(yz)/h + x(yz̄)/h = xy/h。Def. IX (p := xy, q := z) と結合。 -/
theorem split_third (x y z h : IProp) (hc : Cons h) :
    PrI (iand x (iand y z)) h + PrI (iand x (iand y (inot z))) h = PrI (iand x y) h := by
  have e := def_IX_i (iand x y) z h
  rw [assoc3 x y (inot z) h hc, assoc3 x y z h hc] at e
  linarith

/-- 三つ組の第二項で分ける: x(yz)/h + x(ȳz)/h = xz/h。Def. IX (p := xz, q := y) と結合・交換。 -/
theorem split_second (x y z h : IProp) (hc : Cons h) :
    PrI (iand x (iand y z)) h + PrI (iand x (iand (inot y) z)) h = PrI (iand x z) h := by
  have e := def_IX_i (iand x z) y h
  rw [swap23 x (inot y) z h hc, swap23 x y z h hc] at e
  linarith

/-- 第一項で分ける: xw/h + x̄w/h = w/h。Def. IX (p := w, q := x) と交換 (conj_comm_i)。 -/
theorem split_first (x w h : IProp) (hc : Cons h) :
    PrI (iand x w) h + PrI (iand (inot x) w) h = PrI w h := by
  have e := def_IX_i w x h
  rw [conj_comm_i w (inot x) h hc, conj_comm_i w x h hc] at e
  linarith

/-- 与件 e/ā₁ā₂h = 0 から eā₁ā₂/h = 0 (Def. X 左形)。(55) の八通り目の文字が 0 になる段。 -/
theorem eighth_zero (a₁ a₂ e h : IProp)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    PrI (iand e (iand (inot a₁) (inot a₂))) h = 0 := by
  rw [def_X_left_i, hexh, zero_mul]

/-! ## § 1 方程式 (i.)–(vi.) が与件から出る (項目 1) -/

/-- **(i.) λ + ν = a** (a := c₁p₁): ea₁/h を a₂ で分ける (split_third: Def. IX と結合)、
ea₁/h = e/a₁h . a₁/h (Def. X 左形)。 -/
theorem eq_i (a₁ a₂ e h : IProp) (c₁ p₁ : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hp₁ : PrI e (iand a₁ h) = p₁) :
    PrI (iand e (iand a₁ a₂)) h + PrI (iand e (iand a₁ (inot a₂))) h = c₁ * p₁ := by
  rw [split_third e a₁ a₂ h hc, def_X_left_i e a₁ h, hp₁, hc₁, mul_comm]

/-- **(ii.) λ + σ = b** (b := c₂p₂): ea₂/h を a₁ で分ける (split_second: Def. IX と結合・交換)、
ea₂/h = e/a₂h . a₂/h (Def. X 左形)。 -/
theorem eq_ii (a₁ a₂ e h : IProp) (c₂ p₂ : ℝ) (hc : Cons h)
    (hc₂ : PrI a₂ h = c₂) (hp₂ : PrI e (iand a₂ h) = p₂) :
    PrI (iand e (iand a₁ a₂)) h + PrI (iand e (iand (inot a₁) a₂)) h = c₂ * p₂ := by
  rw [split_second e a₁ a₂ h hc, def_X_left_i e a₂ h, hp₂, hc₂, mul_comm]

/-- **(iii.) λ + ν + σ = c** (c := u): e/h = ea₁/h + eā₁/h (Def. IX, p := e, q := a₁)、
ea₁/h = λ + ν (split_third)、eā₁/h = σ + eā₁ā₂/h (split_third)、eā₁ā₂/h = 0 (与件と Def. X 左形)。 -/
theorem eq_iii (a₁ a₂ e h : IProp) (u : ℝ) (hc : Cons h) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    PrI (iand e (iand a₁ a₂)) h + PrI (iand e (iand a₁ (inot a₂))) h
      + PrI (iand e (iand (inot a₁) a₂)) h = u := by
  have s1 := def_IX_i e a₁ h
  have s2 := split_third e a₁ a₂ h hc
  have s3 := split_third e (inot a₁) a₂ h hc
  have z := eighth_zero a₁ a₂ e h hexh
  linarith

/-- **(iv.) λ + μ + ν + ρ = d** (d := c₁): a₁/h = ea₁/h + ēa₁/h (Def. IX, p := a₁, q := e と交換:
split_first)、ea₁/h = λ + ν、ēa₁/h = μ + ρ (split_third)。 -/
theorem eq_iv (a₁ a₂ e h : IProp) (c₁ : ℝ) (hc : Cons h) (hc₁ : PrI a₁ h = c₁) :
    PrI (iand e (iand a₁ a₂)) h + PrI (iand (inot e) (iand a₁ a₂)) h
      + PrI (iand e (iand a₁ (inot a₂))) h + PrI (iand (inot e) (iand a₁ (inot a₂))) h = c₁ := by
  have s1 := split_first e a₁ h hc
  have s2 := split_third e a₁ a₂ h hc
  have s3 := split_third (inot e) a₁ a₂ h hc
  linarith

/-- **(v.) λ + μ + σ + τ = e** (e := c₂): a₂/h = ea₂/h + ēa₂/h (split_first)、ea₂/h = λ + σ、
ēa₂/h = μ + τ (split_second)。 -/
theorem eq_v (a₁ a₂ e h : IProp) (c₂ : ℝ) (hc : Cons h) (hc₂ : PrI a₂ h = c₂) :
    PrI (iand e (iand a₁ a₂)) h + PrI (iand (inot e) (iand a₁ a₂)) h
      + PrI (iand e (iand (inot a₁) a₂)) h + PrI (iand (inot e) (iand (inot a₁) a₂)) h = c₂ := by
  have s1 := split_first e a₂ h hc
  have s2 := split_second e a₁ a₂ h hc
  have s3 := split_second (inot e) a₁ a₂ h hc
  linarith

/-- **(vi.) λ + μ + ν + ρ + σ + τ + υ = 1**: (1) a₁/h + ā₁/h = 1 (th_13_1_i)、a₁/h = λ + μ + ν + ρ
((iv.) と同じ分け方)、ā₁/h = eā₁/h + ēā₁/h (split_first)、eā₁/h = σ + eā₁ā₂/h、ēā₁/h = τ + υ
(split_third)、eā₁ā₂/h = 0 (与件と Def. X 左形)。 -/
theorem eq_vi (a₁ a₂ e h : IProp) (hc : Cons h)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    PrI (iand e (iand a₁ a₂)) h + PrI (iand (inot e) (iand a₁ a₂)) h
      + PrI (iand e (iand a₁ (inot a₂))) h + PrI (iand (inot e) (iand a₁ (inot a₂))) h
      + PrI (iand e (iand (inot a₁) a₂)) h + PrI (iand (inot e) (iand (inot a₁) a₂)) h
      + PrI (iand (inot e) (iand (inot a₁) (inot a₂))) h = 1 := by
  have one := th_13_1_i a₁ h hc
  have s1 := split_first e a₁ h hc
  have s2 := split_third e a₁ a₂ h hc
  have s3 := split_third (inot e) a₁ a₂ h hc
  have s4 := split_first e (inot a₁) h hc
  have s5 := split_third e (inot a₁) a₂ h hc
  have s6 := split_third (inot e) (inot a₁) a₂ h hc
  have z := eighth_zero a₁ a₂ e h hexh
  linarith

/-! ## § 2 範囲 (項目 2): 七つの文字は 0 以上 1 以下 (ch15-056) -/

/-- **項目 2**: 七つの文字が 0 以上 1 以下。th_15_55_r056 (範囲の公理) に対応表の命題を入れる。 -/
theorem range_seven (a₁ a₂ e h : IProp) :
    (0 ≤ PrI (iand e (iand a₁ a₂)) h ∧ PrI (iand e (iand a₁ a₂)) h ≤ 1) ∧
    (0 ≤ PrI (iand (inot e) (iand a₁ a₂)) h ∧ PrI (iand (inot e) (iand a₁ a₂)) h ≤ 1) ∧
    (0 ≤ PrI (iand e (iand a₁ (inot a₂))) h ∧ PrI (iand e (iand a₁ (inot a₂))) h ≤ 1) ∧
    (0 ≤ PrI (iand (inot e) (iand a₁ (inot a₂))) h
      ∧ PrI (iand (inot e) (iand a₁ (inot a₂))) h ≤ 1) ∧
    (0 ≤ PrI (iand e (iand (inot a₁) a₂)) h ∧ PrI (iand e (iand (inot a₁) a₂)) h ≤ 1) ∧
    (0 ≤ PrI (iand (inot e) (iand (inot a₁) a₂)) h
      ∧ PrI (iand (inot e) (iand (inot a₁) a₂)) h ≤ 1) ∧
    (0 ≤ PrI (iand (inot e) (iand (inot a₁) (inot a₂))) h
      ∧ PrI (iand (inot e) (iand (inot a₁) (inot a₂))) h ≤ 1) :=
  th_15_55_r056 _ _ _ _ _ _ _
    (iand e (iand a₁ a₂)) (iand (inot e) (iand a₁ a₂))
    (iand e (iand a₁ (inot a₂))) (iand (inot e) (iand a₁ (inot a₂)))
    (iand e (iand (inot a₁) a₂)) (iand (inot e) (iand (inot a₁) a₂))
    (iand (inot e) (iand (inot a₁) (inot a₂))) h rfl rfl rfl rfl rfl rfl rfl

/-! ## § 3 Keynes の消去を行のとおりにたどる (項目 3) -/

/-- **項目 3 (消去の連鎖)**: (i.)–(vi.) と範囲の下限 (μ の下限は要らない) から、
th_15_55_r057 → r058 → r059 → r060 → r061 → r062 → r063 → r064 → r065 → r066 をこの順に呼ぶ。
結論は r060 の三つ、r064 の二つと r065、r066 の二つ。ℝ の線形算術だけで Keynes の公理を
使わない (printed の行の定理をそのまま呼ぶ)。Keynes の消去どおり μ ⩾ 0 は仮定に取らない。 -/
theorem elimination_rows (lam mu nu rho sig tau ups a b c d e : ℝ)
    (h1 : lam + nu = a) (h2 : lam + sig = b) (h3 : lam + nu + sig = c)
    (h4 : lam + mu + nu + rho = d) (h5 : lam + mu + sig + tau = e)
    (h6 : lam + mu + nu + rho + sig + tau + ups = 1)
    (hlam : 0 ≤ lam) (hnu : 0 ≤ nu) (hrho : 0 ≤ rho)
    (hsig : 0 ≤ sig) (htau : 0 ≤ tau) (hups : 0 ≤ ups) :
    (c - a ≥ 0 ∧ c - b ≥ 0 ∧ a + b - c ≥ 0) ∧
    ((mu ≤ d - a ∧ mu ≤ e - b) ∧ mu ≥ c + d + e - a - b - 1) ∧
    (d - a ≥ c + d + e - a - b - 1 ∧ e - b ≥ c + d + e - a - b - 1) := by
  -- ch15-057: σ = c − a
  have e057 := th_15_55_r057 lam nu sig a c h1 h3
  -- ch15-058: ν = c − b
  have e058 := th_15_55_r058 lam nu sig b c h2 h3
  -- ch15-059: λ = a + b − c
  have e059 := th_15_55_r059 lam nu sig a b c h1 h2 h3
  -- ch15-060: c − a ⩾ 0, c − b ⩾ 0, a + b − c ⩾ 0
  have g060 := th_15_55_r060 lam nu sig a b c e057 e058 e059 hsig hnu hlam
  -- ch15-061: μ + ρ = d − a, μ + τ = e − b, μ + ρ + τ + υ = 1 − c
  obtain ⟨e061a, e061b, e061c⟩ :=
    th_15_55_r061 lam mu nu rho sig tau ups a b c d e h4 h5 h6 e057 e058 e059
  -- ch15-062: ρ = d − a − μ, τ = e − b − μ, υ = 1 − c − d + a − e + b + μ
  obtain ⟨e062a, e062b, e062c⟩ := th_15_55_r062 mu rho tau ups a b c d e e061a e061b e061c
  -- ch15-063: d − a − μ ⩾ 0, e − b − μ ⩾ 0, 1 − c − d + a − e + b + μ ⩾ 0
  obtain ⟨g063a, g063b, g063c⟩ :=
    th_15_55_r063 mu rho tau ups a b c d e e062a e062b e062c hrho htau hups
  -- ch15-064: μ ⩽ d − a, μ ⩽ e − b
  have u064 := th_15_55_r064 mu a b d e g063a g063b
  -- ch15-065: μ ⩾ c + d + e − a − b − 1
  have l065 := th_15_55_r065 mu a b c d e g063c
  -- ch15-066: d − a ⩾ c + d + e − a − b − 1, e − b ⩾ c + d + e − a − b − 1
  have g066 := th_15_55_r066 mu a b c d e u064.1 u064.2 l065
  exact ⟨g060, ⟨u064, l065⟩, g066⟩

/-- **項目 3 (与件を入れる)**: a := c₁p₁, b := c₂p₂, c := u, d := c₁, e := c₂ と対応表の七つの
文字を elimination_rows に入れる。方程式は eq_i〜eq_vi (項目 1)、下限は range_seven (項目 2)。 -/
theorem five_from_55 (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    (u - c₁ * p₁ ≥ 0 ∧ u - c₂ * p₂ ≥ 0 ∧ c₁ * p₁ + c₂ * p₂ - u ≥ 0) ∧
    ((PrI (iand (inot e) (iand a₁ a₂)) h ≤ c₁ - c₁ * p₁
        ∧ PrI (iand (inot e) (iand a₁ a₂)) h ≤ c₂ - c₂ * p₂)
      ∧ PrI (iand (inot e) (iand a₁ a₂)) h ≥ u + c₁ + c₂ - c₁ * p₁ - c₂ * p₂ - 1) ∧
    (c₁ - c₁ * p₁ ≥ u + c₁ + c₂ - c₁ * p₁ - c₂ * p₂ - 1
      ∧ c₂ - c₂ * p₂ ≥ u + c₁ + c₂ - c₁ * p₁ - c₂ * p₂ - 1) := by
  obtain ⟨rl, _, rn, rr, rs, rt, ru⟩ := range_seven a₁ a₂ e h
  exact elimination_rows _ _ _ _ _ _ _ (c₁ * p₁) (c₂ * p₂) u c₁ c₂
    (eq_i a₁ a₂ e h c₁ p₁ hc hc₁ hp₁) (eq_ii a₁ a₂ e h c₂ p₂ hc hc₂ hp₂)
    (eq_iii a₁ a₂ e h u hc hu hexh) (eq_iv a₁ a₂ e h c₁ hc hc₁) (eq_v a₁ a₂ e h c₂ hc hc₂)
    (eq_vi a₁ a₂ e h hc hexh) rl.1 rn.1 rr.1 rs.1 rt.1 ru.1

/-! ## § 4 まとめ (項目 4): th_17_56_1_i と同じ文 -/

/-- **項目 4 (56.1)**: th_17_56_1_i と同じ言明 (前提・結論とも同じ文; statement_check_16a_from55
で照合)。五つの不等式の各々を (55) の一つの行から `linarith only` で出す (対応表 2)。 -/
theorem interval_56_1_from_55 (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    max (c₁ * p₁) (c₂ * p₂) ≤ u
      ∧ u ≤ min (c₁ * p₁ + c₂ * p₂) (min (1 - c₁ * (1 - p₁)) (1 - c₂ * (1 - p₂))) := by
  obtain ⟨⟨r060a, r060b, r060c⟩, -, r066a, r066b⟩ :=
    five_from_55 a₁ a₂ e h c₁ c₂ p₁ p₂ u hc hc₁ hc₂ hp₁ hp₂ hu hexh
  refine ⟨max_le ?_ ?_, le_min ?_ (le_min ?_ ?_)⟩
  · -- u ⩾ c₁p₁ ← r060 の c − a ⩾ 0
    linarith only [r060a]
  · -- u ⩾ c₂p₂ ← r060 の c − b ⩾ 0
    linarith only [r060b]
  · -- u ⩽ c₁p₁ + c₂p₂ ← r060 の a + b − c ⩾ 0
    linarith only [r060c]
  · -- u ⩽ 1 − c₁(1 − p₁) ← r066 の e − b ⩾ c + d + e − a − b − 1 (= c ⩽ a + 1 − d)
    linarith only [r066b]
  · -- u ⩽ 1 − c₂(1 − p₂) ← r066 の d − a ⩾ c + d + e − a − b − 1 (= c ⩽ b + 1 − e)
    linarith only [r066a]

/-! ## § 5 消去される文字 μ の範囲 (項目 7) と数値例 (項目 8) -/

/-- **項目 7**: μ = ēa₁a₂/h について max(0, u + c₁ + c₂ − c₁p₁ − c₂p₂ − 1) ⩽ μ ⩽
min(c₁(1 − p₁), c₂(1 − p₂))。上限は r064 (μ ⩽ d − a, μ ⩽ e − b)、下限は r065
(μ ⩾ c + d + e − a − b − 1) と r056 (μ ⩾ 0; Keynes の印刷された消去は使っていない)。 -/
theorem mu_range (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    max 0 (u + c₁ + c₂ - c₁ * p₁ - c₂ * p₂ - 1) ≤ PrI (iand (inot e) (iand a₁ a₂)) h
      ∧ PrI (iand (inot e) (iand a₁ a₂)) h ≤ min (c₁ * (1 - p₁)) (c₂ * (1 - p₂)) := by
  obtain ⟨-, ⟨⟨u064a, u064b⟩, l065⟩, -⟩ :=
    five_from_55 a₁ a₂ e h c₁ c₂ p₁ p₂ u hc hc₁ hc₂ hp₁ hp₂ hu hexh
  have mu0 := (range_seven a₁ a₂ e h).2.1.1
  exact ⟨max_le mu0 l065, le_min (by linarith only [u064a]) (by linarith only [u064b])⟩

/-- **項目 8 (値の算術)**: c₁ = c₂ = p₁ = p₂ = 1/2 で (55) の与件の文字は a = b = 1/4,
d = e = 1/2、上限 b + 1 − e, a + 1 − d, a + b の最小は 1/2、下限 a, b の最大は 1/4。 -/
theorem numeric_half_limits :
    ((1/2 : ℝ) * (1/2) = 1/4 ∧ (1/2 : ℝ) * (1/2) = 1/4) ∧
    min ((1/4 : ℝ) + 1 - 1/2) (min ((1/4 : ℝ) + 1 - 1/2) ((1/4 : ℝ) + 1/4)) = 1/2 ∧
    max (1/4 : ℝ) (1/4) = 1/4 := by
  norm_num

/-- **項目 8**: data c₁ = c₂ = p₁ = p₂ = 1/2 の下で 1/4 ⩽ u ⩽ 1/2 (interval_56_1_from_55 から)。 -/
theorem numeric_half_i (a₁ a₂ e h : IProp) (hc : Cons h)
    (hc₁ : PrI a₁ h = 1/2) (hc₂ : PrI a₂ h = 1/2)
    (hp₁ : PrI e (iand a₁ h) = 1/2) (hp₂ : PrI e (iand a₂ h) = 1/2)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    1/4 ≤ PrI e h ∧ PrI e h ≤ 1/2 := by
  have r := interval_56_1_from_55 a₁ a₂ e h _ _ _ _ _ hc hc₁ hc₂ hp₁ hp₂ rfl hexh
  norm_num at r
  exact r

end TP15x17.From55

/-! ## § 6 証明に現れる定理名の検査 (項目 5; 外れればコンパイルが落ちる) -/

open Lean in
/-- 作業リスト todo から、推移的に到達する KeynesI の定理をすべて集める。 -/
partial def TP15x17.From55.collectThms (todo : List Name) (seen acc : NameSet) :
    CoreM NameSet := do
  match todo with
  | [] => return acc
  | m :: rest =>
    if seen.contains m then TP15x17.From55.collectThms rest seen acc else
    let seen := seen.insert m
    let env ← getEnv
    -- KeynesI.* の定理 (公理・定義・自動生成の等式補題 evalB.eq_* は除く) を記録する
    let isThm := match env.find? m with
      | some (.thmInfo _) => true
      | _ => false
    let acc := if (`KeynesI).isPrefixOf m && isThm && !(`KeynesI.evalB).isPrefixOf m then
      acc.insert m else acc
    -- TP15x17.From55.* の中へはたどる。KeynesI.* はそこで止める (名前だけ記録)。
    let next : List Name :=
      if (`TP15x17.From55).isPrefixOf m then
        match env.find? m with
        | some ci => match ci.value? with
          | some v => v.getUsedConstants.toList
          | none => []
        | none => []
      else []
    TP15x17.From55.collectThms (next ++ rest) seen acc

open Lean in
/-- 定数 n の証明項から推移的に到達する KeynesI の定理 (TP15x17.From55.* の補題は中へたどる)。 -/
def TP15x17.From55.thmsUsed (n : Name) : CoreM NameSet :=
  TP15x17.From55.collectThms [n] {} {}

open Lean Elab Command in
run_cmd liftCoreM do
  -- 項目 4 の証明に現れる KeynesI.* の定理は (55) の行 (r056〜r066) と、項目 1 で申告した段
  -- (代入原理 subst_taut・連言の交換 conj_comm_i・(1) th_13_1_i) だけ。
  let rows55 : List Name := [``KeynesI.th_15_55_r056, ``KeynesI.th_15_55_r057,
    ``KeynesI.th_15_55_r058, ``KeynesI.th_15_55_r059, ``KeynesI.th_15_55_r060,
    ``KeynesI.th_15_55_r061, ``KeynesI.th_15_55_r062, ``KeynesI.th_15_55_r063,
    ``KeynesI.th_15_55_r064, ``KeynesI.th_15_55_r065, ``KeynesI.th_15_55_r066]
  let declared : List Name := [``KeynesI.subst_taut, ``KeynesI.conj_comm_i, ``KeynesI.th_13_1_i]
  let rows51 : List Name := [``KeynesI.th_15_51_r033, ``KeynesI.th_15_51_r034,
    ``KeynesI.th_15_51_r035, ``KeynesI.th_15_51_r036, ``KeynesI.th_15_51_r037,
    ``KeynesI.th_15_r038, ``KeynesI.th_15_r039]
  let used ← TP15x17.From55.thmsUsed ``TP15x17.From55.interval_56_1_from_55
  for m in used.toList do
    unless (rows55.contains m || declared.contains m) do
      throwError "interval_56_1_from_55 が許されていない定理 {m} を使っている"
    if (m.toString.startsWith "KeynesI.th_17_56") then
      throwError "interval_56_1_from_55 が第17章の定理 {m} を使っている"
  -- (55) の行 r056〜r066 はすべて実際に使われている
  for m in rows55 do
    unless used.contains m do
      throwError "interval_56_1_from_55 が (55) の行 {m} を使っていない"
  -- (51) の行は現れない (B57 の道とは別)
  for m in rows51 do
    if used.contains m then
      throwError "interval_56_1_from_55 が (51) の行 {m} を使っている"
  logInfo m!"interval_56_1_from_55 の証明に現れる KeynesI の定理: {used.toList}"

/-! # 監査クエリ (判定数には数えない) -/

-- (55) の行 (phase10e)
#print axioms KeynesI.th_15_55_r056
#print axioms KeynesI.th_15_55_r060
#print axioms KeynesI.th_15_55_r066
-- § 0 付け替えと分け方
#print axioms TP15x17.From55.assoc3
#print axioms TP15x17.From55.swap23
#print axioms TP15x17.From55.split_third
#print axioms TP15x17.From55.split_second
#print axioms TP15x17.From55.split_first
#print axioms TP15x17.From55.eighth_zero
-- § 1 方程式 (i.)–(vi.) (項目 1)
#print axioms TP15x17.From55.eq_i
#print axioms TP15x17.From55.eq_ii
#print axioms TP15x17.From55.eq_iii
#print axioms TP15x17.From55.eq_iv
#print axioms TP15x17.From55.eq_v
#print axioms TP15x17.From55.eq_vi
-- § 2 範囲 (項目 2)
#print axioms TP15x17.From55.range_seven
-- § 3 消去の連鎖 (項目 3)
#print axioms TP15x17.From55.elimination_rows
#print axioms TP15x17.From55.five_from_55
-- § 4 まとめ (項目 4)
#print axioms TP15x17.From55.interval_56_1_from_55
-- § 5 μ の範囲 (項目 7) と数値例 (項目 8)
#print axioms TP15x17.From55.mu_range
#print axioms TP15x17.From55.numeric_half_limits
#print axioms TP15x17.From55.numeric_half_i
