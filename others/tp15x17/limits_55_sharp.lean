/-
# others/tp15x17/limits_55_sharp.lean — 第15章 (55) の限界は、これ以上狭められない

**比較用。docs/全数台帳 に対応する行は無く、判定数 (check_all の [3]) にも数えない。**
**ここに置くのは Keynes の式ではなく、報告者が足した定理である (B69; § 8 は B74)。** Keynes は (55)
(folio 163) で c の「Upper limits」「Lower limits」を出して終わり、その限界のなかのどの値も
実際に起こりうるか (限界がこれ以上狭められないか) は書いていない。(56.1) (folio 188–189) でも
同じである。本ファイルはそれを定理にする。

## 原文 (1921 年版の頁画像 img_all/folio_163・186〜189 で照合)
  folio 163 (第15章 (55)): "Suppose we have λ + ν = a (i.), λ + σ = b (ii.), λ + ν + σ = c (iii.),
    λ + μ + ν + ρ = d (iv.), λ + μ + σ + τ = e (v.), λ + μ + ν + ρ + σ + τ + υ = 1 (vi.) where
    λ, μ, ν, ρ, σ, τ, υ represent probabilities which are to be eliminated, and limits are to be
    found for c in terms of the standard probabilities a, b, d, e, and 1. λ, μ, etc., must all lie
    between 0 and 1. From (i.) and (iii.) σ = c − a ; from (ii.) and (iii.) ν = c − b. From (i.),
    (ii.), and (iii.) λ = a + b − c, … whence ρ = d − a − μ, τ = e − b − μ,
    υ = 1 − c − d + a − e + b + μ, … Hence we have : Upper limits of c :— b + 1 − e, a + 1 − d,
    a + b (whichever is least) ; Lower limits of c :— a, b (whichever is greatest)."
    印刷された消去は μ ⩾ 0 を使わない (μ の下限は μ ⩾ c + d + e − a − b − 1 だけ; B68 の記録)。
    a ⩽ d, b ⩽ e という与件の側の条件は印刷に無い。限界の区間が空でない条件も印刷に無い。
  folio 188–189 (第17章 (56)・(56.1)): "Then we have a₁/h = c₁, a₂/h = c₂, e/a₁h = p₁,
    e/a₂h = p₂ : we require e/h. … e/ā₁ā₂h = 0." "∴ u lies between the greatest of {c₁p₁, c₂p₂}
    and the least of {c₁p₁ + c₂p₂, 1 − c₁(1 − p₁), 1 − c₂(1 − p₂)}. It will be seen that these
    numerical limits are the same as the limits obtained by Boole for the roots of his equations."
    **folio 186〜189 に、四つの与件 c₁, c₂, p₁, p₂ のあいだの条件 (下の TwoConds:
    c₁p₁ ⩽ 1 − c₂(1 − p₂) かつ c₂p₂ ⩽ 1 − c₁(1 − p₁)) に当たる文は無い。** 区間が空でないこと、
    区間のなかのどの値も起こることにも触れていない。
  Boole の側: folio 187 に引かれた限界 (others/boole/boole_1854.lean の `Boole.Limits`) は
    (56.1) と同じ五つの不等式で、区間が空でないこと `Boole.Possible` は下の L ⩽ U と同じ式である
    (possible_iff_twoConds)。Boole の原著でこの条件がどう書かれているかは照合していない。

## 記号
  (55) の文字: λ, μ, ν, ρ, σ, τ, υ は lam, mu, nu, rho, sig, tau, ups、与件は a, b, d, e、求める
  ものは c。`Eqs` = (i.)–(vi.)、`Limits55` = 印刷された限界 (phase7g th_15_55_worked の結論と同じ文;
  付属ファイル sharp_check_7g.lean が確かめる)、`Solvable` = 0 以上の七つの文字が (i.)–(vi.) を
  満たす、`SolvableMuFree` = μ の符号だけ問わない形、`Nonempty55` = 限界の区間が空でない。
  挑戦問題の形 (B68 と同じ対応): a := c₁p₁, b := c₂p₂, c := u, d := c₁, e := c₂。
  `TwoConds c₁ c₂ p₁ p₂` := c₁p₁ ⩽ 1 − c₂(1 − p₂) ∧ c₂p₂ ⩽ 1 − c₁(1 − p₁)。
  区間の両端は GT12 の `L` = max(c₁p₁, c₂p₂)、`U` = min(c₁p₁ + c₂p₂, 1 − c₁(1 − p₁), 1 − c₂(1 − p₂))、
  与件は GT12 の `DataS` (Cons h, a₁/h = c₁, a₂/h = c₂, e/a₁h = p₁, e/a₂h = p₂, e/ā₁ā₂h = 0)。

## 公理を満たす構造と、`Sys` の欄の対応表
  存在の定理は「Keynes の公理 13 本を満たす構造」の上の命題として述べる。構造は others/boole・
  others/gt12 と同じ phase16a の `NoX.Ops` と `Boole.SysK` (= `SysNoX` の 11 欄と Def. X の両形)。
  phase6c_model の `KeynesI_model.Sys` (13 欄) との対応は下の表のとおりで、`sys_of_sysK` が
  「`Boole.SysK S` ならば `KeynesI_model.Sys (toSysOps S)`」を、各欄をちょうど一つの成分で埋めて
  機械的に確かめる (`every_value_realized_sys` は `Sys` の形の存在定理)。
  | `KeynesI_model.Ops` の欄 | `NoX.Ops` の欄 | 本ファイルのモデル `nnOps ω` |
  |---|---|---|
  | IProp | P | Finset W (世界の集合) |
  | iand / ior / inot / iiff / itrue | and_ / or_ / not_ / iff_ / tru | ∩ / ∪ / 補集合 / wiff / univ |
  | PrI | pr | wpr ω p h = (p ∩ h の重み) ÷ (h の重み) |
  | Cons | cons | wcons ω h = (h の重み) > 0 |
  | `KeynesI_model.Sys` の欄 | `Boole.SysK` の成分 | モデルの定理 |
  |---|---|---|
  | def_IX_i | SysNoX.def_IX | m_def_IX |
  | def_X_left_i | SysK の第 2 成分 | m_def_X_left |
  | def_X_right_i | SysK の第 3 成分 | m_def_X_right |
  | def_XI_i | SysNoX.def_XI | (実数の除法) |
  | ax_range_lo_i / ax_range_hi_i | SysNoX.range_lo / range_hi | m_range_lo / m_range_hi |
  | def_VIII_i | SysNoX.def_VIII | m_def_VIII |
  | def_VIII_i_src | SysNoX.def_VIII_src | m_def_VIII_src |
  | ax_iii_taut | SysNoX.iii_taut | m_iii_taut |
  | cons_true | SysNoX.cons_tru | 重みの合計 > 0 |
  | cons_of_pos_src | SysNoX.pos_src | m_pos_src |
  | cons_of_pos | SysNoX.pos | m_pos |
  | cons_iff_taut | SysNoX.iff_taut | m_iff_taut |

## モデルの作り (重みが 0 の世界があってもよい)
  世界は七つ (W7 = Fin 7)。(55) の七つの文字に一つずつ当て、重みを A の解にする:
  | 世界 | 文字 | 命題 | A₁ | A₂ | Ev |
  |---|---|---|---|---|---|
  | 0 | λ | e a₁ a₂ | ∈ | ∈ | ∈ |
  | 1 | μ | ē a₁ a₂ | ∈ | ∈ | |
  | 2 | ν | e a₁ ā₂ | ∈ | | ∈ |
  | 3 | ρ | ē a₁ ā₂ | ∈ | | |
  | 4 | σ | e ā₁ a₂ | | ∈ | ∈ |
  | 5 | τ | ē ā₁ a₂ | | ∈ | |
  | 6 | υ | ē ā₁ ā₂ | | | |
  重みは 0 以上の実数で、0 でもよい (両端や p が 0・1 のときに 0 になる)。そこで整合性を
  「空でない」ではなく「重みが正」と読む: wcons ω h := (h の重み) > 0。公理の cons_of_pos と
  cons_of_pos_src から、Cons h のとき Cons (a ∧ h) ⇔ a/h ≠ 0 なので、公理を満たす構造では
  この読みしか取れない (cons_iff_pos_s; 重み 0 の世界だけから成る前提は整合でない)。h の重みが 0 のとき
  wpr ω p h は実数の除法の約定で 0 になる (wpr_of_null; phase6c_model の「h.card = 0 のとき 0」と
  同じ約定)。この約定の下で 13 本がすべて成り立つことは sysK_nn が示す (重みは 0 以上、合計は正)。

## 主定理と、示した範囲
  **示した範囲: 0 < c₁、0 < c₂ (ほかに p₁ ⩽ 1、p₂ ⩽ 1)。この範囲で、区間 (56.1) のなかの
  どの u も、公理 13 本と (56) の与件を満たす構造で e/h = u として起こる (every_value_realized)。
  逆に、公理 13 本と与件を満たすどの構造でも u は区間のなかにある (interval_of_dataS; phase16a の
  th_17_56_1_i と同じ文 Stmt56_1 を構造の上で導いたもの)。合わせて realized_iff。**
  c₁ = 0 または c₂ = 0 の場合は扱っていない (a_r h が整合でなく、e/a_r h = p_r という与件が
  中身を持たない。本ファイルのモデルでは約定により p_r = 0 しか置けない)。

## 6 の仮定の一覧 (every_value_realized)
  | 仮定 | なぜ要るか |
  |---|---|
  | 0 < c₁, 0 < c₂ | a₁h, a₂h が整合であるため (e/a_r h = p_r に中身を持たせる)。モデルでは (a_r の重み) = c_r で割って p_r を出す |
  | p₁ ⩽ 1, p₂ ⩽ 1 | (55) の与件の側の条件 a ⩽ d, b ⩽ e (μ, ρ, τ ⩾ 0 に当たる) |
  | L ⩽ u, u ⩽ U | u が (56.1) の区間のなかにあること |
  依頼文に挙がった c₁ ⩽ 1, c₂ ⩽ 1, 0 ⩽ p₁, 0 ⩽ p₂ と「区間が空でないこと」(TwoConds) は、上の仮定
  から出るので仮定に置いていない (interval_data_side)。u を取らない形 (与件を満たす構造がある ⇔
  Boole.Data ∧ TwoConds) は model_exists_iff。
  **ā₁ā₂h の整合性は仮定していない。** υ = 0 になる解では ā₁ā₂h の重みが 0 で整合でなく、与件
  e/ā₁ā₂h = 0 は約定の 0 で満たされる (GT12.endpoints_realized のモデル 1 も ā₁ā₂ = ∅ で同じ)。
  ā₁ā₂h の整合まで求めると、起こる u は u < 1 − c₁(1 − p₁) かつ u < 1 − c₂(1 − p₂) のものに
  ちょうど限られる (realized_cons_iff: 構造の上の同値)。つまり上限のうち 1 − c_r(1 − p_r) の形の
  二つは、「原因が二つとも無い」ことが整合でない構造でだけ達せられる。下限 c_r p_r と上限
  c₁p₁ + c₂p₂ は、その値が 1 − c₁(1 − p₁) と 1 − c₂(1 − p₂) のどちらよりも小さいかぎり、
  ā₁ā₂h が整合な構造でも達せられる (§ 8、B74 で定理にした: 下限は lower_end_realized_cons・
  lower_cons_iff、和の上限は sum_end_realized_cons・sum_cons_iff、上端のまとめは upper_end_cons_iff)。

## 上端の読み (暫定の裁定 2026-12-06)
  ā₁ā₂h が整合でない構造 (与件 e/ā₁ā₂h = 0 を約定の 0 で満たす構造) は「起こる」に数えない (定義 VI
  folio 134、公理 (i.) の但し書き folio 135、第 11 章 §3 folio 124)。数える場合の定理 = realized_iff・
  upper_end_realized、数えない場合の定理 = realized_cons_iff・strict_of_cons_absent (こちらを主に据える)。
  印刷の (56.1) は ⩽ で書かれており、誤りではない。上限 1 − c_r(1 − p_r) の等号に届くのは、与件の一つ
  (e/ā₁ā₂h = 0) が Keynes の枠組みの外に出るときだけである。

## 定理と依頼の項目の対応 (依存公理: 標 = Lean 標準の公理だけ、K = KeynesI の公理を含む)
  | 項目 | 定理 | 言明 | 依存 |
  |---|---|---|---|
  | A1 存在 | exists_seven, exists_seven_max_min, param_solution, eqs_iff_param | a ⩽ d, b ⩽ e と限界から七つの文字 (司令塔の見立ての取り方 muMin; 解は μ の一径数の族) | 標 |
  | A2 逆・同値 | limits_of_seven, solvable_iff | Solvable ⇔ a ⩽ d ∧ b ⩽ e ∧ Limits55 | 標 |
  | A3 書かれていない条件 | solvableMuFree_iff, data_side_of_mu_nonneg, solvable_iff_muFree_and_data_side, limits_unchanged, data_side_needs_mu_nonneg | μ の符号を問わなければ印刷の限界ちょうど。μ ⩾ 0 は a ⩽ d, b ⩽ e を足すだけで c の限界を変えない | 標 |
  | A4 両端 | nonempty55_iff, nonempty55_iff_exists, lower_end_solvable, upper_end_solvable, solvable_some_iff | 区間が空でない ⇔ 0 ⩽ a, 0 ⩽ b, d ⩽ 1, e ⩽ 1, a + e ⩽ b + 1, b + d ⩽ a + 1 | 標 |
  | A5 挑戦問題の形 | challenge_limits_iff, challenge_data_side, challenge_nonempty_iff, possible_iff_twoConds, challenge_can_be_empty | L ⩽ U ⇔ TwoConds (与件が範囲内のとき)。範囲内でも空になりうる | 標 |
  | B6 どの値も起こる | every_value_realized, every_value_realized_sys, stmt56_1_of_sysK, interval_of_dataS, realized_iff, model_exists_iff | 上の「主定理」 | 標 |
  | B6 モデルと必要性 | sysK_nn, seven_model, cons_iff_pos_s, sys_of_sysK, stmt56_1_needs_def_X | 0 以上の重みのモデルは 13 本を満たす。Def. X を外した 11 本では (56.1) は偽になりうる (phase16a の再掲) | 標 |
  | B6 ā₁ā₂h の整合 | every_value_realized_cons, strict_of_cons_absent, realized_cons_iff | 上の「6 の仮定の一覧」の末尾 | 標 |
  | B6 二つの担体を合わせた形 | conds_of_dataI, data_then_conds_then_model | KeynesI 担体の与件 ⇒ Boole.Data ∧ TwoConds (GT12.L_le_U_of_data) ⇒ 構造がある | K |
  | B7 両端 | lower_end_realized, upper_end_realized | u = L の構造と u = U の構造 | 標 |
  | B8 数値例 | half_endpoints_realized, half_agrees_with_gt12 | c = p = 1/2 で 1/4 と 1/2 (GT12.endpoints_realized と同じ値) | 標 |
  | B74 下限 | lower_end_realized_cons, lower_cons_iff, cons_model_exists_iff, lowerStrict_iff, lt_iff_pos_lowerStrict, pos_of_data_lt, lowerStrict_of_cons_lower | 与件が範囲内で L < U ならば、ā₁ā₂h が整合で e/h = L の構造がある。必要十分は L < 1 − c₁(1 − p₁)、L < 1 − c₂(1 − p₂)。ā₁ā₂h が整合な構造が一つでもあれば下限は届く | 標 |
  | B74 L = U のとき | lower_cons_iff_of_eq, p_zero_of_eq_of_sumStrict, lower_eq_upper_reached_example, lower_eq_upper_not_reached_example | 届く ⇔ 一点の値が和で決まり、ほかの二つより狭義に小さい (このとき p₁ = 0 または p₂ = 0)。届く例と届かない例 | 標 |
  | B74 和の上限 | sum_end_realized_cons, sum_cons_iff, sumStrict_iff, sum_tie_first_example, sum_tie_second_example | c₁p₁ + c₂p₂ がほかの二つより狭義に小さければ、ā₁ā₂h が整合で e/h = c₁p₁ + c₂p₂ の構造がある。片方が等号なら無い | 標 |
  | B74 上端のまとめ | upper_end_cons_iff, upper_cons_iff, upper_strict_iff, U_eq_sum_of_sumStrict, sumStrict_of_cons_upper, cause_cons_iff_pos | ā₁ā₂h が整合な構造で e/h = U ⇔ U が和で決まり、ほかの二つより狭義に小さい。a_r h が整合 ⇔ 0 < c_r | 標 |
  | B74 数値例 | quarter_ends_realized_cons, quarter_lower_model, quarter_upper_model | c₁ = c₂ = 1/4、p₁ = p₂ = 1/2 で 1/8 と 1/4 (重みは (1/8, 1/8, 0, 0, 0, 0, 3/4) と (0, 0, 1/8, 1/8, 1/8, 1/8, 1/2)) | 標 |
  末尾の run_cmd が上の依存の区別を検査し、外れればコンパイルが落ちる。

## 実行方法
  bash tools/check_all.sh others/tp15x17/limits_55_sharp.lean others/tp15x17/sharp_check_7g.lean
-/

import phases.keynes_part_ii_phase6c_model
import others.gt12.interval_decision

namespace TP15x17.Sharp

open KeynesI KeynesI.NoX

/-! ## § 1 算術 (A): (55) の方程式と限界 -/

/-- (55) の方程式 (i.)–(vi.) (folio 163)。 -/
def Eqs (lam mu nu rho sig tau ups a b c d e : ℝ) : Prop :=
  lam + nu = a ∧ lam + sig = b ∧ lam + nu + sig = c ∧ lam + mu + nu + rho = d
    ∧ lam + mu + sig + tau = e ∧ lam + mu + nu + rho + sig + tau + ups = 1

/-- (55) の印刷された限界 (folio 163「Upper limits」「Lower limits」; phase7g th_15_55_worked の
結論と同じ文)。 -/
def Limits55 (a b c d e : ℝ) : Prop :=
  (a ≤ c ∧ b ≤ c) ∧ (c ≤ a + b ∧ c ≤ a + 1 - d ∧ c ≤ b + 1 - e)

/-- 0 以上の七つの文字が (i.)–(vi.) を満たす。 -/
def Solvable (a b c d e : ℝ) : Prop :=
  ∃ lam mu nu rho sig tau ups : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧ 0 ≤ nu ∧ 0 ≤ rho ∧ 0 ≤ sig ∧ 0 ≤ tau
    ∧ 0 ≤ ups ∧ Eqs lam mu nu rho sig tau ups a b c d e

/-- μ の符号だけ問わない形 (ほかの六つの文字は 0 以上)。 -/
def SolvableMuFree (a b c d e : ℝ) : Prop :=
  ∃ lam mu nu rho sig tau ups : ℝ, 0 ≤ lam ∧ 0 ≤ nu ∧ 0 ≤ rho ∧ 0 ≤ sig ∧ 0 ≤ tau
    ∧ 0 ≤ ups ∧ Eqs lam mu nu rho sig tau ups a b c d e

/-- 限界の区間が空でない: max(a, b) ⩽ min(a + b, a + 1 − d, b + 1 − e)。 -/
def Nonempty55 (a b d e : ℝ) : Prop := max a b ≤ min (a + b) (min (a + 1 - d) (b + 1 - e))

/-- 司令塔の見立ての μ の取り方: μ の範囲の下端 max(0, c + d + e − a − b − 1)。 -/
noncomputable def muMin (a b c d e : ℝ) : ℝ := max 0 (c + d + e - a - b - 1)

/-- (i.)–(vi.) は、印刷の消去の行 (σ = c − a, ν = c − b, λ = a + b − c, ρ = d − a − μ,
τ = e − b − μ, υ = 1 − c − d + a − e + b + μ) と同値。解は μ を径数とする一つの族。 -/
theorem eqs_iff_param (lam mu nu rho sig tau ups a b c d e : ℝ) :
    Eqs lam mu nu rho sig tau ups a b c d e ↔
      (lam = a + b - c ∧ nu = c - b ∧ sig = c - a ∧ rho = d - a - mu ∧ tau = e - b - mu
        ∧ ups = 1 - c - d + a - e + b + mu) := by
  unfold Eqs
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- 限界のなかの c と、範囲 max(0, c + d + e − a − b − 1) ⩽ m ⩽ min(d − a, e − b) の m について、
μ := m と置いた七つの文字は 0 以上で (i.)–(vi.) を満たす。 -/
theorem param_solution {a b c d e m : ℝ} (hL : Limits55 a b c d e)
    (hm0 : 0 ≤ m) (hm1 : c + d + e - a - b - 1 ≤ m) (hm2 : m ≤ d - a) (hm3 : m ≤ e - b) :
    0 ≤ a + b - c ∧ 0 ≤ m ∧ 0 ≤ c - b ∧ 0 ≤ d - a - m ∧ 0 ≤ c - a ∧ 0 ≤ e - b - m
      ∧ 0 ≤ 1 - c - d + a - e + b + m
      ∧ Eqs (a + b - c) m (c - b) (d - a - m) (c - a) (e - b - m) (1 - c - d + a - e + b + m)
          a b c d e := by
  obtain ⟨⟨h1, h2⟩, h3, -, -⟩ := hL
  refine ⟨by linarith, hm0, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [eqs_iff_param]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- muMin は μ の範囲のなかにある (a ⩽ d, b ⩽ e と限界から)。 -/
theorem muMin_bounds {a b c d e : ℝ} (had : a ≤ d) (hbe : b ≤ e) (hL : Limits55 a b c d e) :
    0 ≤ muMin a b c d e ∧ c + d + e - a - b - 1 ≤ muMin a b c d e
      ∧ muMin a b c d e ≤ d - a ∧ muMin a b c d e ≤ e - b := by
  obtain ⟨-, -, h4, h5⟩ := hL
  exact ⟨le_max_left _ _, le_max_right _ _, max_le (by linarith) (by linarith),
    max_le (by linarith) (by linarith)⟩

/-- 限界の言い直し: Limits55 ⇔ max(a, b) ⩽ c ⩽ min(a + b, a + 1 − d, b + 1 − e)。 -/
theorem limits55_iff_max_min (a b c d e : ℝ) :
    Limits55 a b c d e ↔ (max a b ≤ c ∧ c ≤ min (a + b) (min (a + 1 - d) (b + 1 - e))) := by
  unfold Limits55
  rw [max_le_iff, le_min_iff, le_min_iff]

/-- **A1 存在**: a ⩽ d、b ⩽ e で c が限界のなかにあれば、0 以上の七つの文字で (i.)–(vi.) を
満たすものがある (λ = a + b − c, ν = c − b, σ = c − a, μ = muMin, ρ = d − a − μ, τ = e − b − μ,
υ = 1 − c − d + a − e + b + μ)。 -/
theorem exists_seven {a b c d e : ℝ} (had : a ≤ d) (hbe : b ≤ e) (hL : Limits55 a b c d e) :
    Solvable a b c d e := by
  obtain ⟨m0, m1, m2, m3⟩ := muMin_bounds had hbe hL
  exact ⟨_, _, _, _, _, _, _, param_solution hL m0 m1 m2 m3⟩

/-- A1 を依頼の書き方 (max, min) で。 -/
theorem exists_seven_max_min {a b c d e : ℝ} (had : a ≤ d) (hbe : b ≤ e) (h1 : max a b ≤ c)
    (h2 : c ≤ min (a + b) (min (a + 1 - d) (b + 1 - e))) : Solvable a b c d e :=
  exists_seven had hbe ((limits55_iff_max_min a b c d e).mpr ⟨h1, h2⟩)

/-- **A2 逆**: 0 以上の七つの文字が (i.)–(vi.) を満たせば、c は限界のなかにあり
(th_15_55_worked と同じ文)、かつ a ⩽ d、b ⩽ e。 -/
theorem limits_of_seven {a b c d e : ℝ} (hs : Solvable a b c d e) :
    Limits55 a b c d e ∧ a ≤ d ∧ b ≤ e := by
  obtain ⟨lam, mu, nu, rho, sig, tau, ups, hlam, hmu, hnu, hrho, hsig, htau, hups,
    h1, h2, h3, h4, h5, h6⟩ := hs
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **A1 と A2 を合わせた同値**: 0 以上の七つの文字で (i.)–(vi.) が解ける ⇔ a ⩽ d、b ⩽ e、かつ
c が印刷された限界のなかにある。 -/
theorem solvable_iff (a b c d e : ℝ) :
    Solvable a b c d e ↔ (a ≤ d ∧ b ≤ e ∧ Limits55 a b c d e) :=
  ⟨fun hs => ⟨(limits_of_seven hs).2.1, (limits_of_seven hs).2.2, (limits_of_seven hs).1⟩,
    fun ⟨had, hbe, hL⟩ => exists_seven had hbe hL⟩

/-! ### A3 Keynes が書いていない条件 a ⩽ d、b ⩽ e

印刷された消去は μ ⩾ 0 を使わない (B68 の記録)。μ の符号を問わなければ、(i.)–(vi.) が解ける
条件は印刷された限界ちょうどである (solvableMuFree_iff)。μ ⩾ 0 を足すと与件の側の条件
a ⩽ d、b ⩽ e がちょうど加わる (solvable_iff_muFree_and_data_side)。この二つは c を含まないので、
c の限界は変わらない (limits_unchanged)。 -/

/-- μ の符号を問わない形: (i.)–(vi.) が解ける ⇔ c が印刷された限界のなかにある
(μ := c + d + e − a − b − 1 と取る)。 -/
theorem solvableMuFree_iff (a b c d e : ℝ) :
    SolvableMuFree a b c d e ↔ Limits55 a b c d e := by
  constructor
  · rintro ⟨lam, mu, nu, rho, sig, tau, ups, hlam, hnu, hrho, hsig, htau, hups,
      h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    refine ⟨a + b - c, c + d + e - a - b - 1, c - b, d - a - (c + d + e - a - b - 1), c - a,
      e - b - (c + d + e - a - b - 1), 1 - c - d + a - e + b + (c + d + e - a - b - 1),
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
    rw [eqs_iff_param]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- a ⩽ d、b ⩽ e は μ ⩾ 0 (と ρ ⩾ 0、τ ⩾ 0) から出る: d − a = μ + ρ、e − b = μ + τ。 -/
theorem data_side_of_mu_nonneg {lam mu nu rho sig tau ups a b c d e : ℝ}
    (hE : Eqs lam mu nu rho sig tau ups a b c d e) (hmu : 0 ≤ mu) (hrho : 0 ≤ rho)
    (htau : 0 ≤ tau) : a ≤ d ∧ b ≤ e := by
  obtain ⟨h1, h2, -, h4, h5, -⟩ := hE
  constructor <;> linarith

/-- μ ⩾ 0 を足すと、与件の側の条件 a ⩽ d、b ⩽ e がちょうど加わる。 -/
theorem solvable_iff_muFree_and_data_side (a b c d e : ℝ) :
    Solvable a b c d e ↔ (SolvableMuFree a b c d e ∧ a ≤ d ∧ b ≤ e) := by
  rw [solvable_iff, solvableMuFree_iff]
  tauto

/-- **c の限界は変わらない**: a ⩽ d、b ⩽ e のとき、μ ⩾ 0 を課しても課さなくても、解ける c は同じ。 -/
theorem limits_unchanged {a b c d e : ℝ} (had : a ≤ d) (hbe : b ≤ e) :
    Solvable a b c d e ↔ SolvableMuFree a b c d e := by
  rw [solvable_iff_muFree_and_data_side]
  tauto

/-- μ ⩾ 0 が無ければ a ⩽ d は出ない: a = b = c = e = 1/2、d = 1/4 は印刷された限界を満たし、
μ の符号を問わなければ解けるが、a > d で、どの解でも μ < 0。0 以上の七つの文字では解けない。 -/
theorem data_side_needs_mu_nonneg :
    Limits55 (1/2) (1/2) (1/2) (1/4) (1/2) ∧ SolvableMuFree (1/2) (1/2) (1/2) (1/4) (1/2)
      ∧ ¬ ((1/2 : ℝ) ≤ 1/4) ∧ ¬ Solvable (1/2) (1/2) (1/2) (1/4) (1/2)
      ∧ ∀ lam mu nu rho sig tau ups : ℝ,
          Eqs lam mu nu rho sig tau ups (1/2) (1/2) (1/2) (1/4) (1/2) → 0 ≤ rho → mu < 0 := by
  have hL : Limits55 (1/2) (1/2) (1/2) (1/4) (1/2) := by
    unfold Limits55; norm_num
  refine ⟨hL, (solvableMuFree_iff _ _ _ _ _).mpr hL, by norm_num, ?_, ?_⟩
  · intro hs
    have := (limits_of_seven hs).2.1
    norm_num at this
  · rintro lam mu nu rho sig tau ups ⟨h1, -, -, h4, -, -⟩ hrho
    linarith

/-! ### A4 区間が空でない条件と両端 -/

/-- **区間が空でない条件**: max(a, b) ⩽ min(a + b, a + 1 − d, b + 1 − e) ⇔
0 ⩽ a、0 ⩽ b、d ⩽ 1、e ⩽ 1、a + e ⩽ b + 1、b + d ⩽ a + 1。 -/
theorem nonempty55_iff (a b d e : ℝ) :
    Nonempty55 a b d e ↔ (0 ≤ a ∧ 0 ≤ b ∧ d ≤ 1 ∧ e ≤ 1 ∧ a + e ≤ b + 1 ∧ b + d ≤ a + 1) := by
  unfold Nonempty55
  rw [max_le_iff, le_min_iff, le_min_iff, le_min_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- 区間が空でない ⇔ 限界のなかに c がある。 -/
theorem nonempty55_iff_exists (a b d e : ℝ) :
    Nonempty55 a b d e ↔ ∃ c, Limits55 a b c d e := by
  constructor
  · intro hn
    exact ⟨max a b, (limits55_iff_max_min a b _ d e).mpr ⟨le_refl _, hn⟩⟩
  · rintro ⟨c, hc⟩
    obtain ⟨h1, h2⟩ := (limits55_iff_max_min a b c d e).mp hc
    exact h1.trans h2

/-- **下限が起こる**: a ⩽ d、b ⩽ e で区間が空でなければ、c = max(a, b) の解がある。 -/
theorem lower_end_solvable {a b d e : ℝ} (had : a ≤ d) (hbe : b ≤ e) (hn : Nonempty55 a b d e) :
    Solvable a b (max a b) d e :=
  exists_seven_max_min had hbe (le_refl _) hn

/-- **上限が起こる**: a ⩽ d、b ⩽ e で区間が空でなければ、c = min(a + b, a + 1 − d, b + 1 − e) の
解がある。 -/
theorem upper_end_solvable {a b d e : ℝ} (had : a ≤ d) (hbe : b ≤ e) (hn : Nonempty55 a b d e) :
    Solvable a b (min (a + b) (min (a + 1 - d) (b + 1 - e))) d e :=
  exists_seven_max_min had hbe hn (le_refl _)

/-- ある c で解ける ⇔ a ⩽ d、b ⩽ e、かつ区間が空でない。 -/
theorem solvable_some_iff (a b d e : ℝ) :
    (∃ c, Solvable a b c d e) ↔ (a ≤ d ∧ b ≤ e ∧ Nonempty55 a b d e) := by
  constructor
  · rintro ⟨c, hs⟩
    obtain ⟨had, hbe, hL⟩ := (solvable_iff a b c d e).mp hs
    exact ⟨had, hbe, (nonempty55_iff_exists a b d e).mpr ⟨c, hL⟩⟩
  · rintro ⟨had, hbe, hn⟩
    exact ⟨_, lower_end_solvable had hbe hn⟩

/-! ### A5 挑戦問題の形: a := c₁p₁, b := c₂p₂, c := u, d := c₁, e := c₂ -/

/-- 四つの与件のあいだの二つの条件: c₁p₁ ⩽ 1 − c₂(1 − p₂) かつ c₂p₂ ⩽ 1 − c₁(1 − p₁)
(folio 186〜189 に当たる文は無い)。 -/
def TwoConds (c₁ c₂ p₁ p₂ : ℝ) : Prop :=
  c₁ * p₁ ≤ 1 - c₂ * (1 - p₂) ∧ c₂ * p₂ ≤ 1 - c₁ * (1 - p₁)

/-- 挑戦問題の与件を入れた (55) の限界は (56.1) の区間。 -/
theorem challenge_limits_iff (c₁ c₂ p₁ p₂ u : ℝ) :
    Limits55 (c₁ * p₁) (c₂ * p₂) u c₁ c₂
      ↔ (GT12.L c₁ c₂ p₁ p₂ ≤ u ∧ u ≤ GT12.U c₁ c₂ p₁ p₂) := by
  rw [limits55_iff_max_min]
  unfold GT12.L GT12.U
  rw [show c₁ * p₁ + 1 - c₁ = 1 - c₁ * (1 - p₁) by ring,
    show c₂ * p₂ + 1 - c₂ = 1 - c₂ * (1 - p₂) by ring]

/-- 挑戦問題の与件を入れた「区間が空でない」は L ⩽ U。 -/
theorem challenge_nonempty (c₁ c₂ p₁ p₂ : ℝ) :
    Nonempty55 (c₁ * p₁) (c₂ * p₂) c₁ c₂ ↔ GT12.L c₁ c₂ p₁ p₂ ≤ GT12.U c₁ c₂ p₁ p₂ := by
  unfold Nonempty55 GT12.L GT12.U
  rw [show c₁ * p₁ + 1 - c₁ = 1 - c₁ * (1 - p₁) by ring,
    show c₂ * p₂ + 1 - c₂ = 1 - c₂ * (1 - p₂) by ring]

/-- 与件が範囲内 (0 ⩽ c_r, p_r ⩽ 1) なら、(55) の与件の側の条件 a ⩽ d、b ⩽ e は出る。 -/
theorem challenge_data_side {c₁ c₂ p₁ p₂ : ℝ} (hd : Boole.Data c₁ c₂ p₁ p₂) :
    c₁ * p₁ ≤ c₁ ∧ c₂ * p₂ ≤ c₂ := by
  obtain ⟨h1, -, h3, -, -, h6, -, h8⟩ := hd
  exact ⟨mul_le_of_le_one_right h1 h6, mul_le_of_le_one_right h3 h8⟩

/-- **A5**: 与件が範囲内のとき、区間 (56.1) が空でない ⇔ TwoConds。 -/
theorem challenge_nonempty_iff {c₁ c₂ p₁ p₂ : ℝ} (hd : Boole.Data c₁ c₂ p₁ p₂) :
    GT12.L c₁ c₂ p₁ p₂ ≤ GT12.U c₁ c₂ p₁ p₂ ↔ TwoConds c₁ c₂ p₁ p₂ := by
  rw [← challenge_nonempty, nonempty55_iff]
  obtain ⟨h1, h2, h3, h4, h5, -, h7, -⟩ := hd
  unfold TwoConds
  constructor
  · rintro ⟨-, -, -, -, k5, k6⟩
    constructor <;> linarith
  · rintro ⟨k1, k2⟩
    exact ⟨mul_nonneg h1 h5, mul_nonneg h3 h7, h2, h4, by linarith, by linarith⟩

/-- Boole の側: boole_1854 の `Boole.Possible` (限界の区間が空でない) は、与件が範囲内のとき
TwoConds と同値。 -/
theorem possible_iff_twoConds {c₁ c₂ p₁ p₂ : ℝ} (hd : Boole.Data c₁ c₂ p₁ p₂) :
    Boole.Possible c₁ c₂ p₁ p₂ ↔ TwoConds c₁ c₂ p₁ p₂ :=
  challenge_nonempty_iff hd

/-- **区間が空でないことは範囲からは出ない**: c₁ = c₂ = 1, p₁ = 1, p₂ = 0 は範囲内だが、
L = 1 > 0 = U で、TwoConds の一つ目が破れる。 -/
theorem challenge_can_be_empty :
    Boole.Data 1 1 1 0 ∧ ¬ (GT12.L 1 1 1 0 ≤ GT12.U 1 1 1 0) ∧ ¬ TwoConds 1 1 1 0 := by
  have hd : Boole.Data 1 1 1 0 := by
    unfold Boole.Data; norm_num
  have ht : ¬ TwoConds 1 1 1 0 := by
    unfold TwoConds; norm_num
  exact ⟨hd, fun h => ht ((challenge_nonempty_iff hd).mp h), ht⟩

/-! ## § 2 公理 13 本を満たすどの構造でも (56.1) が成り立つ

phase16a の th_17_56_1_i (KeynesI 担体の定理) と同じ文 `Stmt56_1` を、`Boole.SysK` を満たす任意の
構造の上で導く。補完律 (1)、(12)、代入は phase16a の証明を構造の欄で書き直したもの。 -/

section Generic

variable {S : Ops}

theorem noX_of_sysK (hS : Boole.SysK S) : SysNoX S := by
  obtain ⟨h, -, -⟩ := hS
  exact h

theorem xl_of_sysK (hS : Boole.SysK S) :
    ∀ p q h, S.pr (S.and_ p q) h = S.pr p (S.and_ q h) * S.pr q h := by
  obtain ⟨-, h, -⟩ := hS
  exact h

theorem xr_of_sysK (hS : Boole.SysK S) :
    ∀ p q h, S.pr (S.and_ p q) h = S.pr q (S.and_ p h) * S.pr p h := by
  obtain ⟨-, -, h⟩ := hS
  exact h

theorem tru_certain (hS : Boole.SysK S) (h : S.P) (hc : S.cons h) : S.pr S.tru h = 1 :=
  (noX_of_sysK hS).iii_taut Form.tru (fun _ => S.tru) h hc (fun _ => rfl)

theorem true_conj (hS : Boole.SysK S) (a h : S.P) (hc : S.cons h) :
    S.pr (S.and_ S.tru a) h = S.pr a h := by
  have hr := xl_of_sysK hS S.tru a h
  by_cases ha : S.pr a h = 0
  · rw [ha, mul_zero] at hr
    rw [hr, ha]
  · have hca : S.cons (S.and_ a h) := (noX_of_sysK hS).pos a h ha hc
    rw [tru_certain hS _ hca, one_mul] at hr
    exact hr

/-- Cons h のとき、Cons (a ∧ h) ⇔ a/h ≠ 0 (cons_of_pos と cons_of_pos_src)。公理を満たす構造では、
整合な前提の下で確率 0 の命題を足した前提は整合でない。 -/
theorem cons_iff_pos_s (hS : Boole.SysK S) (a h : S.P) (hc : S.cons h) :
    S.cons (S.and_ a h) ↔ S.pr a h ≠ 0 :=
  ⟨(noX_of_sysK hS).pos_src a h, fun hne => (noX_of_sysK hS).pos a h hne hc⟩

/-- 補完律 (1) (folio 139): a/h + ā/h = 1 (Cons h)。 -/
theorem compl_law (hS : Boole.SysK S) (a h : S.P) (hc : S.cons h) :
    S.pr a h + S.pr (S.not_ a) h = 1 := by
  have step := (noX_of_sysK hS).def_IX S.tru a h
  rw [true_conj hS (S.not_ a) h hc, true_conj hS a h hc, tru_certain hS h hc] at step
  linarith

theorem taut_neg_zero (hS : Boole.SysK S) (f : Form) (env : ℕ → S.P) (h : S.P) (hc : S.cons h)
    (ht : Taut (Form.neg f)) : S.pr (S.interp env f) h = 0 := by
  have h1 : S.pr (S.not_ (S.interp env f)) h = 1 :=
    (noX_of_sysK hS).iii_taut (Form.neg f) env h hc ht
  have h2 := compl_law hS (S.interp env f) h hc
  linarith

theorem conj_neg_cert_zero (hS : Boole.SysK S) (x E h : S.P) (hc : S.cons h)
    (hE : S.pr E h = 1) : S.pr (S.and_ x (S.not_ E)) h = 0 := by
  have h1 := compl_law hS E h hc
  have hnE : S.pr (S.not_ E) h = 0 := by linarith
  rw [xl_of_sysK hS x (S.not_ E) h, hnE, mul_zero]

/-- (12) (folio 141): (a ≡ b)/h = 1 ならば a/h = b/h (phase16a th_12_i_short と同じ経路)。 -/
theorem th_12_s (hS : Boole.SysK S) (a b h : S.P) (hc : S.cons h)
    (hcert : S.pr (S.iff_ a b) h = 1) : S.pr a h = S.pr b h := by
  have hN := noX_of_sysK hS
  have hba : S.pr (S.and_ b (S.not_ a)) h = 0 := by
    have s := hN.def_IX (S.and_ b (S.not_ a)) (S.iff_ a b) h
    have z1 := conj_neg_cert_zero hS (S.and_ b (S.not_ a)) (S.iff_ a b) h hc hcert
    have z2 : S.pr (S.and_ (S.and_ b (S.not_ a)) (S.iff_ a b)) h = 0 :=
      taut_neg_zero hS
        (Form.conj (Form.conj (Form.var 1) (Form.neg (Form.var 0)))
          (Form.iffF (Form.var 0) (Form.var 1)))
        (fun n => match n with | 0 => a | _ => b) h hc
        (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])
    linarith
  have hab : S.pr (S.and_ a (S.not_ b)) h = 0 := by
    have s := hN.def_IX (S.and_ a (S.not_ b)) (S.iff_ a b) h
    have z1 := conj_neg_cert_zero hS (S.and_ a (S.not_ b)) (S.iff_ a b) h hc hcert
    have z2 : S.pr (S.and_ (S.and_ a (S.not_ b)) (S.iff_ a b)) h = 0 :=
      taut_neg_zero hS
        (Form.conj (Form.conj (Form.var 0) (Form.neg (Form.var 1)))
          (Form.iffF (Form.var 0) (Form.var 1)))
        (fun n => match n with | 0 => a | _ => b) h hc
        (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])
    linarith
  have e1 := hN.def_IX a b h
  have e2 := hN.def_IX b a h
  have e3 := xl_of_sysK hS a b h
  have e4 := xr_of_sysK hS b a h
  linarith

/-- 代入: 恒真な同値で結ばれた二つの式の確率は等しい (公理 (iii) と (12))。 -/
theorem subst_taut_s (hS : Boole.SysK S) (f g : Form) (env : ℕ → S.P) (h : S.P) (hc : S.cons h)
    (ht : Taut (Form.iffF f g)) : S.pr (S.interp env f) h = S.pr (S.interp env g) h :=
  th_12_s hS _ _ h hc ((noX_of_sysK hS).iii_taut (Form.iffF f g) env h hc ht)

/-- 連言の交換 (Def. X の両形)。 -/
theorem conj_comm_s (hS : Boole.SysK S) (p q h : S.P) :
    S.pr (S.and_ p q) h = S.pr (S.and_ q p) h := by
  rw [xl_of_sysK hS p q h, xr_of_sysK hS q p h]

/-- **公理 13 本を満たすどの構造でも (56.1) が成り立つ** (phase16a の `Stmt56_1`; th_17_56_1_i と
同じ文)。Def. X を外した 11 本では偽になりうる (phase16a model_56_1_fails) のと対になる。 -/
theorem stmt56_1_of_sysK (hS : Boole.SysK S) : Stmt56_1 S := by
  intro a₁ a₂ e h hc hexh
  have hN := noX_of_sysK hS
  have hXl := xl_of_sysK hS
  -- 下限 c_r p_r ⩽ u
  have s1 := hN.def_IX e a₁ h
  have s2 := hN.def_IX e a₂ h
  have x1 := hXl e a₁ h
  have x2 := hXl e a₂ h
  have l1 := hN.range_lo (S.and_ e (S.not_ a₁)) h
  have l2 := hN.range_lo (S.and_ e (S.not_ a₂)) h
  -- 上限 1 − c_r(1 − p_r)
  have y1 := hXl e (S.not_ a₁) h
  have y2 := hXl e (S.not_ a₂) h
  have n1 := compl_law hS a₁ h hc
  have n2 := compl_law hS a₂ h hc
  have b1 : S.pr e (S.and_ (S.not_ a₁) h) * S.pr (S.not_ a₁) h ≤ S.pr (S.not_ a₁) h :=
    mul_le_of_le_one_left (hN.range_lo _ _) (hN.range_hi _ _)
  have b2 : S.pr e (S.and_ (S.not_ a₂) h) * S.pr (S.not_ a₂) h ≤ S.pr (S.not_ a₂) h :=
    mul_le_of_le_one_left (hN.range_lo _ _) (hN.range_hi _ _)
  -- 上限 c₁p₁ + c₂p₂
  have hsum : S.pr e h
      ≤ S.pr e (S.and_ a₁ h) * S.pr a₁ h + S.pr e (S.and_ a₂ h) * S.pr a₂ h := by
    have t1 := hN.def_IX e (S.and_ (S.not_ a₁) (S.not_ a₂)) h
    have z : S.pr (S.and_ e (S.and_ (S.not_ a₁) (S.not_ a₂))) h = 0 := by
      rw [hXl e (S.and_ (S.not_ a₁) (S.not_ a₂)) h, hexh, zero_mul]
    have t2 := hN.def_IX (S.and_ e (S.not_ (S.and_ (S.not_ a₁) (S.not_ a₂)))) a₁ h
    have m1 : S.pr (S.and_ (S.and_ e (S.not_ (S.and_ (S.not_ a₁) (S.not_ a₂)))) a₁) h
        ≤ S.pr e (S.and_ a₁ h) * S.pr a₁ h := by
      rw [hXl (S.and_ e (S.not_ (S.and_ (S.not_ a₁) (S.not_ a₂)))) a₁ h]
      have k1 := hN.def_IX e (S.and_ (S.not_ a₁) (S.not_ a₂)) (S.and_ a₁ h)
      have k2 := hN.range_lo (S.and_ e (S.and_ (S.not_ a₁) (S.not_ a₂))) (S.and_ a₁ h)
      exact mul_le_mul_of_nonneg_right (by linarith) (hN.range_lo a₁ h)
    have e1 : S.pr (S.and_ (S.and_ e (S.not_ (S.and_ (S.not_ a₁) (S.not_ a₂)))) (S.not_ a₁)) h
        = S.pr (S.and_ (S.and_ e (S.not_ a₁)) a₂) h :=
      subst_taut_s hS
        (Form.conj (Form.conj (.var 0)
          (Form.neg (Form.conj (Form.neg (.var 1)) (Form.neg (.var 2))))) (Form.neg (.var 1)))
        (Form.conj (Form.conj (.var 0) (Form.neg (.var 1))) (.var 2))
        (fun n => match n with | 0 => e | 1 => a₁ | _ => a₂) h hc
        (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
              simp [evalB, h0, h1, h2])
    have m2 : S.pr (S.and_ (S.and_ e (S.not_ a₁)) a₂) h ≤ S.pr e (S.and_ a₂ h) * S.pr a₂ h := by
      rw [hXl (S.and_ e (S.not_ a₁)) a₂ h]
      have k1 := hN.def_IX e a₁ (S.and_ a₂ h)
      have k2 := hN.range_lo (S.and_ e a₁) (S.and_ a₂ h)
      exact mul_le_mul_of_nonneg_right (by linarith) (hN.range_lo a₂ h)
    linarith
  exact ⟨max_le (by linarith) (by linarith),
    le_min (by linarith) (le_min (by linarith) (by linarith))⟩

/-- 公理 13 本と (56) の与件を満たすどの構造でも、u = e/h は区間 (56.1) のなかにある。 -/
theorem interval_of_dataS (hS : Boole.SysK S) {a₁ a₂ e h : S.P} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂) :
    GT12.L c₁ c₂ p₁ p₂ ≤ S.pr e h ∧ S.pr e h ≤ GT12.U c₁ c₂ p₁ p₂ := by
  obtain ⟨hc, rfl, rfl, rfl, rfl, hx⟩ := hd
  exact stmt56_1_of_sysK hS a₁ a₂ e h hc hx

/-- 公理 13 本と与件を満たす構造では、四つの与件は範囲内 (範囲の公理)。 -/
theorem data_range_of_dataS (hS : Boole.SysK S) {a₁ a₂ e h : S.P} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂) : Boole.Data c₁ c₂ p₁ p₂ := by
  have hN := noX_of_sysK hS
  obtain ⟨-, rfl, rfl, rfl, rfl, -⟩ := hd
  exact ⟨hN.range_lo _ _, hN.range_hi _ _, hN.range_lo _ _, hN.range_hi _ _,
    hN.range_lo _ _, hN.range_hi _ _, hN.range_lo _ _, hN.range_hi _ _⟩

/-- ēa/h = (a/h)(1 − e/ah) (Cons h; a/h = 0 のときは両辺 0)。 -/
theorem neg_e_and_cause (hS : Boole.SysK S) (a e h : S.P) (hc : S.cons h) :
    S.pr (S.and_ (S.not_ e) a) h = S.pr a h * (1 - S.pr e (S.and_ a h)) := by
  have x := xl_of_sysK hS (S.not_ e) a h
  by_cases ha : S.pr a h = 0
  · rw [x, ha]; ring
  · have hca : S.cons (S.and_ a h) := (noX_of_sysK hS).pos a h ha hc
    have n := compl_law hS e (S.and_ a h) hca
    rw [x, show S.pr (S.not_ e) (S.and_ a h) = 1 - S.pr e (S.and_ a h) by linarith]
    ring

/-- ā/ēh · ē/h = 1 − e/h − (a/h)(1 − e/ah) (= ēā/h)。 -/
theorem neg_e_neg_cause (hS : Boole.SysK S) (a e h : S.P) (hc : S.cons h) :
    S.pr (S.not_ a) (S.and_ (S.not_ e) h) * S.pr (S.not_ e) h
      = 1 - S.pr e h - S.pr a h * (1 - S.pr e (S.and_ a h)) := by
  have r := xr_of_sysK hS (S.not_ e) (S.not_ a) h
  have d := (noX_of_sysK hS).def_IX (S.not_ e) a h
  have n := compl_law hS e h hc
  have k := neg_e_and_cause hS a e h hc
  linarith

/-- **ā₁ā₂h が整合な構造では、上限 1 − c_r(1 − p_r) は達せられない**: 公理 13 本と与件を満たし、
ā₁ā₂h が整合ならば u < 1 − c₁(1 − p₁) かつ u < 1 − c₂(1 − p₂)。 -/
theorem strict_of_cons_absent (hS : Boole.SysK S) {a₁ a₂ e h : S.P} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂)
    (hcq : S.cons (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h)) :
    S.pr e h < 1 - c₁ * (1 - p₁) ∧ S.pr e h < 1 - c₂ * (1 - p₂) := by
  have hN := noX_of_sysK hS
  obtain ⟨hc, rfl, rfl, rfl, rfl, hx⟩ := hd
  have hq0 := hN.pos_src _ _ hcq
  have hqpos : 0 < S.pr (S.and_ (S.not_ a₁) (S.not_ a₂)) h :=
    lt_of_le_of_ne (hN.range_lo _ _) (Ne.symm hq0)
  have d1 := hN.def_IX (S.and_ (S.not_ a₁) (S.not_ a₂)) e h
  have z : S.pr (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) e) h = 0 := by
    rw [xr_of_sysK hS (S.and_ (S.not_ a₁) (S.not_ a₂)) e h, hx, zero_mul]
  have k := xl_of_sysK hS (S.and_ (S.not_ a₁) (S.not_ a₂)) (S.not_ e) h
  have A1 := neg_e_neg_cause hS a₁ e h hc
  have A2 := neg_e_neg_cause hS a₂ e h hc
  have le1 : S.pr (S.and_ (S.not_ a₁) (S.not_ a₂)) (S.and_ (S.not_ e) h)
      ≤ S.pr (S.not_ a₁) (S.and_ (S.not_ e) h) := by
    have k1 := hN.def_IX (S.not_ a₁) a₂ (S.and_ (S.not_ e) h)
    have k2 := hN.range_lo (S.and_ (S.not_ a₁) a₂) (S.and_ (S.not_ e) h)
    linarith
  have le2 : S.pr (S.and_ (S.not_ a₁) (S.not_ a₂)) (S.and_ (S.not_ e) h)
      ≤ S.pr (S.not_ a₂) (S.and_ (S.not_ e) h) := by
    have k0 := conj_comm_s hS (S.not_ a₁) (S.not_ a₂) (S.and_ (S.not_ e) h)
    have k1 := hN.def_IX (S.not_ a₂) a₁ (S.and_ (S.not_ e) h)
    have k2 := hN.range_lo (S.and_ (S.not_ a₂) a₁) (S.and_ (S.not_ e) h)
    linarith
  have ne0 := hN.range_lo (S.not_ e) h
  have m1 := mul_le_mul_of_nonneg_right le1 ne0
  have m2 := mul_le_mul_of_nonneg_right le2 ne0
  constructor <;> linarith

end Generic

/-! ## § 3 0 以上の重みのモデル: 公理 13 本をすべて満たす

世界の型 W (有限)、重み ω : W → ℝ (0 以上、合計は正)。命題 = 世界の集合。
x/h := (x ∩ h の重み) ÷ (h の重み)、Cons h := (h の重み) > 0。重みが 0 の世界があってよい。 -/

section Model

variable {W : Type} [Fintype W] [DecidableEq W]

/-- 命題 p の重み (p に入る世界の重みの和)。 -/
def wsum (ω : W → ℝ) (p : Finset W) : ℝ := ∑ w ∈ p, ω w

/-- x/h := (x ∩ h の重み) ÷ (h の重み)。h の重みが 0 のときは実数の除法の約定で 0。 -/
noncomputable def wpr (ω : W → ℝ) (p h : Finset W) : ℝ := wsum ω (p ∩ h) / wsum ω h

/-- 整合性: h の重みが正。 -/
def wcons (ω : W → ℝ) (h : Finset W) : Prop := 0 < wsum ω h

/-- 同値 (p ∩ q) ∪ (pᶜ ∩ qᶜ)。 -/
def wiff (p q : Finset W) : Finset W := (p ∩ q) ∪ (pᶜ ∩ qᶜ)

/-- 0 以上の重み ω のモデル。 -/
noncomputable def nnOps (ω : W → ℝ) : Ops where
  P := Finset W
  and_ := fun p q => p ∩ q
  or_ := fun p q => p ∪ q
  not_ := fun p => pᶜ
  iff_ := wiff
  tru := Finset.univ
  pr := wpr ω
  cons := wcons ω

omit [Fintype W] in
/-- 約定: h の重みが 0 のとき x/h = 0。 -/
theorem wpr_of_null {ω : W → ℝ} {p h : Finset W} (hh : wsum ω h = 0) : wpr ω p h = 0 := by
  unfold wpr
  rw [hh, div_zero]

omit [Fintype W] [DecidableEq W] in
theorem wsum_nonneg {ω : W → ℝ} (hω : ∀ w, 0 ≤ ω w) (p : Finset W) : 0 ≤ wsum ω p :=
  Finset.sum_nonneg (fun w _ => hω w)

omit [Fintype W] [DecidableEq W] in
theorem wsum_mono {ω : W → ℝ} (hω : ∀ w, 0 ≤ ω w) {p q : Finset W} (hpq : p ⊆ q) :
    wsum ω p ≤ wsum ω q :=
  Finset.sum_le_sum_of_subset_of_nonneg hpq (fun w _ _ => hω w)

theorem wsum_split (ω : W → ℝ) (p q : Finset W) :
    wsum ω (p ∩ q) + wsum ω (p ∩ qᶜ) = wsum ω p := by
  have e1 : p ∩ q = p.filter (· ∈ q) := by
    ext w; simp
  have e2 : p ∩ qᶜ = p.filter (· ∉ q) := by
    ext w; simp
  rw [e1, e2]
  exact Finset.sum_filter_add_sum_filter_not p (· ∈ q) ω

theorem m_def_IX (ω : W → ℝ) (p q h : Finset W) :
    wpr ω (p ∩ qᶜ) h + wpr ω (p ∩ q) h = wpr ω p h := by
  unfold wpr
  rw [← add_div, Finset.inter_right_comm p qᶜ h, Finset.inter_right_comm p q h, add_comm,
    wsum_split ω (p ∩ h) q]

omit [Fintype W] in
theorem m_def_X_left {ω : W → ℝ} (hω : ∀ w, 0 ≤ ω w) (p q h : Finset W) :
    wpr ω (p ∩ q) h = wpr ω p (q ∩ h) * wpr ω q h := by
  unfold wpr
  rw [Finset.inter_assoc p q h]
  by_cases hq : wsum ω (q ∩ h) = 0
  · have hz : wsum ω (p ∩ (q ∩ h)) = 0 :=
      le_antisymm ((wsum_mono hω Finset.inter_subset_right).trans_eq hq) (wsum_nonneg hω _)
    rw [hz, hq]
    simp
  · rw [div_mul_div_comm, mul_comm (wsum ω (q ∩ h)) (wsum ω h), mul_div_mul_right _ _ hq]

omit [Fintype W] in
theorem m_def_X_right {ω : W → ℝ} (hω : ∀ w, 0 ≤ ω w) (p q h : Finset W) :
    wpr ω (p ∩ q) h = wpr ω q (p ∩ h) * wpr ω p h := by
  rw [Finset.inter_comm p q]
  exact m_def_X_left hω q p h

omit [Fintype W] in
theorem m_range_lo {ω : W → ℝ} (hω : ∀ w, 0 ≤ ω w) (p h : Finset W) : 0 ≤ wpr ω p h :=
  div_nonneg (wsum_nonneg hω _) (wsum_nonneg hω _)

omit [Fintype W] in
theorem m_range_hi {ω : W → ℝ} (hω : ∀ w, 0 ≤ ω w) (p h : Finset W) : wpr ω p h ≤ 1 :=
  div_le_one_of_le₀ (wsum_mono hω Finset.inter_subset_right) (wsum_nonneg hω _)

/-- x/h = 1 ⇔ h の重みが正で、h のうち x の外にある部分の重みが 0。 -/
theorem wpr_eq_one_iff {ω : W → ℝ} (hω : ∀ w, 0 ≤ ω w) (p h : Finset W) :
    wpr ω p h = 1 ↔ (0 < wsum ω h ∧ wsum ω (h ∩ pᶜ) = 0) := by
  have sp := wsum_split ω h p
  unfold wpr
  rw [Finset.inter_comm p h]
  constructor
  · intro H
    have hne : wsum ω h ≠ 0 := by
      intro h0
      rw [h0, div_zero] at H
      exact zero_ne_one H
    rw [div_eq_one_iff_eq hne] at H
    exact ⟨lt_of_le_of_ne (wsum_nonneg hω h) (Ne.symm hne), by linarith⟩
  · rintro ⟨hpos, hz⟩
    rw [div_eq_one_iff_eq hpos.ne']
    linarith

theorem wsum_not_iff (ω : W → ℝ) (a b h : Finset W) :
    wsum ω (h ∩ (wiff a b)ᶜ) = wsum ω ((a ∩ h) ∩ bᶜ) + wsum ω ((b ∩ h) ∩ aᶜ) := by
  have sp := wsum_split ω (h ∩ (wiff a b)ᶜ) a
  have e1 : (h ∩ (wiff a b)ᶜ) ∩ a = (a ∩ h) ∩ bᶜ := by
    ext w
    simp only [wiff, Finset.mem_inter, Finset.mem_compl, Finset.mem_union]
    tauto
  have e2 : (h ∩ (wiff a b)ᶜ) ∩ aᶜ = (b ∩ h) ∩ aᶜ := by
    ext w
    simp only [wiff, Finset.mem_inter, Finset.mem_compl, Finset.mem_union]
    tauto
  rw [e1, e2] at sp
  linarith

theorem m_def_VIII {ω : W → ℝ} (hω : ∀ w, 0 ≤ ω w) (a b h : Finset W)
    (hca : wcons ω (a ∩ h)) (hcb : wcons ω (b ∩ h)) :
    wpr ω (wiff a b) h = 1 ↔ (wpr ω b (a ∩ h) = 1 ∧ wpr ω a (b ∩ h) = 1) := by
  have hca' : 0 < wsum ω (a ∩ h) := hca
  have hcb' : 0 < wsum ω (b ∩ h) := hcb
  have hh : 0 < wsum ω h := lt_of_lt_of_le hca' (wsum_mono hω Finset.inter_subset_right)
  have n1 := wsum_nonneg hω ((a ∩ h) ∩ bᶜ)
  have n2 := wsum_nonneg hω ((b ∩ h) ∩ aᶜ)
  rw [wpr_eq_one_iff hω, wpr_eq_one_iff hω, wpr_eq_one_iff hω, wsum_not_iff]
  constructor
  · rintro ⟨-, H⟩
    exact ⟨⟨hca', by linarith⟩, ⟨hcb', by linarith⟩⟩
  · rintro ⟨⟨-, H1⟩, -, H2⟩
    exact ⟨hh, by linarith⟩

theorem m_def_VIII_src {ω : W → ℝ} (hω : ∀ w, 0 ≤ ω w) (a b h : Finset W) :
    wpr ω b (a ∩ h) = 1 → wpr ω a (b ∩ h) = 1 → wpr ω (wiff a b) h = 1 := by
  intro H1 H2
  have c1 := ((wpr_eq_one_iff hω _ _).mp H1).1
  have c2 := ((wpr_eq_one_iff hω _ _).mp H2).1
  exact (m_def_VIII hω a b h c1 c2).mpr ⟨H1, H2⟩

/-- 構文の解釈 (集合として)。 -/
def finI (env : ℕ → Finset W) : Form → Finset W
  | .var n    => env n
  | .tru      => Finset.univ
  | .fls      => (Finset.univ : Finset W)ᶜ
  | .conj f g => finI env f ∩ finI env g
  | .disj f g => finI env f ∪ finI env g
  | .neg f    => (finI env f)ᶜ
  | .iffF f g => wiff (finI env f) (finI env g)

theorem nnOps_interp (ω : W → ℝ) (env : ℕ → Finset W) (f : Form) :
    (nnOps ω).interp env f = finI env f := by
  induction f with
  | var n => rfl
  | tru => rfl
  | fls => rfl
  | conj f g ihf ihg => simp only [Ops.interp]; rw [ihf, ihg]; rfl
  | disj f g ihf ihg => simp only [Ops.interp]; rw [ihf, ihg]; rfl
  | neg f ihf => simp only [Ops.interp]; rw [ihf]; rfl
  | iffF f g ihf ihg => simp only [Ops.interp]; rw [ihf, ihg]; rfl

theorem mem_finI (env : ℕ → Finset W) (f : Form) (w : W) :
    w ∈ finI env f ↔ evalB (fun n => decide (w ∈ env n)) f = true := by
  induction f with
  | var n => simp [finI, evalB]
  | tru => simp [finI, evalB]
  | fls => simp [finI, evalB]
  | conj f g ihf ihg => simp [finI, evalB, ihf, ihg]
  | disj f g ihf ihg => simp [finI, evalB, ihf, ihg]
  | neg f ihf => simp [finI, evalB, ihf]
  | iffF f g ihf ihg =>
    simp only [finI, evalB, wiff, Finset.mem_union, Finset.mem_inter, Finset.mem_compl,
      ihf, ihg]
    cases evalB (fun n => decide (w ∈ env n)) f <;> cases evalB (fun n => decide (w ∈ env n)) g <;>
      simp

theorem m_iii_taut {ω : W → ℝ} (f : Form) (env : ℕ → Finset W) (h : Finset W)
    (hc : wcons ω h) (ht : Taut f) : wpr ω (finI env f) h = 1 := by
  have hc' : 0 < wsum ω h := hc
  have e : finI env f = Finset.univ := by
    ext w
    simp only [Finset.mem_univ, iff_true]
    rw [mem_finI]
    exact ht _
  unfold wpr
  rw [e, Finset.univ_inter]
  exact div_self hc'.ne'

omit [Fintype W] in
theorem m_pos_src {ω : W → ℝ} (hω : ∀ w, 0 ≤ ω w) (a h : Finset W) :
    wcons ω (a ∩ h) → wpr ω a h ≠ 0 := by
  intro hca
  have hca' : 0 < wsum ω (a ∩ h) := hca
  have hh : 0 < wsum ω h := lt_of_lt_of_le hca' (wsum_mono hω Finset.inter_subset_right)
  exact (div_pos hca' hh).ne'

omit [Fintype W] in
theorem m_pos {ω : W → ℝ} (hω : ∀ w, 0 ≤ ω w) (a h : Finset W) :
    wpr ω a h ≠ 0 → wcons ω h → wcons ω (a ∩ h) := by
  intro hne _
  by_contra hz
  have hz' : ¬ 0 < wsum ω (a ∩ h) := hz
  apply hne
  have h0 : wsum ω (a ∩ h) = 0 := le_antisymm (not_lt.mp hz') (wsum_nonneg hω _)
  unfold wpr
  rw [h0, zero_div]

theorem m_iff_taut (ω : W → ℝ) (f g : Form) (env : ℕ → Finset W)
    (ht : Taut (Form.iffF f g)) : wcons ω (finI env f) ↔ wcons ω (finI env g) := by
  have e : finI env f = finI env g := by
    ext w
    rw [mem_finI, mem_finI]
    have H := ht (fun n => decide (w ∈ env n))
    simp only [evalB, beq_iff_eq] at H
    rw [H]
  rw [e]

/-- 0 以上で合計が正の重みのモデルは、Def. X を除く 11 本を満たす。 -/
theorem sysNoX_nn {ω : W → ℝ} (hω : ∀ w, 0 ≤ ω w) (htot : 0 < wsum ω Finset.univ) :
    SysNoX (nnOps ω) where
  def_IX := m_def_IX ω
  def_XI := fun _ _ _ hQ H => (eq_div_iff hQ).mpr H
  range_lo := m_range_lo hω
  range_hi := m_range_hi hω
  def_VIII := m_def_VIII hω
  def_VIII_src := m_def_VIII_src hω
  iii_taut := fun f env h hc ht => by
    show wpr ω ((nnOps ω).interp env f) h = 1
    rw [nnOps_interp]
    exact m_iii_taut f env h hc ht
  cons_tru := htot
  pos_src := m_pos_src hω
  pos := m_pos hω
  iff_taut := fun f g env ht => by
    show wcons ω ((nnOps ω).interp env f) ↔ wcons ω ((nnOps ω).interp env g)
    rw [nnOps_interp, nnOps_interp]
    exact m_iff_taut ω f g env ht

/-- **0 以上で合計が正の重みのモデルは、公理 13 本をすべて満たす** (重み 0 の世界があってよい)。 -/
theorem sysK_nn {ω : W → ℝ} (hω : ∀ w, 0 ≤ ω w) (htot : 0 < wsum ω Finset.univ) :
    Boole.SysK (nnOps ω) :=
  ⟨sysNoX_nn hω htot, m_def_X_left hω, m_def_X_right hω⟩

end Model

/-! ## § 4 七つの世界のモデル: 重みは (55) の七つの文字 -/

/-- 七つの世界 (0 … 6 が λ, μ, ν, ρ, σ, τ, υ)。 -/
abbrev W7 := Fin 7

/-- 重み: 世界 0 … 6 に λ, μ, ν, ρ, σ, τ, υ。 -/
def w7 (lam mu nu rho sig tau ups : ℝ) : W7 → ℝ := ![lam, mu, nu, rho, sig, tau, ups]

/-- 原因 a₁ = {λ, μ, ν, ρ}。 -/
def A₁ : Finset W7 := {0, 1, 2, 3}
/-- 原因 a₂ = {λ, μ, σ, τ}。 -/
def A₂ : Finset W7 := {0, 1, 4, 5}
/-- 結果 e = {λ, ν, σ}。 -/
def Ev : Finset W7 := {0, 2, 4}

/-- 七つの世界のモデル。 -/
noncomputable abbrev M7 (lam mu nu rho sig tau ups : ℝ) : Ops :=
  nnOps (w7 lam mu nu rho sig tau ups)

theorem wsum7 (ω : W7 → ℝ) (p : Finset W7) :
    wsum ω p = (if 0 ∈ p then ω 0 else 0) + (if 1 ∈ p then ω 1 else 0)
      + (if 2 ∈ p then ω 2 else 0) + (if 3 ∈ p then ω 3 else 0) + (if 4 ∈ p then ω 4 else 0)
      + (if 5 ∈ p then ω 5 else 0) + (if 6 ∈ p then ω 6 else 0) := by
  have h := Fin.sum_univ_seven (fun w => if w ∈ p then ω w else 0)
  rw [Finset.sum_ite_mem, Finset.univ_inter] at h
  exact h

theorem s_univ (lam mu nu rho sig tau ups : ℝ) :
    wsum (w7 lam mu nu rho sig tau ups) Finset.univ = lam + mu + nu + rho + sig + tau + ups := by
  rw [wsum7]; simp [w7]

theorem s_A₁ (lam mu nu rho sig tau ups : ℝ) :
    wsum (w7 lam mu nu rho sig tau ups) (A₁ ∩ Finset.univ) = lam + mu + nu + rho := by
  rw [wsum7]; simp [w7, A₁]

theorem s_A₂ (lam mu nu rho sig tau ups : ℝ) :
    wsum (w7 lam mu nu rho sig tau ups) (A₂ ∩ Finset.univ) = lam + mu + sig + tau := by
  rw [wsum7]; simp [w7, A₂]

theorem s_EA₁ (lam mu nu rho sig tau ups : ℝ) :
    wsum (w7 lam mu nu rho sig tau ups) (Ev ∩ (A₁ ∩ Finset.univ)) = lam + nu := by
  rw [wsum7]; simp [w7, A₁, Ev]

theorem s_EA₂ (lam mu nu rho sig tau ups : ℝ) :
    wsum (w7 lam mu nu rho sig tau ups) (Ev ∩ (A₂ ∩ Finset.univ)) = lam + sig := by
  rw [wsum7]; simp [w7, A₂, Ev]

theorem s_E (lam mu nu rho sig tau ups : ℝ) :
    wsum (w7 lam mu nu rho sig tau ups) (Ev ∩ Finset.univ) = lam + nu + sig := by
  rw [wsum7]; simp [w7, Ev]

theorem s_absent (lam mu nu rho sig tau ups : ℝ) :
    wsum (w7 lam mu nu rho sig tau ups) ((A₁ᶜ ∩ A₂ᶜ) ∩ Finset.univ) = ups := by
  rw [wsum7]; simp [w7, A₁, A₂]

theorem s_E_absent (lam mu nu rho sig tau ups : ℝ) :
    wsum (w7 lam mu nu rho sig tau ups) (Ev ∩ ((A₁ᶜ ∩ A₂ᶜ) ∩ Finset.univ)) = 0 := by
  rw [wsum7]; simp [A₁, A₂, Ev]

/-- **七つの世界のモデル**: 0 以上の七つの文字が、挑戦問題の与件を入れた (i.)–(vi.) を満たし、
c₁ ≠ 0、c₂ ≠ 0 ならば、M7 は公理 13 本と (56) の与件を満たし、e/h = u。ā₁ā₂h が整合なのは
υ > 0 のとき、かつそのときに限る。 -/
theorem seven_model {lam mu nu rho sig tau ups c₁ c₂ p₁ p₂ u : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (hrho : 0 ≤ rho) (hsig : 0 ≤ sig)
    (htau : 0 ≤ tau) (hups : 0 ≤ ups)
    (hE : Eqs lam mu nu rho sig tau ups (c₁ * p₁) (c₂ * p₂) u c₁ c₂)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    Boole.SysK (M7 lam mu nu rho sig tau ups)
      ∧ GT12.DataS (M7 lam mu nu rho sig tau ups) A₁ A₂ Ev Finset.univ c₁ c₂ p₁ p₂
      ∧ (M7 lam mu nu rho sig tau ups).pr Ev Finset.univ = u
      ∧ ((M7 lam mu nu rho sig tau ups).cons ((A₁ᶜ ∩ A₂ᶜ) ∩ Finset.univ : Finset W7)
          ↔ 0 < ups) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hE
  have hω : ∀ w, 0 ≤ w7 lam mu nu rho sig tau ups w := by
    intro w
    fin_cases w <;> simp [w7, *]
  have tot : wsum (w7 lam mu nu rho sig tau ups) Finset.univ = 1 := by
    rw [s_univ]; exact h6
  have htot : 0 < wsum (w7 lam mu nu rho sig tau ups) Finset.univ := by
    rw [tot]; exact one_pos
  refine ⟨sysK_nn hω htot, ⟨htot, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show wpr (w7 lam mu nu rho sig tau ups) A₁ Finset.univ = c₁
    unfold wpr
    rw [s_A₁, tot, div_one]; exact h4
  · show wpr (w7 lam mu nu rho sig tau ups) A₂ Finset.univ = c₂
    unfold wpr
    rw [s_A₂, tot, div_one]; exact h5
  · show wpr (w7 lam mu nu rho sig tau ups) Ev (A₁ ∩ Finset.univ) = p₁
    unfold wpr
    rw [s_EA₁, s_A₁, h1, h4]
    exact mul_div_cancel_left₀ p₁ hc₁
  · show wpr (w7 lam mu nu rho sig tau ups) Ev (A₂ ∩ Finset.univ) = p₂
    unfold wpr
    rw [s_EA₂, s_A₂, h2, h5]
    exact mul_div_cancel_left₀ p₂ hc₂
  · show wpr (w7 lam mu nu rho sig tau ups) Ev ((A₁ᶜ ∩ A₂ᶜ) ∩ Finset.univ) = 0
    unfold wpr
    rw [s_E_absent, zero_div]
  · show wpr (w7 lam mu nu rho sig tau ups) Ev Finset.univ = u
    unfold wpr
    rw [s_E, tot, div_one]; exact h3
  · show 0 < wsum (w7 lam mu nu rho sig tau ups) ((A₁ᶜ ∩ A₂ᶜ) ∩ Finset.univ) ↔ 0 < ups
    rw [s_absent]

/-! ## § 5 どの値も起こる (B6)・両端 (B7)・数値例 (B8) -/

/-- 0 < c_r、p_r ⩽ 1 で u が区間 (56.1) のなかにあれば、与件は範囲内で、TwoConds が成り立つ
(依頼文の仮定のうち every_value_realized に置かなかったもの)。 -/
theorem interval_data_side {c₁ c₂ p₁ p₂ u : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hp₁ : p₁ ≤ 1) (hp₂ : p₂ ≤ 1)
    (hL : GT12.L c₁ c₂ p₁ p₂ ≤ u) (hU : u ≤ GT12.U c₁ c₂ p₁ p₂) :
    Boole.Data c₁ c₂ p₁ p₂ ∧ TwoConds c₁ c₂ p₁ p₂ := by
  obtain ⟨⟨k1, k2⟩, k3, k4, k5⟩ := (challenge_limits_iff c₁ c₂ p₁ p₂ u).mpr ⟨hL, hU⟩
  have q1 : 0 ≤ c₁ * p₁ := by linarith
  have q2 : 0 ≤ c₂ * p₂ := by linarith
  have hd : Boole.Data c₁ c₂ p₁ p₂ :=
    ⟨hc₁.le, by linarith, hc₂.le, by linarith, nonneg_of_mul_nonneg_right q1 hc₁, hp₁,
      nonneg_of_mul_nonneg_right q2 hc₂, hp₂⟩
  exact ⟨hd, (challenge_nonempty_iff hd).mp (hL.trans hU)⟩

/-- **B6 どの値も起こる**: 0 < c₁、0 < c₂、p₁ ⩽ 1、p₂ ⩽ 1 で、u が区間 (56.1) のなかにあれば、
Keynes の公理 13 本を満たす構造 S と、そのなかの a₁, a₂, e, h で、(56) の与件 (Cons h、
a₁/h = c₁、a₂/h = c₂、e/a₁h = p₁、e/a₂h = p₂、e/ā₁ā₂h = 0) を満たし、e/h = u となるものがある。
ā₁ā₂h の整合性は求めていない (求めた形は every_value_realized_cons)。 -/
theorem every_value_realized {c₁ c₂ p₁ p₂ u : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hp₁ : p₁ ≤ 1) (hp₂ : p₂ ≤ 1)
    (hL : GT12.L c₁ c₂ p₁ p₂ ≤ u) (hU : u ≤ GT12.U c₁ c₂ p₁ p₂) :
    ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂
      ∧ S.pr e h = u := by
  have hl : Limits55 (c₁ * p₁) (c₂ * p₂) u c₁ c₂ :=
    (challenge_limits_iff c₁ c₂ p₁ p₂ u).mpr ⟨hL, hU⟩
  have had : c₁ * p₁ ≤ c₁ := mul_le_of_le_one_right hc₁.le hp₁
  have hbe : c₂ * p₂ ≤ c₂ := mul_le_of_le_one_right hc₂.le hp₂
  obtain ⟨m0, m1, m2, m3⟩ := muMin_bounds had hbe hl
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, hE⟩ := param_solution hl m0 m1 m2 m3
  obtain ⟨hS, hD, hu, -⟩ := seven_model n1 n2 n3 n4 n5 n6 n7 hE hc₁.ne' hc₂.ne'
  exact ⟨_, A₁, A₂, Ev, Finset.univ, hS, hD, hu⟩

/-- **B6 (ā₁ā₂h も整合な形)**: さらに u < 1 − c₁(1 − p₁) かつ u < 1 − c₂(1 − p₂) ならば、構造は
ā₁ā₂h が整合なものに取れる (μ を範囲の上端 min(d − a, e − b) に取ると υ > 0)。 -/
theorem every_value_realized_cons {c₁ c₂ p₁ p₂ u : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hp₁ : p₁ ≤ 1) (hp₂ : p₂ ≤ 1)
    (hL : GT12.L c₁ c₂ p₁ p₂ ≤ u) (hU : u ≤ GT12.U c₁ c₂ p₁ p₂)
    (hs₁ : u < 1 - c₁ * (1 - p₁)) (hs₂ : u < 1 - c₂ * (1 - p₂)) :
    ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂
      ∧ S.pr e h = u ∧ S.cons (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h) := by
  have hl : Limits55 (c₁ * p₁) (c₂ * p₂) u c₁ c₂ :=
    (challenge_limits_iff c₁ c₂ p₁ p₂ u).mpr ⟨hL, hU⟩
  have had : c₁ * p₁ ≤ c₁ := mul_le_of_le_one_right hc₁.le hp₁
  have hbe : c₂ * p₂ ≤ c₂ := mul_le_of_le_one_right hc₂.le hp₂
  obtain ⟨-, -, k4, k5⟩ := hl
  have m0 : 0 ≤ min (c₁ - c₁ * p₁) (c₂ - c₂ * p₂) := le_min (by linarith) (by linarith)
  have m1 : u + c₁ + c₂ - c₁ * p₁ - c₂ * p₂ - 1 ≤ min (c₁ - c₁ * p₁) (c₂ - c₂ * p₂) :=
    le_min (by linarith) (by linarith)
  have hpos : 0 < 1 - u - c₁ + c₁ * p₁ - c₂ + c₂ * p₂ + min (c₁ - c₁ * p₁) (c₂ - c₂ * p₂) := by
    rcases le_total (c₁ - c₁ * p₁) (c₂ - c₂ * p₂) with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith
  have hl' : Limits55 (c₁ * p₁) (c₂ * p₂) u c₁ c₂ :=
    (challenge_limits_iff c₁ c₂ p₁ p₂ u).mpr ⟨hL, hU⟩
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, hE⟩ :=
    param_solution hl' m0 m1 (min_le_left _ _) (min_le_right _ _)
  obtain ⟨hS, hD, hu, hcons⟩ := seven_model n1 n2 n3 n4 n5 n6 n7 hE hc₁.ne' hc₂.ne'
  refine ⟨_, _, _, _, _, hS, hD, hu, ?_⟩
  exact hcons.mpr hpos

/-- **B6 同値 (起こる値はちょうど区間)**: 0 < c₁、0 < c₂ のとき、公理 13 本と (56) の与件を満たし
e/h = u となる構造がある ⇔ p₁ ⩽ 1、p₂ ⩽ 1、かつ u が区間 (56.1) のなかにある。 -/
theorem realized_iff {c₁ c₂ p₁ p₂ u : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂
        ∧ S.pr e h = u)
      ↔ (p₁ ≤ 1 ∧ p₂ ≤ 1 ∧ GT12.L c₁ c₂ p₁ p₂ ≤ u ∧ u ≤ GT12.U c₁ c₂ p₁ p₂) := by
  constructor
  · rintro ⟨S, a₁, a₂, e, h, hS, hD, rfl⟩
    obtain ⟨-, -, -, -, -, k6, -, k8⟩ := data_range_of_dataS hS hD
    exact ⟨k6, k8, interval_of_dataS hS hD⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact every_value_realized hc₁ hc₂ h1 h2 h3 h4

/-- **B6 同値 (ā₁ā₂h も整合な構造)**: 0 < c₁、0 < c₂ のとき、公理 13 本と与件を満たし、ā₁ā₂h が
整合で e/h = u となる構造がある ⇔ p₁ ⩽ 1、p₂ ⩽ 1、L ⩽ u ⩽ U、かつ u < 1 − c₁(1 − p₁)、
u < 1 − c₂(1 − p₂)。 -/
theorem realized_cons_iff {c₁ c₂ p₁ p₂ u : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂
        ∧ S.pr e h = u ∧ S.cons (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h))
      ↔ (p₁ ≤ 1 ∧ p₂ ≤ 1 ∧ GT12.L c₁ c₂ p₁ p₂ ≤ u ∧ u ≤ GT12.U c₁ c₂ p₁ p₂
          ∧ u < 1 - c₁ * (1 - p₁) ∧ u < 1 - c₂ * (1 - p₂)) := by
  constructor
  · rintro ⟨S, a₁, a₂, e, h, hS, hD, rfl, hcq⟩
    obtain ⟨-, -, -, -, -, k6, -, k8⟩ := data_range_of_dataS hS hD
    obtain ⟨i1, i2⟩ := interval_of_dataS hS hD
    obtain ⟨j1, j2⟩ := strict_of_cons_absent hS hD hcq
    exact ⟨k6, k8, i1, i2, j1, j2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact every_value_realized_cons hc₁ hc₂ h1 h2 h3 h4 h5 h6

/-- **B6 同値 (与件を満たす構造がある ⇔ 二つの条件)**: 0 < c₁、0 < c₂ のとき、公理 13 本と
(56) の与件 c₁, c₂, p₁, p₂ を満たす構造がある ⇔ 与件が範囲内で TwoConds が成り立つ。
四つの確率を自由に選べるわけではない、という与件の側の条件である。 -/
theorem model_exists_iff {c₁ c₂ p₁ p₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂)
      ↔ (Boole.Data c₁ c₂ p₁ p₂ ∧ TwoConds c₁ c₂ p₁ p₂) := by
  constructor
  · rintro ⟨S, a₁, a₂, e, h, hS, hD⟩
    have hd := data_range_of_dataS hS hD
    obtain ⟨i1, i2⟩ := interval_of_dataS hS hD
    exact ⟨hd, (challenge_nonempty_iff hd).mp (i1.trans i2)⟩
  · rintro ⟨hd, ht⟩
    have hLU := (challenge_nonempty_iff hd).mpr ht
    obtain ⟨-, -, -, -, -, k6, -, k8⟩ := hd
    obtain ⟨S, a₁, a₂, e, h, hS, hD, -⟩ := every_value_realized hc₁ hc₂ k6 k8 (le_refl _) hLU
    exact ⟨S, a₁, a₂, e, h, hS, hD⟩

/-- **B7 下限が起こる**: 0 < c₁、0 < c₂、与件が範囲内で TwoConds が成り立てば、公理 13 本と与件を
満たし e/h = L = max(c₁p₁, c₂p₂) となる構造がある。 -/
theorem lower_end_realized {c₁ c₂ p₁ p₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hd : Boole.Data c₁ c₂ p₁ p₂) (ht : TwoConds c₁ c₂ p₁ p₂) :
    ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂
      ∧ S.pr e h = GT12.L c₁ c₂ p₁ p₂ := by
  have hLU := (challenge_nonempty_iff hd).mpr ht
  obtain ⟨-, -, -, -, -, k6, -, k8⟩ := hd
  exact every_value_realized hc₁ hc₂ k6 k8 (le_refl _) hLU

/-- **B7 上限が起こる**: 同じ仮定で、e/h = U = min(c₁p₁ + c₂p₂, 1 − c₁(1 − p₁), 1 − c₂(1 − p₂)) と
なる構造がある。 -/
theorem upper_end_realized {c₁ c₂ p₁ p₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hd : Boole.Data c₁ c₂ p₁ p₂) (ht : TwoConds c₁ c₂ p₁ p₂) :
    ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂
      ∧ S.pr e h = GT12.U c₁ c₂ p₁ p₂ := by
  have hLU := (challenge_nonempty_iff hd).mpr ht
  obtain ⟨-, -, -, -, -, k6, -, k8⟩ := hd
  exact every_value_realized hc₁ hc₂ k6 k8 hLU (le_refl _)

/-- **B8 数値例**: c₁ = c₂ = p₁ = p₂ = 1/2 で、公理 13 本と与件を満たす構造に e/h = 1/4 のものと
e/h = 1/2 のものがある。 -/
theorem half_endpoints_realized :
    (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S
        ∧ GT12.DataS S a₁ a₂ e h (1/2) (1/2) (1/2) (1/2) ∧ S.pr e h = 1/4)
    ∧ (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S
        ∧ GT12.DataS S a₁ a₂ e h (1/2) (1/2) (1/2) (1/2) ∧ S.pr e h = 1/2) := by
  have hd : Boole.Data (1/2) (1/2) (1/2) (1/2) := by
    unfold Boole.Data; norm_num
  have ht : TwoConds (1/2) (1/2) (1/2) (1/2) := by
    unfold TwoConds; norm_num
  have lo := lower_end_realized (by norm_num) (by norm_num) hd ht
  have hi := upper_end_realized (by norm_num) (by norm_num) hd ht
  rw [GT12.half_L] at lo
  rw [GT12.half_U] at hi
  exact ⟨lo, hi⟩

/-! ## § 6 phase6c_model の `Sys` との対応 (欄の対応の機械検査) -/

/-- phase6c_model の構文を phase16a の構文へ写す (構成子ごとに同じ名前)。 -/
def formTo : KeynesI_model.Form → Form
  | .var n    => .var n
  | .tru      => .tru
  | .fls      => .fls
  | .conj f g => .conj (formTo f) (formTo g)
  | .disj f g => .disj (formTo f) (formTo g)
  | .neg f    => .neg (formTo f)
  | .iffF f g => .iffF (formTo f) (formTo g)

theorem evalB_formTo (v : ℕ → Bool) (f : KeynesI_model.Form) :
    evalB v (formTo f) = KeynesI_model.evalB v f := by
  induction f with
  | var n => rfl
  | tru => rfl
  | fls => rfl
  | conj f g ihf ihg => simp only [formTo, evalB, KeynesI_model.evalB, ihf, ihg]
  | disj f g ihf ihg => simp only [formTo, evalB, KeynesI_model.evalB, ihf, ihg]
  | neg f ihf => simp only [formTo, evalB, KeynesI_model.evalB, ihf]
  | iffF f g ihf ihg => simp only [formTo, evalB, KeynesI_model.evalB, ihf, ihg]

/-- phase16a の `NoX.Ops` を phase6c_model の `Ops` として読む (欄ごとに同じもの)。 -/
def toSysOps (S : Ops) : KeynesI_model.Ops :=
  ⟨S.P, S.and_, S.or_, S.not_, S.iff_, S.tru, S.pr, S.cons⟩

theorem interp_formTo (S : Ops) (env : ℕ → S.P) (f : KeynesI_model.Form) :
    (toSysOps S).interp env f = S.interp env (formTo f) := by
  induction f with
  | var n => rfl
  | tru => rfl
  | fls => rfl
  | conj f g ihf ihg =>
    show (toSysOps S).iand ((toSysOps S).interp env f) ((toSysOps S).interp env g) = _
    rw [ihf, ihg]; rfl
  | disj f g ihf ihg =>
    show (toSysOps S).ior ((toSysOps S).interp env f) ((toSysOps S).interp env g) = _
    rw [ihf, ihg]; rfl
  | neg f ihf =>
    show (toSysOps S).inot ((toSysOps S).interp env f) = _
    rw [ihf]; rfl
  | iffF f g ihf ihg =>
    show (toSysOps S).iiff ((toSysOps S).interp env f) ((toSysOps S).interp env g) = _
    rw [ihf, ihg]; rfl

/-- **`Boole.SysK` を満たす構造は phase6c_model の `Sys` を満たす**: `Sys` の 13 欄を、`SysK` の
成分ちょうど一つずつで埋める (冒頭の対応表の機械検査)。 -/
theorem sys_of_sysK {S : Ops} (hS : Boole.SysK S) : KeynesI_model.Sys (toSysOps S) where
  def_IX_i := (noX_of_sysK hS).def_IX
  def_X_left_i := xl_of_sysK hS
  def_X_right_i := xr_of_sysK hS
  def_XI_i := (noX_of_sysK hS).def_XI
  ax_range_lo_i := (noX_of_sysK hS).range_lo
  ax_range_hi_i := (noX_of_sysK hS).range_hi
  def_VIII_i := (noX_of_sysK hS).def_VIII
  def_VIII_i_src := (noX_of_sysK hS).def_VIII_src
  ax_iii_taut := fun f env h hc ht => by
    rw [interp_formTo]
    exact (noX_of_sysK hS).iii_taut (formTo f) env h hc
      (fun v => by rw [evalB_formTo]; exact ht v)
  cons_true := (noX_of_sysK hS).cons_tru
  cons_of_pos_src := (noX_of_sysK hS).pos_src
  cons_of_pos := (noX_of_sysK hS).pos
  cons_iff_taut := fun f g env ht => by
    rw [interp_formTo, interp_formTo]
    exact (noX_of_sysK hS).iff_taut (formTo f) (formTo g) env
      (fun v => by
        show evalB v (formTo (KeynesI_model.Form.iffF f g)) = true
        rw [evalB_formTo]; exact ht v)

/-- **B6 を phase6c_model の `Sys` の形で**: 同じ仮定で、`KeynesI_model.Sys` を満たす構造 T と、
そのなかの a₁, a₂, e, h で、(56) の与件を満たし e/h = u となるものがある。 -/
theorem every_value_realized_sys {c₁ c₂ p₁ p₂ u : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hp₁ : p₁ ≤ 1) (hp₂ : p₂ ≤ 1)
    (hL : GT12.L c₁ c₂ p₁ p₂ ≤ u) (hU : u ≤ GT12.U c₁ c₂ p₁ p₂) :
    ∃ (T : KeynesI_model.Ops) (a₁ a₂ e h : T.IProp), KeynesI_model.Sys T ∧ T.Cons h
      ∧ T.PrI a₁ h = c₁ ∧ T.PrI a₂ h = c₂ ∧ T.PrI e (T.iand a₁ h) = p₁
      ∧ T.PrI e (T.iand a₂ h) = p₂
      ∧ T.PrI e (T.iand (T.iand (T.inot a₁) (T.inot a₂)) h) = 0 ∧ T.PrI e h = u := by
  obtain ⟨S, a₁, a₂, e, h, hS, ⟨d1, d2, d3, d4, d5, d6⟩, hu⟩ :=
    every_value_realized hc₁ hc₂ hp₁ hp₂ hL hU
  exact ⟨toSysOps S, a₁, a₂, e, h, sys_of_sysK hS, d1, d2, d3, d4, d5, d6, hu⟩

/-! ## § 7 既存の定理とつなぐ (GT12 の数値例、KeynesI 担体の L_le_U_of_data) -/

/-- **B8 (GT12.endpoints_realized と同じ値)**: 本ファイルの構造の両端 1/4・1/2 は、GT12 の
モデル 2 (u = 1/4 = L) とモデル 1 (u = 1/2 = U) の値に等しい。 -/
theorem half_agrees_with_gt12 :
    (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S
        ∧ GT12.DataS S a₁ a₂ e h (1/2) (1/2) (1/2) (1/2)
        ∧ S.pr e h = Boole.MU.pr Boole.eᵢ mtrue)
    ∧ (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S
        ∧ GT12.DataS S a₁ a₂ e h (1/2) (1/2) (1/2) (1/2)
        ∧ S.pr e h = Boole.MU.pr eₘ mtrue) := by
  rw [GT12.u_m2, GT12.u_m1]
  exact half_endpoints_realized

/-- **Def. X の必要性** (phase16a model_56_1_fails の再掲): Def. X を外した 11 本を満たす構造 M₄ では
(56.1) が偽。stmt56_1_of_sysK は Def. X の両形を使う。 -/
theorem stmt56_1_needs_def_X : SysNoX M₄ ∧ ¬ Stmt56_1 M₄ := model_56_1_fails

/-- KeynesI 担体 (公理の上) の与件から、与件は範囲内で TwoConds が成り立つ
(GT12.L_le_U_of_data と範囲の公理、A5)。KeynesI の公理に依る。 -/
theorem conds_of_dataI {a₁ a₂ e h : IProp} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataI a₁ a₂ e h c₁ c₂ p₁ p₂) :
    Boole.Data c₁ c₂ p₁ p₂ ∧ TwoConds c₁ c₂ p₁ p₂ := by
  have hD : Boole.Data c₁ c₂ p₁ p₂ := by
    rw [← hd.hc₁, ← hd.hc₂, ← hd.hp₁, ← hd.hp₂]
    exact ⟨ax_range_lo_i _ _, ax_range_hi_i _ _, ax_range_lo_i _ _, ax_range_hi_i _ _,
      ax_range_lo_i _ _, ax_range_hi_i _ _, ax_range_lo_i _ _, ax_range_hi_i _ _⟩
  exact ⟨hD, (challenge_nonempty_iff hD).mp (GT12.L_le_U_of_data hd)⟩

/-- **二つの担体を合わせた形**: 0 < c₁、0 < c₂ のとき、(a) KeynesI 担体に与件 c₁, c₂, p₁, p₂ を
満たす a₁, a₂, e, h があれば、与件は範囲内で TwoConds が成り立ち (GT12.L_le_U_of_data)、
(b) 与件が範囲内で TwoConds が成り立てば、公理 13 本と与件を満たす構造がある (B6)。
(a) は KeynesI の公理に依る。構造の上だけで閉じた同値は model_exists_iff。 -/
theorem data_then_conds_then_model {c₁ c₂ p₁ p₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ((∃ a₁ a₂ e h : IProp, GT12.DataI a₁ a₂ e h c₁ c₂ p₁ p₂)
        → Boole.Data c₁ c₂ p₁ p₂ ∧ TwoConds c₁ c₂ p₁ p₂)
    ∧ (Boole.Data c₁ c₂ p₁ p₂ ∧ TwoConds c₁ c₂ p₁ p₂
        → ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂) :=
  ⟨fun ⟨_, _, _, _, hd⟩ => conds_of_dataI hd, (model_exists_iff hc₁ hc₂).mpr⟩

/-! ## § 8 下限と「和の上限」は、ā₁ā₂h が整合な構造でも届く (B74)

§ 5 の realized_cons_iff は、ā₁ā₂h が整合な構造で起こる u を u < 1 − c₁(1 − p₁)、
u < 1 − c₂(1 − p₂) で特徴づけた。ここではそれを区間 (56.1) の両端に当てはめる。上限のうち
1 − c_r(1 − p_r) の形の二つは ā₁ā₂h が整合な構造では届かない (strict_of_cons_absent)。下限
L = max(c₁p₁, c₂p₂) と上限の候補 c₁p₁ + c₂p₂ には、この制限は生じない。新しい構造は作らず、
§ 4 の七つの世界のモデルと § 5 の同値だけを使う。

  | 項目 | 定理 | 仮定 | 仮定が要る理由 |
  |---|---|---|---|
  | 1 下限 | lower_end_realized_cons | 与件が範囲内、L < U | L < U を L ⩽ U に緩めると偽 (lower_eq_upper_not_reached_example: c₁ = c₂ = 1/2, p₁ = 0, p₂ = 1 で L = U = 1/2)。0 < c₁、0 < c₂ は範囲と L < U から出るので置かない (pos_of_data_lt) |
  | 1 下限 (必要十分) | lower_cons_iff | 0 < c₁、0 < c₂ | 届く ⇔ 与件が範囲内で L < 1 − c₁(1 − p₁)、L < 1 − c₂(1 − p₂) (`LowerStrict`; lowerStrict_iff で c₁ < 1、c₂ < 1 と `TwoConds` の狭義形)。L < U ⇔ 0 < p₁、0 < p₂、`LowerStrict` (lt_iff_pos_lowerStrict) なので、L < U は十分だが必要ではない |
  | 1 L = U のとき | lower_cons_iff_of_eq, p_zero_of_eq_of_sumStrict | 0 < c₁、0 < c₂、L = U | 届く ⇔ 与件が範囲内で `SumStrict`。このとき p₁ = 0 または p₂ = 0 (L が和に等しい)。届く例 lower_eq_upper_reached_example、届かない例 lower_eq_upper_not_reached_example |
  | 2 和の上限 | sum_end_realized_cons, sum_cons_iff | 0 < c₁、0 < c₂、与件が範囲内、`SumStrict` | `SumStrict` の二つの狭義の不等式は必要十分 (sum_cons_iff)。片方が等号になると偽 (sum_tie_first_example・sum_tie_second_example; そこでは L < U は成り立つ)。L < U は要らない |
  | 3 まとめ | upper_end_cons_iff, upper_cons_iff | 0 < c₁、0 < c₂ (、与件が範囲内) | ā₁ā₂h が整合な構造で e/h = U ⇔ `SumStrict` (このとき U = c₁p₁ + c₂p₂; U_eq_sum_of_sumStrict) |
  | 4 数値例 | quarter_ends_realized_cons, quarter_lower_model, quarter_upper_model | c₁ = c₂ = 1/4、p₁ = p₂ = 1/2 | L = 1/8、和 = U = 1/4、ほかの二つ = 7/8 |
  c の符号を問わない向き (どの構造でも): ā₁ā₂h が整合で e/h = L ならば `LowerStrict`
  (lowerStrict_of_cons_lower)、e/h = U ならば `SumStrict` (sumStrict_of_cons_upper)。
  0 < c₁、0 < c₂ は項目 2・3 の存在の向きに置いた仮定で、与件 e/a_r h = p_r の前提 a_r h が整合で
  あることと同値である (cause_cons_iff_pos)。c₁ = 0 または c₂ = 0 の場合は § 5 と同じく扱っていない。 -/

/-- 公理 13 本と (56) の与件を満たし、ā₁ā₂h が整合で、e/h = u となる構造がある
(realized_cons_iff の左辺と同じ文)。 -/
def RealizedCons (c₁ c₂ p₁ p₂ u : ℝ) : Prop :=
  ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂
    ∧ S.pr e h = u ∧ S.cons (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h)

/-- 上限 U が和 c₁p₁ + c₂p₂ で決まり、ほかの二つ 1 − c₁(1 − p₁)、1 − c₂(1 − p₂) より狭義に小さい。 -/
def SumStrict (c₁ c₂ p₁ p₂ : ℝ) : Prop :=
  c₁ * p₁ + c₂ * p₂ < 1 - c₁ * (1 - p₁) ∧ c₁ * p₁ + c₂ * p₂ < 1 - c₂ * (1 - p₂)

/-- 下限 L が 1 − c₁(1 − p₁)、1 − c₂(1 − p₂) のどちらよりも狭義に小さい。 -/
def LowerStrict (c₁ c₂ p₁ p₂ : ℝ) : Prop :=
  GT12.L c₁ c₂ p₁ p₂ < 1 - c₁ * (1 - p₁) ∧ GT12.L c₁ c₂ p₁ p₂ < 1 - c₂ * (1 - p₂)

/-- realized_cons_iff を `RealizedCons` で書いた形。 -/
theorem realizedCons_iff {c₁ c₂ p₁ p₂ u : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    RealizedCons c₁ c₂ p₁ p₂ u
      ↔ (p₁ ≤ 1 ∧ p₂ ≤ 1 ∧ GT12.L c₁ c₂ p₁ p₂ ≤ u ∧ u ≤ GT12.U c₁ c₂ p₁ p₂
          ∧ u < 1 - c₁ * (1 - p₁) ∧ u < 1 - c₂ * (1 - p₂)) :=
  realized_cons_iff hc₁ hc₂

/-! ### 算術: 二つの狭義の条件の言い直し -/

/-- `SumStrict` ⇔ c₁ + c₂p₂ < 1 かつ c₂ + c₁p₁ < 1。 -/
theorem sumStrict_iff (c₁ c₂ p₁ p₂ : ℝ) :
    SumStrict c₁ c₂ p₁ p₂ ↔ (c₁ + c₂ * p₂ < 1 ∧ c₂ + c₁ * p₁ < 1) := by
  unfold SumStrict
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- `LowerStrict` ⇔ c₁ < 1、c₂ < 1、かつ `TwoConds` の二つの不等式が狭義で成り立つ。 -/
theorem lowerStrict_iff (c₁ c₂ p₁ p₂ : ℝ) :
    LowerStrict c₁ c₂ p₁ p₂
      ↔ (c₁ < 1 ∧ c₂ < 1 ∧ c₁ * p₁ < 1 - c₂ * (1 - p₂) ∧ c₂ * p₂ < 1 - c₁ * (1 - p₁)) := by
  unfold LowerStrict GT12.L
  rw [max_lt_iff, max_lt_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨by linarith, by linarith, h3, h2⟩
  · rintro ⟨k1, k2, k3, k4⟩
    exact ⟨⟨by linarith, k4⟩, k3, by linarith⟩

/-- 三つの数の最小が後ろの二つのどちらよりも狭義に小さい ⇔ 先頭がその二つより狭義に小さい。 -/
theorem min3_lt_iff (s A B : ℝ) :
    (min s (min A B) < A ∧ min s (min A B) < B) ↔ (s < A ∧ s < B) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total s (min A B) with h | h
    · rw [min_eq_left h] at h1 h2
      exact ⟨h1, h2⟩
    · rw [min_eq_right h] at h1 h2
      rcases min_choice A B with e | e
      · rw [e] at h1
        exact absurd h1 (lt_irrefl _)
      · rw [e] at h2
        exact absurd h2 (lt_irrefl _)
  · rintro ⟨h1, h2⟩
    rw [min_eq_left (le_min h1.le h2.le)]
    exact ⟨h1, h2⟩

/-- U < 1 − c₁(1 − p₁) かつ U < 1 − c₂(1 − p₂) ⇔ `SumStrict`。 -/
theorem upper_strict_iff (c₁ c₂ p₁ p₂ : ℝ) :
    (GT12.U c₁ c₂ p₁ p₂ < 1 - c₁ * (1 - p₁) ∧ GT12.U c₁ c₂ p₁ p₂ < 1 - c₂ * (1 - p₂))
      ↔ SumStrict c₁ c₂ p₁ p₂ :=
  min3_lt_iff _ _ _

/-- `SumStrict` のとき U = c₁p₁ + c₂p₂ (上限は和で決まる)。 -/
theorem U_eq_sum_of_sumStrict {c₁ c₂ p₁ p₂ : ℝ} (hs : SumStrict c₁ c₂ p₁ p₂) :
    GT12.U c₁ c₂ p₁ p₂ = c₁ * p₁ + c₂ * p₂ :=
  min_eq_left (le_min hs.1.le hs.2.le)

/-- 与件が範囲内なら L ⩽ c₁p₁ + c₂p₂。 -/
theorem L_le_sum {c₁ c₂ p₁ p₂ : ℝ} (hd : Boole.Data c₁ c₂ p₁ p₂) :
    GT12.L c₁ c₂ p₁ p₂ ≤ c₁ * p₁ + c₂ * p₂ := by
  obtain ⟨k1, -, k3, -, k5, -, k7, -⟩ := hd
  exact max_le (by linarith [mul_nonneg k3 k7]) (by linarith [mul_nonneg k1 k5])

/-- 0 < c₁、0 < c₂ のとき、L < U ⇔ 0 < p₁、0 < p₂、かつ `LowerStrict`
(L < c₁p₁ + c₂p₂ ⇔ 0 < p₁ かつ 0 < p₂)。 -/
theorem lt_iff_pos_lowerStrict {c₁ c₂ p₁ p₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    GT12.L c₁ c₂ p₁ p₂ < GT12.U c₁ c₂ p₁ p₂
      ↔ (0 < p₁ ∧ 0 < p₂ ∧ LowerStrict c₁ c₂ p₁ p₂) := by
  have key : GT12.L c₁ c₂ p₁ p₂ < c₁ * p₁ + c₂ * p₂ ↔ (0 < p₁ ∧ 0 < p₂) := by
    unfold GT12.L
    rw [max_lt_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith [mul_pos hc₂ h2], by linarith [mul_pos hc₁ h1]⟩
  unfold LowerStrict GT12.U
  rw [lt_min_iff, lt_min_iff, key]
  tauto

/-- 与件が範囲内で L < U ならば 0 < c₁、0 < c₂ (c_r = 0 なら L = c₁p₁ + c₂p₂ で L < U にならない)。 -/
theorem pos_of_data_lt {c₁ c₂ p₁ p₂ : ℝ} (hd : Boole.Data c₁ c₂ p₁ p₂)
    (hLU : GT12.L c₁ c₂ p₁ p₂ < GT12.U c₁ c₂ p₁ p₂) : 0 < c₁ ∧ 0 < c₂ := by
  obtain ⟨k1, -, k3, -, -, -, -, -⟩ := hd
  have hs : GT12.L c₁ c₂ p₁ p₂ < c₁ * p₁ + c₂ * p₂ := lt_of_lt_of_le hLU (min_le_left _ _)
  unfold GT12.L at hs
  obtain ⟨h1, h2⟩ := max_lt_iff.mp hs
  constructor
  · rcases k1.eq_or_lt with h | h
    · rw [← h, zero_mul] at h2
      linarith
    · exact h
  · rcases k3.eq_or_lt with h | h
    · rw [← h, zero_mul] at h1
      linarith
    · exact h

/-! ### どの構造でも成り立つ向き (c の符号を問わない) -/

section GenericEnds

variable {S : Ops}

/-- ā₁ā₂h が整合な構造で e/h = L ならば `LowerStrict` (strict_of_cons_absent を u = L で)。 -/
theorem lowerStrict_of_cons_lower (hS : Boole.SysK S) {a₁ a₂ e h : S.P} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂)
    (hcq : S.cons (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h))
    (hu : S.pr e h = GT12.L c₁ c₂ p₁ p₂) : LowerStrict c₁ c₂ p₁ p₂ := by
  have k := strict_of_cons_absent hS hd hcq
  rw [hu] at k
  exact k

/-- ā₁ā₂h が整合な構造で e/h = U ならば `SumStrict` (strict_of_cons_absent を u = U で)。 -/
theorem sumStrict_of_cons_upper (hS : Boole.SysK S) {a₁ a₂ e h : S.P} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂)
    (hcq : S.cons (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h))
    (hu : S.pr e h = GT12.U c₁ c₂ p₁ p₂) : SumStrict c₁ c₂ p₁ p₂ := by
  have k := strict_of_cons_absent hS hd hcq
  rw [hu] at k
  exact (upper_strict_iff c₁ c₂ p₁ p₂).mp k

/-- 公理 13 本と与件を満たす構造では、a_r h が整合 ⇔ 0 < c_r (cons_iff_pos_s と範囲の公理)。
0 < c₁、0 < c₂ という仮定は、与件 e/a_r h = p_r の前提が整合であることと同じである。 -/
theorem cause_cons_iff_pos (hS : Boole.SysK S) {a₁ a₂ e h : S.P} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂) :
    (S.cons (S.and_ a₁ h) ↔ 0 < c₁) ∧ (S.cons (S.and_ a₂ h) ↔ 0 < c₂) := by
  have hN := noX_of_sysK hS
  obtain ⟨hc, rfl, rfl, -, -, -⟩ := hd
  exact ⟨⟨fun k => lt_of_le_of_ne (hN.range_lo _ _) (Ne.symm ((cons_iff_pos_s hS a₁ h hc).mp k)),
      fun k => (cons_iff_pos_s hS a₁ h hc).mpr k.ne'⟩,
    ⟨fun k => lt_of_le_of_ne (hN.range_lo _ _) (Ne.symm ((cons_iff_pos_s hS a₂ h hc).mp k)),
      fun k => (cons_iff_pos_s hS a₂ h hc).mpr k.ne'⟩⟩

end GenericEnds

/-! ### 項目 1: 下限 -/

/-- **下限 (必要十分)**: 0 < c₁、0 < c₂ のとき、ā₁ā₂h が整合で e/h = L となる構造がある ⇔
与件が範囲内で `LowerStrict`。 -/
theorem lower_cons_iff {c₁ c₂ p₁ p₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    RealizedCons c₁ c₂ p₁ p₂ (GT12.L c₁ c₂ p₁ p₂)
      ↔ (Boole.Data c₁ c₂ p₁ p₂ ∧ LowerStrict c₁ c₂ p₁ p₂) := by
  constructor
  · intro H
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (realizedCons_iff hc₁ hc₂).mp H
    exact ⟨(interval_data_side hc₁ hc₂ h1 h2 h3 h4).1, h5, h6⟩
  · rintro ⟨hd, h5, h6⟩
    have hs := L_le_sum hd
    obtain ⟨-, -, -, -, -, k6, -, k8⟩ := hd
    exact (realizedCons_iff hc₁ hc₂).mpr
      ⟨k6, k8, le_refl _, le_min hs (le_min h5.le h6.le), h5, h6⟩

/-- 0 < c₁、0 < c₂ のとき、ā₁ā₂h が整合な構造が (どの u についてであれ) あれば、下限 L も
ā₁ā₂h が整合な構造で届く。上端 U については成り立たない (sum_tie_first_example)。 -/
theorem cons_model_exists_iff {c₁ c₂ p₁ p₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∃ u, RealizedCons c₁ c₂ p₁ p₂ u) ↔ RealizedCons c₁ c₂ p₁ p₂ (GT12.L c₁ c₂ p₁ p₂) := by
  constructor
  · rintro ⟨u, H⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (realizedCons_iff hc₁ hc₂).mp H
    exact (realizedCons_iff hc₁ hc₂).mpr
      ⟨h1, h2, le_refl _, h3.trans h4, lt_of_le_of_lt h3 h5, lt_of_le_of_lt h3 h6⟩
  · intro H
    exact ⟨_, H⟩

/-- **項目 1 下限は ā₁ā₂h が整合な構造でも届く**: 与件が範囲内で、区間が一点でない (L < U) とき、
公理 13 本と (56) の与件を満たし、ā₁ā₂h が整合で、e/h = L = max(c₁p₁, c₂p₂) となる構造がある。
0 < c₁、0 < c₂ は仮定から出る (pos_of_data_lt)。 -/
theorem lower_end_realized_cons {c₁ c₂ p₁ p₂ : ℝ} (hd : Boole.Data c₁ c₂ p₁ p₂)
    (hLU : GT12.L c₁ c₂ p₁ p₂ < GT12.U c₁ c₂ p₁ p₂) :
    ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂
      ∧ S.pr e h = GT12.L c₁ c₂ p₁ p₂
      ∧ S.cons (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h) := by
  obtain ⟨hc₁, hc₂⟩ := pos_of_data_lt hd hLU
  exact (lower_cons_iff hc₁ hc₂).mpr ⟨hd, ((lt_iff_pos_lowerStrict hc₁ hc₂).mp hLU).2.2⟩

/-! ### 項目 2・3: 和の上限と、上端のまとめ -/

/-- **和の上限 (必要十分)**: 0 < c₁、0 < c₂ のとき、ā₁ā₂h が整合で e/h = c₁p₁ + c₂p₂ となる構造が
ある ⇔ 与件が範囲内で `SumStrict`。 -/
theorem sum_cons_iff {c₁ c₂ p₁ p₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    RealizedCons c₁ c₂ p₁ p₂ (c₁ * p₁ + c₂ * p₂)
      ↔ (Boole.Data c₁ c₂ p₁ p₂ ∧ SumStrict c₁ c₂ p₁ p₂) := by
  constructor
  · intro H
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (realizedCons_iff hc₁ hc₂).mp H
    exact ⟨(interval_data_side hc₁ hc₂ h1 h2 h3 h4).1, h5, h6⟩
  · rintro ⟨hd, hs⟩
    have hl := L_le_sum hd
    obtain ⟨-, -, -, -, -, k6, -, k8⟩ := hd
    exact (realizedCons_iff hc₁ hc₂).mpr
      ⟨k6, k8, hl, (U_eq_sum_of_sumStrict hs).ge, hs.1, hs.2⟩

/-- **項目 2 和の上限は ā₁ā₂h が整合な構造でも届く**: 0 < c₁、0 < c₂、与件が範囲内で、
c₁p₁ + c₂p₂ < 1 − c₁(1 − p₁) かつ c₁p₁ + c₂p₂ < 1 − c₂(1 − p₂) ならば、公理 13 本と (56) の与件を
満たし、ā₁ā₂h が整合で、e/h = c₁p₁ + c₂p₂ となる構造がある。L < U は仮定しない。 -/
theorem sum_end_realized_cons {c₁ c₂ p₁ p₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hd : Boole.Data c₁ c₂ p₁ p₂)
    (h₁ : c₁ * p₁ + c₂ * p₂ < 1 - c₁ * (1 - p₁)) (h₂ : c₁ * p₁ + c₂ * p₂ < 1 - c₂ * (1 - p₂)) :
    ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂
      ∧ S.pr e h = c₁ * p₁ + c₂ * p₂
      ∧ S.cons (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h) :=
  (sum_cons_iff hc₁ hc₂).mpr ⟨hd, h₁, h₂⟩

/-- **上端 (必要十分)**: 0 < c₁、0 < c₂ のとき、ā₁ā₂h が整合で e/h = U となる構造がある ⇔
与件が範囲内で `SumStrict`。 -/
theorem upper_cons_iff {c₁ c₂ p₁ p₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    RealizedCons c₁ c₂ p₁ p₂ (GT12.U c₁ c₂ p₁ p₂)
      ↔ (Boole.Data c₁ c₂ p₁ p₂ ∧ SumStrict c₁ c₂ p₁ p₂) := by
  constructor
  · intro H
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (realizedCons_iff hc₁ hc₂).mp H
    exact ⟨(interval_data_side hc₁ hc₂ h1 h2 h3 h4).1,
      (upper_strict_iff c₁ c₂ p₁ p₂).mp ⟨h5, h6⟩⟩
  · rintro ⟨hd, hs⟩
    rw [U_eq_sum_of_sumStrict hs]
    exact (sum_cons_iff hc₁ hc₂).mpr ⟨hd, hs⟩

/-- **項目 3 まとめの同値**: 0 < c₁、0 < c₂ で与件が範囲内のとき、ā₁ā₂h が整合な構造で e/h = U と
なるものがある ⇔ c₁p₁ + c₂p₂ < 1 − c₁(1 − p₁) かつ c₁p₁ + c₂p₂ < 1 − c₂(1 − p₂) (上限 U が和で
決まり、ほかの二つより狭義に小さい)。 -/
theorem upper_end_cons_iff {c₁ c₂ p₁ p₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hd : Boole.Data c₁ c₂ p₁ p₂) :
    (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂
        ∧ S.pr e h = GT12.U c₁ c₂ p₁ p₂
        ∧ S.cons (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h))
      ↔ (c₁ * p₁ + c₂ * p₂ < 1 - c₁ * (1 - p₁) ∧ c₁ * p₁ + c₂ * p₂ < 1 - c₂ * (1 - p₂)) :=
  ⟨fun H => ((upper_cons_iff hc₁ hc₂).mp H).2, fun hs => (upper_cons_iff hc₁ hc₂).mpr ⟨hd, hs⟩⟩

/-! ### 項目 1 の続き: L = U のとき -/

/-- **L = U のとき**: 0 < c₁、0 < c₂ で区間が一点 (L = U) ならば、ā₁ā₂h が整合で e/h = L となる
構造がある ⇔ 与件が範囲内で `SumStrict` (一点の値が和で決まり、ほかの二つより狭義に小さい)。 -/
theorem lower_cons_iff_of_eq {c₁ c₂ p₁ p₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hLU : GT12.L c₁ c₂ p₁ p₂ = GT12.U c₁ c₂ p₁ p₂) :
    RealizedCons c₁ c₂ p₁ p₂ (GT12.L c₁ c₂ p₁ p₂)
      ↔ (Boole.Data c₁ c₂ p₁ p₂ ∧ SumStrict c₁ c₂ p₁ p₂) := by
  rw [hLU]
  exact upper_cons_iff hc₁ hc₂

/-- L = U で `SumStrict` ならば p₁ = 0 または p₂ = 0 (max(c₁p₁, c₂p₂) = c₁p₁ + c₂p₂ から)。 -/
theorem p_zero_of_eq_of_sumStrict {c₁ c₂ p₁ p₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hLU : GT12.L c₁ c₂ p₁ p₂ = GT12.U c₁ c₂ p₁ p₂) (hs : SumStrict c₁ c₂ p₁ p₂) :
    p₁ = 0 ∨ p₂ = 0 := by
  rw [U_eq_sum_of_sumStrict hs] at hLU
  unfold GT12.L at hLU
  rcases le_total (c₁ * p₁) (c₂ * p₂) with h | h
  · rw [max_eq_right h] at hLU
    have h0 : c₁ * p₁ = 0 := by linarith
    rcases mul_eq_zero.mp h0 with k | k
    · exact absurd k hc₁.ne'
    · exact Or.inl k
  · rw [max_eq_left h] at hLU
    have h0 : c₂ * p₂ = 0 := by linarith
    rcases mul_eq_zero.mp h0 with k | k
    · exact absurd k hc₂.ne'
    · exact Or.inr k

/-- **L = U でも届く例** (L < U は必要ではない): c₁ = c₂ = 1/4、p₁ = 1/2、p₂ = 0 で
L = U = 1/8 (和 = 1/8、ほかの二つ = 7/8 と 3/4)。ā₁ā₂h が整合で e/h = 1/8 となる構造がある。 -/
theorem lower_eq_upper_reached_example :
    GT12.L (1/4) (1/4) (1/2) 0 = 1/8 ∧ GT12.U (1/4) (1/4) (1/2) 0 = 1/8
      ∧ RealizedCons (1/4) (1/4) (1/2) 0 (1/8) := by
  have hd : Boole.Data (1/4) (1/4) (1/2) 0 := by
    unfold Boole.Data; norm_num
  have hs : SumStrict (1/4) (1/4) (1/2) 0 := by
    unfold SumStrict; norm_num
  have hL : GT12.L (1/4) (1/4) (1/2) 0 = 1/8 := by
    unfold GT12.L; norm_num
  have hU : GT12.U (1/4) (1/4) (1/2) 0 = 1/8 := by
    rw [U_eq_sum_of_sumStrict hs]; norm_num
  have h := (upper_cons_iff (by norm_num) (by norm_num)).mpr ⟨hd, hs⟩
  rw [hU] at h
  exact ⟨hL, hU, h⟩

/-- **L < U を L ⩽ U に緩めると項目 1 は偽**: c₁ = c₂ = 1/2、p₁ = 0、p₂ = 1 は範囲内で `TwoConds` を
満たし (L = U = 1/2)、公理 13 本と与件を満たし e/h = 1/2 となる構造はあるが、ā₁ā₂h が整合な構造は
どの u についても無い (c₂p₂ = 1 − c₁(1 − p₁) = 1/2)。 -/
theorem lower_eq_upper_not_reached_example :
    Boole.Data (1/2) (1/2) 0 1 ∧ TwoConds (1/2) (1/2) 0 1
      ∧ GT12.L (1/2) (1/2) 0 1 = 1/2 ∧ GT12.U (1/2) (1/2) 0 1 = 1/2
      ∧ (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S
          ∧ GT12.DataS S a₁ a₂ e h (1/2) (1/2) 0 1 ∧ S.pr e h = 1/2)
      ∧ ∀ u, ¬ RealizedCons (1/2) (1/2) 0 1 u := by
  have hd : Boole.Data (1/2) (1/2) 0 1 := by
    unfold Boole.Data; norm_num
  have ht : TwoConds (1/2) (1/2) 0 1 := by
    unfold TwoConds; norm_num
  have hL : GT12.L (1/2) (1/2) 0 1 = 1/2 := by
    unfold GT12.L; norm_num
  have hU : GT12.U (1/2) (1/2) 0 1 = 1/2 := by
    unfold GT12.U; norm_num
  have lo := lower_end_realized (by norm_num) (by norm_num) hd ht
  rw [hL] at lo
  refine ⟨hd, ht, hL, hU, lo, ?_⟩
  intro u H
  obtain ⟨-, -, h3, -, h5, -⟩ := (realizedCons_iff (by norm_num) (by norm_num)).mp H
  rw [hL] at h3
  norm_num at h5
  linarith

/-! ### 項目 2 の仮定の必要性: 狭義の不等式の片方が等号になる与件 -/

/-- **一つ目の狭義を落とすと項目 2 は偽**: c₁ = c₂ = 1/2、p₁ = 1/2、p₂ = 1 は範囲内で、
和 = 1 − c₁(1 − p₁) = 3/4 = U、L = 1/2 < U。e/h = 3/4 となる構造はあるが、ā₁ā₂h が整合なものは無い。
下限 1/2 は ā₁ā₂h が整合な構造で届く。 -/
theorem sum_tie_first_example :
    Boole.Data (1/2) (1/2) (1/2) 1
      ∧ GT12.L (1/2) (1/2) (1/2) 1 = 1/2 ∧ GT12.U (1/2) (1/2) (1/2) 1 = 3/4
      ∧ (1/2 : ℝ) * (1/2) + 1/2 * 1 = 3/4 ∧ (1 : ℝ) - 1/2 * (1 - 1/2) = 3/4
      ∧ (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S
          ∧ GT12.DataS S a₁ a₂ e h (1/2) (1/2) (1/2) 1 ∧ S.pr e h = 3/4)
      ∧ ¬ RealizedCons (1/2) (1/2) (1/2) 1 (3/4)
      ∧ RealizedCons (1/2) (1/2) (1/2) 1 (1/2) := by
  have hd : Boole.Data (1/2) (1/2) (1/2) 1 := by
    unfold Boole.Data; norm_num
  have ht : TwoConds (1/2) (1/2) (1/2) 1 := by
    unfold TwoConds; norm_num
  have hL : GT12.L (1/2) (1/2) (1/2) 1 = 1/2 := by
    unfold GT12.L; norm_num
  have hU : GT12.U (1/2) (1/2) (1/2) 1 = 3/4 := by
    unfold GT12.U; norm_num
  have hi := upper_end_realized (by norm_num) (by norm_num) hd ht
  rw [hU] at hi
  have lo := lower_end_realized_cons hd (by rw [hL, hU]; norm_num)
  rw [hL] at lo
  refine ⟨hd, hL, hU, by norm_num, by norm_num, hi, ?_, lo⟩
  intro H
  obtain ⟨-, -, -, -, h5, -⟩ := (realizedCons_iff (by norm_num) (by norm_num)).mp H
  norm_num at h5

/-- **二つ目の狭義を落とすと項目 2 は偽**: c₁ = c₂ = 1/2、p₁ = 1、p₂ = 1/2 (上の例の添字を入れ替えた
もの) で、和 = 1 − c₂(1 − p₂) = 3/4 = U。ā₁ā₂h が整合で e/h = 3/4 となる構造は無い。 -/
theorem sum_tie_second_example :
    Boole.Data (1/2) (1/2) 1 (1/2)
      ∧ GT12.U (1/2) (1/2) 1 (1/2) = 3/4
      ∧ (1/2 : ℝ) * 1 + 1/2 * (1/2) = 3/4 ∧ (1 : ℝ) - 1/2 * (1 - 1/2) = 3/4
      ∧ ¬ RealizedCons (1/2) (1/2) 1 (1/2) (3/4) := by
  have hd : Boole.Data (1/2) (1/2) 1 (1/2) := by
    unfold Boole.Data; norm_num
  have hU : GT12.U (1/2) (1/2) 1 (1/2) = 3/4 := by
    unfold GT12.U; norm_num
  refine ⟨hd, hU, by norm_num, by norm_num, ?_⟩
  intro H
  obtain ⟨-, -, -, -, -, h6⟩ := (realizedCons_iff (by norm_num) (by norm_num)).mp H
  norm_num at h6

/-! ### 項目 4: 数値例 c₁ = c₂ = 1/4、p₁ = p₂ = 1/2 -/

/-- c₁ = c₂ = 1/4、p₁ = p₂ = 1/2 で L = 1/8。 -/
theorem quarter_L : GT12.L (1/4) (1/4) (1/2) (1/2) = 1/8 := by
  unfold GT12.L; norm_num

/-- c₁ = c₂ = 1/4、p₁ = p₂ = 1/2 で `SumStrict` (和 1/4 < 7/8)。 -/
theorem quarter_sumStrict : SumStrict (1/4) (1/4) (1/2) (1/2) := by
  unfold SumStrict; norm_num

/-- c₁ = c₂ = 1/4、p₁ = p₂ = 1/2 で U = 1/4 (和で決まる)。 -/
theorem quarter_U : GT12.U (1/4) (1/4) (1/2) (1/2) = 1/4 := by
  rw [U_eq_sum_of_sumStrict quarter_sumStrict]; norm_num

/-- **項目 4 数値例**: c₁ = c₂ = 1/4、p₁ = p₂ = 1/2 (L = 1/8、和 = U = 1/4、
1 − c_r(1 − p_r) = 7/8) で、公理 13 本と与件を満たし ā₁ā₂h が整合な構造に、e/h = 1/8 のものと
e/h = 1/4 のものがある。 -/
theorem quarter_ends_realized_cons :
    (1 : ℝ) - 1/4 * (1 - 1/2) = 7/8
    ∧ (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S
        ∧ GT12.DataS S a₁ a₂ e h (1/4) (1/4) (1/2) (1/2) ∧ S.pr e h = 1/8
        ∧ S.cons (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h))
    ∧ (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S
        ∧ GT12.DataS S a₁ a₂ e h (1/4) (1/4) (1/2) (1/2) ∧ S.pr e h = 1/4
        ∧ S.cons (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h)) := by
  have hd : Boole.Data (1/4) (1/4) (1/2) (1/2) := by
    unfold Boole.Data; norm_num
  have hLU : GT12.L (1/4) (1/4) (1/2) (1/2) < GT12.U (1/4) (1/4) (1/2) (1/2) := by
    rw [quarter_L, quarter_U]; norm_num
  have lo := lower_end_realized_cons hd hLU
  rw [quarter_L] at lo
  have hi : RealizedCons (1/4) (1/4) (1/2) (1/2) (GT12.U (1/4) (1/4) (1/2) (1/2)) :=
    (upper_cons_iff (by norm_num) (by norm_num)).mpr ⟨hd, quarter_sumStrict⟩
  rw [quarter_U] at hi
  exact ⟨by norm_num, lo, hi⟩

/-- 数値例の下限の構造を重みで書いたもの: 七つの世界の重み (λ, μ, ν, ρ, σ, τ, υ) =
(1/8, 1/8, 0, 0, 0, 0, 3/4)。e/h = 1/8、ā₁ā₂h の重みは 3/4 > 0。 -/
theorem quarter_lower_model :
    Boole.SysK (M7 (1/8) (1/8) 0 0 0 0 (3/4))
      ∧ GT12.DataS (M7 (1/8) (1/8) 0 0 0 0 (3/4)) A₁ A₂ Ev Finset.univ (1/4) (1/4) (1/2) (1/2)
      ∧ (M7 (1/8) (1/8) 0 0 0 0 (3/4)).pr Ev Finset.univ = 1/8
      ∧ (M7 (1/8) (1/8) 0 0 0 0 (3/4)).cons ((A₁ᶜ ∩ A₂ᶜ) ∩ Finset.univ : Finset W7) := by
  have hE : Eqs (1/8) (1/8) 0 0 0 0 (3/4) (1/4 * (1/2)) (1/4 * (1/2)) (1/8) (1/4) (1/4) := by
    unfold Eqs; norm_num
  obtain ⟨hS, hD, hu, hc⟩ := seven_model (by norm_num) (by norm_num) (le_refl 0) (le_refl 0)
    (le_refl 0) (le_refl 0) (by norm_num) hE (by norm_num) (by norm_num)
  exact ⟨hS, hD, hu, hc.mpr (by norm_num)⟩

/-- 数値例の和の上限の構造を重みで書いたもの: (λ, μ, ν, ρ, σ, τ, υ) =
(0, 0, 1/8, 1/8, 1/8, 1/8, 1/2) (a₁a₂ の重みが 0 の構造)。e/h = 1/4、ā₁ā₂h の重みは 1/2 > 0。 -/
theorem quarter_upper_model :
    Boole.SysK (M7 0 0 (1/8) (1/8) (1/8) (1/8) (1/2))
      ∧ GT12.DataS (M7 0 0 (1/8) (1/8) (1/8) (1/8) (1/2)) A₁ A₂ Ev Finset.univ
          (1/4) (1/4) (1/2) (1/2)
      ∧ (M7 0 0 (1/8) (1/8) (1/8) (1/8) (1/2)).pr Ev Finset.univ = 1/4
      ∧ (M7 0 0 (1/8) (1/8) (1/8) (1/8) (1/2)).cons ((A₁ᶜ ∩ A₂ᶜ) ∩ Finset.univ : Finset W7) := by
  have hE : Eqs 0 0 (1/8) (1/8) (1/8) (1/8) (1/2) (1/4 * (1/2)) (1/4 * (1/2)) (1/4) (1/4) (1/4) := by
    unfold Eqs; norm_num
  obtain ⟨hS, hD, hu, hc⟩ := seven_model (le_refl 0) (le_refl 0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hE (by norm_num) (by norm_num)
  exact ⟨hS, hD, hu, hc.mpr (by norm_num)⟩

end TP15x17.Sharp

/-! ## § 9 依存公理の検査 (外れればコンパイルが落ちる) -/

open Lean Elab Command in
run_cmd liftCoreM do
  -- 標: Lean 標準の公理だけ (A の算術と、B の構造の上の定理)
  for n in [``TP15x17.Sharp.eqs_iff_param, ``TP15x17.Sharp.param_solution,
      ``TP15x17.Sharp.muMin_bounds, ``TP15x17.Sharp.limits55_iff_max_min,
      ``TP15x17.Sharp.exists_seven, ``TP15x17.Sharp.exists_seven_max_min,
      ``TP15x17.Sharp.limits_of_seven, ``TP15x17.Sharp.solvable_iff,
      ``TP15x17.Sharp.solvableMuFree_iff, ``TP15x17.Sharp.data_side_of_mu_nonneg,
      ``TP15x17.Sharp.solvable_iff_muFree_and_data_side, ``TP15x17.Sharp.limits_unchanged,
      ``TP15x17.Sharp.data_side_needs_mu_nonneg, ``TP15x17.Sharp.nonempty55_iff,
      ``TP15x17.Sharp.nonempty55_iff_exists, ``TP15x17.Sharp.lower_end_solvable,
      ``TP15x17.Sharp.upper_end_solvable, ``TP15x17.Sharp.solvable_some_iff,
      ``TP15x17.Sharp.challenge_limits_iff, ``TP15x17.Sharp.challenge_nonempty,
      ``TP15x17.Sharp.challenge_data_side, ``TP15x17.Sharp.challenge_nonempty_iff,
      ``TP15x17.Sharp.possible_iff_twoConds, ``TP15x17.Sharp.challenge_can_be_empty,
      ``TP15x17.Sharp.cons_iff_pos_s, ``TP15x17.Sharp.stmt56_1_needs_def_X,
      ``TP15x17.Sharp.compl_law, ``TP15x17.Sharp.th_12_s, ``TP15x17.Sharp.subst_taut_s,
      ``TP15x17.Sharp.stmt56_1_of_sysK, ``TP15x17.Sharp.interval_of_dataS,
      ``TP15x17.Sharp.data_range_of_dataS, ``TP15x17.Sharp.strict_of_cons_absent,
      ``TP15x17.Sharp.sysNoX_nn, ``TP15x17.Sharp.sysK_nn, ``TP15x17.Sharp.seven_model,
      ``TP15x17.Sharp.interval_data_side, ``TP15x17.Sharp.every_value_realized,
      ``TP15x17.Sharp.every_value_realized_cons, ``TP15x17.Sharp.realized_iff,
      ``TP15x17.Sharp.realized_cons_iff, ``TP15x17.Sharp.model_exists_iff,
      ``TP15x17.Sharp.lower_end_realized, ``TP15x17.Sharp.upper_end_realized,
      ``TP15x17.Sharp.half_endpoints_realized, ``TP15x17.Sharp.sys_of_sysK,
      ``TP15x17.Sharp.every_value_realized_sys, ``TP15x17.Sharp.half_agrees_with_gt12,
      -- § 8 (B74)
      ``TP15x17.Sharp.realizedCons_iff, ``TP15x17.Sharp.sumStrict_iff,
      ``TP15x17.Sharp.lowerStrict_iff, ``TP15x17.Sharp.min3_lt_iff,
      ``TP15x17.Sharp.upper_strict_iff, ``TP15x17.Sharp.U_eq_sum_of_sumStrict,
      ``TP15x17.Sharp.L_le_sum, ``TP15x17.Sharp.lt_iff_pos_lowerStrict,
      ``TP15x17.Sharp.pos_of_data_lt, ``TP15x17.Sharp.lowerStrict_of_cons_lower,
      ``TP15x17.Sharp.sumStrict_of_cons_upper, ``TP15x17.Sharp.cause_cons_iff_pos,
      ``TP15x17.Sharp.lower_cons_iff, ``TP15x17.Sharp.cons_model_exists_iff,
      ``TP15x17.Sharp.lower_end_realized_cons, ``TP15x17.Sharp.sum_cons_iff,
      ``TP15x17.Sharp.sum_end_realized_cons, ``TP15x17.Sharp.upper_cons_iff,
      ``TP15x17.Sharp.upper_end_cons_iff,
      ``TP15x17.Sharp.lower_cons_iff_of_eq, ``TP15x17.Sharp.p_zero_of_eq_of_sumStrict,
      ``TP15x17.Sharp.lower_eq_upper_reached_example,
      ``TP15x17.Sharp.lower_eq_upper_not_reached_example,
      ``TP15x17.Sharp.sum_tie_first_example, ``TP15x17.Sharp.sum_tie_second_example,
      ``TP15x17.Sharp.quarter_L, ``TP15x17.Sharp.quarter_sumStrict, ``TP15x17.Sharp.quarter_U,
      ``TP15x17.Sharp.quarter_ends_realized_cons, ``TP15x17.Sharp.quarter_lower_model,
      ``TP15x17.Sharp.quarter_upper_model] do
    unless ← GT12.onlyStd n do
      throwError "{n} が Lean 標準以外の公理に依存している"
  -- K: KeynesI 担体の与件から出発する二つだけが KeynesI の公理に依る
  for n in [``TP15x17.Sharp.conds_of_dataI, ``TP15x17.Sharp.data_then_conds_then_model] do
    unless ← GT12.usesPrefix `KeynesI n do
      throwError "{n} が KeynesI の公理に依存していない (K 欄の想定と違う)"
    if ← GT12.usesPrefix `Boole n then
      throwError "{n} が Boole の公理に依存している"

/-! # 監査クエリ (判定数には数えない) -/

-- A1・A2
#print axioms TP15x17.Sharp.eqs_iff_param
#print axioms TP15x17.Sharp.param_solution
#print axioms TP15x17.Sharp.exists_seven
#print axioms TP15x17.Sharp.exists_seven_max_min
#print axioms TP15x17.Sharp.limits_of_seven
#print axioms TP15x17.Sharp.solvable_iff
-- A3
#print axioms TP15x17.Sharp.solvableMuFree_iff
#print axioms TP15x17.Sharp.data_side_of_mu_nonneg
#print axioms TP15x17.Sharp.solvable_iff_muFree_and_data_side
#print axioms TP15x17.Sharp.limits_unchanged
#print axioms TP15x17.Sharp.data_side_needs_mu_nonneg
-- A4
#print axioms TP15x17.Sharp.nonempty55_iff
#print axioms TP15x17.Sharp.nonempty55_iff_exists
#print axioms TP15x17.Sharp.lower_end_solvable
#print axioms TP15x17.Sharp.upper_end_solvable
#print axioms TP15x17.Sharp.solvable_some_iff
-- A5
#print axioms TP15x17.Sharp.challenge_limits_iff
#print axioms TP15x17.Sharp.challenge_data_side
#print axioms TP15x17.Sharp.challenge_nonempty_iff
#print axioms TP15x17.Sharp.possible_iff_twoConds
#print axioms TP15x17.Sharp.challenge_can_be_empty
-- B: 構造の上の導出とモデル
#print axioms TP15x17.Sharp.cons_iff_pos_s
#print axioms TP15x17.Sharp.stmt56_1_of_sysK
#print axioms TP15x17.Sharp.stmt56_1_needs_def_X
#print axioms TP15x17.Sharp.interval_of_dataS
#print axioms TP15x17.Sharp.strict_of_cons_absent
#print axioms TP15x17.Sharp.sysK_nn
#print axioms TP15x17.Sharp.seven_model
-- B6
#print axioms TP15x17.Sharp.every_value_realized
#print axioms TP15x17.Sharp.every_value_realized_cons
#print axioms TP15x17.Sharp.realized_iff
#print axioms TP15x17.Sharp.realized_cons_iff
#print axioms TP15x17.Sharp.model_exists_iff
#print axioms TP15x17.Sharp.sys_of_sysK
#print axioms TP15x17.Sharp.every_value_realized_sys
-- B7・B8
#print axioms TP15x17.Sharp.lower_end_realized
#print axioms TP15x17.Sharp.upper_end_realized
#print axioms TP15x17.Sharp.half_endpoints_realized
#print axioms TP15x17.Sharp.half_agrees_with_gt12
-- § 8 (B74): 下限と和の上限、ā₁ā₂h が整合な構造
#print axioms TP15x17.Sharp.lowerStrict_iff
#print axioms TP15x17.Sharp.sumStrict_iff
#print axioms TP15x17.Sharp.upper_strict_iff
#print axioms TP15x17.Sharp.lt_iff_pos_lowerStrict
#print axioms TP15x17.Sharp.pos_of_data_lt
#print axioms TP15x17.Sharp.lowerStrict_of_cons_lower
#print axioms TP15x17.Sharp.sumStrict_of_cons_upper
#print axioms TP15x17.Sharp.cause_cons_iff_pos
#print axioms TP15x17.Sharp.lower_cons_iff
#print axioms TP15x17.Sharp.cons_model_exists_iff
#print axioms TP15x17.Sharp.lower_end_realized_cons
#print axioms TP15x17.Sharp.sum_cons_iff
#print axioms TP15x17.Sharp.sum_end_realized_cons
#print axioms TP15x17.Sharp.upper_cons_iff
#print axioms TP15x17.Sharp.upper_end_cons_iff
#print axioms TP15x17.Sharp.lower_cons_iff_of_eq
#print axioms TP15x17.Sharp.p_zero_of_eq_of_sumStrict
#print axioms TP15x17.Sharp.lower_eq_upper_reached_example
#print axioms TP15x17.Sharp.lower_eq_upper_not_reached_example
#print axioms TP15x17.Sharp.sum_tie_first_example
#print axioms TP15x17.Sharp.sum_tie_second_example
#print axioms TP15x17.Sharp.quarter_ends_realized_cons
#print axioms TP15x17.Sharp.quarter_lower_model
#print axioms TP15x17.Sharp.quarter_upper_model
-- KeynesI 担体と合わせた形 (K)
#print axioms TP15x17.Sharp.conds_of_dataI
#print axioms TP15x17.Sharp.data_then_conds_then_model
