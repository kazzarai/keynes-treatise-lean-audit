/-
# Keynes (1921) *A Treatise on Probability* Part IV — Lean 4 Phase 19b
#
# B66 (2026-12-04): 第 25 章 (第 IV 部) の台帳行 ch25-004 は、「既存の Lean」欄が
# **古い枠** (`Pr : Prop → Prop → ℝ`、phase3c/th_14_38_full) の定理だけを指していた。
# この行を **修復版の枠** (内包の枠 IProp・PrI、公理 (i) の但し書き `Cons` つき。正本は
# phases/keynes_part_ii_phase10b.lean の冒頭) の上で、印刷どおりの形の定理にする。
#
# ## 古い枠の定理だけでは足りない理由
#   古い枠の公理は矛盾しないが、propext と古典論理のもとで a/h の値が 0 か 1 に
#   強制される (phase7i_model の ext_forced、phase4 の th_15_degeneracy)。したがって古い枠の
#   定理は、値が中間をとりうる枠の上で「Keynes の公理から導ける」ことを示していない。
#
# ## 担体
#   phase10b の冒頭から、本ファイルの定理に使う公理だけを同名・同形で写す:
#   IProp・iand・PrI・Cons、Def. X (左右)・XI、Def. VI の印刷の向き (cons_of_pos_src)。
#   新しい公理は置かない。`Prop → Prop → ℝ` 型の Pr も置かない。
#
# ## 原典 (唯一の基準、1921 Macmillan 初版) の該当箇所
#   folio 298 (第 25 章 §4): 「The inverse principle of probability already demonstrated
#     shows that b/ah = a/bh . (b/h)/(a/h), and b/ah is therefore not determinate in terms of
#     a/bh and a/h alone.」右端は横線の分数 (分子 b/h、分母 a/h) を一つの因子として
#     a/bh に掛ける形。
#
# ## 読み方
#   - 前提の連言は Def. X の形 (iand q h = 「qh」) で書く。印刷の b/ah・a/bh は
#     PrI b (iand a h)・PrI a (iand b h)。
#   - 印刷の結合 X . (Y/Z) をそのまま `X * (Y / Z)` で書く (古い枠の th_14_38_full は
#     `(X * Y) / Z` で、結合が違うので台帳で ≈ だった)。
#   - 公理 (i) の但し書き (b/ah は ah が整合なときだけ存在する; 第 14 章 (38) の但し書き
#     『provided bh, a₁h, and a₂h are each consistent』のうち bh（ここでは ah）に当たる) を
#     `Cons (iand a h)` の前提で置く。
#
# ## 実行方法
#   lake env lean phases/keynes_part_iv_phase19b.lean
-/

import Mathlib

namespace KeynesP19b

/-! ## §1 修復版の公理群 (phase10b の冒頭から、使うものだけを同名・同形で写す) -/

axiom IProp : Type
axiom iand : IProp → IProp → IProp

axiom PrI : IProp → IProp → ℝ

/-- 整合性述語 `Cons h`: 「h は矛盾する連言でない」(folio 135、公理 (i))。 -/
axiom Cons : IProp → Prop

axiom def_X_left_i (p q h : IProp) :
    PrI (iand p q) h = PrI p (iand q h) * PrI q h
axiom def_X_right_i (p q h : IProp) :
    PrI (iand p q) h = PrI q (iand p h) * PrI p h
axiom def_XI_i (P Q R : ℝ) (hQ : Q ≠ 0) : P * Q = R → P = R / Q

/-- Def. VI 印刷の向きの対偶 (folio 134)。 -/
axiom cons_of_pos_src (a h : IProp) : Cons (iand a h) → PrI a h ≠ 0

/-! ## §2 第 25 章 folio 298: 逆確率原理 (ch25-004) -/

/-- **ch25-004** (folio 298): 「b/ah = a/bh . (b/h)/(a/h)」(第 14 章 (38) の逆確率原理)。
印刷どおり、右辺は a/bh に分数 (b/h)/(a/h) を掛けた形で書く。b/ah が存在する範囲
Cons (a ∧ h) (公理 (i) の但し書き) の下で示す。古い枠の phase3c/th_14_38_full は
a/h ≠ 0 を前提にし、右辺を (a/bh · b/h)/(a/h) と結合していた。
経路: Def. X 右形 ab/h = b/ah · a/h と左形 ab/h = a/bh · b/h から b/ah · a/h = a/bh · b/h、
a/h ≠ 0 (Def. VI の印刷の向き) で Def. XI により b/ah = (a/bh · b/h)/(a/h)、
積と商の結合を印刷の形に直す。 -/
theorem th_25_r004 (a b h : IProp) (hca : Cons (iand a h)) :
    PrI b (iand a h) = PrI a (iand b h) * (PrI b h / PrI a h) := by
  have ha : PrI a h ≠ 0 := cons_of_pos_src a h hca
  have hl := def_X_left_i a b h
  have hr := def_X_right_i a b h
  have heq : PrI b (iand a h) * PrI a h = PrI a (iand b h) * PrI b h := by
    rw [← hr, hl]
  have h38 : PrI b (iand a h) = PrI a (iand b h) * PrI b h / PrI a h :=
    def_XI_i _ _ _ ha heq
  rw [h38, mul_div_assoc]

/-! ## §3 必要性の確認 (公理を一つ落とすと赤になることの記録)

  - def_X_left_i または def_X_right_i を落とす: heq が作れず th_25_r004 が赤。
  - def_XI_i を落とす: h38 が作れず th_25_r004 が赤。
  - cons_of_pos_src を落とす: a/h ≠ 0 が得られず th_25_r004 が赤。
  (B66 の作業で、各公理を一時的にコメントアウトして確かめた。) -/

end KeynesP19b

/-! ## 監査クエリ -/

#check @KeynesP19b.th_25_r004

-- 第 25 章 folio 298 (ch25-004)
#print axioms KeynesP19b.th_25_r004
