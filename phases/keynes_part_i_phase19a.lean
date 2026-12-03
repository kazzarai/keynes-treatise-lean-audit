/-
# Keynes (1921) *A Treatise on Probability* Part I — Lean 4 Phase 19a
#
# B66 (2026-12-04): 第 4・6・8 章 (第 I 部) の台帳行のうち、「既存の Lean」欄が
# **古い枠** (`Pr : Prop → Prop → ℝ`、phase2・3d・6b) の定理だけを指していた 9 行を、
# **修復版の枠** (内包の枠 IProp・PrI、公理 (i) の但し書き `Cons` つき。正本は
# phases/keynes_part_ii_phase10b.lean の冒頭) の上で定理にする。
#
# ## 対象の行 (docs/全数台帳/ch04.md・ch06.md・ch08.md の行 ID)
#   ch04-052, 053, 055, 056, 058 (folio 55、無関連の定義と対称性)
#   ch06-003 (folio 72、§3 (iii.) ab/h ≤ a/h)
#   ch08-006, 025, 027 (folio 105–106、加法定理・乗法定理・逆確率定理)
#
# ## 古い枠の定理だけでは足りない理由
#   古い枠の公理は矛盾しないが、propext と古典論理のもとで a/h の値が 0 か 1 に
#   強制される (phase7i_model の ext_forced、phase4 の th_15_degeneracy)。したがって古い枠の
#   定理は、値が中間をとりうる枠の上で「Keynes の公理から導ける」ことを示していない。
#   第 I 部は内包の枠に載せる決まり (CLAUDE.md 不変条件 3) でもある。
#
# ## 担体
#   phase10b の冒頭から、本ファイルの定理に使う公理だけを同名・同形で写す:
#   IProp・iand・ior・inot・iiff・itrue・PrI・Cons、Def. IX・X (左右)・XI、範囲の下限、
#   公理 (iii) の深い埋め込み (Form/evalB/Taut/interp, ax_iii_taut)、Def. VI の両向き
#   (cons_of_pos_src・cons_of_pos)。新しい公理は置かない。`Prop → Prop → ℝ` 型の Pr も置かない。
#
# ## 原典 (唯一の基準、1921 Macmillan 初版) の該当箇所
#   folio 55 (第 4 章 §14) 本文: 「If the condition x/h₁h = x/h alone is satisfied, we may say
#     that the evidence h₁ is ‘irrelevant as a whole.’」「If h̄₁ is the contradictory of h₁ and
#     x/h₁h = x/h, then x/h̄₁h = x/h.」「Also, if x/yh = x/h, it follows that y/xh = y/h.」
#     脚注 1: 「That is to say, h₁ is irrelevant to x/h if x/h₁h = x/h.」
#   folio 72 (第 6 章 §3): 「(iii.) ab/h ≤ a/h.」
#   folio 105 (第 8 章 §13): 「this theorem may be written (a + b)/h = a/h + b/h − ab/h」
#   folio 106 (第 8 章 §13): 「the multiplication theorem ab/h = a/bh . b/h」、
#     「the theorem of inverse probability  b/ah ⁄ c/ah = a/bh ⁄ a/ch . b/h ⁄ c/h」(三つの縦分数)
#
# ## 読み方
#   - 前提の連言は Def. X の形 (iand q h = 「qh」) で書く。印刷の x/h₁h・x/yh・a/bh・b/ah は
#     それぞれ PrI x (iand h₁ h)・PrI x (iand y h)・PrI a (iand b h)・PrI b (iand a h)。
#   - 公理 (i) の但し書き (「a/h は h が整合な連言のときだけ存在する」) を `Cons …` の前提で
#     置く。印刷に但し書きはないので、`Cons …` を足しただけの形は台帳で ✓ (ch10.md ヘッダ細則)。
#   - 第 I 部の行のうち第 II 部の定理の先取り (ch08-006・025・027) は、第 II 部の定理を
#     写すのではなく、本ファイルで公理から証明し直す。
#   - 定義を写すだけの行 (ch04-052・053・058) は、修復版の枠で同じ定義 `Irrelevant` を書き、
#     その本体を述べる行定理を 1 本ずつ添える。
#
# ## 実行方法
#   lake env lean phases/keynes_part_i_phase19a.lean
-/

import Mathlib

namespace KeynesP19a

/-! ## §1 修復版の公理群 (phase10b の冒頭から、使うものだけを同名・同形で写す) -/

axiom IProp : Type
axiom iand : IProp → IProp → IProp
axiom ior  : IProp → IProp → IProp
axiom inot : IProp → IProp
axiom iiff : IProp → IProp → IProp
axiom itrue : IProp

axiom PrI : IProp → IProp → ℝ

/-- 整合性述語 `Cons h`: 「h は矛盾する連言でない」(folio 135、公理 (i))。 -/
axiom Cons : IProp → Prop

axiom def_IX_i (p q h : IProp) :
    PrI (iand p (inot q)) h + PrI (iand p q) h = PrI p h
axiom def_X_left_i (p q h : IProp) :
    PrI (iand p q) h = PrI p (iand q h) * PrI q h
axiom def_X_right_i (p q h : IProp) :
    PrI (iand p q) h = PrI q (iand p h) * PrI p h
axiom def_XI_i (P Q R : ℝ) (hQ : Q ≠ 0) : P * Q = R → P = R / Q
axiom ax_range_lo_i (p h : IProp) : 0 ≤ PrI p h

inductive Form : Type where
  | var  : ℕ → Form
  | tru  : Form
  | fls  : Form
  | conj : Form → Form → Form
  | disj : Form → Form → Form
  | neg  : Form → Form
  | iffF : Form → Form → Form

def evalB (v : ℕ → Bool) : Form → Bool
  | .var n    => v n
  | .tru      => true
  | .fls      => false
  | .conj f g => evalB v f && evalB v g
  | .disj f g => evalB v f || evalB v g
  | .neg f    => !(evalB v f)
  | .iffF f g => evalB v f == evalB v g

def Taut (f : Form) : Prop := ∀ v : ℕ → Bool, evalB v f = true

noncomputable def interp (env : ℕ → IProp) : Form → IProp
  | .var n    => env n
  | .tru      => itrue
  | .fls      => inot itrue
  | .conj f g => iand (interp env f) (interp env g)
  | .disj f g => ior (interp env f) (interp env g)
  | .neg f    => inot (interp env f)
  | .iffF f g => iiff (interp env f) (interp env g)

/-- 公理 (iii) の本体、但し書き付き (phase10b と同一)。 -/
axiom ax_iii_taut (f : Form) (env : ℕ → IProp) (h : IProp) :
    Cons h → Taut f → PrI (interp env f) h = 1

/-- Def. VI 印刷の向きの対偶 (folio 134)。 -/
axiom cons_of_pos_src (a h : IProp) : Cons (iand a h) → PrI a h ≠ 0
/-- Def. VI の逆向き ((10) folio 140 の用法)。 -/
axiom cons_of_pos (a h : IProp) : PrI a h ≠ 0 → Cons h → Cons (iand a h)

/-! ## §2 補助定理 (phase10b の再掲、同じ証明) -/

theorem itrue_certain (h : IProp) (hc : Cons h) : PrI itrue h = 1 :=
  ax_iii_taut Form.tru (fun _ => itrue) h hc (fun _ => rfl)

theorem true_conj (a h : IProp) (hc : Cons h) : PrI (iand itrue a) h = PrI a h := by
  have hr := def_X_left_i itrue a h
  by_cases ha : PrI a h = 0
  · rw [ha, mul_zero] at hr
    rw [hr, ha]
  · have hca : Cons (iand a h) := cons_of_pos a h ha hc
    rw [itrue_certain (iand a h) hca, one_mul] at hr
    exact hr

/-- (1) a/h + ā/h = 1 (第 13 章 folio 140)。 -/
theorem th_13_1_i (a h : IProp) (hc : Cons h) : PrI a h + PrI (inot a) h = 1 := by
  have step := def_IX_i itrue a h
  rw [true_conj (inot a) h hc, true_conj a h hc, itrue_certain h hc] at step
  linarith

theorem taut_neg_zero (f : Form) (env : ℕ → IProp) (h : IProp) (hc : Cons h)
    (ht : Taut (Form.neg f)) : PrI (interp env f) h = 0 := by
  have h1 : PrI (inot (interp env f)) h = 1 := ax_iii_taut (Form.neg f) env h hc ht
  have h2 := th_13_1_i (interp env f) h hc
  linarith

theorem conj_neg_cert_zero (x E h : IProp) (hc : Cons h) (hE : PrI E h = 1) :
    PrI (iand x (inot E)) h = 0 := by
  have h1 := th_13_1_i E h hc
  have hnE : PrI (inot E) h = 0 := by linarith
  rw [def_X_left_i x (inot E) h, hnE, mul_zero]

/-- (12) の短い証明: (a≡b)/h = 1 ならば a/h = b/h。 -/
theorem eq_of_cert_iff (a b h : IProp) (hc : Cons h) (hcert : PrI (iiff a b) h = 1) :
    PrI a h = PrI b h := by
  have hba : PrI (iand b (inot a)) h = 0 := by
    have s := def_IX_i (iand b (inot a)) (iiff a b) h
    have z1 := conj_neg_cert_zero (iand b (inot a)) (iiff a b) h hc hcert
    have z2 : PrI (iand (iand b (inot a)) (iiff a b)) h = 0 :=
      taut_neg_zero
        (Form.conj (Form.conj (Form.var 1) (Form.neg (Form.var 0)))
          (Form.iffF (Form.var 0) (Form.var 1)))
        (fun n => match n with | 0 => a | _ => b) h hc
        (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])
    linarith
  have hab : PrI (iand a (inot b)) h = 0 := by
    have s := def_IX_i (iand a (inot b)) (iiff a b) h
    have z1 := conj_neg_cert_zero (iand a (inot b)) (iiff a b) h hc hcert
    have z2 : PrI (iand (iand a (inot b)) (iiff a b)) h = 0 :=
      taut_neg_zero
        (Form.conj (Form.conj (Form.var 0) (Form.neg (Form.var 1)))
          (Form.iffF (Form.var 0) (Form.var 1)))
        (fun n => match n with | 0 => a | _ => b) h hc
        (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])
    linarith
  have e1 := def_IX_i a b h
  have e2 := def_IX_i b a h
  have e3 := def_X_left_i a b h
  have e4 := def_X_right_i b a h
  linarith

/-- 認証代入: 恒真な ↔ の両辺の解釈は、整合な前提の下で確率が等しい。 -/
theorem subst_taut (f g : Form) (env : ℕ → IProp) (h : IProp) (hc : Cons h)
    (ht : Taut (Form.iffF f g)) :
    PrI (interp env f) h = PrI (interp env g) h :=
  eq_of_cert_iff _ _ h hc (ax_iii_taut (Form.iffF f g) env h hc ht)

/-- pq/h ≤ p/h (Def. IX と範囲の下限だけ。但し書きは要らない)。 -/
theorem conj_le_left_i (p q h : IProp) : PrI (iand p q) h ≤ PrI p h := by
  have e := def_IX_i p q h
  have l := ax_range_lo_i (iand p (inot q)) h
  linarith

/-! ## §3 第 4 章 folio 55: 無関連の定義とその対称性 (ch04-052, 053, 055, 056, 058) -/

/-- **単純な無関連** (folio 55 本文・脚注 1): 「h₁ is irrelevant to x/h if x/h₁h = x/h」。
古い枠の phase2/Irrelevant (`Pr α₁ (α₂ ∧ h) = Pr α₁ h`) と同じ本体を内包の枠で書く。 -/
def Irrelevant (x h₁ h : IProp) : Prop := PrI x (iand h₁ h) = PrI x h

/-- **ch04-052** (folio 55 本文): 「If the condition x/h₁h = x/h alone is satisfied, we may say
that the evidence h₁ is ‘irrelevant as a whole.’」定義 `Irrelevant` の本体がこの条件である
(定義の展開、rfl)。 -/
theorem th_4_r052 (x h₁ h : IProp) : Irrelevant x h₁ h ↔ PrI x (iand h₁ h) = PrI x h :=
  Iff.rfl

/-- **ch04-053** (folio 55 本文): 「If h̄₁ is the contradictory of h₁ and x/h₁h = x/h, then
x/h̄₁h = x/h.」の前提 x/h₁h = x/h。前提をこの印刷形のまま置き、帰結 (ch04-054) を導く。
前提 Cons h と、x/h̄₁h が存在する範囲 Cons (h̄₁ ∧ h) (公理 (i) の但し書き) の下で示す。
経路: Def. IX で x/h = x h̄₁/h + x h₁/h、Def. X 左形で各項を x/h̄₁h · h̄₁/h と x/h₁h · h₁/h に
開き、(1) h₁/h + h̄₁/h = 1 から (x/h̄₁h − x/h) · h̄₁/h = 0。h̄₁/h ≠ 0 は Def. VI の印刷の向き。 -/
theorem th_4_r053 (x h₁ h : IProp) (hc : Cons h) (hcn : Cons (iand (inot h₁) h))
    (hirr : PrI x (iand h₁ h) = PrI x h) : PrI x (iand (inot h₁) h) = PrI x h := by
  have hq : PrI (inot h₁) h ≠ 0 := cons_of_pos_src (inot h₁) h hcn
  have hsum := th_13_1_i h₁ h hc
  have s := def_IX_i x h₁ h
  have e1 := def_X_left_i x (inot h₁) h
  have e2 := def_X_left_i x h₁ h
  rw [hirr] at e2
  have key : (PrI x (iand (inot h₁) h) - PrI x h) * PrI (inot h₁) h = 0 := by
    linear_combination -e1 + s - e2 - (PrI x h) * hsum
  rcases mul_eq_zero.mp key with h0 | h0
  · linarith
  · exact absurd h0 hq

/-- **ch04-055・056** (folio 55 本文): 「Also, if x/yh = x/h, it follows that y/xh = y/h.」
無関連の対称性。前提 (ch04-055) と結論 (ch04-056) を印刷形のまま置く。
y/xh が存在する範囲 Cons (x ∧ h) (公理 (i) の但し書き) の下で示す。古い枠の
phase6b/th_14_31 は代わりに x/h ≠ 0 を前提にしていた; ここでは x/h ≠ 0 を Def. VI の
印刷の向き (cons_of_pos_src) から得る。
経路: Def. X 左形 xy/h = x/yh · y/h と右形 xy/h = y/xh · x/h、前提で x/yh = x/h とし、
(y/xh − y/h) · x/h = 0。 -/
theorem th_4_r055 (x y h : IProp) (hcx : Cons (iand x h))
    (hirr : PrI x (iand y h) = PrI x h) : PrI y (iand x h) = PrI y h := by
  have hx : PrI x h ≠ 0 := cons_of_pos_src x h hcx
  have hl := def_X_left_i x y h
  have hr := def_X_right_i x y h
  rw [hirr] at hl
  have key : (PrI y (iand x h) - PrI y h) * PrI x h = 0 := by
    linear_combination hl - hr
  rcases mul_eq_zero.mp key with h0 | h0
  · linarith
  · exact absurd h0 hx

/-- **ch04-056** (folio 55 本文): 「it follows that y/xh = y/h」。th_4_r055 の結論を、
定義 `Irrelevant` の語で述べ直したもの (y/xh = y/h は「x は y/h に無関連」)。 -/
theorem th_4_r056 (x y h : IProp) (hcx : Cons (iand x h))
    (hirr : Irrelevant x y h) : Irrelevant y x h :=
  th_4_r055 x y h hcx hirr

/-- **ch04-058** (folio 55 脚注 1): 「That is to say, h₁ is irrelevant to x/h if x/h₁h = x/h.」
定義 `Irrelevant` の本体 (定義の展開、rfl)。ch04-052 の再掲。 -/
theorem th_4_r058 (x h₁ h : IProp) : Irrelevant x h₁ h ↔ PrI x (iand h₁ h) = PrI x h :=
  Iff.rfl

/-! ## §4 第 6 章 folio 72: §3 (iii.) ab/h ≤ a/h (ch06-003) -/

/-- **ch06-003** (folio 72、§3 (iii.)): 「ab/h ≤ a/h」。印刷どおり「連言 ≤ 一つ目の項」の形。
Def. IX の ab̄/h + ab/h = a/h と範囲の下限 0 ≤ ab̄/h だけで出る。
但し書き (Cons) は要らない。古い枠の phase6b/th_13_4 は「連言 ≤ 二つ目の項」の形で、
印刷に合わせるには連言の順の入れ替えが要った (≈)。 -/
theorem th_6_r003 (a b h : IProp) : PrI (iand a b) h ≤ PrI a h :=
  conj_le_left_i a b h

/-! ## §5 第 8 章 folio 105–106: 加法定理・乗法定理・逆確率定理 (ch08-006, 025, 027) -/

/-- **ch08-006** (folio 105): 「(a + b)/h = a/h + b/h − ab/h」(第 14 章 (24) の先取り)。
但し書き Cons h の下で、Def. IX と公理 (iii) (認証代入 2 回) から。 -/
theorem th_8_r006 (a b h : IProp) (hc : Cons h) :
    PrI (ior a b) h = PrI a h + PrI b h - PrI (iand a b) h := by
  have step1 := def_IX_i (ior a b) b h
  have e1 : PrI (iand (ior a b) (inot b)) h = PrI (iand a (inot b)) h :=
    subst_taut
      (Form.conj (Form.disj (Form.var 0) (Form.var 1)) (Form.neg (Form.var 1)))
      (Form.conj (Form.var 0) (Form.neg (Form.var 1)))
      (fun n => match n with | 0 => a | _ => b) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])
  have e2 : PrI (iand (ior a b) b) h = PrI b h :=
    subst_taut
      (Form.conj (Form.disj (Form.var 0) (Form.var 1)) (Form.var 1))
      (Form.var 1)
      (fun n => match n with | 0 => a | _ => b) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])
  have step3 := def_IX_i a b h
  linarith [step1, e1, e2, step3]

/-- **ch08-025** (folio 106): 「the multiplication theorem ab/h = a/bh . b/h」
(第 12 章 Def. X 左形の先取り)。公理 def_X_left_i そのもの。但し書きは要らない。 -/
theorem th_8_r025 (a b h : IProp) : PrI (iand a b) h = PrI a (iand b h) * PrI b h :=
  def_X_left_i a b h

/-- (38) の形: a/h ≠ 0 のとき b/ah = (a/bh · b/h) / (a/h)。Def. X の左右の形と Def. XI。 -/
theorem inverse_of_ne (a b h : IProp) (ha : PrI a h ≠ 0) :
    PrI b (iand a h) = PrI a (iand b h) * PrI b h / PrI a h := by
  have hl := def_X_left_i a b h
  have hr := def_X_right_i a b h
  have heq : PrI b (iand a h) * PrI a h = PrI a (iand b h) * PrI b h := by
    rw [← hr, hl]
  exact def_XI_i _ _ _ ha heq

/-- **ch08-027** (folio 106): 「the theorem of inverse probability
  b/ah ⁄ c/ah = a/bh ⁄ a/ch . b/h ⁄ c/h」(三つの縦分数; 第 14 章 (47) の先取り)。
印刷どおり、右辺は二つの比の積 (X/Z) · (Y/W) で書く。b/ah・c/ah が存在する範囲
Cons (a ∧ h) (公理 (i) の但し書き) の下で示す。古い枠の phase3d/th_14_47_odds は
右辺を積の商 (X · Y)/(Z · W) に並べ替え、非零前提 4 つを置いていた。ここで要るのは
a/h ≠ 0 (Def. VI の印刷の向きから) だけである: 分母 c/ah・a/ch・c/h が 0 のときは
Lean の実数の約定 x/0 = 0 により両辺とも 0 になる。
経路: b/ah = (a/bh · b/h)/(a/h)、c/ah = (a/ch · c/h)/(a/h) ((38) の形) から、共通の
分母 a/h を約し、積の商を比の積に分ける。 -/
theorem th_8_r027 (a b c h : IProp) (hca : Cons (iand a h)) :
    PrI b (iand a h) / PrI c (iand a h)
      = (PrI a (iand b h) / PrI a (iand c h)) * (PrI b h / PrI c h) := by
  have ha : PrI a h ≠ 0 := cons_of_pos_src a h hca
  rw [inverse_of_ne a b h ha, inverse_of_ne a c h ha, div_div_div_cancel_right₀ ha,
    div_mul_div_comm]

/-! ## §6 必要性の確認 (公理を一つ落とすと赤になることの記録)

  - def_IX_i を落とす: th_13_1_i・conj_le_left_i が赤 → th_4_r053・th_6_r003・th_8_r006 が赤。
  - def_X_right_i を落とす: eq_of_cert_iff・th_4_r055・inverse_of_ne が赤 → subst_taut・
    th_8_r006・th_4_r056・th_8_r027 が赤。
  - cons_of_pos_src を落とす: th_4_r053・th_4_r055・th_8_r027 が赤。
  - ax_iii_taut を落とす: itrue_certain が赤 → th_13_1_i・taut_neg_zero・subst_taut・th_8_r006 が赤。
  (B66 の作業で、各公理の宣言を落とした写しを一時ディレクトリに作って lake env lean にかけ、
  上のとおり赤になることを確かめた。写しはリポジトリに残していない。) -/

end KeynesP19a

/-! ## 監査クエリ -/

#check @KeynesP19a.th_4_r052
#check @KeynesP19a.th_4_r053
#check @KeynesP19a.th_4_r055
#check @KeynesP19a.th_4_r056
#check @KeynesP19a.th_4_r058
#check @KeynesP19a.th_6_r003
#check @KeynesP19a.th_8_r006
#check @KeynesP19a.th_8_r025
#check @KeynesP19a.th_8_r027

-- 定義
#print axioms KeynesP19a.Irrelevant
-- 補助定理
#print axioms KeynesP19a.th_13_1_i
#print axioms KeynesP19a.subst_taut
#print axioms KeynesP19a.conj_le_left_i
#print axioms KeynesP19a.inverse_of_ne
-- 第 4 章 folio 55 (ch04-052, 053, 055, 056, 058)
#print axioms KeynesP19a.th_4_r052
#print axioms KeynesP19a.th_4_r053
#print axioms KeynesP19a.th_4_r055
#print axioms KeynesP19a.th_4_r056
#print axioms KeynesP19a.th_4_r058
-- 第 6 章 folio 72 (ch06-003)
#print axioms KeynesP19a.th_6_r003
-- 第 8 章 folio 105–106 (ch08-006, 025, 027)
#print axioms KeynesP19a.th_8_r006
#print axioms KeynesP19a.th_8_r025
#print axioms KeynesP19a.th_8_r027
