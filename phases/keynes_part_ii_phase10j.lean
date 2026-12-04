/-
# Keynes (1921) *A Treatise on Probability* Part II — Lean 4 Phase 10j
#
# 第13章 (The Fundamental Theorems of Necessary Inference, folio 139–143) の言明行のうち、
# docs/全数台帳/ch13.md で「既存の Lean」欄が古い枠 (`Pr : Prop → Prop → ℝ`; phase2・6b・7a・
# 7c・7i) の定理だけを指していた 54 行 (依頼 B63) を、修復版の枠 (内包的担体 IProp・PrI、
# 公理 (i) の但し書き `Cons` 付き; 正本は phase10b の冒頭) の上で定理にする。
# 古い枠では propext と古典論理のもとで a/h の値が 0 か 1 に強制される (phase7i_model の
# `ext_forced`、phase4 の `th_15_degeneracy`) ので、これらの行は値が中間をとりうる枠の上で
# 改めて確かめる。
#
# ## 担体
#   phase10b (= phase6c、B09 修復後) の公理群のうち、本ファイルで使うものだけを写す:
#   IProp・PrI・Cons、Def. IX・X (左右)、範囲、公理 (iii) の深い埋め込み (Form/evalB/Taut/
#   interp, ax_iii_taut)、Def. VI の両向き (cons_of_pos_src, cons_of_pos)。
#   新しい公理は置かない。`Prop → Prop → ℝ` 型の Pr も置かない。
#
# ## 読み方
#   1. 各定理は台帳の行 ID (ch13-NNN) を名前 th_13_rNNN に持つ。言明が前件・後件の複数行に
#      またがるときは結論の行の名前を付け、前件の行は台帳でその定理を (前提 …) として挙げる。
#      結論が選言のとき ((6)・(18)) は言明の最初の行の名前を付ける。
#   2. 印刷の前提 a, h₁, h₂ をそのまま項として書けない行 ((12.1)(13.1)(13.2)(14)(15)(16)
#      (16.1)(18)(21)(22)(23)) は、phase6b・7c と同じく背景 h を足した形 (a/h₁ を a/(h₁ ∧ h)、
#      hx を x ∧ h) で書く (台帳で ≈、ch10.md ヘッダの細則 3)。
#   3. 公理 (i) の但し書き (`Cons h`、「bh is not inconsistent」= `Cons (iand b h)`) は印刷の
#      条件として前提に置く (台帳で ✓ のまま、細則 (b))。
#   4. 「⊃」(folio 142、(16.1) で (16) の h₁ + h̄₂ の書き換えとして導入) は def `iimp` で書く
#      (記号の def 名、細則 1)。
#   5. 言明の証明は Keynes の本文の経路 ((9) は (1.1)・(8)・(1.4)、(10) は X.・(9)・(8)、
#      (19) は (18)・(1.1)(1.2)・(15) 等) を phase10b の行定理と同じ形でたどる。
#
# ## 実行方法
#   lake env lean phases/keynes_part_ii_phase10j.lean
-/

import Mathlib

namespace KeynesI

/-! ## 内包的担体と公理群 (phase10b = phase6c と同一。使うものだけ) -/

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
axiom ax_range_lo_i (p h : IProp) : 0 ≤ PrI p h
axiom ax_range_hi_i (p h : IProp) : PrI p h ≤ 1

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

/-- 公理 (iii) の本体、但し書き付き (phase6c と同一)。 -/
axiom ax_iii_taut (f : Form) (env : ℕ → IProp) (h : IProp) :
    Cons h → Taut f → PrI (interp env f) h = 1

/-- Def. VI 印刷の向きの対偶 (folio 134)。 -/
axiom cons_of_pos_src (a h : IProp) : Cons (iand a h) → PrI a h ≠ 0
/-- Def. VI の逆向き ((10) folio 140 の用法)。 -/
axiom cons_of_pos (a h : IProp) : PrI a h ≠ 0 → Cons h → Cons (iand a h)

/-- 「⊃」(folio 142): (16.1) で (16) の h₁ + h̄₂ を (h₂ ⊃ h₁) と書き換えるので、
`iimp p q` (p ⊃ q) を `ior q (inot p)` で定める。 -/
noncomputable def iimp (p q : IProp) : IProp := ior q (inot p)

/-! ## 補助定理 (phase10b の再掲。行の証明に使う一般形) -/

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

/-- (1) a/h + ā/h = 1 (phase6c の th_13_1_i の再掲)。 -/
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

/-- pq/h ≤ p/h (Def. IX と範囲)。 -/
theorem conj_le_left_i (p q h : IProp) : PrI (iand p q) h ≤ PrI p h := by
  have e := def_IX_i p q h
  have l := ax_range_lo_i (iand p (inot q)) h
  linarith

/-- pq/h ≤ q/h (Def. X 左形と範囲。但し書きなし)。 -/
theorem conj_le_right_i (p q h : IProp) : PrI (iand p q) h ≤ PrI q h := by
  rw [def_X_left_i]
  exact mul_le_of_le_one_left (ax_range_lo_i q h) (ax_range_hi_i p (iand q h))

/-- (12) の短い証明 (phase6c の th_12_i_short の再掲): (a≡b)/h = 1 ならば a/h = b/h。 -/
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

/-- 結論側の連言の可換: ab/h = ba/h (公理 (iii) と (12))。 -/
theorem conj_comm_i (p q h : IProp) (hc : Cons h) :
    PrI (iand p q) h = PrI (iand q p) h :=
  subst_taut (Form.conj (Form.var 0) (Form.var 1)) (Form.conj (Form.var 1) (Form.var 0))
    (fun n => match n with | 0 => p | _ => q) h hc
    (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])

/-- f ∧ ¬g が恒偽ならば f/h ≤ g/h。 -/
theorem le_of_taut (f g : Form) (env : ℕ → IProp) (h : IProp) (hc : Cons h)
    (ht : Taut (Form.neg (Form.conj f (Form.neg g)))) :
    PrI (interp env f) h ≤ PrI (interp env g) h := by
  have e := def_IX_i (interp env f) (interp env g) h
  have z : PrI (iand (interp env f) (inot (interp env g))) h = 0 :=
    taut_neg_zero (Form.conj f (Form.neg g)) env h hc ht
  have le := conj_le_right_i (interp env f) (interp env g) h
  linarith

/-- b/h = 1 ならば x/bh = x/h ((1) の証明の「bh ≡ h … by (ii.)」の一歩を Def. IX・X と (1) で)。 -/
theorem prem_drop_cert (x b h : IProp) (hc : Cons h) (hb : PrI b h = 1) :
    PrI x (iand b h) = PrI x h := by
  have hx := def_X_left_i x b h
  rw [hb, mul_one] at hx
  have hnb : PrI (inot b) h = 0 := by have := th_13_1_i b h hc; linarith
  have h9 := def_IX_i x b h
  have hle := conj_le_right_i x (inot b) h
  have hlo := ax_range_lo_i (iand x (inot b)) h
  linarith

/-- (13) の背景 h 付きの形: ah が整合ならば a/ah = 1 (Def. X 右形・公理 (iii)・Def. VI)。 -/
theorem self_cert (a h : IProp) (hc : Cons h) (hca : Cons (iand a h)) :
    PrI a (iand a h) = 1 := by
  have hx := def_X_right_i a a h
  have e : PrI (iand a a) h = PrI a h :=
    subst_taut (Form.conj (Form.var 0) (Form.var 0)) (Form.var 0) (fun _ => a) h hc
      (by intro v; cases h0 : v 0 <;> simp [evalB, h0])
  have ha := cons_of_pos_src a h hca
  rw [e] at hx
  have h2 : PrI a (iand a h) * PrI a h = 1 * PrI a h := by linarith
  exact mul_right_cancel₀ ha h2

/-! ## (2)–(4) (folio 139–140) -/

/-- ch13-021 (folio 139): (2) a/h < 1 or a/h = 1 — 「by IV.」 -/
theorem th_13_r021 (a h : IProp) : PrI a h < 1 ∨ PrI a h = 1 :=
  (ax_range_hi_i a h).lt_or_eq

/-- ch13-022 (folio 139): (3) a/h > 0 or a/h = 0 — 「by V.」 -/
theorem th_13_r022 (a h : IProp) : PrI a h > 0 ∨ PrI a h = 0 := by
  rcases (ax_range_lo_i a h).lt_or_eq with hp | hp
  · left; exact hp
  · right; exact hp.symm

/-- ch13-023 (folio 140): (4) ab/h < b/h or ab/h = b/h — 「by X. and (iv. b).」
印刷の「< or =」をそのまま選言で (但し書きなし)。 -/
theorem th_13_r023 (a b h : IProp) :
    PrI (iand a b) h < PrI b h ∨ PrI (iand a b) h = PrI b h :=
  (conj_le_right_i a b h).lt_or_eq

/-! ## (5)–(7) (folio 140)

P, Q は確率関係 (relations of probability)。P := α/h、Q := β/k と書く (台帳で ≈)。 -/

/-- ch13-024, ch13-025 (folio 140): (5) If P + Q = 0, then P = 0。 -/
theorem th_13_r025 (α β h k : IProp) (hs : PrI α h + PrI β k = 0) : PrI α h = 0 := by
  have := ax_range_lo_i α h
  have := ax_range_lo_i β k
  linarith

/-- ch13-024, ch13-026 (folio 140): (5) If P + Q = 0, then Q = 0。 -/
theorem th_13_r026 (α β h k : IProp) (hs : PrI α h + PrI β k = 0) : PrI β k = 0 := by
  have := ax_range_lo_i α h
  have := ax_range_lo_i β k
  linarith

/-- ch13-033, ch13-034, ch13-035 (folio 140): (6) If PQ = 0, P = 0 or Q = 0。 -/
theorem th_13_r033 (α β h k : IProp) (hm : PrI α h * PrI β k = 0) :
    PrI α h = 0 ∨ PrI β k = 0 :=
  mul_eq_zero.mp hm

/-- ch13-040, ch13-041 (folio 140): (7) If PQ = 1, P = 1。 -/
theorem th_13_r041 (α β h k : IProp) (hm : PrI α h * PrI β k = 1) : PrI α h = 1 := by
  have h0 := ax_range_lo_i α h
  have h1 := ax_range_hi_i α h
  have k1 := ax_range_hi_i β k
  have := mul_le_mul_of_nonneg_left k1 h0
  rw [mul_one] at this
  linarith

/-- ch13-040, ch13-042 (folio 140): (7) If PQ = 1, Q = 1。 -/
theorem th_13_r042 (α β h k : IProp) (hm : PrI α h * PrI β k = 1) : PrI β k = 1 := by
  have hm' : PrI β k * PrI α h = 1 := by rw [mul_comm]; exact hm
  exact th_13_r041 β α k h hm'

/-! ## (8)–(11) (folio 140–141) -/

/-- ch13-049, ch13-050 (folio 140): (8) If a/h = 0, ab/h = 0。 -/
theorem th_13_r050 (a b h : IProp) (h0 : PrI a h = 0) : PrI (iand a b) h = 0 := by
  have := conj_le_left_i a b h
  have := ax_range_lo_i (iand a b) h
  linarith

/-- ch13-049, ch13-051 (folio 140): (8) If a/h = 0, a/bh = 0 if bh is not inconsistent。
「bh が不整合でない」を `Cons (iand b h)` で (公理 (i) の但し書き)。 -/
theorem th_13_r051 (a b h : IProp) (h0 : PrI a h = 0) (hcb : Cons (iand b h)) :
    PrI a (iand b h) = 0 := by
  have hz := th_13_r050 a b h h0
  rw [def_X_left_i] at hz
  rcases mul_eq_zero.mp hz with h' | h'
  · exact h'
  · exact absurd h' (cons_of_pos_src b h hcb)

/-- ch13-056, ch13-057 (folio 140): (9) If a/h = 1, a/bh = 1 if bh is not inconsistent。
経路は本文どおり (1.1)・(8)・(1.4)。(1) に公理 (i) の但し書き `Cons h` が要る。 -/
theorem th_13_r057 (a b h : IProp) (hc : Cons h) (h1 : PrI a h = 1)
    (hcb : Cons (iand b h)) : PrI a (iand b h) = 1 := by
  have hn : PrI (inot a) h = 0 := by have := th_13_1_i a h hc; linarith
  have hz := th_13_r051 (inot a) b h hn hcb
  have := th_13_1_i a (iand b h) hcb
  linarith

/-- ch13-061, ch13-062 (folio 140): (10) If a/h = 1, ab/h = b/ah = b/h (連鎖の二つの等号を連言で)。
経路は本文どおり X.・(9) (b/h ≠ 0 のとき、bh の整合は Def. VI)・(8) (b/h = 0 のとき)。 -/
theorem th_13_r062 (a b h : IProp) (hc : Cons h) (h1 : PrI a h = 1) :
    PrI (iand a b) h = PrI b (iand a h) ∧ PrI b (iand a h) = PrI b h := by
  have e1 : PrI (iand a b) h = PrI b (iand a h) := by
    rw [def_X_right_i, h1, mul_one]
  refine ⟨e1, ?_⟩
  rw [← e1, def_X_left_i a b h]
  by_cases hb : PrI b h = 0
  · rw [hb, mul_zero]
  · rw [th_13_r057 a b h hc h1 (cons_of_pos b h hb hc), one_mul]

/-- ch13-070, ch13-071 (folio 141): (11) If ab/h = 1, a/h = 1 — X. と (7)。 -/
theorem th_13_r071 (a b h : IProp) (h1 : PrI (iand a b) h = 1) : PrI a h = 1 := by
  rw [def_X_right_i] at h1
  exact th_13_r042 b a (iand a h) h h1

/-! ## (12.1) (folio 141) -/

/-- ch13-079, ch13-080 (folio 141): (12.1) If (a≡b)/h = 1 and hx is not inconsistent,
a/hx = b/hx。前提 hx を x ∧ h で書く (台帳で ≈)。「hx が不整合でない」を `Cons (iand x h)` で。
経路: (9) で (a≡b)/hx = 1、(12) で a/hx = b/hx。 -/
theorem th_13_r080 (a b x h : IProp) (hc : Cons h) (hcert : PrI (iiff a b) h = 1)
    (hcx : Cons (iand x h)) : PrI a (iand x h) = PrI b (iand x h) :=
  eq_of_cert_iff a b (iand x h) hcx (th_13_r057 (iiff a b) x h hc hcert hcx)

/-! ## (13.1)・(13.2)・(14) (folio 141)

a/a・ā/a・a/ā・a/b は背景 h を足した a/ah・ā/ah・a/āh・a/bh で書く (台帳で ≈)。 -/

/-- ch13-092 (folio 141): (13.1) ā/a = 0, unless a is inconsistent — (13) と (1.1)。 -/
theorem th_13_r092 (a h : IProp) (hc : Cons h) (hca : Cons (iand a h)) :
    PrI (inot a) (iand a h) = 0 := by
  have := th_13_1_i a (iand a h) hca
  have := self_cert a h hc hca
  linarith

/-- ch13-093 (folio 141): (13.2) a/ā = 0, unless ā is inconsistent — (13.1) で a を ā に。 -/
theorem th_13_r093 (a h : IProp) (hc : Cons h) (hcn : Cons (iand (inot a) h)) :
    PrI a (iand (inot a) h) = 0 := by
  have := th_13_1_i a (iand (inot a) h) hcn
  have := self_cert (inot a) h hc hcn
  linarith

/-- ch13-094, ch13-095 (folio 141): (14) If a/b = 0 and a is not inconsistent, b/a = 0。
「a が不整合でない」を `Cons (iand a h)` で (a/h ≠ 0、Def. VI)。 -/
theorem th_13_r095 (a b h : IProp) (h0 : PrI a (iand b h) = 0) (hca : Cons (iand a h)) :
    PrI b (iand a h) = 0 := by
  have hl := def_X_left_i a b h
  have hr := def_X_right_i a b h
  rw [h0, zero_mul] at hl
  rw [hl] at hr
  rcases mul_eq_zero.mp hr.symm with h' | h'
  · exact h'
  · exact absurd h' (cons_of_pos_src a h hca)

/-! ## (15)・(15.1)・(16)–(17) (folio 141–142)

h₁/h₂ は背景 h を足した h₁/(h₂ ∧ h) で書く (台帳で ≈)。 -/

/-- ch13-102, ch13-103 (folio 141): (15) If h₁/h₂ = 0, h₁h₂/h = 0 — Def. X 左形。 -/
theorem th_13_r103 (h₁ h₂ h : IProp) (h0 : PrI h₁ (iand h₂ h) = 0) :
    PrI (iand h₁ h₂) h = 0 := by
  rw [def_X_left_i, h0, zero_mul]

/-- ch13-111, ch13-112 (folio 142): (15.1) If h₁h₂/h = 0 and h₂h is not inconsistent,
h₁/h₂h = 0 — X. と (6)。 -/
theorem th_13_r112 (h₁ h₂ h : IProp) (h0 : PrI (iand h₁ h₂) h = 0)
    (hc2 : Cons (iand h₂ h)) : PrI h₁ (iand h₂ h) = 0 := by
  rw [def_X_left_i] at h0
  rcases mul_eq_zero.mp h0 with h' | h'
  · exact h'
  · exact absurd h' (cons_of_pos_src h₂ h hc2)

/-- ch13-113, ch13-114 (folio 142): (16) If h₁/h₂ = 1, (h₁ + h̄₂)/h = 1。
経路は本文どおり (1)・(15)・(1.3)・(12) と (iii.)。h₂/h = 0 のときは (15) の段が例外なしに成り立つ。 -/
theorem th_13_r114 (h₁ h₂ h : IProp) (hc : Cons h) (h1 : PrI h₁ (iand h₂ h) = 1) :
    PrI (ior h₁ (inot h₂)) h = 1 := by
  have hz : PrI (iand (inot h₁) h₂) h = 0 := by
    rw [def_X_left_i]
    by_cases hd : PrI h₂ h = 0
    · rw [hd, mul_zero]
    · have hc2 := cons_of_pos h₂ h hd hc
      have := th_13_1_i h₁ (iand h₂ h) hc2
      have hn : PrI (inot h₁) (iand h₂ h) = 0 := by linarith
      rw [hn, zero_mul]
  have e : PrI (inot (iand (inot h₁) h₂)) h = PrI (ior h₁ (inot h₂)) h :=
    subst_taut (Form.neg (Form.conj (Form.neg (Form.var 0)) (Form.var 1)))
      (Form.disj (Form.var 0) (Form.neg (Form.var 1)))
      (fun n => match n with | 0 => h₁ | _ => h₂) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])
  have := th_13_1_i (iand (inot h₁) h₂) h hc
  linarith

/-- ch13-119, ch13-120 (folio 142): (16.1) If h₁/h₂ = 1, (h₂ ⊃ h₁)/h = 1 — (16) の書き換え。 -/
theorem th_13_r120 (h₁ h₂ h : IProp) (hc : Cons h) (h1 : PrI h₁ (iand h₂ h) = 1) :
    PrI (iimp h₂ h₁) h = 1 :=
  th_13_r114 h₁ h₂ h hc h1

/-- ch13-122, ch13-123 (folio 142): (16.2) If (h₁ + h̄₂)/h = 1 and h₂h is not inconsistent,
h₁/h₂h = 1。経路は本文どおり (16) の段・(15.1)・(1.4)。 -/
theorem th_13_r123 (h₁ h₂ h : IProp) (hc : Cons h) (hcert : PrI (ior h₁ (inot h₂)) h = 1)
    (hc2 : Cons (iand h₂ h)) : PrI h₁ (iand h₂ h) = 1 := by
  have e : PrI (inot (iand (inot h₁) h₂)) h = PrI (ior h₁ (inot h₂)) h :=
    subst_taut (Form.neg (Form.conj (Form.neg (Form.var 0)) (Form.var 1)))
      (Form.disj (Form.var 0) (Form.neg (Form.var 1)))
      (fun n => match n with | 0 => h₁ | _ => h₂) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])
  have hz : PrI (iand (inot h₁) h₂) h = 0 := by
    have := th_13_1_i (iand (inot h₁) h₂) h hc
    linarith
  have hn := th_13_r112 (inot h₁) h₂ h hz hc2
  have := th_13_1_i h₁ (iand h₂ h) hc2
  linarith

/-- ch13-127, ch13-128 (folio 142): (16.3) If (h₂ ⊃ h₁)/h = 1 and h₂h is not inconsistent,
h₁/h₂h = 1 — (16.2) の書き換え。 -/
theorem th_13_r128 (h₁ h₂ h : IProp) (hc : Cons h) (hcert : PrI (iimp h₂ h₁) h = 1)
    (hc2 : Cons (iand h₂ h)) : PrI h₁ (iand h₂ h) = 1 :=
  th_13_r123 h₁ h₂ h hc hcert hc2

/-- ch13-130, ch13-131 (folio 142): (17) If (h₁ ⊃ : a≡b)/h = 1 and h₁h is not inconsistent,
a/h₁h = b/h₁h — (16.3) と (12)。 -/
theorem th_13_r131 (a b h₁ h : IProp) (hc : Cons h) (hcert : PrI (iimp h₁ (iiff a b)) h = 1)
    (hc1 : Cons (iand h₁ h)) : PrI a (iand h₁ h) = PrI b (iand h₁ h) :=
  eq_of_cert_iff a b (iand h₁ h) hc1 (th_13_r128 (iiff a b) h₁ h hc hcert hc1)

/-! ## (18)–(20) (folio 142–143)

a/a・ā/ā は背景 h を足した a/ah・ā/āh で書く (台帳で ≈)。「a が不整合」は ¬Cons (a ∧ h)。 -/

/-- ch13-132, ch13-133 (folio 142): (18) a/a = 1 or ā/ā = 1。
経路は本文どおり: a が整合なら (13)、不整合なら a/h = 0 (Def. VI)・ā/h = 1 (1.3)・ā/ā = 1 (13)。 -/
theorem th_13_r132 (a h : IProp) (hc : Cons h) :
    PrI a (iand a h) = 1 ∨ PrI (inot a) (iand (inot a) h) = 1 := by
  by_cases hca : Cons (iand a h)
  · left; exact self_cert a h hc hca
  · right
    have ha : PrI a h = 0 := by
      by_contra hne
      exact hca (cons_of_pos a h hne hc)
    have h1 : PrI (inot a) h = 1 := by have := th_13_1_i a h hc; linarith
    have hne : PrI (inot a) h ≠ 0 := by rw [h1]; norm_num
    exact self_cert (inot a) h hc (cons_of_pos (inot a) h hne hc)

/-- ch13-138 (folio 142): (19) aā/h = 0 (Law of Contradiction)。
経路は本文どおり (18)・(1.1)(1.2) (= (13.1))・(15) (= Def. X)。 -/
theorem th_13_r138 (a h : IProp) (hc : Cons h) : PrI (iand a (inot a)) h = 0 := by
  rw [def_X_right_i]
  by_cases ha : PrI a h = 0
  · rw [ha, mul_zero]
  · rw [th_13_r092 a h hc (cons_of_pos a h ha hc), zero_mul]

/-- ch13-142 (folio 143): (20) (a + ā)/h = 1 (Law of Excluded Middle)。
経路は本文どおり (iii.)・(19) と (12)・(1.3)。 -/
theorem th_13_r142 (a h : IProp) (hc : Cons h) : PrI (ior a (inot a)) h = 1 := by
  have e : PrI (inot (ior a (inot a))) h = PrI (iand a (inot a)) h :=
    subst_taut (Form.neg (Form.disj (Form.var 0) (Form.neg (Form.var 0))))
      (Form.conj (Form.var 0) (Form.neg (Form.var 0))) (fun _ => a) h hc
      (by intro v; cases h0 : v 0 <;> simp [evalB, h0])
  have := th_13_1_i (ior a (inot a)) h hc
  have := th_13_r138 a h hc
  linarith

/-! ## (21)–(23) (folio 143)

a/h₁ を a/(h₁ ∧ h)、b/a を b/(a ∧ h) のように背景 h を足して書く (台帳で ≈)。 -/

/-- ch13-146, ch13-147, ch13-148 (folio 143): (21) If a/h₁ = 1 and a/h₂ = 0, h₁h₂/h = 0。
結論側の Def. IX・X と公理 (iii) で (phase10b の th_13_21_r157 と同じ経路)。 -/
theorem th_13_r148 (a h₁ h₂ h : IProp) (hc : Cons h) (h1 : PrI a (iand h₁ h) = 1)
    (h0 : PrI a (iand h₂ h) = 0) : PrI (iand h₁ h₂) h = 0 := by
  have z1 : PrI (iand a h₂) h = 0 := by rw [def_X_left_i, h0, zero_mul]
  have z2 : PrI (iand (inot a) h₁) h = 0 := by
    rw [def_X_left_i]
    by_cases hd : PrI h₁ h = 0
    · rw [hd, mul_zero]
    · have hc1 := cons_of_pos h₁ h hd hc
      have := th_13_1_i a (iand h₁ h) hc1
      have hn : PrI (inot a) (iand h₁ h) = 0 := by linarith
      rw [hn, zero_mul]
  have e := def_IX_i (iand h₁ h₂) a h
  have l1 : PrI (iand (iand h₁ h₂) (inot a)) h ≤ PrI (iand (inot a) h₁) h :=
    le_of_taut (Form.conj (Form.conj (Form.var 1) (Form.var 2)) (Form.neg (Form.var 0)))
      (Form.conj (Form.neg (Form.var 0)) (Form.var 1))
      (fun n => match n with | 0 => a | 1 => h₁ | _ => h₂) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
        simp [evalB, h0, h1, h2])
  have l2 : PrI (iand (iand h₁ h₂) a) h ≤ PrI (iand a h₂) h :=
    le_of_taut (Form.conj (Form.conj (Form.var 1) (Form.var 2)) (Form.var 0))
      (Form.conj (Form.var 0) (Form.var 2))
      (fun n => match n with | 0 => a | 1 => h₁ | _ => h₂) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
        simp [evalB, h0, h1, h2])
  have p1 := ax_range_lo_i (iand (iand h₁ h₂) (inot a)) h
  have p2 := ax_range_lo_i (iand (iand h₁ h₂) a) h
  linarith

/-- ch13-158, ch13-159, ch13-160 (folio 143): (22) If a/h₁ = 0 and h₁/h = 1, a/h = 0。
h₁/h = 1 ゆえ a/h₁h = a/h (prem_drop_cert; 本文の (15)・(9) の経路を一歩で)。 -/
theorem th_13_r160 (a h₁ h : IProp) (hc : Cons h) (h0 : PrI a (iand h₁ h) = 0)
    (h1 : PrI h₁ h = 1) : PrI a h = 0 := by
  rw [← prem_drop_cert a h₁ h hc h1]
  exact h0

/-- ch13-164, ch13-165, ch13-166 (folio 143): (23) If b/a = 0 and b/ā = 0, b/h = 0。
経路は本文どおり (15) で ab/h = 0, āb/h = 0、Def. IX で b/h = ba/h + bā/h = 0。 -/
theorem th_13_r166 (a b h : IProp) (hc : Cons h) (h1 : PrI b (iand a h) = 0)
    (h2 : PrI b (iand (inot a) h) = 0) : PrI b h = 0 := by
  have e := def_IX_i b a h
  have z1 : PrI (iand b a) h = 0 := by
    rw [conj_comm_i b a h hc, def_X_right_i, h1, zero_mul]
  have z2 : PrI (iand b (inot a)) h = 0 := by
    rw [conj_comm_i b (inot a) h hc, def_X_right_i, h2, zero_mul]
  linarith

end KeynesI

/-! ## 監査クエリ -/

#print axioms KeynesI.th_13_r021
#print axioms KeynesI.th_13_r022
#print axioms KeynesI.th_13_r023
#print axioms KeynesI.th_13_r025
#print axioms KeynesI.th_13_r026
#print axioms KeynesI.th_13_r033
#print axioms KeynesI.th_13_r041
#print axioms KeynesI.th_13_r042
#print axioms KeynesI.th_13_r050
#print axioms KeynesI.th_13_r051
#print axioms KeynesI.th_13_r057
#print axioms KeynesI.th_13_r062
#print axioms KeynesI.th_13_r071
#print axioms KeynesI.th_13_r080
#print axioms KeynesI.th_13_r092
#print axioms KeynesI.th_13_r093
#print axioms KeynesI.th_13_r095
#print axioms KeynesI.th_13_r103
#print axioms KeynesI.th_13_r112
#print axioms KeynesI.th_13_r114
#print axioms KeynesI.th_13_r120
#print axioms KeynesI.th_13_r123
#print axioms KeynesI.th_13_r128
#print axioms KeynesI.th_13_r131
#print axioms KeynesI.th_13_r132
#print axioms KeynesI.th_13_r138
#print axioms KeynesI.th_13_r142
#print axioms KeynesI.th_13_r148
#print axioms KeynesI.th_13_r160
#print axioms KeynesI.th_13_r166
