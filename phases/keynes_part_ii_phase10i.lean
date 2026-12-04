/-
# Keynes (1921) *A Treatise on Probability* Part II — Lean 4 Phase 10i
#
# 第 X 章 (Introductory, folio 115–122) と第 XII 章 (The Definitions and Axioms of
# Inference and Probability, folio 133–138) の台帳 (docs/全数台帳/ch10.md・ch12.md) のうち、
# 「既存の Lean」欄が古い枠 (`Pr : Prop → Prop → ℝ`; phase2・3a〜3d・6b・7b・7i) の
# 定理だけを指していた 25 行を、修復版の枠 (内包の担体 IProp・PrI、公理 (i) の但し書き
# `Cons` つき; 正本は phase10b の冒頭) の上で定理にする (B62)。
#
# ## 対象の行 (台帳の行 ID → 定理名)
#   第 X 章 (15 行):
#     ch10-018, 019  Def. XI (独立) の 2 成分              Independent, th_10_r018, th_10_r019
#     ch10-024       (24.1) (a + b)/h = a/h + b/h            th_10_r024
#     ch10-025       (25)  a/h = Σ pᵣa/h                     th_10_r025
#     ch10-026, 027  (30)  a/h₁h₂ = a/h₁ ⟹ a/h₁h̄₂ = a/h₁   th_10_r027 (026 は前提 hirr)
#     ch10-028, 029  (31)  a₂/a₁h = a₂/h ⟹ a₁/a₂h = a₁/h   th_10_r029 (028 は前提 hirr)
#     ch10-035       (47)  逆確率の定理 (比の形)              th_10_r035
#     ch10-036–041   (48)  a₁/bh = p₁q₁/(p₁q₁ + p₂q₂)       th_10_r041 (036–040 は前提 hp₁ … hsum)
#   第 XII 章 (10 行):
#     ch12-008, 009  Def. IV・V (P < 1、P > 0)               NonCertain, NonImpossible, th_12_r008, th_12_r009
#     ch12-016, 017  Ax. (ii.) 等値の公理                     th_12_r017 (016 は前提 hcert)
#     ch12-030, 031  Def. XII (P + Q = R ⟹ P = R − Q)       th_12_r031 (030 は前提 hPQ)
#     ch12-034, 036  Ax. (iv. a) 交換律 (積・和)              th_12_r034, th_12_r036
#                    (P・Q・R は phase10a の (iv. b) の枝と同じく p/h・q/k・r/l で書く)
#     ch12-070, 071  Def. XIII (独立) の 2 成分              Independent, th_12_r070, th_12_r071
#
# ## 担体
#   phase6c (B09 修復後) の内包的担体をそのまま写す (phase10b の冒頭と同一の宣言のうち、
#   本ファイルの証明が使うものだけ): IProp・PrI・Cons、Def. IX・X (左右)、範囲、公理 (iii) の
#   深い埋め込み (Form/evalB/Taut/interp, ax_iii_taut)、整合性の公理 2 本 (cons_of_pos_src・
#   cons_of_pos)。新しい公理は置かない。`Prop → Prop → ℝ` 型の Pr も置かない (CLAUDE.md
#   不変条件 3)。
#
# ## 前提の補充 (公理 (i) の但し書き)
#   印刷に但し書きの無い行でも、修復版の枠では前提の整合性 `Cons h` が要る。除法を含む行
#   ((47)(48)) は b/h ≠ 0 が要り、第 XIV 章 (38) の「provided bh is consistent」の形
#   `Cons (iand b h)` で置く (phase10g の th_10_48_equal と同じ扱い)。(30) は第 XIV 章 (30) の
#   「if h₁h̄₂ is not inconsistent」、(31) は第 XIV 章 (31) の「and a₂h is not inconsistent」を
#   `Cons` で置く。
#
# ## 前提側の連言の順序
#   Def. X が出す前提の形は q ∧ h なので、印刷の a/h₁h₂ は a/(h₂ ∧ h₁) で書く ((30) の行;
#   台帳では ≈)。a₁h・a₂h・bh のように印刷の順序がそのまま Def. X の形になる行は印刷どおり。
#
# ## 実行方法
#   lake env lean phases/keynes_part_ii_phase10i.lean
-/

import Mathlib

namespace KeynesI

/-! ## 内包的担体と公理群 (phase6c・phase10b と同一; 使うものだけ) -/

axiom IProp : Type
axiom iand : IProp → IProp → IProp
axiom ior  : IProp → IProp → IProp
axiom inot : IProp → IProp
axiom iiff : IProp → IProp → IProp
axiom itrue : IProp

axiom PrI : IProp → IProp → ℝ

/-- 整合性述語 `Cons h`: 「h は矛盾する連言でない」(folio 135、公理 (i))。 -/
axiom Cons : IProp → Prop

/-- Def. IX (folio 135): ab/h + ab̄/h = a/h (phase6c の順序 ab̄/h + ab/h)。 -/
axiom def_IX_i (p q h : IProp) :
    PrI (iand p (inot q)) h + PrI (iand p q) h = PrI p h
/-- Def. X 左 (folio 135): ab/h = a/bh . b/h。 -/
axiom def_X_left_i (p q h : IProp) :
    PrI (iand p q) h = PrI p (iand q h) * PrI q h
/-- Def. X 右 (folio 135): ab/h = b/ah . a/h。 -/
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

/-- Def. VI 印刷の向きの対偶 (folio 134): ah が整合ならば a/h ≠ 0。 -/
axiom cons_of_pos_src (a h : IProp) : Cons (iand a h) → PrI a h ≠ 0
/-- Def. VI の逆向き ((10) folio 140 の用法)。 -/
axiom cons_of_pos (a h : IProp) : PrI a h ≠ 0 → Cons h → Cons (iand a h)

/-! ## 補助定理 (phase10b・phase10c の再掲) -/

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

/-- 3 変数の環境 (phase10c)。 -/
noncomputable def env3 (a b c : IProp) : ℕ → IProp :=
  fun n => match n with | 0 => a | 1 => b | _ => c

/-- 真理値表で恒真式を確かめる (3 変数、phase10c)。 -/
macro "taut3" : tactic =>
  `(tactic| (intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
      simp [evalB, h0, h1, h2]))

/-- 結論側の連言の可換: ab/h = ba/h (公理 (iii) と (12))。 -/
theorem conj_comm_i (p q h : IProp) (hc : Cons h) :
    PrI (iand p q) h = PrI (iand q p) h :=
  subst_taut (Form.conj (Form.var 0) (Form.var 1)) (Form.conj (Form.var 1) (Form.var 0))
    (fun n => match n with | 0 => p | _ => q) h hc
    (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])

/-- pq/h ≤ p/h (Def. IX と範囲)。 -/
theorem conj_le_left_i (p q h : IProp) : PrI (iand p q) h ≤ PrI p h := by
  have e := def_IX_i p q h
  have l := ax_range_lo_i (iand p (inot q)) h
  linarith

/-- pq/h ≤ q/h。 -/
theorem conj_le_right_i (p q h : IProp) (hc : Cons h) : PrI (iand p q) h ≤ PrI q h := by
  rw [conj_comm_i p q h hc]
  exact conj_le_left_i q p h

/-- f ∧ ¬g が恒偽ならば f/h ≤ g/h。 -/
theorem le_of_taut (f g : Form) (env : ℕ → IProp) (h : IProp) (hc : Cons h)
    (ht : Taut (Form.neg (Form.conj f (Form.neg g)))) :
    PrI (interp env f) h ≤ PrI (interp env g) h := by
  have e := def_IX_i (interp env f) (interp env g) h
  have z : PrI (iand (interp env f) (inot (interp env g))) h = 0 :=
    taut_neg_zero (Form.conj f (Form.neg g)) env h hc ht
  have le := conj_le_right_i (interp env f) (interp env g) h hc
  linarith

/-- 加法定理 (24) (folio 144)、phase6c の th_24_i (phase10c の証明)。 -/
theorem th_24_i (a b h : IProp) (hc : Cons h) :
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

/-- ā/h = 1 − a/h ((1) の言い換え)。 -/
theorem pr_not (a h : IProp) (hc : Cons h) : PrI (inot a) h = 1 - PrI a h := by
  have := th_13_1_i a h hc; linarith

/-- (27.1) の一歩: x/H = 0 かつ y/H = 0 ならば (x + y)/H = 0。 -/
theorem disj_zero (x y H : IProp) (hc : Cons H) (hx : PrI x H = 0) (hy : PrI y H = 0) :
    PrI (ior x y) H = 0 := by
  have e := th_24_i x y H hc
  have h1 := conj_le_left_i x y H
  have h2 := ax_range_lo_i (iand x y) H
  linarith

/-- Bayes の一歩: a/bh · b/h = b/ah · a/h (Def. X の両形)。 -/
theorem bayes_mul (a b h : IProp) :
    PrI a (iand b h) * PrI b h = PrI b (iand a h) * PrI a h := by
  rw [← def_X_left_i, ← def_X_right_i]

/-! ### 選言のリスト ((24.6) の p₁ + p₂ + … + pₙ、phase10c) -/

/-- n 個の命題の選言 p₁ + p₂ + … + pₙ (右結合)。空リストは ⊤ の否定。 -/
noncomputable def disjL : List IProp → IProp
  | [] => inot itrue
  | [a] => a
  | a :: b :: l => ior a (disjL (b :: l))

theorem falsum_zero (h : IProp) (hc : Cons h) : PrI (inot itrue) h = 0 := by
  have := pr_not itrue h hc; rw [itrue_certain h hc] at this; linarith

/-- p ∧ (q₁ + … + qₙ) の確率は、各 pqᵣ/h = 0 なら 0。 -/
theorem conj_disjL_zero (p h : IProp) (hc : Cons h) :
    ∀ l : List IProp, (∀ q ∈ l, PrI (iand p q) h = 0) → PrI (iand p (disjL l)) h = 0
  | [], _ => by
      have h1 := conj_le_right_i p (inot itrue) h hc
      have h2 := ax_range_lo_i (iand p (inot itrue)) h
      have h3 := falsum_zero h hc
      simp only [disjL]; linarith
  | [q], hq => by simpa [disjL] using hq q (by simp)
  | q :: r :: l, hq => by
      have ih := conj_disjL_zero p h hc (r :: l)
        (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq'))
      have hpq := hq q (by simp)
      have e1 : PrI (iand p (ior q (disjL (r :: l)))) h
          = PrI (ior (iand p q) (iand p (disjL (r :: l)))) h :=
        subst_taut (Form.conj (Form.var 0) (Form.disj (Form.var 1) (Form.var 2)))
          (Form.disj (Form.conj (Form.var 0) (Form.var 1)) (Form.conj (Form.var 0) (Form.var 2)))
          (env3 p q (disjL (r :: l))) h hc (by taut3)
      have e2 := disj_zero _ _ h hc hpq ih
      simp only [disjL]
      rw [e1, e2]

/-! ### 文脈への代入 (「principle of equivalence」、folio 141; phase10b) -/

def envAt (x : IProp) (ctx : ℕ → IProp) : ℕ → IProp
  | 0 => x
  | n + 1 => ctx n

def env2 (a b : IProp) (ctx : ℕ → IProp) : ℕ → IProp
  | 0 => a
  | 1 => b
  | n + 2 => ctx n

/-- 文脈の変数 0 をそのまま、変数 n+1 を n+2 に移す。 -/
def slotA : Form → Form
  | .var 0 => .var 0
  | .var (n + 1) => .var (n + 2)
  | .tru => .tru
  | .fls => .fls
  | .conj f g => .conj (slotA f) (slotA g)
  | .disj f g => .disj (slotA f) (slotA g)
  | .neg f => .neg (slotA f)
  | .iffF f g => .iffF (slotA f) (slotA g)

/-- 文脈の変数 0 を 1 に、変数 n+1 を n+2 に移す。 -/
def slotB : Form → Form
  | .var 0 => .var 1
  | .var (n + 1) => .var (n + 2)
  | .tru => .tru
  | .fls => .fls
  | .conj f g => .conj (slotB f) (slotB g)
  | .disj f g => .disj (slotB f) (slotB g)
  | .neg f => .neg (slotB f)
  | .iffF f g => .iffF (slotB f) (slotB g)

theorem interp_slotA (a b : IProp) (ctx : ℕ → IProp) (f : Form) :
    interp (env2 a b ctx) (slotA f) = interp (envAt a ctx) f := by
  induction f with
  | var n => cases n <;> rfl
  | tru => rfl
  | fls => rfl
  | conj f g ihf ihg => simp only [slotA, interp, ihf, ihg]
  | disj f g ihf ihg => simp only [slotA, interp, ihf, ihg]
  | neg f ih => simp only [slotA, interp, ih]
  | iffF f g ihf ihg => simp only [slotA, interp, ihf, ihg]

theorem interp_slotB (a b : IProp) (ctx : ℕ → IProp) (f : Form) :
    interp (env2 a b ctx) (slotB f) = interp (envAt b ctx) f := by
  induction f with
  | var n => cases n <;> rfl
  | tru => rfl
  | fls => rfl
  | conj f g ihf ihg => simp only [slotB, interp, ihf, ihg]
  | disj f g ihf ihg => simp only [slotB, interp, ihf, ihg]
  | neg f ih => simp only [slotB, interp, ih]
  | iffF f g ihf ihg => simp only [slotB, interp, ihf, ihg]

theorem eval_slot (v : ℕ → Bool) (hv : v 0 = v 1) (f : Form) :
    evalB v (slotA f) = evalB v (slotB f) := by
  induction f with
  | var n => cases n with
    | zero => simp only [slotA, slotB, evalB, hv]
    | succ n => rfl
  | tru => rfl
  | fls => rfl
  | conj f g ihf ihg => simp only [slotA, slotB, evalB, ihf, ihg]
  | disj f g ihf ihg => simp only [slotA, slotB, evalB, ihf, ihg]
  | neg f ih => simp only [slotA, slotB, evalB, ih]
  | iffF f g ihf ihg => simp only [slotA, slotB, evalB, ihf, ihg]

theorem taut_slot (f : Form) :
    Taut (Form.neg (Form.conj (Form.iffF (Form.var 0) (Form.var 1))
      (Form.neg (Form.iffF (slotA f) (slotB f))))) := by
  intro v
  by_cases hv : v 0 = v 1
  · simp [evalB, eval_slot v hv f]
  · simp [evalB, hv]

/-- (a≡b)/h = 1 ならば、文脈 f の中で a を b に替えた命題との同値も確実。 -/
theorem cert_ctx (a b h : IProp) (ctx : ℕ → IProp) (f : Form) (hc : Cons h)
    (hcert : PrI (iiff a b) h = 1) :
    PrI (iiff (interp (envAt a ctx) f) (interp (envAt b ctx) f)) h = 1 := by
  have hle := le_of_taut (Form.iffF (Form.var 0) (Form.var 1))
    (Form.iffF (slotA f) (slotB f)) (env2 a b ctx) h hc (taut_slot f)
  have e1 : interp (env2 a b ctx) (Form.iffF (Form.var 0) (Form.var 1)) = iiff a b := rfl
  have e2 : interp (env2 a b ctx) (Form.iffF (slotA f) (slotB f)) =
      iiff (interp (envAt a ctx) f) (interp (envAt b ctx) f) := by
    simp only [interp, interp_slotA, interp_slotB]
  rw [e1, e2, hcert] at hle
  exact le_antisymm (ax_range_hi_i _ _) hle

theorem subst_ctx (a b h : IProp) (ctx : ℕ → IProp) (f : Form) (hc : Cons h)
    (hcert : PrI (iiff a b) h = 1) :
    PrI (interp (envAt a ctx) f) h = PrI (interp (envAt b ctx) f) h :=
  eq_of_cert_iff _ _ h hc (cert_ctx a b h ctx f hc hcert)

/-- 前提側の置換: (a≡b)/h = 1 で ah が整合ならば x/ah = x/bh (phase10b の prem_subst)。
公理 (ii) (folio 135) の内容を、公理 (i) の但し書き (x/ah が存在する範囲) の下で Def. X と
(12) から導く。 -/
theorem prem_subst (a b x h : IProp) (hc : Cons h) (hcert : PrI (iiff a b) h = 1)
    (hca : Cons (iand a h)) : PrI x (iand a h) = PrI x (iand b h) := by
  have ha : PrI a h ≠ 0 := cons_of_pos_src a h hca
  have hab : PrI a h = PrI b h := eq_of_cert_iff a b h hc hcert
  have e : PrI (iand x a) h = PrI (iand x b) h :=
    subst_ctx a b h (fun _ => x) (Form.conj (Form.var 1) (Form.var 0)) hc hcert
  rw [def_X_left_i x a h, def_X_left_i x b h, ← hab] at e
  exact mul_right_cancel₀ ha e

/-! ## 第 XII 章 §4 Def. IV・V (folio 134) -/

/-- **Def. IV** (folio 134): 「IV. If P is a relation of probability, but not the relation
of certainty  P < 1.」 台帳 ch12-008。P を a/h (Def. I) で書く。 -/
def NonCertain (a h : IProp) : Prop := PrI a h < 1

/-- **Def. V** (folio 134): 「V. If P is a relation of probability, but not the relation of
impossibility  P > 0.」 台帳 ch12-009。P を a/h (Def. I) で書く (P > 0 は Lean の 0 < P)。 -/
def NonImpossible (a h : IProp) : Prop := 0 < PrI a h

/-- ch12-008 (folio 134): Def. IV の用例。h が整合で a/h が確実でない (P < 1) ならば、
ā/h は不可能でない (ā/h > 0)。(1) a/h + ā/h = 1 による。 -/
theorem th_12_r008 (a h : IProp) (hc : Cons h) (hnc : NonCertain a h) :
    NonImpossible (inot a) h := by
  unfold NonCertain at hnc
  unfold NonImpossible
  have := th_13_1_i a h hc
  linarith

/-- ch12-009 (folio 134): Def. V の用例。h が整合で a/h が不可能でない (P > 0) ならば、
ā/h は確実でない (ā/h < 1)。(1) による。 -/
theorem th_12_r009 (a h : IProp) (hc : Cons h) (hni : NonImpossible a h) :
    NonCertain (inot a) h := by
  unfold NonImpossible at hni
  unfold NonCertain
  have := th_13_1_i a h hc
  linarith

/-! ## 第 XII 章 §5 Ax. (ii.) (folio 135) -/

/-- ch12-016, ch12-017 (folio 135): 「(ii.) If (a≡b)/h = 1, and x is a proposition,
x/ah = x/bh.」 前件 (a≡b)/h = 1 は印刷どおり (前提 hcert)、後件 x/ah = x/bh も印刷どおり。
公理 (i) の但し書き `Cons h`・`Cons (iand a h)` (x/ah が存在する範囲) を足す。
修復版の枠では公理ではなく、Def. X と (12) から導かれる定理 (prem_subst)。 -/
theorem th_12_r017 (a b x h : IProp) (hc : Cons h) (hca : Cons (iand a h))
    (hcert : PrI (iiff a b) h = 1) :
    PrI x (iand a h) = PrI x (iand b h) :=
  prem_subst a b x h hc hcert hca

/-! ## 第 XII 章 §6 Def. XII・Ax. (iv. a) (folio 136) -/

/- P = p/h, Q = q/k, R = r/l は確率関係 (前提はそれぞれ別でよい; phase10a の公理 (iv. b)
の枝 th_12_ivb_* と同じ書き方)。 -/

/-- ch12-030, ch12-031 (folio 136): 「XII. If P + Q = R, P = R − Q.」 前件は前提 hPQ。
ℝ の加法群の性質だけで出る (Keynes の公理は使わない)。 -/
theorem th_12_r031 (p h q k r l : IProp) (hPQ : PrI p h + PrI q k = PrI r l) :
    PrI p h = PrI r l - PrI q k := by
  linarith

/-- ch12-034 (folio 136): 「(iv. a) If PQ exists, QP exists, and PQ = QP.」
積の交換律。ℝ の可換環の性質 (存在の言明は記法行 ch12-033)。 -/
theorem th_12_r034 (p h q k : IProp) : PrI p h * PrI q k = PrI q k * PrI p h :=
  mul_comm _ _

/-- ch12-036 (folio 136): 「If P + Q exists, Q + P exists and P + Q = Q + P.」
和の交換律。ℝ の可換環の性質 (存在の言明は記法行 ch12-035)。 -/
theorem th_12_r036 (p h q k : IProp) : PrI p h + PrI q k = PrI q k + PrI p h :=
  add_comm _ _

/-! ## 第 XII 章 §8 Def. XIII (folio 138) と第 X 章 Def. XI (folio 120) -/

/-- **Def. XIII** (folio 138): 「XIII. If a₁/a₂h = a₁/h and a₂/a₁h = a₂/h, the probabilities
a₁/h and a₂/h are independent.」 第 X 章 folio 120 では XI.。def の第 1 成分が
台帳 ch12-070 (= ch10-018)、第 2 成分が ch12-071 (= ch10-019)。 -/
def Independent (a₁ a₂ h : IProp) : Prop :=
  PrI a₁ (iand a₂ h) = PrI a₁ h ∧ PrI a₂ (iand a₁ h) = PrI a₂ h

/-- ch12-070 (folio 138): Def. XIII の第 1 成分 a₁/a₂h = a₁/h (独立から取り出す)。 -/
theorem th_12_r070 (a₁ a₂ h : IProp) (hind : Independent a₁ a₂ h) :
    PrI a₁ (iand a₂ h) = PrI a₁ h :=
  hind.1

/-- ch12-071 (folio 138): Def. XIII の第 2 成分 a₂/a₁h = a₂/h (独立から取り出す)。 -/
theorem th_12_r071 (a₁ a₂ h : IProp) (hind : Independent a₁ a₂ h) :
    PrI a₂ (iand a₁ h) = PrI a₂ h :=
  hind.2

/-- Def. XIII の 2 成分から独立へ (定義の逆向き)。 -/
theorem independent_intro (a₁ a₂ h : IProp) (h₁ : PrI a₁ (iand a₂ h) = PrI a₁ h)
    (h₂ : PrI a₂ (iand a₁ h) = PrI a₂ h) : Independent a₁ a₂ h :=
  ⟨h₁, h₂⟩

/-- 乗法定理 (36) (folio 148; 第 X 章 folio 121 の予告): a₁/h と a₂/h が独立ならば
a₁a₂/h = a₁/h . a₂/h (phase6c の th_14_36_i)。def `Independent` を前提に使う定理。 -/
theorem th_14_36_i (a₁ a₂ h : IProp) (hind : Independent a₁ a₂ h) :
    PrI (iand a₁ a₂) h = PrI a₁ h * PrI a₂ h := by
  rw [def_X_left_i, hind.1]

/-- ch10-018 (folio 120): 「XI. The Definition of Independence : if a₁/a₂h = a₁/h and …」
Def. XI (第 XII 章では XIII) の第 1 成分。 -/
theorem th_10_r018 (a₁ a₂ h : IProp) (hind : Independent a₁ a₂ h) :
    PrI a₁ (iand a₂ h) = PrI a₁ h :=
  th_12_r070 a₁ a₂ h hind

/-- ch10-019 (folio 120): 「and a₂/a₁h = a₂/h, a₁/h and a₂/h are independent.」
Def. XI の第 2 成分。 -/
theorem th_10_r019 (a₁ a₂ h : IProp) (hind : Independent a₁ a₂ h) :
    PrI a₂ (iand a₁ h) = PrI a₂ h :=
  th_12_r071 a₁ a₂ h hind

/-! ## 第 X 章 §6 第 XIV 章の定理の予告 (folio 121) -/

/-- ch10-024 (folio 121): 「which reduces to (a + b)/h = a/h + b/h, where a and b are
mutually exclusive」 (24.1)。排反 ab/h = 0 を前提 hexcl に、公理 (i) の但し書き Cons h。 -/
theorem th_10_r024 (a b h : IProp) (hc : Cons h) (hexcl : PrI (iand a b) h = 0) :
    PrI (ior a b) h = PrI a h + PrI b h := by
  rw [th_24_i a b h hc, hexcl, sub_zero]

/-! ### 排反・網羅な選択肢と (25) の道具 (phase10c の再掲) -/

/-- (24.6) のリスト形 (phase10c の disjL_sum): p_sp_t/h = 0 (全ての対) ならば
(p₁ + … + pₙ)/h = Σ pᵣ/h。 -/
theorem disjL_sum (h : IProp) (hc : Cons h) :
    ∀ l : List IProp, l.Pairwise (fun p q => PrI (iand p q) h = 0) →
      PrI (disjL l) h = (l.map (fun p => PrI p h)).sum
  | [], _ => by simp [disjL, falsum_zero h hc]
  | [p], _ => by simp [disjL]
  | p :: q :: l, hpw => by
      obtain ⟨hp, hrest⟩ := List.pairwise_cons.mp hpw
      have ih := disjL_sum h hc (q :: l) hrest
      have hz := conj_disjL_zero p h hc (q :: l) hp
      have e := th_24_i p (disjL (q :: l)) h hc
      simp only [disjL, List.map_cons, List.sum_cons] at e ih ⊢
      rw [e, ih, hz]; ring

/-- 「a set of exclusive and exhaustive alternatives」(folio 121・145; phase10c の ExclExh):
p_sp_t/h = 0 (全ての対) かつ (p₁ + p₂ + … + pₙ)/h = 1。 -/
def ExclExh (ps : List IProp) (h : IProp) : Prop :=
  ps.Pairwise (fun p q => PrI (iand p q) h = 0) ∧ PrI (disjL ps) h = 1

/-- (8) (folio 140) の後半: a/h = 0 ならば a/bh = 0 (bh が整合なら)。 -/
theorem th_8_i (a b h : IProp) (h0 : PrI a h = 0) (hcb : Cons (iand b h)) :
    PrI a (iand b h) = 0 := by
  have hx := def_X_left_i a b h
  have hle := conj_le_left_i a b h
  have hlo := ax_range_lo_i (iand a b) h
  have hab : PrI (iand a b) h = 0 := by linarith
  have hb := cons_of_pos_src b h hcb
  rw [hab] at hx
  rcases mul_eq_zero.mp hx.symm with h1 | h1
  · exact h1
  · exact absurd h1 hb

/-- (9) (folio 140): a/h = 1 ならば a/bh = 1 (bh が整合なら)。 -/
theorem th_9_i (a b h : IProp) (h1 : PrI a h = 1) (hc : Cons h) (hcb : Cons (iand b h)) :
    PrI a (iand b h) = 1 := by
  have hn : PrI (inot a) h = 0 := by have := th_13_1_i a h hc; linarith
  have hn' := th_8_i (inot a) b h hn hcb
  have := th_13_1_i a (iand b h) hcb
  linarith

theorem list_sum_mul_right (f : IProp → ℝ) (c : ℝ) :
    ∀ l : List IProp, (l.map (fun x => f x * c)).sum = (l.map f).sum * c
  | [] => by simp
  | x :: l => by simp [list_sum_mul_right f c l, add_mul]

/-- 排反・網羅の性質は整合な ah に移る ((8)(9))。 -/
theorem exclExh_premiss (ps : List IProp) (a h : IProp) (hc : Cons h)
    (hca : Cons (iand a h)) (hE : ExclExh ps h) : ExclExh ps (iand a h) :=
  ⟨hE.1.imp (fun hpq => th_8_i _ a h hpq hca), th_9_i _ a h hE.2 hc hca⟩

/-- (24.7) のリスト形: Σ pᵣ/h = 1。 -/
theorem exclExh_sum (ps : List IProp) (h : IProp) (hc : Cons h) (hE : ExclExh ps h) :
    (ps.map (fun p => PrI p h)).sum = 1 := by
  rw [← disjL_sum h hc ps hE.1, hE.2]

/-- ch10-025 (folio 121): 「if p₁p₂ … pₙ form, relative to h, a set of exclusive and
exhaustive alternatives, a/h = Σ₁ⁿ pᵣa/h」 (25) の予告。phase10c の th_14_r032
(第 XIV 章 (25) の導出の末尾 ch14-032「∴ a/h = Σ₁ⁿ pᵣa/h, if ah is not inconsistent」) と
同じ形: 印刷の前提「exclusive and exhaustive」を `ExclExh ps h`、第 XIV 章の但し書き
「if ah is not inconsistent」を `Cons (iand a h)` で置き、公理 (i) の但し書き Cons h を足す。
証明は phase10c の連鎖 ch14-028〜032 を畳んだもの: pᵣa/h = pᵣ/ah . a/h (Def. X) で
Σ pᵣa/h = a/h . Σ pᵣ/ah、Σ pᵣ/ah = (p₁ + … + pₙ)/ah ((24.6)、排反が ah に移る (8)) = 1
(網羅が ah に移る (9))。排反と網羅の両方を使う。`Cons (iand a h)` は、第 XIV 章 (25) の
但し書き (if ah is not inconsistent) を印刷どおり前提に置いたもの。`Cons h` があれば
この前提を落としても定理は成り立つ。 -/
theorem th_10_r025 (ps : List IProp) (a h : IProp) (hc : Cons h)
    (hca : Cons (iand a h)) (hE : ExclExh ps h) :
    PrI a h = (ps.map (fun p => PrI (iand p a) h)).sum := by
  have hs : (ps.map (fun p => PrI p (iand a h))).sum = 1 :=
    exclExh_sum ps (iand a h) hca (exclExh_premiss ps a h hc hca hE)
  have e : (ps.map (fun p => PrI (iand p a) h))
      = ps.map (fun p => PrI p (iand a h) * PrI a h) := by
    apply List.map_congr_left; intro p _; exact def_X_left_i p a h
  rw [e, list_sum_mul_right, hs, one_mul]

/-- ch10-026, ch10-027 (folio 121): 「Theorem of Irrelevance : If a/h₁h₂ = a/h₁, then
a/h₁h̄₂ = a/h₁」 (30)。前件は前提 hirr。前提側の連言は Def. X の出す順序 h₂ ∧ h₁・h̄₂ ∧ h₁
で書く (台帳 ≈)。第 XIV 章 (30) の但し書き「if h₁h̄₂ is not inconsistent」を
`Cons (iand (inot h₂) h₁)` で置き、公理 (i) の但し書き Cons h₁ を足す。 -/
theorem th_10_r027 (a h₁ h₂ : IProp) (hc : Cons h₁) (hcons : Cons (iand (inot h₂) h₁))
    (hirr : PrI a (iand h₂ h₁) = PrI a h₁) :
    PrI a (iand (inot h₂) h₁) = PrI a h₁ := by
  have hne : PrI (inot h₂) h₁ ≠ 0 := cons_of_pos_src (inot h₂) h₁ hcons
  have e9 := def_IX_i a h₂ h₁
  have l1 := def_X_left_i a h₂ h₁
  have l2 := def_X_left_i a (inot h₂) h₁
  have c1 := th_13_1_i h₂ h₁ hc
  rw [hirr] at l1
  rw [l1, l2] at e9
  have key : PrI a (iand (inot h₂) h₁) * PrI (inot h₂) h₁ = PrI a h₁ * PrI (inot h₂) h₁ := by
    linear_combination e9 - PrI a h₁ * c1
  exact mul_right_cancel₀ hne key

/-- ch10-028, ch10-029 (folio 121): 「Theorem of Independence : If a₂/a₁h = a₂/h,
a₁/a₂h = a₁/h」 (31)。前件は前提 hirr。第 XIV 章 (31) の但し書き「and a₂h is not
inconsistent」を `Cons (iand a₂ h)` で置く。Def. X の両形 (bayes_mul) で a₂/h を約す。 -/
theorem th_10_r029 (a₁ a₂ h : IProp) (hca : Cons (iand a₂ h))
    (hirr : PrI a₂ (iand a₁ h) = PrI a₂ h) :
    PrI a₁ (iand a₂ h) = PrI a₁ h := by
  have h2 : PrI a₂ h ≠ 0 := cons_of_pos_src a₂ h hca
  have e := bayes_mul a₁ a₂ h
  rw [hirr, mul_comm (PrI a₂ h)] at e
  exact mul_right_cancel₀ h2 e

/-- ch10-035 (folio 121): 「Theorem of Inverse Probability : a₁/bh ÷ a₂/bh
= (b/a₁h ÷ b/a₂h) . (a₁/h ÷ a₂/h)」 (分数で印刷; ÷ は転記の便宜)。印刷どおりの比の形。
除法のため b/h ≠ 0 が要り、第 XIV 章 (38) の「provided bh is consistent」を
`Cons (iand b h)` で置く。a₂/bh = 0 のときは両辺とも 0 (Lean の x/0 = 0) で等式は保たれる。
Def. X の両形 (bayes_mul) を分子・分母に当てて b/h を約す。 -/
theorem th_10_r035 (a₁ a₂ b h : IProp) (hcb : Cons (iand b h)) :
    PrI a₁ (iand b h) / PrI a₂ (iand b h)
      = PrI b (iand a₁ h) / PrI b (iand a₂ h) * (PrI a₁ h / PrI a₂ h) := by
  have hb : PrI b h ≠ 0 := cons_of_pos_src b h hcb
  have k₁ := bayes_mul a₁ b h
  have k₂ := bayes_mul a₂ b h
  rw [div_mul_div_comm, ← k₁, ← k₂, mul_div_mul_right _ _ hb]

/-- ch10-036 … ch10-041 (folio 121): 「Further, if a₁/h = p₁, a₂/h = p₂, b/a₁h = q₁,
b/a₂h = q₂, and a₁/bh + a₂/bh = 1, then a₁/bh = p₁q₁/(p₁q₁ + p₂q₂)」 (48) の予告。
前提 hp₁ (036)・hp₂ (037)・hq₁ (038)・hq₂ (039)・hsum (040)、結論が 041。
印刷に但し書きは無いが、除法のため b/h ≠ 0 が要り、第 XIV 章 (38) の
「provided bh is consistent」を `Cons (iand b h)` で置く (phase10g の th_10_48_equal と同じ)。
証明: Def. X の両形で a_i/bh · b/h = p_i q_i、和をとって b/h = p₁q₁ + p₂q₂。 -/
theorem th_10_r041 (a₁ a₂ b h : IProp) (p₁ p₂ q₁ q₂ : ℝ)
    (hp₁ : PrI a₁ h = p₁) (hp₂ : PrI a₂ h = p₂)
    (hq₁ : PrI b (iand a₁ h) = q₁) (hq₂ : PrI b (iand a₂ h) = q₂)
    (hsum : PrI a₁ (iand b h) + PrI a₂ (iand b h) = 1)
    (hcb : Cons (iand b h)) :
    PrI a₁ (iand b h) = p₁ * q₁ / (p₁ * q₁ + p₂ * q₂) := by
  have hb : PrI b h ≠ 0 := cons_of_pos_src b h hcb
  have k₁ : PrI a₁ (iand b h) * PrI b h = p₁ * q₁ := by
    rw [bayes_mul, hq₁, hp₁, mul_comm]
  have k₂ : PrI a₂ (iand b h) * PrI b h = p₂ * q₂ := by
    rw [bayes_mul, hq₂, hp₂, mul_comm]
  have hS : PrI b h = p₁ * q₁ + p₂ * q₂ := by
    have : (PrI a₁ (iand b h) + PrI a₂ (iand b h)) * PrI b h = p₁ * q₁ + p₂ * q₂ := by
      rw [add_mul, k₁, k₂]
    rw [hsum, one_mul] at this
    exact this
  have hS0 : p₁ * q₁ + p₂ * q₂ ≠ 0 := by rw [← hS]; exact hb
  rw [eq_div_iff hS0, ← hS]
  exact k₁

end KeynesI

/-! ## 監査クエリ (Phase 10i) -/

-- 補助定理 (phase10b・phase10c の再掲)
#print axioms KeynesI.itrue_certain
#print axioms KeynesI.true_conj
#print axioms KeynesI.th_13_1_i
#print axioms KeynesI.taut_neg_zero
#print axioms KeynesI.conj_neg_cert_zero
#print axioms KeynesI.eq_of_cert_iff
#print axioms KeynesI.subst_taut
#print axioms KeynesI.conj_comm_i
#print axioms KeynesI.conj_le_left_i
#print axioms KeynesI.conj_le_right_i
#print axioms KeynesI.le_of_taut
#print axioms KeynesI.th_24_i
#print axioms KeynesI.pr_not
#print axioms KeynesI.disj_zero
#print axioms KeynesI.bayes_mul
#print axioms KeynesI.falsum_zero
#print axioms KeynesI.conj_disjL_zero
#print axioms KeynesI.cert_ctx
#print axioms KeynesI.subst_ctx
#print axioms KeynesI.prem_subst
-- 第 XII 章 Def. IV・V (ch12-008, 009)
#print axioms KeynesI.th_12_r008
#print axioms KeynesI.th_12_r009
-- 第 XII 章 Ax. (ii.) (ch12-016, 017)
#print axioms KeynesI.th_12_r017
-- 第 XII 章 Def. XII・Ax. (iv. a) (ch12-030, 031, 034, 036)
#print axioms KeynesI.th_12_r031
#print axioms KeynesI.th_12_r034
#print axioms KeynesI.th_12_r036
-- 第 XII 章 Def. XIII・第 X 章 Def. XI (ch12-070, 071; ch10-018, 019)
#print axioms KeynesI.th_12_r070
#print axioms KeynesI.th_12_r071
#print axioms KeynesI.independent_intro
#print axioms KeynesI.th_14_36_i
#print axioms KeynesI.th_10_r018
#print axioms KeynesI.th_10_r019
-- 第 X 章 §6 (ch10-024, 025, 026–027, 028–029, 035, 036–041)
#print axioms KeynesI.th_10_r024
-- (25) の道具 (phase10c の再掲)
#print axioms KeynesI.disjL_sum
#print axioms KeynesI.th_8_i
#print axioms KeynesI.th_9_i
#print axioms KeynesI.list_sum_mul_right
#print axioms KeynesI.exclExh_premiss
#print axioms KeynesI.exclExh_sum
#print axioms KeynesI.th_10_r025
#print axioms KeynesI.th_10_r027
#print axioms KeynesI.th_10_r029
#print axioms KeynesI.th_10_r035
#print axioms KeynesI.th_10_r041
