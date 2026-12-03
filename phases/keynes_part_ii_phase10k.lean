/-
# Keynes (1921) *A Treatise on Probability* Part II — Lean 4 Phase 10k
#
# 第 XIV 章 (蓋然的推論の基本定理、folio 144–157) の全数台帳 (docs/全数台帳/ch14.md) で、
# 「既存の Lean」欄が古い枠 (`Pr : Prop → Prop → ℝ`; pilot・phase2・3a–3d・6b・7b・7e・
# 7g・7h・7i) の定理だけを指していた 66 行を、修復版の枠 (内包の担体 IProp・PrI、公理 (i)
# の但し書き Cons つき; 正本は phases/keynes_part_ii_phase10b.lean の冒頭) の上で定理にする
# (B64)。古い枠は propext と古典論理のもとで a/h の値が 0 か 1 に強制される
# (phase7i_model の ext_forced、phase4 の th_15_degeneracy) ので、これらの行が「Keynes の
# 公理から導ける」ことは、値が中間をとりうる枠の上ではまだ確かめられていなかった。
# 1921 Macmillan 初版の頁 (folio) が唯一の基準。定理名 `th_14_rNNN` の NNN は台帳の行 ID。
#
# ## 担体
#   phase6c (B09 修復後) の KeynesI を写す (使う公理だけ: Def. IX・X、範囲、公理 (iii) の
#   深い埋め込み ax_iii_taut、整合性の公理 cons_of_pos_src・cons_of_pos・cons_iff_taut)。
#   新しい公理は置かない。`Prop → Prop → ℝ` 型の確率も置かない。
#
# ## 書き方の約束 (phase10c と同じ)
#   * 「h が矛盾する連言でない」は Cons h。正値性は cons_of_pos_src から出す。
#   * 公理系に前提側の置換 (公理 (ii)) も前提の連言の可換も無いので、前提の連言の順序は
#     Def. X の出す形 (q ∧ h) に従う。印刷の順序と違う行は台帳で ≈。
#   * (29) 系は前提 h₁、h₁ + h₂ に共通前提 h を足した形 (phase10c と同じ)。
#   * n 個の命題 abc … はリストの右結合連言 conjL、p₁ + … + pₙ は disjL、Σ・Π はリスト上の
#     和・積 (prodL)。Keynes の記号 {aʰb} 等は比で定義した coef2・coef3・coef4・coef5・coefL。
#   * 言明の前件と後件が別の行のときは 1 本の定理にし、前件の行は台帳で「(前提 …)」と書く
#     (phase10c の th_14_r060 等と同じ)。
#
# ## 本ファイルで新しく分かったこと
#   h̄/h = 0 (したがって h/h = 1) は、公理 (i) の但し書きの公理 cons_of_pos と cons_iff_taut
#   から出る (not_self_zero・self_cert_src): h̄/h ≠ 0 なら Cons (h̄ ∧ h) で、h̄ ∧ h は矛盾式
#   ¬⊤ と論証的同値だから Cons (¬⊤) になるが、これは公理 (iii) と cons_of_pos_src に反する。
#   これで (26) a/h = (a + h̄)/h は印刷どおりの前提 h で証明できる (phase10c の ch14-038 は
#   共通前提 k を足していた; ch13.md の所見 (e) 「a/a = 1 は本公理系では導いていない」は
#   改められる)。
#
# ## 実行方法
#   lake env lean phases/keynes_part_ii_phase10k.lean
-/

import Mathlib

namespace KeynesI

/-! ## 担体と公理 (phase6c の写し、B09 修復後; 使うものだけ) -/

axiom IProp : Type
axiom iand : IProp → IProp → IProp
axiom ior  : IProp → IProp → IProp
axiom inot : IProp → IProp
axiom iiff : IProp → IProp → IProp
axiom itrue : IProp

axiom PrI : IProp → IProp → ℝ

/-- 整合性述語 (公理 (i) の但し書き、folio 135)。 -/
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

/-- 公理 (iii) の本体、但し書き付き。 -/
axiom ax_iii_taut (f : Form) (env : ℕ → IProp) (h : IProp) :
    Cons h → Taut f → PrI (interp env f) h = 1

/-- Def. VI 印刷の向きの対偶 (folio 134)。 -/
axiom cons_of_pos_src (a h : IProp) : Cons (iand a h) → PrI a h ≠ 0
/-- Def. VI の逆向き ((10) folio 140 の用法)。 -/
axiom cons_of_pos (a h : IProp) : PrI a h ≠ 0 → Cons h → Cons (iand a h)
/-- 論証的同値な命題は整合性を共有する。 -/
axiom cons_iff_taut (f g : Form) (env : ℕ → IProp) :
    Taut (Form.iffF f g) → (Cons (interp env f) ↔ Cons (interp env g))

/-! ## phase6c・phase10c の初期定理 (写し) -/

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

/-- 補完律 (第13章の式 (1)、folio 139)。 -/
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

/-- Th.(12) (folio 141)、def_VIII_i を用いない短い証明 (phase6c の th_12_i_short)。 -/
theorem th_12_i_short (a b h : IProp) (hc : Cons h) (hcert : PrI (iiff a b) h = 1) :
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

/-- 代入原理 (論証的同値な結論は同じ確率)。th_12_i_short 経由。 -/
theorem subst_taut (f g : Form) (env : ℕ → IProp) (h : IProp) (hc : Cons h)
    (ht : Taut (Form.iffF f g)) :
    PrI (interp env f) h = PrI (interp env g) h :=
  th_12_i_short _ _ h hc (ax_iii_taut (Form.iffF f g) env h hc ht)

/-- 3 変数の環境。 -/
noncomputable def env3 (a b c : IProp) : ℕ → IProp :=
  fun n => match n with | 0 => a | 1 => b | _ => c

/-- 7 変数の環境 ((42.2) の例のため)。 -/
noncomputable def env7 (a b c d e f g : IProp) : ℕ → IProp :=
  fun n => match n with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => g

/-- 真理値表で恒真式を確かめる (3 変数)。 -/
macro "taut3" : tactic =>
  `(tactic| (intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
      simp [evalB, h0, h1, h2]))

/-- 真理値表で恒真式を確かめる (7 変数)。 -/
macro "taut7" : tactic =>
  `(tactic| (intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
      cases h4 : v 4 <;> cases h5 : v 5 <;> cases h6 : v 6 <;>
      simp [evalB, h0, h1, h2, h3, h4, h5, h6]))

/-- 加法定理 (24) (folio 144)、phase6c の th_24_i。 -/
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

/-! ## 補助定理 (phase10c の写し) -/

/-- ah が整合ならば a/h > 0。 -/
theorem pos_of_cons (a h : IProp) (hc : Cons (iand a h)) : 0 < PrI a h :=
  lt_of_le_of_ne (ax_range_lo_i a h) (Ne.symm (cons_of_pos_src a h hc))

/-- ā/h = 1 − a/h ((1) の言い換え)。 -/
theorem pr_not (a h : IProp) (hc : Cons h) : PrI (inot a) h = 1 - PrI a h := by
  have := th_13_1_i a h hc; linarith

/-- 連言の交換 ab/h = ba/h (公理 (iii) の代入)。 -/
theorem pr_comm (p q h : IProp) (hc : Cons h) :
    PrI (iand p q) h = PrI (iand q p) h :=
  subst_taut (Form.conj (Form.var 0) (Form.var 1)) (Form.conj (Form.var 1) (Form.var 0))
    (env3 p q p) h hc
    (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])

/-- ab/h ≤ a/h (Def. IX と公理 (v.) の範囲)。 -/
theorem conj_le_left (p q h : IProp) : PrI (iand p q) h ≤ PrI p h := by
  have := def_IX_i p q h; have := ax_range_lo_i (iand p (inot q)) h; linarith

/-- ab/h ≤ b/h。 -/
theorem conj_le_right (p q h : IProp) (hc : Cons h) : PrI (iand p q) h ≤ PrI q h := by
  rw [pr_comm p q h hc]; exact conj_le_left q p h

/-- **(8)** (folio 140) の後半: a/h = 0 ならば a/bh = 0 (bh が整合なら)。 -/
theorem th_8_i (a b h : IProp) (h0 : PrI a h = 0) (hcb : Cons (iand b h)) :
    PrI a (iand b h) = 0 := by
  have hx := def_X_left_i a b h
  have hle := conj_le_left a b h
  have hlo := ax_range_lo_i (iand a b) h
  have hab : PrI (iand a b) h = 0 := by linarith
  have hb := cons_of_pos_src b h hcb
  rw [hab] at hx
  rcases mul_eq_zero.mp hx.symm with h1 | h1
  · exact h1
  · exact absurd h1 hb

/-- **(9)** (folio 140): a/h = 1 ならば a/bh = 1 (bh が整合なら)。 -/
theorem th_9_i (a b h : IProp) (h1 : PrI a h = 1) (hc : Cons h) (hcb : Cons (iand b h)) :
    PrI a (iand b h) = 1 := by
  have hn : PrI (inot a) h = 0 := by have := th_13_1_i a h hc; linarith
  have hn' := th_8_i (inot a) b h hn hcb
  have := th_13_1_i a (iand b h) hcb
  linarith

/-- Bayes の一歩: a/bh · b/h = b/ah · a/h (Def. X の両形)。 -/
theorem bayes_mul (a b h : IProp) :
    PrI a (iand b h) * PrI b h = PrI b (iand a h) * PrI a h := by
  rw [← def_X_left_i, ← def_X_right_i]

/-- (27) の一歩: (x + y)/H = 0 ならば x/H = 0 (H 整合)。 -/
theorem zero_of_disj_zero (x y H : IProp) (hc : Cons H) (h0 : PrI (ior x y) H = 0) :
    PrI x H = 0 := by
  have e := th_24_i x y H hc
  have h1 := conj_le_right x y H hc
  have h2 := ax_range_lo_i x H
  linarith

/-- (27.1) の一歩: x/H = 0 かつ y/H = 0 ならば (x + y)/H = 0。 -/
theorem disj_zero (x y H : IProp) (hc : Cons H) (hx : PrI x H = 0) (hy : PrI y H = 0) :
    PrI (ior x y) H = 0 := by
  have e := th_24_i x y H hc
  have h1 := conj_le_left x y H
  have h2 := ax_range_lo_i (iand x y) H
  linarith

/-- (24.2) の形: aH/h + āH/h = H/h。 -/
theorem pr_split (a H h : IProp) (hc : Cons h) :
    PrI (iand a H) h + PrI (iand (inot a) H) h = PrI H h := by
  have e := def_IX_i H a h
  rw [pr_comm H (inot a) h hc, pr_comm H a h hc] at e
  linarith

/-! ## 新しい補助定理: h̄/h = 0、h/h = 1 (但し書きの公理から)

矛盾する連言 ¬⊤ は整合でない (公理 (iii) で ⊤/¬⊤ = 1 ゆえ ¬⊤/¬⊤ = 0 だが、Cons (¬⊤ ∧ ¬⊤)
なら cons_of_pos_src で ¬⊤/¬⊤ ≠ 0)。h̄/h ≠ 0 なら cons_of_pos で Cons (h̄ ∧ h)、h̄ ∧ h は
¬⊤ と論証的同値 (cons_iff_taut) だから矛盾。 -/

/-- 矛盾式 ¬⊤ は整合でない。 -/
theorem not_cons_falsum : ¬ Cons (inot itrue) := by
  intro hc
  have h1 : PrI itrue (inot itrue) = 1 := itrue_certain _ hc
  have h2 : PrI (inot itrue) (inot itrue) = 0 := by
    have := th_13_1_i itrue (inot itrue) hc; linarith
  have hcc : Cons (iand (inot itrue) (inot itrue)) :=
    (cons_iff_taut (Form.conj (Form.neg Form.tru) (Form.neg Form.tru)) (Form.neg Form.tru)
      (fun _ => itrue) (by intro v; simp [evalB])).mpr hc
  exact cons_of_pos_src _ _ hcc h2

/-- (13.1) の印刷どおりの前提での形: h̄/h = 0 (h が整合なら)。 -/
theorem not_self_zero (h : IProp) (hc : Cons h) : PrI (inot h) h = 0 := by
  by_contra hne
  have hcc : Cons (iand (inot h) h) := cons_of_pos (inot h) h hne hc
  have e := cons_iff_taut (Form.conj (Form.neg (Form.var 0)) (Form.var 0)) (Form.neg Form.tru)
    (fun _ => h) (by intro v; cases h0 : v 0 <;> simp [evalB, h0])
  exact not_cons_falsum (e.mp hcc)

/-- (13) の印刷どおりの前提での形: h/h = 1 (h が整合なら)。 -/
theorem self_cert_src (h : IProp) (hc : Cons h) : PrI h h = 1 := by
  have := th_13_1_i h h hc; have := not_self_zero h hc; linarith

/-! ## 選言・連言のリスト ((24.5)–(25) の p₁ + p₂ + … + pₙ と abc …) -/

/-- n 個の命題の連言 abc … (右結合)。空リストは ⊤。 -/
noncomputable def conjL : List IProp → IProp
  | [] => itrue
  | [a] => a
  | a :: b :: l => iand a (conjL (b :: l))

/-- n 個の命題の選言 p₁ + p₂ + … + pₙ (右結合)。空リストは ⊤ の否定。 -/
noncomputable def disjL : List IProp → IProp
  | [] => inot itrue
  | [a] => a
  | a :: b :: l => ior a (disjL (b :: l))

/-- (24.7) の「exclusive and exhaustive alternatives」(folio 145):
p_sp_t/h = 0 (全ての対) かつ (p₁ + p₂ + … + pₙ)/h = 1。 -/
def ExclExh (ps : List IProp) (h : IProp) : Prop :=
  ps.Pairwise (fun p q => PrI (iand p q) h = 0) ∧ PrI (disjL ps) h = 1

theorem falsum_zero (h : IProp) (hc : Cons h) : PrI (inot itrue) h = 0 := by
  have := pr_not itrue h hc; rw [itrue_certain h hc] at this; linarith

/-- p ∧ (q₁ + … + qₙ) の確率は、各 pqᵣ/h = 0 なら 0。 -/
theorem conj_disjL_zero (p h : IProp) (hc : Cons h) :
    ∀ l : List IProp, (∀ q ∈ l, PrI (iand p q) h = 0) → PrI (iand p (disjL l)) h = 0
  | [], _ => by
      have h1 := conj_le_right p (inot itrue) h hc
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

/-- (24.6) のリスト形: p_sp_t/h = 0 (全ての対) ならば (p₁ + … + pₙ)/h = Σ pᵣ/h。 -/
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

theorem list_sum_mul_right {α : Type} (f : α → ℝ) (c : ℝ) :
    ∀ l : List α, (l.map (fun x => f x * c)).sum = (l.map f).sum * c
  | [] => by simp
  | x :: l => by simp [list_sum_mul_right f c l, add_mul]

theorem list_sum_neg {α : Type} (f : α → ℝ) :
    ∀ l : List α, (l.map (fun x => -(f x))).sum = -(l.map f).sum
  | [] => by simp
  | x :: l => by simp [list_sum_neg f l]; ring

theorem list_sum_zero {α : Type} (f : α → ℝ) :
    ∀ l : List α, (∀ x ∈ l, f x = 0) → (l.map f).sum = 0
  | [], _ => by simp
  | x :: l, hl => by
      simp [hl x (by simp), list_sum_zero f l (fun y hy => hl y (List.mem_cons_of_mem _ hy))]

/-- 排反・網羅の性質は整合な ah に移る ((8)(9))。 -/
theorem exclExh_premiss (ps : List IProp) (a h : IProp) (hc : Cons h)
    (hca : Cons (iand a h)) (hE : ExclExh ps h) : ExclExh ps (iand a h) :=
  ⟨hE.1.imp (fun hpq => th_8_i _ a h hpq hca), th_9_i _ a h hE.2 hc hca⟩

/-- (24.7) のリスト形: Σ pᵣ/h = 1。 -/
theorem exclExh_sum (ps : List IProp) (h : IProp) (hc : Cons h) (hE : ExclExh ps h) :
    (ps.map (fun p => PrI p h)).sum = 1 := by
  rw [← disjL_sum h hc ps hE.1, hE.2]

/-- **(25)** のリスト形 (folio 145): a/h = Σ pᵣa/h。ah が矛盾する場合も含む。 -/
theorem th_25_i (ps : List IProp) (a h : IProp) (hc : Cons h) (hE : ExclExh ps h) :
    PrI a h = (ps.map (fun p => PrI (iand p a) h)).sum := by
  by_cases ha : PrI a h = 0
  · rw [ha, list_sum_zero _ ps]
    intro p _
    have h1 := conj_le_right p a h hc
    have h2 := ax_range_lo_i (iand p a) h
    linarith
  · have hca := cons_of_pos a h ha hc
    have hs := exclExh_sum ps (iand a h) hca (exclExh_premiss ps a h hc hca hE)
    have e : (ps.map (fun p => PrI (iand p a) h))
        = ps.map (fun p => PrI p (iand a h) * PrI a h) := by
      apply List.map_congr_left; intro p _; exact def_X_left_i p a h
    rw [e, list_sum_mul_right, hs, one_mul]

/-! ## 命題のリストの恒真式 (公理 (iii) の深い埋め込みをリストに延ばす)

(24.5) の分配 p(q₁ + … + qₙ) ≡ pq₁ + … + pqₙ と、部分リストの連言 p(abc …) ≡ (pa)(pb)(pc) …
を、Form のリストの連言・選言 formConj・formDisj の恒真式として示し、subst_taut で
IProp のリストに移す。環境は 0 ↦ p、i + 1 ↦ リストの i 番目。 -/

/-- Form のリストの連言 (conjL と同じ形)。 -/
def formConj : List Form → Form
  | [] => .tru
  | [f] => f
  | f :: g :: l => .conj f (formConj (g :: l))

/-- Form のリストの選言 (disjL と同じ形)。 -/
def formDisj : List Form → Form
  | [] => .fls
  | [f] => f
  | f :: g :: l => .disj f (formDisj (g :: l))

theorem interp_formConj (env : ℕ → IProp) :
    ∀ fs : List Form, interp env (formConj fs) = conjL (fs.map (interp env))
  | [] => rfl
  | [_] => rfl
  | f :: g :: l => by
      rw [show formConj (f :: g :: l) = Form.conj f (formConj (g :: l)) from rfl,
        show interp env (Form.conj f (formConj (g :: l)))
          = iand (interp env f) (interp env (formConj (g :: l))) from rfl,
        interp_formConj env (g :: l)]
      rfl

theorem interp_formDisj (env : ℕ → IProp) :
    ∀ fs : List Form, interp env (formDisj fs) = disjL (fs.map (interp env))
  | [] => rfl
  | [_] => rfl
  | f :: g :: l => by
      rw [show formDisj (f :: g :: l) = Form.disj f (formDisj (g :: l)) from rfl,
        show interp env (Form.disj f (formDisj (g :: l)))
          = ior (interp env f) (interp env (formDisj (g :: l))) from rfl,
        interp_formDisj env (g :: l)]
      rfl

theorem evalB_formConj (v : ℕ → Bool) :
    ∀ fs : List Form, evalB v (formConj fs) = fs.all (evalB v)
  | [] => rfl
  | [f] => by simp [formConj]
  | f :: g :: l => by
      rw [show formConj (f :: g :: l) = Form.conj f (formConj (g :: l)) from rfl]
      simp only [evalB, evalB_formConj v (g :: l), List.all_cons]

theorem evalB_formDisj (v : ℕ → Bool) :
    ∀ fs : List Form, evalB v (formDisj fs) = fs.any (evalB v)
  | [] => rfl
  | [f] => by simp [formDisj]
  | f :: g :: l => by
      rw [show formDisj (f :: g :: l) = Form.disj f (formDisj (g :: l)) from rfl]
      simp only [evalB, evalB_formDisj v (g :: l), List.any_cons]

/-- 分配 p(q₁ + … + qₙ) ≡ pq₁ + … + pqₙ の恒真式 (変数 0 が p)。 -/
theorem taut_conj_disj (fs : List Form) :
    Taut (Form.iffF (Form.conj (Form.var 0) (formDisj fs))
      (formDisj (fs.map (Form.conj (Form.var 0))))) := by
  intro v
  have key : ∀ gs : List Form,
      (v 0 && gs.any (evalB v)) = gs.any (fun f => v 0 && evalB v f) := by
    intro gs
    induction gs with
    | nil => simp
    | cons g gs ih =>
        simp only [List.any_cons]
        cases v 0 <;> simp_all
  simp only [evalB, evalB_formDisj, List.any_map, Function.comp_def, beq_iff_eq]
  exact key fs

/-- 部分リストの連言 (pq₁)(pq₂) … ≡ p(q₁q₂ …) の恒真式 (リストが空でないとき)。 -/
theorem taut_conj_conjL :
    ∀ fs : List Form, fs ≠ [] →
      Taut (Form.iffF (formConj (fs.map (Form.conj (Form.var 0))))
        (Form.conj (Form.var 0) (formConj fs)))
  | [], hne => absurd rfl hne
  | [f], _ => by
      intro v
      simp [formConj, evalB]
  | f :: g :: l, _ => by
      intro v
      have ih := taut_conj_conjL (g :: l) (by simp) v
      simp only [evalB, beq_iff_eq] at ih
      rw [show formConj (List.map (Form.conj (Form.var 0)) (f :: g :: l))
          = Form.conj (Form.conj (Form.var 0) f)
              (formConj (List.map (Form.conj (Form.var 0)) (g :: l))) from rfl,
        show formConj (f :: g :: l) = Form.conj f (formConj (g :: l)) from rfl]
      simp only [evalB, beq_iff_eq]
      rw [ih]
      cases v 0 <;> simp

/-- 変数 1, …, n の列 (変数 0 は別の命題のために空けておく)。 -/
def vars1 (n : ℕ) : List Form := (List.range n).map (fun i => Form.var (i + 1))

/-- 0 ↦ p、i + 1 ↦ l の i 番目 (範囲外は ⊤)。 -/
noncomputable def env1 (p : IProp) (l : List IProp) : ℕ → IProp
  | 0 => p
  | i + 1 => l.getD i itrue

theorem map_getD_range :
    ∀ l : List IProp, (List.range l.length).map (fun i => l.getD i itrue) = l
  | [] => rfl
  | a :: l => by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      have e : ((fun i => (a :: l).getD i itrue) ∘ Nat.succ) = fun i => l.getD i itrue := by
        funext i; simp
      rw [e, map_getD_range l]
      rfl

theorem vars1_interp (p : IProp) (l : List IProp) :
    (vars1 l.length).map (interp (env1 p l)) = l := by
  unfold vars1
  rw [List.map_map]
  exact map_getD_range l

theorem vars1_ne_nil (n : ℕ) : vars1 (n + 1) ≠ [] := by simp [vars1]

/-- 分配 (24.5) の一歩: p(q₁ + … + qₙ)/h = (pq₁ + … + pqₙ)/h。 -/
theorem conj_disjL_distrib (p h : IProp) (hc : Cons h) (l : List IProp) :
    PrI (iand p (disjL l)) h = PrI (disjL (l.map (iand p))) h := by
  have e := subst_taut _ _ (env1 p l) h hc (taut_conj_disj (vars1 l.length))
  have e1 : interp (env1 p l) (Form.conj (Form.var 0) (formDisj (vars1 l.length)))
      = iand p (disjL l) := by
    rw [show interp (env1 p l) (Form.conj (Form.var 0) (formDisj (vars1 l.length)))
        = iand (env1 p l 0) (interp (env1 p l) (formDisj (vars1 l.length))) from rfl,
      interp_formDisj, vars1_interp]
    rfl
  have e2 : interp (env1 p l) (formDisj ((vars1 l.length).map (Form.conj (Form.var 0))))
      = disjL (l.map (iand p)) := by
    rw [interp_formDisj, List.map_map]
    have e3 : (interp (env1 p l) ∘ Form.conj (Form.var 0)) = (iand p ∘ interp (env1 p l)) := by
      funext f; rfl
    rw [e3, ← List.map_map, vars1_interp]
  rw [e1, e2] at e
  exact e

/-- 部分リストの連言: (pq₁)(pq₂) … /h = p(q₁q₂ …)/h (q₁ … が 1 個以上)。 -/
theorem conjL_map_conj (p h : IProp) (hc : Cons h) (q : IProp) (S : List IProp) :
    PrI (conjL ((q :: S).map (iand p))) h = PrI (iand p (conjL (q :: S))) h := by
  have e := subst_taut _ _ (env1 p (q :: S)) h hc
    (taut_conj_conjL (vars1 (q :: S).length) (by rw [List.length_cons]; exact vars1_ne_nil _))
  have e1 : interp (env1 p (q :: S)) (formConj ((vars1 (q :: S).length).map (Form.conj (Form.var 0))))
      = conjL ((q :: S).map (iand p)) := by
    rw [interp_formConj, List.map_map]
    have e3 : (interp (env1 p (q :: S)) ∘ Form.conj (Form.var 0))
        = (iand p ∘ interp (env1 p (q :: S))) := by
      funext f; rfl
    rw [e3, ← List.map_map, vars1_interp]
  have e2 : interp (env1 p (q :: S)) (Form.conj (Form.var 0) (formConj (vars1 (q :: S).length)))
      = iand p (conjL (q :: S)) := by
    rw [show interp (env1 p (q :: S)) (Form.conj (Form.var 0) (formConj (vars1 (q :: S).length)))
        = iand (env1 p (q :: S) 0) (interp (env1 p (q :: S)) (formConj (vars1 (q :: S).length)))
        from rfl, interp_formConj, vars1_interp]
    rfl
  rw [e1, e2] at e
  exact e

/-! ## (24.5) 包除の和 (folio 145) -/

/-- 空でない部分リスト (p₁ … pₙ のうちの 1 個以上の組) の一覧。 -/
def subsNE : List IProp → List (List IProp)
  | [] => []
  | p :: l => subsNE l ++ ([p] :: (subsNE l).map (fun S => p :: S))

theorem ne_nil_of_mem_subsNE :
    ∀ (l : List IProp) (S : List IProp), S ∈ subsNE l → S ≠ []
  | [], S, hS => by simp [subsNE] at hS
  | p :: l, S, hS => by
      simp only [subsNE, List.mem_append, List.mem_cons, List.mem_map] at hS
      rcases hS with h1 | h1 | ⟨T, _, rfl⟩
      · exact ne_nil_of_mem_subsNE l S h1
      · subst h1; simp
      · simp

theorem subsNE_map (f : IProp → IProp) :
    ∀ l : List IProp, subsNE (l.map f) = (subsNE l).map (List.map f)
  | [] => rfl
  | p :: l => by
      simp only [List.map_cons, subsNE, subsNE_map f l, List.map_append, List.map_map]
      rfl

/-- 包除の和 Σpᵣ/h − Σp_sp_t/h + Σp_rp_sp_t/h … + (−1)^{n−1}p₁p₂ … pₙ/h
(空でない部分リスト S ごとに (−1)^{|S|−1} (S の連言)/h を足したもの)。 -/
noncomputable def ieSum (l : List IProp) (h : IProp) : ℝ :=
  ((subsNE l).map (fun S => (-1 : ℝ) ^ (S.length - 1) * PrI (conjL S) h)).sum

/-- 包除の和の再帰: p を加えると、p/h が加わり、p を含む組の分が (符号を変えて) 加わる。 -/
theorem ieSum_cons (p h : IProp) (hc : Cons h) (l : List IProp) :
    ieSum (p :: l) h = ieSum l h + PrI p h - ieSum (l.map (iand p)) h := by
  unfold ieSum
  rw [subsNE_map, show subsNE (p :: l) = subsNE l ++ ([p] :: (subsNE l).map (fun S => p :: S))
    from rfl, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map,
    List.map_map]
  have e : ((subsNE l).map ((fun S => (-1 : ℝ) ^ (S.length - 1) * PrI (conjL S) h)
        ∘ (fun S => p :: S)))
      = (subsNE l).map (fun S => -(((fun S => (-1 : ℝ) ^ (S.length - 1) * PrI (conjL S) h)
        ∘ List.map (iand p)) S)) := by
    apply List.map_congr_left
    intro S hS
    obtain ⟨q, S', rfl⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_subsNE l S hS)
    simp only [Function.comp_def]
    rw [conjL_map_conj p h hc q S', show conjL (p :: q :: S') = iand p (conjL (q :: S')) from rfl]
    simp only [List.length_map, List.length_cons, Nat.add_sub_cancel, pow_succ]
    ring
  rw [e, list_sum_neg]
  simp only [conjL, List.length_singleton, Nat.sub_self, pow_zero, one_mul]
  ring

theorem ie_aux (h : IProp) (hc : Cons h) :
    ∀ (n : ℕ) (l : List IProp), l.length = n → PrI (disjL l) h = ieSum l h
  | 0, [], _ => by simp [disjL, ieSum, subsNE, falsum_zero h hc]
  | 0, _ :: _, hl => by simp at hl
  | _ + 1, [], hl => by simp at hl
  | _ + 1, [p], _ => by simp [disjL, ieSum, subsNE, conjL]
  | n + 1, p :: q :: l, hl => by
      have hlen : (q :: l).length = n := by simpa using hl
      have ih := ie_aux h hc n ((q :: l).map (iand p)) (by simpa using hlen)
      have ih' := ie_aux h hc n (q :: l) hlen
      rw [show disjL (p :: q :: l) = ior p (disjL (q :: l)) from rfl, th_24_i p _ h hc,
        conj_disjL_distrib p h hc (q :: l), ih, ih', ieSum_cons p h hc (q :: l)]
      ring

/-! ## §2 (24.1)–(24.7)、(25)、(25.1) (folio 144–145) -/

/-- ch14-009, ch14-010 (folio 144): **(24.1)** If ab/h = 0, (a + b)/h = a/h + b/h。 -/
theorem th_14_r010 (a b h : IProp) (hc : Cons h) (hexcl : PrI (iand a b) h = 0) :
    PrI (ior a b) h = PrI a h + PrI b h := by
  have := th_24_i a b h hc; linarith

/-- ch14-011 (folio 144): **(24.2)** ab/h + āb/h = b/h。 -/
theorem th_14_r011 (a b h : IProp) (hc : Cons h) :
    PrI (iand a b) h + PrI (iand (inot a) b) h = PrI b h :=
  pr_split a b h hc

/-- ch14-014 (folio 144): **(24.3)** (a + b)/h = a/h + bā/h (連言 bā は印刷の順)。 -/
theorem th_14_r014 (a b h : IProp) (hc : Cons h) :
    PrI (ior a b) h = PrI a h + PrI (iand b (inot a)) h := by
  have e1 := th_24_i a b h hc
  have e2 := def_IX_i b a h
  have e3 := pr_comm b a h hc
  linarith

/-- ch14-016 (folio 145): **(24.4)** 第 2 行 = a/h + b/h + c/h − ab/h − bc/h − ca/h + abc/h
(連鎖の頭 (a + b + c)/h との等式; 連言 ca は印刷の順、abc は a ∧ (b ∧ c))。 -/
theorem th_14_r016 (a b c h : IProp) (hc : Cons h) :
    PrI (ior (ior a b) c) h
      = PrI a h + PrI b h + PrI c h - PrI (iand a b) h - PrI (iand b c) h - PrI (iand c a) h
        + PrI (iand a (iand b c)) h := by
  have e0 := th_24_i (ior a b) c h hc
  have e1 := th_24_i a b h hc
  have e2 : PrI (iand (ior a b) c) h = PrI (ior (iand a c) (iand b c)) h :=
    subst_taut (Form.conj (Form.disj (Form.var 0) (Form.var 1)) (Form.var 2))
      (Form.disj (Form.conj (Form.var 0) (Form.var 2)) (Form.conj (Form.var 1) (Form.var 2)))
      (env3 a b c) h hc (by taut3)
  have e3 := th_24_i (iand a c) (iand b c) h hc
  have e4 : PrI (iand (iand a c) (iand b c)) h = PrI (iand a (iand b c)) h :=
    subst_taut (Form.conj (Form.conj (Form.var 0) (Form.var 2)) (Form.conj (Form.var 1) (Form.var 2)))
      (Form.conj (Form.var 0) (Form.conj (Form.var 1) (Form.var 2)))
      (env3 a b c) h hc (by taut3)
  have e5 := pr_comm a c h hc
  linarith

/-- ch14-017 (folio 145): **(24.5)** (p₁ + p₂ + … + pₙ)/h = Σpᵣ/h − Σp_sp_t/h + Σp_rp_sp_t/h …
+ (−1)^{n−1}p₁p₂ … pₙ/h (右辺は空でない部分リストごとの符号付きの和 ieSum)。 -/
theorem th_14_r017 (ps : List IProp) (h : IProp) (hc : Cons h) :
    PrI (disjL ps) h = ieSum ps h :=
  ie_aux h hc ps.length ps rfl

/-- ch14-018, ch14-019 (folio 145): **(24.6)** If p_sp_t/h = 0 for all pairs,
(p₁ + p₂ + … + pₙ)/h = Σ₁ⁿ pᵣ/h。 -/
theorem th_14_r019 (ps : List IProp) (h : IProp) (hc : Cons h)
    (hexcl : ps.Pairwise (fun p q => PrI (iand p q) h = 0)) :
    PrI (disjL ps) h = (ps.map (fun p => PrI p h)).sum :=
  disjL_sum h hc ps hexcl

/-- ch14-020, ch14-021, ch14-022 (folio 145): **(24.7)** If p_sp_t/h = 0, etc., and
(p₁ + p₂ + … + pₙ)/h = 1, then Σ₁ⁿ pᵣ/h = 1。 -/
theorem th_14_r022 (ps : List IProp) (h : IProp) (hc : Cons h)
    (hexcl : ps.Pairwise (fun p q => PrI (iand p q) h = 0)) (hexh : PrI (disjL ps) h = 1) :
    (ps.map (fun p => PrI p h)).sum = 1 :=
  exclExh_sum ps h hc ⟨hexcl, hexh⟩

/-- ch14-023 (folio 145): **(25)** If p₁p₂ … pₙ form, relative to h, a set of exclusive and
exhaustive alternatives, a/h = Σ₁ⁿ pᵣa/h (ah が矛盾する場合も含む)。 -/
theorem th_14_r023 (ps : List IProp) (a h : IProp) (hc : Cons h)
    (hexcl : ps.Pairwise (fun p q => PrI (iand p q) h = 0)) (hexh : PrI (disjL ps) h = 1) :
    PrI a h = (ps.map (fun p => PrI (iand p a) h)).sum :=
  th_25_i ps a h hc ⟨hexcl, hexh⟩

/-- ch14-035 (folio 145): **(25.1)** If pᵣa/h = Xᵣ, the above may be written
pᵣ/ah = Xᵣ / Σ₁ⁿ Xᵣ (名付け pᵣa/h = Xᵣ は前提 hX; ah が整合なとき)。 -/
theorem th_14_r035 (ps : List IProp) (a h : IProp) (X : IProp → ℝ) (hc : Cons h)
    (hca : Cons (iand a h))
    (hexcl : ps.Pairwise (fun p q => PrI (iand p q) h = 0)) (hexh : PrI (disjL ps) h = 1)
    (hX : ∀ p ∈ ps, PrI (iand p a) h = X p) (p : IProp) (hp : p ∈ ps) :
    PrI p (iand a h) = X p / (ps.map X).sum := by
  have hs : (ps.map X).sum = PrI a h := by
    rw [th_25_i ps a h hc ⟨hexcl, hexh⟩]
    apply congrArg; apply List.map_congr_left; intro q hq; exact (hX q hq).symm
  have ha := cons_of_pos_src a h hca
  rw [hs, ← hX p hp, def_X_left_i p a h]
  field_simp

/-! ## §2 (26)–(29) (folio 146) -/

/-- ch14-036 (folio 146): **(26)** a/h = (a + h̄)/h (印刷どおりの前提 h; h̄/h = 0 は
not_self_zero)。 -/
theorem th_14_r036 (a h : IProp) (hc : Cons h) : PrI a h = PrI (ior a (inot h)) h := by
  have e := th_24_i a (inot h) h hc
  have h0 := not_self_zero h hc
  have h1 := conj_le_right a (inot h) h hc
  have h2 := ax_range_lo_i (iand a (inot h)) h
  linarith

/-- h ⊃ a を第 XIII 章 (16.1) の書き換えどおり a + h̄ で書く (phase10b の ch13-129 と同じ)。 -/
noncomputable def iimp (p q : IProp) : IProp := ior q (inot p)

/-- ch14-039 (folio 146): **(26.1)** This may be written a/h = (h ⊃ a)/h。 -/
theorem th_14_r039 (a h : IProp) (hc : Cons h) : PrI a h = PrI (iimp h a) h :=
  th_14_r036 a h hc

/-- ch14-040, ch14-041 (folio 146): **(27)** If (a + b)/h = 0, a/h = 0。 -/
theorem th_14_r041 (a b h : IProp) (hc : Cons h) (h0 : PrI (ior a b) h = 0) : PrI a h = 0 :=
  zero_of_disj_zero a b h hc h0

/-- ch14-044, ch14-045, ch14-046 (folio 146): **(27.1)** If a/h = 0 and b/h = 0,
(a + b)/h = 0。 -/
theorem th_14_r046 (a b h : IProp) (hc : Cons h) (h0a : PrI a h = 0) (h0b : PrI b h = 0) :
    PrI (ior a b) h = 0 :=
  disj_zero a b h hc h0a h0b

/-- ch14-047, ch14-048 (folio 146): **(28)** If a/h = 1, (a + b̄)/h = 1。 -/
theorem th_14_r048 (a b h : IProp) (hc : Cons h) (h1 : PrI a h = 1) :
    PrI (ior a (inot b)) h = 1 := by
  have e := th_24_i a (inot b) h hc
  have h2 := conj_le_right a (inot b) h hc
  have h3 := ax_range_hi_i (ior a (inot b)) h
  linarith

/-- ch14-051, ch14-052 (folio 146): **(28.1)** If a/h = 0, (ā + b)/h = 1。 -/
theorem th_14_r052 (a b h : IProp) (hc : Cons h) (h0 : PrI a h = 0) :
    PrI (ior (inot a) b) h = 1 := by
  have h1 : PrI (inot a) h = 1 := by rw [pr_not a h hc, h0]; ring
  have e := th_24_i (inot a) b h hc
  have h2 := conj_le_right (inot a) b h hc
  have h3 := ax_range_hi_i (ior (inot a) b) h
  linarith

/-- (ā(h₁ + h₂))/h = (āh₁ + āh₂)/h。 -/
theorem conj_disj_distrib (a h₁ h₂ H : IProp) (hc : Cons H) :
    PrI (iand (inot a) (ior h₁ h₂)) H
      = PrI (ior (iand (inot a) h₁) (iand (inot a) h₂)) H :=
  subst_taut (Form.conj (Form.neg (Form.var 0)) (Form.disj (Form.var 1) (Form.var 2)))
    (Form.disj (Form.conj (Form.neg (Form.var 0)) (Form.var 1))
      (Form.conj (Form.neg (Form.var 0)) (Form.var 2)))
    (env3 a h₁ h₂) H hc (by taut3)

/-- ch14-053, ch14-054 (folio 146): **(29)** If a/(h₁ + h₂) = 1, a/h₁ = 1
(前提 h₁ + h₂、h₁ に共通前提 h を足した形; phase10c の th_29_i と同じ)。 -/
theorem th_14_r054 (a h₁ h₂ h : IProp) (hc : Cons h) (hc12 : Cons (iand (ior h₁ h₂) h))
    (hc1 : Cons (iand h₁ h)) (h1 : PrI a (iand (ior h₁ h₂) h) = 1) :
    PrI a (iand h₁ h) = 1 := by
  have e0 : PrI (iand (inot a) (ior h₁ h₂)) h = 0 := by
    rw [def_X_left_i]
    have : PrI (inot a) (iand (ior h₁ h₂) h) = 0 := by
      have := pr_not a _ hc12; linarith
    rw [this, zero_mul]
  rw [conj_disj_distrib a h₁ h₂ h hc] at e0
  have e1 := zero_of_disj_zero _ _ _ hc e0
  rw [def_X_left_i] at e1
  have hne := cons_of_pos_src h₁ h hc1
  have e2 : PrI (inot a) (iand h₁ h) = 0 := by
    rcases mul_eq_zero.mp e1 with e | e
    · exact e
    · exact absurd e hne
  have := pr_not a _ hc1; linarith

/-! ## §3 (30)(31) (folio 146–147) -/

/-- ch14-068, ch14-069 (folio 146): **(30)** If a/h₁h₂ = a/h₁, then a/h₁h̄₂ = a/h₁, if h₁h̄₂
is not inconsistent (前提 h₁h₂・h₁h̄₂ は Def. X の出す順 h₂ ∧ h₁・h̄₂ ∧ h₁)。 -/
theorem th_14_r069 (a h₁ h₂ : IProp) (hc : Cons h₁) (hcn : Cons (iand (inot h₂) h₁))
    (hirr : PrI a (iand h₂ h₁) = PrI a h₁) :
    PrI a (iand (inot h₂) h₁) = PrI a h₁ := by
  have hne := cons_of_pos_src _ _ hcn
  have e0 := def_IX_i a h₂ h₁
  rw [def_X_left_i a h₂ h₁, def_X_left_i a (inot h₂) h₁, hirr, pr_not h₂ h₁ hc] at e0
  rw [pr_not h₂ h₁ hc] at hne
  have e1 : (PrI a (iand (inot h₂) h₁) - PrI a h₁) * (1 - PrI h₂ h₁) = 0 := by linarith
  rcases mul_eq_zero.mp e1 with e | e
  · linarith
  · exact absurd e hne

/-- ch14-076, ch14-077 (folio 147): **(31)** If a₂/a₁h = a₂/h and a₂h is not inconsistent,
a₁/a₂h = a₁/h。 -/
theorem th_14_r077 (a₁ a₂ h : IProp) (hirr : PrI a₂ (iand a₁ h) = PrI a₂ h)
    (hc2 : Cons (iand a₂ h)) : PrI a₁ (iand a₂ h) = PrI a₁ h := by
  have hne := cons_of_pos_src _ _ hc2
  have e := bayes_mul a₁ a₂ h
  rw [hirr] at e
  exact mul_right_cancel₀ hne (by rw [e]; ring)

/-! ## §4 (32) (folio 147) -/

/-- ch14-080, ch14-081 (folio 147): **(32)** If a/hh₁ > a/h, h₁/ah > h₁/h
(前提 hh₁ は Def. X の出す順 h₁ ∧ h)。 -/
theorem th_14_r081 (a h₁ h : IProp) (hc1 : Cons (iand h₁ h))
    (hfav : PrI a (iand h₁ h) > PrI a h) : PrI h₁ (iand a h) > PrI h₁ h := by
  have hpos : 0 < PrI a h := by
    rcases lt_or_eq_of_le (ax_range_lo_i a h) with hp | hz
    · exact hp
    · have := th_8_i a h₁ h hz.symm hc1; linarith
  have e := bayes_mul a h₁ h
  have key : PrI a h * PrI h₁ h < PrI h₁ (iand a h) * PrI a h := by
    rw [← e]; exact mul_lt_mul_of_pos_right hfav (pos_of_cons h₁ h hc1)
  have key' : PrI a h * PrI h₁ h < PrI a h * PrI h₁ (iand a h) := by
    rw [mul_comm (PrI a h) (PrI h₁ (iand a h))]; exact key
  exact lt_of_mul_lt_mul_left key' hpos.le

/-! ## §5 (36)(37) (folio 148) -/

/-- Def. XIII (folio 138): a₁/a₂h = a₁/h かつ a₂/a₁h = a₂/h のとき a₁/h と a₂/h は独立
(ch14-097 の「by XIII.」の再掲元)。 -/
def Independent (a₁ a₂ h : IProp) : Prop :=
  PrI a₁ (iand a₂ h) = PrI a₁ h ∧ PrI a₂ (iand a₁ h) = PrI a₂ h

/-- ch14-098 と同内容 ((36) の結論; 10c/th_14_r098 と同じ): Independent から
a₁a₂/h = a₁/h . a₂/h。ch14-097 (仮定の再掲) が前提 hind として現れる定理。 -/
theorem th_14_r097 (a₁ a₂ h : IProp) (hind : Independent a₁ a₂ h) :
    PrI (iand a₁ a₂) h = PrI a₁ h * PrI a₂ h := by
  rw [def_X_left_i, hind.1]

/-- 連鎖 p₂/p₁h = p₃/p₁p₂h = … = v: 各段の確率が v に等しい (前提は Def. X の積む順
pₖ ∧ (… ∧ h))。 -/
def ChainEq (v : ℝ) : IProp → List IProp → Prop
  | _, [] => True
  | H, p :: l => PrI p H = v ∧ ChainEq v (iand p H) l

theorem chain_pow (v : ℝ) :
    ∀ (H p : IProp) (l : List IProp), ChainEq v H (p :: l) →
      PrI (conjL (p :: l)) H = v ^ (p :: l).length
  | H, p, [], hch => by simp [conjL, hch.1]
  | H, p, q :: l, hch => by
      have ih := chain_pow v (iand p H) q l hch.2
      rw [show conjL (p :: q :: l) = iand p (conjL (q :: l)) from rfl, def_X_right_i, ih, hch.1]
      simp only [List.length_cons, pow_succ]

/-- ch14-099, ch14-100 (folio 148): **(37)** If p₁/h = p₂/p₁h = p₃/p₁p₂h = …,
p₁p₂p₃ … pₙ/h = {p₁/h}ⁿ (連鎖の前件は、p₂ 以降の各段が p₁/h に等しいこと ChainEq)。 -/
theorem th_14_r100 (h p : IProp) (l : List IProp) (hch : ChainEq (PrI p h) (iand p h) l) :
    PrI (conjL (p :: l)) h = PrI p h ^ (p :: l).length :=
  chain_pow (PrI p h) h p l ⟨rfl, hch⟩

/-! ## §6 (38)(38.1) (folio 148–149) -/

set_option linter.unusedVariables false in
/-- ch14-102 (folio 148): **(38)** a₁/bh ÷ a₂/bh = (b/a₁h ÷ b/a₂h) . (a₁/h ÷ a₂/h), provided
bh, a₁h, and a₂h are each consistent (印刷の但し書き 3 つをそのまま前提に; 証明に要るのは
b/h ≠ 0 だけ)。 -/
theorem th_14_r102 (a₁ a₂ b h : IProp) (hcb : Cons (iand b h)) (hc1 : Cons (iand a₁ h))
    (hc2 : Cons (iand a₂ h)) :
    PrI a₁ (iand b h) / PrI a₂ (iand b h)
      = (PrI b (iand a₁ h) / PrI b (iand a₂ h)) * (PrI a₁ h / PrI a₂ h) := by
  have hb := cons_of_pos_src b h hcb
  have e1 : PrI a₁ (iand b h) = PrI b (iand a₁ h) * PrI a₁ h / PrI b h := by
    rw [eq_div_iff hb]; exact bayes_mul a₁ b h
  have e2 : PrI a₂ (iand b h) = PrI b (iand a₂ h) * PrI a₂ h / PrI b h := by
    rw [eq_div_iff hb]; exact bayes_mul a₂ b h
  rw [e1, e2, div_div_div_cancel_right₀ hb, div_mul_div_comm]

/-- ch14-106 … ch14-112 (folio 148–149): **(38.1)** If a₁/h = p₁, a₂/h = p₂, b/a₁h = q₁,
b/a₂h = q₂, and a₁/bh + a₂/bh = 1, then a₁/bh = p₁q₁ / (p₁q₁ + p₂q₂) and
a₂/bh = p₂q₂ / (p₁q₁ + p₂q₂) (bh が整合なとき: (38) の但し書き)。 -/
theorem th_14_r112 (a₁ a₂ b h : IProp) (p₁ p₂ q₁ q₂ : ℝ)
    (hp₁ : PrI a₁ h = p₁) (hp₂ : PrI a₂ h = p₂)
    (hq₁ : PrI b (iand a₁ h) = q₁) (hq₂ : PrI b (iand a₂ h) = q₂)
    (hsum : PrI a₁ (iand b h) + PrI a₂ (iand b h) = 1) (hcb : Cons (iand b h)) :
    PrI a₁ (iand b h) = p₁ * q₁ / (p₁ * q₁ + p₂ * q₂) ∧
      PrI a₂ (iand b h) = p₂ * q₂ / (p₁ * q₁ + p₂ * q₂) := by
  have hb := cons_of_pos_src b h hcb
  have k₁ : PrI a₁ (iand b h) * PrI b h = p₁ * q₁ := by
    rw [bayes_mul, hq₁, hp₁]; ring
  have k₂ : PrI a₂ (iand b h) * PrI b h = p₂ * q₂ := by
    rw [bayes_mul, hq₂, hp₂]; ring
  have hB : PrI b h = p₁ * q₁ + p₂ * q₂ := by
    linear_combination k₁ + k₂ - PrI b h * hsum
  rw [← hB]
  constructor
  · rw [eq_div_iff hb]; exact k₁
  · rw [eq_div_iff hb]; exact k₂

/-! ## §7 (39)(40)(40.1) (folio 150) -/

/-- ch14-121 (folio 150): **(39)** 連鎖の 2 行目 = u / (u + v), where u is the à priori
probability of the conclusion a and both hypotheses h₁ and h₂ jointly, and v is the à priori
probability of the contradictory of the conclusion and both hypotheses h₁ and h₂ jointly
(u, v の名付けは前提 hu・hv; 連鎖の頭 a/h₁h₂h との等式)。 -/
theorem th_14_r121 (a h₁ h₂ h : IProp) (u v : ℝ)
    (hu : u = PrI (iand a (iand h₁ h₂)) h) (hv : v = PrI (iand (inot a) (iand h₁ h₂)) h)
    (hc : Cons h) (hc12 : Cons (iand (iand h₁ h₂) h)) :
    PrI a (iand (iand h₁ h₂) h) = u / (u + v) := by
  have hne := cons_of_pos_src _ _ hc12
  have hs := pr_split a (iand h₁ h₂) h hc
  rw [hu, hv, hs, eq_div_iff hne]
  exact (def_X_left_i a (iand h₁ h₂) h).symm

/-- ch14-123 (folio 150): **(40)** 第 2 行 = h₂/ah₁ . p ÷ (h₂/ah₁ . p + h₂/āh₁ . (1 − p)),
where p = a/h₁ (連鎖の頭 a/h₁h₂ との等式; 前提 h₁h₂ は Def. X の出す順 h₂ ∧ h₁; p の名付けは
前提 hp)。 -/
theorem th_14_r123 (a h₁ h₂ : IProp) (p : ℝ) (hp : p = PrI a h₁) (hc1 : Cons h₁)
    (hc21 : Cons (iand h₂ h₁)) :
    PrI a (iand h₂ h₁) = PrI h₂ (iand a h₁) * p
      / (PrI h₂ (iand a h₁) * p + PrI h₂ (iand (inot a) h₁) * (1 - p)) := by
  have hne := cons_of_pos_src _ _ hc21
  have hs := pr_split a h₂ h₁ hc1
  rw [def_X_right_i a h₂ h₁, def_X_right_i (inot a) h₂ h₁, pr_not a h₁ hc1] at hs
  rw [hp, hs, eq_div_iff hne]
  exact bayes_mul a h₂ h₁

/-- ch14-126, ch14-127 (folio 150): **(40.1)** If p = ½,
a/h₁h₂ = h₂/ah₁ ÷ (h₂/ah₁ + h₂/āh₁) (p の名付けは前提 hpdef; 前提 h₁h₂ は h₂ ∧ h₁)。 -/
theorem th_14_r127 (a h₁ h₂ : IProp) (p : ℝ) (hpdef : p = PrI a h₁) (hp : p = 1 / 2)
    (hc1 : Cons h₁) (hc21 : Cons (iand h₂ h₁)) :
    PrI a (iand h₂ h₁) = PrI h₂ (iand a h₁) / (PrI h₂ (iand a h₁) + PrI h₂ (iand (inot a) h₁)) := by
  rw [th_14_r123 a h₁ h₂ p hpdef hc1 hc21, hp]
  rw [show PrI h₂ (iand a h₁) * (1 / 2) + PrI h₂ (iand (inot a) h₁) * (1 - 1 / 2)
      = (PrI h₂ (iand a h₁) + PrI h₂ (iand (inot a) h₁)) * (1 / 2) by ring,
    mul_div_mul_right _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]

/-! ## §8 影響係数 (41)–(45) (folio 150–151) -/

/-- 影響係数 {aʰb} (Def. XV、folio 150): ab/h ÷ (a/h . b/h)。 -/
noncomputable def coef2 (a b h : IProp) : ℝ := PrI (iand a b) h / (PrI a h * PrI b h)

/-- {aʰbʰc} (3 項の影響係数): abc/h ÷ (a/h . b/h . c/h) (abc は (ab)c)。 -/
noncomputable def coef3 (a b c h : IProp) : ℝ :=
  PrI (iand (iand a b) c) h / (PrI a h * PrI b h * PrI c h)

/-- 4 項の影響係数 {aʰbʰcʰd}。 -/
noncomputable def coef4 (a b c d h : IProp) : ℝ :=
  PrI (iand (iand (iand a b) c) d) h / (PrI a h * PrI b h * PrI c h * PrI d h)

/-- 5 項の影響係数 {aʰbʰcʰdʰe}。 -/
noncomputable def coef5 (a b c d e h : IProp) : ℝ :=
  PrI (iand (iand (iand (iand a b) c) d) e) h
    / (PrI a h * PrI b h * PrI c h * PrI d h * PrI e h)

/-- ch14-129 (folio 150): **Def. XV** a/bh = {aʰb}a/h (bh が整合なとき; coef2 は同値な別形
ab/h ÷ (a/h . b/h) で定義してある)。 -/
theorem th_14_r129 (a b h : IProp) (hcb : Cons (iand b h)) :
    PrI a (iand b h) = coef2 a b h * PrI a h := by
  have hb := cons_of_pos_src b h hcb
  unfold coef2
  by_cases ha : PrI a h = 0
  · rw [th_8_i a b h ha hcb, ha, mul_zero]
  · rw [def_X_left_i a b h]
    field_simp

/-- ch14-132 (folio 150): **Def. XVI** (5 文字形) {aʰb} · {abʰcdʰe} = {aʰbʰcdʰe}
(積の順序は印刷どおり; 係数は比で定義した coef2・coef3・coef4)。 -/
theorem th_14_r132 (a b c d e h : IProp) :
    coef2 a b h * coef3 (iand a b) (iand c d) e h = coef4 a b (iand c d) e h := by
  unfold coef2 coef3 coef4
  by_cases hab : PrI (iand a b) h = 0
  · have hJ : PrI (iand (iand (iand a b) (iand c d)) e) h = 0 :=
      le_antisymm (le_trans (conj_le_left _ _ _) (le_trans (conj_le_left _ _ _) hab.le))
        (ax_range_lo_i _ _)
    rw [hab, hJ]; simp
  · rw [div_mul_div_comm,
      show PrI a h * PrI b h * (PrI (iand a b) h * PrI (iand c d) h * PrI e h)
        = PrI (iand a b) h * (PrI a h * PrI b h * PrI (iand c d) h * PrI e h) by ring,
      mul_div_mul_left _ _ hab]

/-- ch14-133 (folio 150): **(41)** ab/h = {aʰb} . a/h . b/h (a/h . b/h = 0 の場合も含む)。 -/
theorem th_14_r133 (a b h : IProp) (hc : Cons h) :
    PrI (iand a b) h = coef2 a b h * PrI a h * PrI b h := by
  unfold coef2
  by_cases hz : PrI a h * PrI b h = 0
  · have h1 := conj_le_left a b h
    have h2 := conj_le_right a b h hc
    have h3 := ax_range_lo_i (iand a b) h
    rcases mul_eq_zero.mp hz with e | e
    · have : PrI (iand a b) h = 0 := by linarith
      rw [this, e]; simp
    · have : PrI (iand a b) h = 0 := by linarith
      rw [this, e]; simp
  · rw [mul_assoc, div_mul_cancel₀ _ hz]

/-- ch14-137 (folio 151): **(41·1)** abc/h = {aʰbʰc} . a/h . b/h . c/h (abc は (ab)c)。 -/
theorem th_14_r137 (a b c h : IProp) (hc : Cons h) :
    PrI (iand (iand a b) c) h = coef3 a b c h * PrI a h * PrI b h * PrI c h := by
  unfold coef3
  by_cases hz : PrI a h * PrI b h * PrI c h = 0
  · have h1 := conj_le_left (iand a b) c h
    have h2 := conj_le_right (iand a b) c h hc
    have h3 := conj_le_left a b h
    have h4 := conj_le_right a b h hc
    have h5 := ax_range_lo_i (iand (iand a b) c) h
    have : PrI (iand (iand a b) c) h = 0 := by
      rcases mul_eq_zero.mp hz with e | e
      · rcases mul_eq_zero.mp e with e | e <;> linarith
      · linarith
    rw [this]; simp
  · rw [mul_assoc, mul_assoc, ← mul_assoc (PrI a h), div_mul_cancel₀ _ hz]

/-! ### リスト上の積と n 項の係数 ((41.2)(46)–(48)) -/

/-- Π: リスト上の積。 -/
noncomputable def prodL (f : IProp → ℝ) (l : List IProp) : ℝ := (l.map f).prod

/-- {a^{H}b^{H}c^{H} …}: 全ての項を区切った影響係数 abc …/H ÷ (a/H . b/H . c/H …)。 -/
noncomputable def coefL (ds : List IProp) (H : IProp) : ℝ :=
  PrI (conjL ds) H / prodL (fun d => PrI d H) ds

theorem prodL_cons (f : IProp → ℝ) (d : IProp) (l : List IProp) :
    prodL f (d :: l) = f d * prodL f l := by simp [prodL]

theorem prodL_mul (f g : IProp → ℝ) :
    ∀ l : List IProp, prodL (fun d => f d * g d) l = prodL f l * prodL g l
  | [] => by simp [prodL]
  | d :: l => by rw [prodL_cons, prodL_cons, prodL_cons, prodL_mul f g l]; ring

theorem prodL_div (f g : IProp → ℝ) :
    ∀ l : List IProp, prodL (fun d => f d / g d) l = prodL f l / prodL g l
  | [] => by simp [prodL]
  | d :: l => by rw [prodL_cons, prodL_cons, prodL_cons, prodL_div f g l, div_mul_div_comm]

theorem prodL_const (c : ℝ) : ∀ l : List IProp, prodL (fun _ => c) l = c ^ l.length
  | [] => by simp [prodL]
  | d :: l => by rw [prodL_cons, prodL_const c l]; simp [pow_succ]; ring

theorem prodL_congr (f g : IProp → ℝ) :
    ∀ l : List IProp, (∀ d ∈ l, f d = g d) → prodL f l = prodL g l
  | [], _ => rfl
  | d :: l, h => by
      rw [prodL_cons, prodL_cons, h d (by simp),
        prodL_congr f g l (fun e he => h e (List.mem_cons_of_mem _ he))]

theorem prodL_ne_zero (f : IProp → ℝ) :
    ∀ l : List IProp, (∀ d ∈ l, f d ≠ 0) → prodL f l ≠ 0
  | [], _ => by simp [prodL]
  | d :: l, h => by
      rw [prodL_cons]
      exact mul_ne_zero (h d (by simp))
        (prodL_ne_zero f l (fun e he => h e (List.mem_cons_of_mem _ he)))

/-- abc …/H ≤ d/H (d が abc … の一つのとき)。 -/
theorem conjL_le (H : IProp) (hc : Cons H) :
    ∀ l : List IProp, ∀ d ∈ l, PrI (conjL l) H ≤ PrI d H
  | [], d, hd => by simp at hd
  | [e], d, hd => by simp at hd; subst hd; simp [conjL]
  | e :: f :: l, d, hd => by
      simp only [conjL]
      rcases List.mem_cons.mp hd with h1 | h1
      · subst h1; exact conj_le_left _ _ _
      · exact le_trans (conj_le_right _ _ _ hc) (conjL_le H hc (f :: l) d h1)

/-- **(41.2)** のリスト形: abc …/H = {a^{H}b^{H}c^{H} …} . a/H . b/H . c/H …
(積が 0 の場合も含む)。 -/
theorem coefL_joint (ds : List IProp) (H : IProp) (hc : Cons H) :
    PrI (conjL ds) H = coefL ds H * prodL (fun d => PrI d H) ds := by
  unfold coefL
  by_cases hz : prodL (fun d => PrI d H) ds = 0
  · rw [hz, div_zero, zero_mul]
    unfold prodL at hz
    obtain ⟨d, hd, hd0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hz)
    have := conjL_le H hc ds d hd
    have := ax_range_lo_i (conjL ds) H
    linarith
  · rw [div_mul_cancel₀ _ hz]

/-- ch14-140 (folio 151): **(41.2)** And in general abcd … /h = {aʰbʰcʰdʰ …} . a/h . b/h . c/h
. d/h …。 -/
theorem th_14_r140 (ds : List IProp) (h : IProp) (hc : Cons h) :
    PrI (conjL ds) h = coefL ds h * prodL (fun d => PrI d h) ds :=
  coefL_joint ds h hc

/-- ch14-141 (folio 151): **(42)** {aʰb} = {bʰa}。 -/
theorem th_14_r141 (a b h : IProp) (hc : Cons h) : coef2 a b h = coef2 b a h := by
  unfold coef2; rw [pr_comm a b h hc, mul_comm]

/-- ch14-143 (folio 151): **(42.1)** {aʰbʰc} = {aʰcʰb}。 -/
theorem th_14_r143 (a b c h : IProp) (hc : Cons h) : coef3 a b c h = coef3 a c b h := by
  unfold coef3
  have e : PrI (iand (iand a b) c) h = PrI (iand (iand a c) b) h :=
    subst_taut (Form.conj (Form.conj (Form.var 0) (Form.var 1)) (Form.var 2))
      (Form.conj (Form.conj (Form.var 0) (Form.var 2)) (Form.var 1))
      (env3 a b c) h hc (by taut3)
  rw [e]; ring

/-- ch14-145 (folio 151): **(42.2)** e.g. {aʰbcʰ defʰg} = {bcʰaʰgʰ def}
(区切りで分けた項 a, bc, def, g をリストにした coefL)。 -/
theorem th_14_r145 (a b c d e f g h : IProp) (hc : Cons h) :
    coefL [a, iand b c, conjL [d, e, f], g] h = coefL [iand b c, a, g, conjL [d, e, f]] h := by
  unfold coefL
  simp only [conjL]
  have e1 : PrI (iand a (iand (iand b c) (iand (iand d (iand e f)) g))) h
      = PrI (iand (iand b c) (iand a (iand g (iand d (iand e f))))) h :=
    subst_taut
      (Form.conj (Form.var 0) (Form.conj (Form.conj (Form.var 1) (Form.var 2))
        (Form.conj (Form.conj (Form.var 3) (Form.conj (Form.var 4) (Form.var 5))) (Form.var 6))))
      (Form.conj (Form.conj (Form.var 1) (Form.var 2)) (Form.conj (Form.var 0)
        (Form.conj (Form.var 6) (Form.conj (Form.var 3) (Form.conj (Form.var 4) (Form.var 5))))))
      (env7 a b c d e f g) h hc (by taut7)
  rw [e1]
  simp only [prodL, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  ring

/-- ch14-146 (folio 151): **(42.2)** e.g. {aʰbcʰ defʰg} = {aʰcbʰ fed ʰg}。 -/
theorem th_14_r146 (a b c d e f g h : IProp) (hc : Cons h) :
    coefL [a, iand b c, conjL [d, e, f], g] h = coefL [a, iand c b, conjL [f, e, d], g] h := by
  unfold coefL
  simp only [conjL]
  have e1 : PrI (iand a (iand (iand b c) (iand (iand d (iand e f)) g))) h
      = PrI (iand a (iand (iand c b) (iand (iand f (iand e d)) g))) h :=
    subst_taut
      (Form.conj (Form.var 0) (Form.conj (Form.conj (Form.var 1) (Form.var 2))
        (Form.conj (Form.conj (Form.var 3) (Form.conj (Form.var 4) (Form.var 5))) (Form.var 6))))
      (Form.conj (Form.var 0) (Form.conj (Form.conj (Form.var 2) (Form.var 1))
        (Form.conj (Form.conj (Form.var 5) (Form.conj (Form.var 4) (Form.var 3))) (Form.var 6))))
      (env7 a b c d e f g) h hc (by taut7)
  have e2 : PrI (iand b c) h = PrI (iand c b) h := pr_comm b c h hc
  have e3 : PrI (iand d (iand e f)) h = PrI (iand f (iand e d)) h :=
    subst_taut (Form.conj (Form.var 0) (Form.conj (Form.var 1) (Form.var 2)))
      (Form.conj (Form.var 2) (Form.conj (Form.var 1) (Form.var 0)))
      (env3 d e f) h hc (by taut3)
  rw [e1]
  simp only [prodL, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  rw [e2, e3]

/-- ch14-147 (folio 151): **(43)** Thus {abʰcdʰe} . {aʰb} = {aʰbʰcdʰe}。 -/
theorem th_14_r147 (a b c d e h : IProp) :
    coef3 (iand a b) (iand c d) e h * coef2 a b h = coef4 a b (iand c d) e h := by
  rw [mul_comm]; exact th_14_r132 a b c d e h

/-- ch14-151 (folio 151): **(43)** Similarly {abcʰdʰef} . {abʰc} . {aʰb} = {aʰbʰcʰdʰef}
(abc は (ab)c、ef は e ∧ f)。 -/
theorem th_14_r151 (a b c d e f h : IProp) :
    coef3 (iand (iand a b) c) d (iand e f) h * coef2 (iand a b) c h * coef2 a b h
      = coef5 a b c d (iand e f) h := by
  unfold coef3 coef2 coef5
  by_cases habc : PrI (iand (iand a b) c) h = 0
  · have hJ : PrI (iand (iand (iand (iand a b) c) d) (iand e f)) h = 0 :=
      le_antisymm (le_trans (conj_le_left _ _ _) (le_trans (conj_le_left _ _ _) habc.le))
        (ax_range_lo_i _ _)
    rw [habc, hJ]; simp
  · have hab : PrI (iand a b) h ≠ 0 := by
      intro hz
      exact habc (le_antisymm (le_trans (conj_le_left _ _ _) hz.le) (ax_range_lo_i _ _))
    rw [div_mul_div_comm, div_mul_div_comm,
      show PrI (iand (iand (iand (iand a b) c) d) (iand e f)) h * PrI (iand (iand a b) c) h
          * PrI (iand a b) h
        = (PrI (iand (iand a b) c) h * PrI (iand a b) h)
          * PrI (iand (iand (iand (iand a b) c) d) (iand e f)) h by ring,
      show PrI (iand (iand a b) c) h * PrI d h * PrI (iand e f) h * (PrI (iand a b) h * PrI c h)
          * (PrI a h * PrI b h)
        = (PrI (iand (iand a b) c) h * PrI (iand a b) h)
          * (PrI a h * PrI b h * PrI c h * PrI d h * PrI (iand e f) h) by ring,
      mul_div_mul_left _ _ (mul_ne_zero habc hab)]

/-- ch14-155 (folio 151): **(44.1)** If {aʰb} = 1, it follows that a/h and b/h are independent
arguments (Def. XIII の両式)。 -/
theorem th_14_r155 (a b h : IProp) (hinfl : coef2 a b h = 1) : Independent a b h := by
  unfold coef2 at hinfl
  have hprod : PrI a h * PrI b h ≠ 0 := by
    intro hz; rw [hz, div_zero] at hinfl; exact zero_ne_one hinfl
  have ha : PrI a h ≠ 0 := left_ne_zero_of_mul hprod
  have hb : PrI b h ≠ 0 := right_ne_zero_of_mul hprod
  have hab : PrI (iand a b) h = PrI a h * PrI b h := (div_eq_one_iff_eq hprod).mp hinfl
  constructor
  · have e := def_X_left_i a b h
    rw [hab] at e
    exact (mul_right_cancel₀ hb e.symm)
  · have e := def_X_right_i a b h
    rw [hab] at e
    exact (mul_right_cancel₀ ha (by rw [← e]; ring))

/-- ch14-157 (folio 151): **(45)** Rule of Repetition {aaʰb} = {aʰb}。 -/
theorem th_14_r157 (a b h : IProp) (hc : Cons h) : coef2 (iand a a) b h = coef2 a b h := by
  unfold coef2
  have e1 : PrI (iand (iand a a) b) h = PrI (iand a b) h :=
    subst_taut (Form.conj (Form.conj (Form.var 0) (Form.var 0)) (Form.var 1))
      (Form.conj (Form.var 0) (Form.var 1)) (env3 a b a) h hc (by taut3)
  have e2 : PrI (iand a a) h = PrI a h :=
    subst_taut (Form.conj (Form.var 0) (Form.var 0)) (Form.var 0) (env3 a b a) h hc
      (by taut3)
  rw [e1, e2]

/-! ## §8 累積公式 (46.1)(47)(47.1)(48) (folio 152–153) -/

/-- ch14-176 (folio 152): **(46.1)** 前件 abc … /xh = {a^{xh}b^{xh}c …} a/xh . b/xh . c/xh …
(前提 xh は x ∧ h)。 -/
theorem th_14_r176 (x h : IProp) (ds : List IProp) (hcx : Cons (iand x h)) :
    PrI (conjL ds) (iand x h) = coefL ds (iand x h) * prodL (fun d => PrI d (iand x h)) ds :=
  coefL_joint ds (iand x h) hcx

/-- Π x/dh . Π d/h = (x/h)^{n} . Π d/xh (Def. X を項ごとに; 割り算なし)。 -/
theorem prod_inverse (x h : IProp) :
    ∀ ds : List IProp,
      prodL (fun d => PrI x (iand d h)) ds * prodL (fun d => PrI d h) ds
        = PrI x h ^ ds.length * prodL (fun d => PrI d (iand x h)) ds
  | [] => by simp [prodL]
  | d :: l => by
      rw [prodL_cons, prodL_cons, prodL_cons, List.length_cons, pow_succ]
      have e := bayes_mul x d h
      have ih := prod_inverse x h l
      calc PrI x (iand d h) * prodL (fun d => PrI x (iand d h)) l
            * (PrI d h * prodL (fun d => PrI d h) l)
          = (PrI x (iand d h) * PrI d h)
            * (prodL (fun d => PrI x (iand d h)) l * prodL (fun d => PrI d h) l) := by ring
        _ = (PrI d (iand x h) * PrI x h)
            * (PrI x h ^ l.length * prodL (fun d => PrI d (iand x h)) l) := by rw [e, ih]
        _ = PrI x h ^ l.length * PrI x h
            * (PrI d (iand x h) * prodL (fun d => PrI d (iand x h)) l) := by ring

/-- Π d/xh = Π (x/dh ÷ x/h) . Π d/h (x/h ≠ 0)。 -/
theorem prod_d_xh (x h : IProp) (ds : List IProp) (hx : PrI x h ≠ 0) :
    prodL (fun d => PrI d (iand x h)) ds
      = prodL (fun d => PrI x (iand d h) / PrI x h) ds * prodL (fun d => PrI d h) ds := by
  rw [prodL_div, prodL_const]
  have e := prod_inverse x h ds
  field_simp
  linarith

/-- ch14-181 (folio 153): **(47)** x/habc … ÷ x/h = (a/h . b/h . c/h … ÷ abc … /h)
. (abc … /xh ÷ (a/xh . b/xh . c/xh …)) . [x/ah ÷ x/h . x/bh ÷ x/h …]
(第 2 行 ch14-182 の括弧を含む; 前提 habc … は abc … ∧ h; 分母が 0 でないとき)。 -/
theorem th_14_r181 (x h : IProp) (ds : List IProp) (hx : PrI x h ≠ 0)
    (hD : PrI (conjL ds) h ≠ 0) (hQ : prodL (fun d => PrI d (iand x h)) ds ≠ 0) :
    PrI x (iand (conjL ds) h) / PrI x h
      = (prodL (fun d => PrI d h) ds / PrI (conjL ds) h)
        * (PrI (conjL ds) (iand x h) / prodL (fun d => PrI d (iand x h)) ds)
        * prodL (fun d => PrI x (iand d h) / PrI x h) ds := by
  have e1 : PrI x (iand (conjL ds) h) = PrI (conjL ds) (iand x h) * PrI x h / PrI (conjL ds) h := by
    rw [eq_div_iff hD]; exact bayes_mul x (conjL ds) h
  have e2 := prod_d_xh x h ds hx
  rw [e2] at hQ ⊢
  have hR : prodL (fun d => PrI x (iand d h) / PrI x h) ds ≠ 0 := left_ne_zero_of_mul hQ
  have hP : prodL (fun d => PrI d h) ds ≠ 0 := right_ne_zero_of_mul hQ
  rw [e1]
  field_simp

/-- ch14-187 (folio 153): **(47.1)** {abc … ʰx} = 1 ÷ {aʰbʰcʰ …} · {a^{xh}b^{xh}c^{xh} …}
· [{aʰx} · {bʰx} · {cʰx} …] (分母が 0 でないとき)。 -/
theorem th_14_r187 (x h : IProp) (ds : List IProp) (hx : PrI x h ≠ 0)
    (hD : PrI (conjL ds) h ≠ 0) (hP : prodL (fun d => PrI d h) ds ≠ 0)
    (hQ : prodL (fun d => PrI d (iand x h)) ds ≠ 0) :
    coef2 (conjL ds) x h
      = (1 / coefL ds h) * coefL ds (iand x h) * prodL (fun d => coef2 d x h) ds := by
  unfold coef2 coefL
  have e1 : prodL (fun d => PrI (iand d x) h / (PrI d h * PrI x h)) ds
      = prodL (fun d => PrI d (iand x h)) ds * PrI x h ^ ds.length
        / (prodL (fun d => PrI d h) ds * PrI x h ^ ds.length) := by
    rw [prodL_div, prodL_mul, prodL_const]
    congr 1
    rw [← prodL_const (PrI x h) ds, ← prodL_mul]
    apply prodL_congr
    intro d _
    exact def_X_left_i d x h
  rw [e1, def_X_left_i (conjL ds) x h]
  have hxn : PrI x h ^ ds.length ≠ 0 := pow_ne_zero _ hx
  field_simp

/-- 累積公式の一点: (x/h)ⁿ . x/habc … = (Π d/h ÷ abc …/h) . {a^{xh}b^{xh}c …} . Π x/dh
(n + 1 個の命題 a, b, c …)。 -/
theorem cum_point (x h : IProp) (ds : List IProp) (n : ℕ) (hlen : ds.length = n + 1)
    (hcx : Cons (iand x h)) (hcD : Cons (iand (conjL ds) h)) :
    PrI x h ^ n * PrI x (iand (conjL ds) h)
      = prodL (fun d => PrI d h) ds / PrI (conjL ds) h
        * (coefL ds (iand x h) * prodL (fun d => PrI x (iand d h)) ds) := by
  have hD := cons_of_pos_src _ _ hcD
  have e1 := bayes_mul x (conjL ds) h
  have e2 := coefL_joint ds (iand x h) hcx
  have e3 := prod_inverse x h ds
  rw [hlen] at e3
  have hx : PrI x (iand (conjL ds) h)
      = PrI (conjL ds) (iand x h) * PrI x h / PrI (conjL ds) h := by
    field_simp; linarith
  rw [hx, e2]
  field_simp
  linear_combination (-coefL ds (iand x h)) * e3

/-- ch14-188 (folio 153): **(48)** {x/h}ⁿx/habc … ÷ {x̄/h}ⁿx̄/habc …
= {a^{xh}b^{xh}c^{xh} …} ÷ {a^{x̄h}b^{x̄h}c^{x̄h} …} . (x/ah . x/bh . x/ch … ÷ (x̄/ah . x̄/bh . x̄/ch …))
(n + 1 個の命題 a, b, c …; 前提 habc … は abc … ∧ h; xh, x̄h, ah 等と abc … h が整合なとき)。 -/
theorem th_14_r188 (x h : IProp) (ds : List IProp) (n : ℕ) (hlen : ds.length = n + 1)
    (hcx : Cons (iand x h)) (hcnx : Cons (iand (inot x) h))
    (hd : ∀ d ∈ ds, Cons (iand d h)) (hcD : Cons (iand (conjL ds) h)) :
    (PrI x h ^ n * PrI x (iand (conjL ds) h))
        / (PrI (inot x) h ^ n * PrI (inot x) (iand (conjL ds) h))
      = (coefL ds (iand x h) / coefL ds (iand (inot x) h))
        * (prodL (fun d => PrI x (iand d h)) ds / prodL (fun d => PrI (inot x) (iand d h)) ds) := by
  have hP := prodL_ne_zero (fun d => PrI d h) ds (fun d hm => cons_of_pos_src d h (hd d hm))
  have hD := cons_of_pos_src _ _ hcD
  have hK : prodL (fun d => PrI d h) ds / PrI (conjL ds) h ≠ 0 := div_ne_zero hP hD
  rw [cum_point x h ds n hlen hcx hcD, cum_point (inot x) h ds n hlen hcnx hcD,
    mul_div_mul_left _ _ hK, div_mul_div_comm]

end KeynesI

/-! ## 監査クエリ

行定理 (th_14_rNNN) は台帳 ch14.md の行 ID ch14-NNN に対応する (前件と後件が別の行のときは
後件の行番号)。注目点:
  * 代入原理 (subst_taut) を使う行は ax_iii_taut と cons_of_pos (補完律 (1) の証明経由) を含む。
  * h̄/h = 0 (not_self_zero) は cons_iff_taut を含む。(26)(26.1) はこれを経由する。
  * def_VIII_i・def_VIII_i_src・def_XI_i・cons_true は本ファイルでは使わない (置いていない)。 -/

#print axioms KeynesI.not_cons_falsum
#print axioms KeynesI.not_self_zero
#print axioms KeynesI.self_cert_src
#print axioms KeynesI.th_14_r010
#print axioms KeynesI.th_14_r011
#print axioms KeynesI.th_14_r014
#print axioms KeynesI.th_14_r016
#print axioms KeynesI.th_14_r017
#print axioms KeynesI.th_14_r019
#print axioms KeynesI.th_14_r022
#print axioms KeynesI.th_14_r023
#print axioms KeynesI.th_14_r035
#print axioms KeynesI.th_14_r036
#print axioms KeynesI.th_14_r039
#print axioms KeynesI.th_14_r041
#print axioms KeynesI.th_14_r046
#print axioms KeynesI.th_14_r048
#print axioms KeynesI.th_14_r052
#print axioms KeynesI.th_14_r054
#print axioms KeynesI.th_14_r069
#print axioms KeynesI.th_14_r077
#print axioms KeynesI.th_14_r081
#print axioms KeynesI.th_14_r097
#print axioms KeynesI.th_14_r100
#print axioms KeynesI.th_14_r102
#print axioms KeynesI.th_14_r112
#print axioms KeynesI.th_14_r121
#print axioms KeynesI.th_14_r123
#print axioms KeynesI.th_14_r127
#print axioms KeynesI.th_14_r129
#print axioms KeynesI.th_14_r132
#print axioms KeynesI.th_14_r133
#print axioms KeynesI.th_14_r137
#print axioms KeynesI.th_14_r140
#print axioms KeynesI.th_14_r141
#print axioms KeynesI.th_14_r143
#print axioms KeynesI.th_14_r145
#print axioms KeynesI.th_14_r146
#print axioms KeynesI.th_14_r147
#print axioms KeynesI.th_14_r151
#print axioms KeynesI.th_14_r155
#print axioms KeynesI.th_14_r157
#print axioms KeynesI.th_14_r176
#print axioms KeynesI.th_14_r181
#print axioms KeynesI.th_14_r187
#print axioms KeynesI.th_14_r188
