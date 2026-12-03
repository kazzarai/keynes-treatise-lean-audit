/-
# Keynes (1921) *A Treatise on Probability* Part II — Lean 4 Phase 10l
#
# 第 15・16・17 章の台帳 (docs/全数台帳/ch15.md・ch16.md・ch17.md) で、「既存の Lean」欄が
# 古い枠 (`Pr : Prop → Prop → ℝ`; phase2・3a–3d・4・5・6a・6b・7a–7i・pilot) の定理だけを
# 指していた 27 行を、修復版の枠 (内包の担体 IProp・PrI、公理 (i) の但し書き `Cons` 付き;
# 正本は phases/keynes_part_ii_phase10b.lean の冒頭) の上で定理にする (B65、2026-12-04)。
# 古い枠の公理は矛盾しないが、propext と古典論理のもとで a/h の値が 0 か 1 に強制される
# (phase7i_model の ext_forced、phase4 の th_15_degeneracy)。したがって古い枠だけの行は、
# 値が中間をとりうる枠の上で「Keynes の公理から導ける」ことをまだ確かめていなかった。
#
# ## 対象の行 (行 ID → 定理名 th_<章>_r<行番号 3 桁>; 前件だけの行は、それを前提に置く定理)
#   第 15 章: ch15-031, 032 ((51) の言明)、041 ((52))、044, 045 ((53))、049 ((54))
#   第 16 章: ch16-002 ((36) の再掲)
#   第 17 章: ch17-052, 053, 055 ((57) (ii.)(iii.))、056, 061 ((57.1))、062–065 ((57.2))、
#            066 ((57.3))、071 ((57.4))、073, 074 ((57.6))、076, 078, 086 ((58))、
#            087, 088 ((58.1))、090, 092 ((58.2))
#
# ## 担体
#   phase10b の冒頭 (= phase6c、B09 修復版) から、本ファイルで使う公理だけを写す:
#   IProp・結合子・PrI・Cons、Def. IX・X (左右)、範囲 2 本、公理 (iii) の深い埋め込み
#   (Form/evalB/Taut/interp, ax_iii_taut)、cons_true、cons_of_pos。def_XI_i・def_VIII_i・
#   def_VIII_i_src・cons_of_pos_src・cons_iff_taut は使わないので写さない。新しい公理は
#   置かない。`Prop → Prop → ℝ` 型の Pr も置かない。
#   有限モデル (第 III 部) では修復版の公理群 13 本すべてを構造 Sys に写し (phase6c_model と
#   同形)、4 世界のモデルがそれをすべて満たすことを示したうえで反例を置く。
#
# ## 読み方 (行ごとの定理の書き方; phase10d・10e と同じ)
#   1. 各行は「その段で成り立つ関係」として 1 本の定理にする。仮定は、本文がその行の
#      直前で得ている関係・言明の前件・記号の約束 (cᵣ = aᵣ/h 等は前提 hcr に置く) と、
#      公理 (i) の但し書き (`Cons h` = 「h は矛盾する連言でない」) だけを置く。
#   2. 並置 ā₁…ā_k は nb (phase10d と同形)、x₁…x_k は xc (同) で書く。Σ・Π は Finset の
#      Icc・Ico で、添字は印刷どおり 1 から。
#   3. 語の between は ≤ 2 本で書く (台帳では ≈)。
#   4. 印刷形が成り立たない行 ((52)(53) の狭義の不等号、(57.1)(57.3)(57.4) の対独立の前提)
#      は、修正形を定理にし、印刷形の反駁を (a) 公理からの導出 (x を全部 ⊤ にとる) と
#      (b) 修復版の公理群をすべて満たす有限モデル (第 III 部 KeynesI_model、4 世界) の
#      両方で置く。(b) は健全性による: 公理群から導ける命題はすべてのモデルで真なので、
#      モデルで偽な命題は導けない。
#   5. (58) の閉形式 x₁…x_k/h = a + (p − a)((p − a)/(1 − a))^{k−1} (th_17_r078) は、
#      others/tp17x20 とは独立に、このファイルの中で証明する。
#   6. (B65 r1) (58) の前提 Boole58 は、Boole の仮定 (ch17-078) を印刷どおり「x_s が連鎖
#      x₁ … x_k に入らない場合」に限り、試行の数 N を添える。第 1 回の形 (phase10d と同形) は
#      s を連鎖の中にもとれたので q = q² を強制していた (付録 Boole58_old、
#      boole58_old_degenerate・boole58_old_inconsistent)。直した前提の充足可能性は、公理群
#      13 本を満たす 16 世界モデルで示す (第 III 部 boole58_satisfiable; 有限モデル節は
#      世界数 n を引数にとる形に一般化した)。
#
# ## 実行方法
#   lake env lean phases/keynes_part_ii_phase10l.lean
-/

import Mathlib

open Finset

/-! # 第 I 部: KeynesI 担体 (修復版) の上の行定理 -/

namespace KeynesI

/-! ## 内包的担体と公理群 (phase10b の冒頭 = phase6c と同一; 使うものだけ) -/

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

axiom cons_true : Cons itrue
/-- Def. VI の逆向き ((10) folio 140 の用法)。 -/
axiom cons_of_pos (a h : IProp) : PrI a h ≠ 0 → Cons h → Cons (iand a h)

/-! ## 補助定理 (phase10b・10d の再掲) -/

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

/-- 結論側の連言の可換: ab/h = ba/h (公理 (iii) と (12))。 -/
theorem conj_comm_i (p q h : IProp) (hc : Cons h) :
    PrI (iand p q) h = PrI (iand q p) h :=
  subst_taut (Form.conj (Form.var 0) (Form.var 1)) (Form.conj (Form.var 1) (Form.var 0))
    (fun n => match n with | 0 => p | _ => q) h hc
    (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])

/-- 結合: ((xy)z)/h = (x(yz))/h。 -/
theorem conj_assoc_i (x y z h : IProp) (hc : Cons h) :
    PrI (iand (iand x y) z) h = PrI (iand x (iand y z)) h :=
  subst_taut (Form.conj (Form.conj (.var 0) (.var 1)) (.var 2))
    (Form.conj (.var 0) (Form.conj (.var 1) (.var 2)))
    (fun n => match n with | 0 => x | 1 => y | _ => z) h hc
    (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> simp [evalB, h0, h1, h2])

/-- pq/h ≤ p/h (Def. IX と範囲)。 -/
theorem conj_le_left_i (p q h : IProp) : PrI (iand p q) h ≤ PrI p h := by
  have e := def_IX_i p q h
  have l := ax_range_lo_i (iand p (inot q)) h
  linarith

/-- pq/h ≤ q/h。 -/
theorem conj_le_right_i (p q h : IProp) (hc : Cons h) : PrI (iand p q) h ≤ PrI q h := by
  rw [conj_comm_i p q h hc]
  exact conj_le_left_i q p h

/-- x/h + y/h − 1 ≤ xy/h ((51) の下限; Def. IX・(1)・範囲)。 -/
theorem conj_lower_i (x y h : IProp) (hc : Cons h) :
    PrI x h + PrI y h - 1 ≤ PrI (iand x y) h := by
  have s := def_IX_i x y h
  have le := conj_le_right_i x (inot y) h hc
  have c := th_13_1_i y h hc
  linarith

/-! ## 第 15 章 (folio 162): (51)–(54) の言明 -/

/-- **ch15-031 (folio 162)** (51) xy/h always lies between x/h and x/h + y/h − 1
(脚注 1: between は端を含む; 語の between を ≤ 2 本で)。 -/
theorem th_15_r031 (x y h : IProp) (hc : Cons h) :
    PrI x h + PrI y h - 1 ≤ PrI (iand x y) h ∧ PrI (iand x y) h ≤ PrI x h :=
  ⟨conj_lower_i x y h hc, conj_le_left_i x y h⟩

/-- **ch15-032 (folio 162)** and between y/h and x/h + y/h − 1。 -/
theorem th_15_r032 (x y h : IProp) (hc : Cons h) :
    PrI x h + PrI y h - 1 ≤ PrI (iand x y) h ∧ PrI (iand x y) h ≤ PrI y h :=
  ⟨conj_lower_i x y h hc, conj_le_right_i x y h hc⟩

/-- **(51) の言明全体** (ch15-031・032): xy/h は x/h と x/h + y/h − 1 のあいだ、
かつ y/h と x/h + y/h − 1 のあいだにある。 -/
theorem th_15_51_i (x y h : IProp) (hc : Cons h) :
    (PrI x h + PrI y h - 1 ≤ PrI (iand x y) h ∧ PrI (iand x y) h ≤ PrI x h) ∧
    (PrI x h + PrI y h - 1 ≤ PrI (iand x y) h ∧ PrI (iand x y) h ≤ PrI y h) :=
  ⟨th_15_r031 x y h hc, th_15_r032 x y h hc⟩

/-- x₁x₂ … x_k (k ≥ 1; xc x 0 は使わない; phase10d と同形)。 -/
noncomputable def xc (x : ℕ → IProp) : ℕ → IProp
  | 0 => itrue
  | 1 => x 1
  | (k + 2) => iand (xc x (k + 1)) (x (k + 2))

theorem xc_succ (x : ℕ → IProp) (k : ℕ) (hk : 1 ≤ k) :
    xc x (k + 1) = iand (xc x k) (x (k + 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rfl

/-- **ch15-041 (folio 162) 修正形** (52) x₁x₂ … x_{n+1}/h is always greater than
Σ₁^{n+1} xᵣ/h − n を、狭義 > ではなく ≥ で (n ≥ 1)。印刷の狭義形は th_15_r041_strict_fails。 -/
theorem th_15_r041 (x : ℕ → IProp) (h : IProp) (hc : Cons h) (n : ℕ) (hn : 1 ≤ n) :
    PrI (xc x (n + 1)) h ≥ ∑ r ∈ Icc 1 (n + 1), PrI (x r) h - n := by
  induction n, hn using Nat.le_induction with
  | base =>
      have l := conj_lower_i (x 1) (x 2) h hc
      rw [show xc x (1 + 1) = iand (x 1) (x 2) from rfl, sum_Icc_succ_top (by norm_num),
        Icc_self, sum_singleton]
      push_cast
      linarith
  | succ n hn ih =>
      rw [xc_succ x (n + 1) (by omega), sum_Icc_succ_top (by omega)]
      have l := conj_lower_i (xc x (n + 1)) (x (n + 1 + 1)) h hc
      push_cast
      linarith

/-- **ch15-041 印刷形の反駁** (狭義 >): x を全部 ⊤、h = ⊤、n = 1 とすると両辺 1
(COLLATION 分類 S; phase7i th_15_52_strict_fails・phase10e th_15_52_r042_strict_fails と同じ
等号の場合を、修復版の公理から導く)。 -/
theorem th_15_r041_strict_fails :
    ¬ ∀ (x : ℕ → IProp) (h : IProp) (n : ℕ), 1 ≤ n → Cons h →
      PrI (xc x (n + 1)) h > ∑ r ∈ Icc 1 (n + 1), PrI (x r) h - n := by
  intro H
  have s := H (fun _ => itrue) itrue 1 le_rfl cons_true
  have e2 : PrI (iand itrue itrue) itrue = 1 :=
    ax_iii_taut (Form.conj Form.tru Form.tru) (fun _ => itrue) itrue cons_true (fun _ => rfl)
  have e1 := itrue_certain itrue cons_true
  rw [show xc (fun _ => itrue) (1 + 1) = iand itrue itrue from rfl,
    sum_Icc_succ_top (by norm_num), Icc_self, sum_singleton] at s
  simp only [e1, e2] at s
  norm_num at s

/-- 4 象限の分解 (補題): xȳ/h + xy/h = x/h、x̄ȳ/h + x̄y/h = 1 − x/h、x̄y/h + xy/h = y/h。 -/
theorem quad_i (x y h : IProp) (hc : Cons h) :
    PrI (iand x (inot y)) h + PrI (iand x y) h = PrI x h ∧
    PrI (iand (inot x) (inot y)) h + PrI (iand (inot x) y) h = 1 - PrI x h ∧
    PrI (iand (inot x) y) h + PrI (iand x y) h = PrI y h := by
  refine ⟨def_IX_i x y h, ?_, ?_⟩
  · have s := def_IX_i (inot x) y h
    have c := th_13_1_i x h hc
    linarith
  · have s := def_IX_i y x h
    rw [conj_comm_i y (inot x) h hc, conj_comm_i y x h hc] at s
    exact s

/-- **ch15-044 (folio 162) 修正形** (53) xy/h + x̄ȳ/h is always less than x/h − y/h + 1
を、狭義 < ではなく ≤ で。印刷の狭義形は th_15_r044_strict_fails。 -/
theorem th_15_r044 (x y h : IProp) (hc : Cons h) :
    PrI (iand x y) h + PrI (iand (inot x) (inot y)) h ≤ PrI x h - PrI y h + 1 := by
  obtain ⟨q1, q2, q3⟩ := quad_i x y h hc
  have l := ax_range_lo_i (iand x (inot y)) h
  linarith

/-- **ch15-045 (folio 162) 修正形** and less than y/h − x/h + 1 を ≤ で。 -/
theorem th_15_r045 (x y h : IProp) (hc : Cons h) :
    PrI (iand x y) h + PrI (iand (inot x) (inot y)) h ≤ PrI y h - PrI x h + 1 := by
  obtain ⟨q1, q2, q3⟩ := quad_i x y h hc
  have l := ax_range_lo_i (iand (inot x) y) h
  linarith

/-- **ch15-044 印刷形の反駁** (狭義 <): x = y = h = ⊤ で両辺 1 (phase7i の y := x と同じ
等号の場合)。 -/
theorem th_15_r044_strict_fails :
    ¬ ∀ (x y h : IProp), Cons h →
      PrI (iand x y) h + PrI (iand (inot x) (inot y)) h < PrI x h - PrI y h + 1 := by
  intro H
  have s := H itrue itrue itrue cons_true
  have e2 : PrI (iand itrue itrue) itrue = 1 :=
    ax_iii_taut (Form.conj Form.tru Form.tru) (fun _ => itrue) itrue cons_true (fun _ => rfl)
  have e0 : PrI (iand (inot itrue) (inot itrue)) itrue = 0 :=
    taut_neg_zero (Form.conj (Form.neg Form.tru) (Form.neg Form.tru)) (fun _ => itrue) itrue
      cons_true (fun _ => rfl)
  have e1 := itrue_certain itrue cons_true
  rw [e2, e0, e1] at s
  norm_num at s

/-- **ch15-045 印刷形の反駁** (狭義 <): 同じ場合。 -/
theorem th_15_r045_strict_fails :
    ¬ ∀ (x y h : IProp), Cons h →
      PrI (iand x y) h + PrI (iand (inot x) (inot y)) h < PrI y h - PrI x h + 1 := by
  intro H
  have s := H itrue itrue itrue cons_true
  have e2 : PrI (iand itrue itrue) itrue = 1 :=
    ax_iii_taut (Form.conj Form.tru Form.tru) (fun _ => itrue) itrue cons_true (fun _ => rfl)
  have e0 : PrI (iand (inot itrue) (inot itrue)) itrue = 0 :=
    taut_neg_zero (Form.conj (Form.neg Form.tru) (Form.neg Form.tru)) (fun _ => itrue) itrue
      cons_true (fun _ => rfl)
  have e1 := itrue_certain itrue cons_true
  rw [e2, e0, e1] at s
  norm_num at s

/-- **ch15-049 (folio 162)** (54) xy/h − x̄ȳ/h = x/h + y/h − 1 (4 象限の分解と (1))。 -/
theorem th_15_r049 (x y h : IProp) (hc : Cons h) :
    PrI (iand x y) h - PrI (iand (inot x) (inot y)) h = PrI x h + PrI y h - 1 := by
  obtain ⟨q1, q2, q3⟩ := quad_i x y h hc
  linarith

/-! ## 第 16 章 (folio 164): (36) の再掲 -/

/-- **ch16-002 (folio 164)** if a₁/h and a₂/h are independent, a₁a₂/h = a₁/h . a₂/h
(Def. XIII の独立 a₁/a₂h = a₁/h を前提 hind に; Def. X 左形)。 -/
theorem th_16_r002 (a₁ a₂ h : IProp) (hind : PrI a₁ (iand a₂ h) = PrI a₁ h) :
    PrI (iand a₁ a₂) h = PrI a₁ h * PrI a₂ h := by
  rw [def_X_left_i, hind]

/-! ## 第 17 章 (folio 190–191): (57) の (ii.)(iii.) と (57.1)–(57.6)

ā₁ā₂ … ā_k を nb a k (phase10d と同形) で書く。記号の約束 cᵣ = aᵣ/h、pᵣ = e/aᵣh、
nᵣ = e‾(ā₁…ā_{r−1})aᵣ/h、mᵣ = e/‾(ā₁…ā_{r−1})aᵣh は前提 hcr・hpr・hnr・hm に置く。 -/

/-- ā₁ā₂ … ā_k (k ≥ 1; nb a 0 は使わない)。 -/
noncomputable def nb (a : ℕ → IProp) : ℕ → IProp
  | 0 => itrue
  | 1 => inot (a 1)
  | (k + 2) => iand (nb a (k + 1)) (inot (a (k + 2)))

theorem nb_succ (a : ℕ → IProp) (k : ℕ) (hk : 1 ≤ k) :
    nb a (k + 1) = iand (nb a k) (inot (a (k + 1))) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rfl

/-- (57) (i.) の両端 (ch17-039): e/h = eā₁/h + c₁p₁ (Def. IX・X)。 -/
theorem decomp57_base (a₁ e h : IProp) (c₁ p₁ : ℝ) (hc₁ : PrI a₁ h = c₁)
    (hp₁ : PrI e (iand a₁ h) = p₁) :
    PrI e h = PrI (iand e (inot a₁)) h + c₁ * p₁ := by
  have s := def_IX_i e a₁ h
  have x := def_X_left_i e a₁ h
  rw [hc₁, hp₁] at x
  linear_combination -s + x

/-- (57) の一段 (ch17-047–050 の両端、r ≥ 2):
eā₁…ā_{r−1}/h = eā₁…āᵣ/h + cᵣpᵣ − e‾(ā₁…ā_{r−1})aᵣ/h。 -/
theorem decomp57_step (a : ℕ → IProp) (c p : ℕ → ℝ) (e h : IProp) (hc : Cons h) (r : ℕ)
    (hr : 2 ≤ r) (hcr : PrI (a r) h = c r) (hpr : PrI e (iand (a r) h) = p r) :
    PrI (iand e (nb a (r - 1))) h
      = PrI (iand e (nb a r)) h + c r * p r
        - PrI (iand (iand e (inot (nb a (r - 1)))) (a r)) h := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, nb_succ a k (by omega)]
  have s := def_IX_i (iand e (nb a k)) (a (k + 1)) h
  have kk := conj_assoc_i e (nb a k) (inot (a (k + 1))) h hc
  have x1 := def_X_left_i (iand e (nb a k)) (a (k + 1)) h
  have s2 := def_IX_i e (nb a k) (iand (a (k + 1)) h)
  have x2 := def_X_left_i (iand e (inot (nb a k))) (a (k + 1)) h
  rw [hcr] at x1 x2
  rw [hpr] at s2
  linear_combination -s + kk + x1 + c (k + 1) * s2 + x2

/-- (57) の展開 (ch17-051 の形): e/h = eā₁…āₙ/h + Σ₁ⁿ cᵣpᵣ − Σ₂ⁿ e‾(ā₁…ā_{r−1})aᵣ/h。 -/
theorem decomp57 (a : ℕ → IProp) (c p : ℕ → ℝ) (e h : IProp) (hc : Cons h)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r)
    (n : ℕ) (hn : 1 ≤ n) :
    PrI e h = PrI (iand e (nb a n)) h + ∑ r ∈ Icc 1 n, c r * p r
      - ∑ r ∈ Icc 2 n, PrI (iand (iand e (inot (nb a (r - 1)))) (a r)) h := by
  induction n, hn using Nat.le_induction with
  | base =>
      have b := decomp57_base (a 1) e h (c 1) (p 1) (hcr 1) (hpr 1)
      simp only [Icc_self, sum_singleton, show Icc 2 1 = (∅ : Finset ℕ) by rfl, sum_empty]
      show PrI e h = PrI (iand e (inot (a 1))) h + c 1 * p 1 - 0
      linarith
  | succ n hn ih =>
      have st := decomp57_step a c p e h hc (n + 1) (by omega) (hcr (n + 1)) (hpr (n + 1))
      rw [Nat.add_sub_cancel] at st
      rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
      linarith

/-- **ch17-052, 053 (folio 190)** (ii.) 網羅 eā₁…āₙ/h = 0 (ch17-052、前提 hexh) の下で
e/h = Σ₁ⁿ cᵣpᵣ − Σ₂ⁿ eā₁…ā_{r−1}aᵣ(上にバー)/h。 -/
theorem th_17_r053 (a : ℕ → IProp) (c p : ℕ → ℝ) (e h : IProp) (hc : Cons h)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r)
    (n : ℕ) (hn : 1 ≤ n) (hexh : PrI (iand e (nb a n)) h = 0) :
    PrI e h = ∑ r ∈ Icc 1 n, c r * p r
      - ∑ r ∈ Icc 2 n, PrI (iand (iand e (inot (nb a (r - 1)))) (a r)) h := by
  rw [decomp57 a c p e h hc hcr hpr n hn, hexh, zero_add]

/-- **ch17-055 (folio 190)** (iii.) nᵣ = e‾(ā₁…ā_{r−1})aᵣ/h (ch17-054、前提 hnr) の下で
e/h = Σ₁ⁿ cᵣpᵣ − Σ₂ⁿ nᵣ。 -/
theorem th_17_r055 (a : ℕ → IProp) (c p nn : ℕ → ℝ) (e h : IProp) (hc : Cons h)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r)
    (hnr : ∀ r, PrI (iand (iand e (inot (nb a (r - 1)))) (a r)) h = nn r)
    (n : ℕ) (hn : 1 ≤ n) (hexh : PrI (iand e (nb a n)) h = 0) :
    PrI e h = ∑ r ∈ Icc 1 n, c r * p r - ∑ r ∈ Icc 2 n, nn r := by
  rw [th_17_r053 a c p e h hc hcr hpr n hn hexh]
  simp only [hnr]

/-! ### (57.1) (folio 190): 独立な原因 -/

/-- (57.1) の一段 (補題): 任意の N について (e N̄ aᵣ)/h = cᵣ . e/N̄aᵣh . {1 − N/aᵣh}。
cᵣ = 0 なら両辺 0、cᵣ ≠ 0 なら aᵣh は整合 (cons_of_pos) で (1) が使える。 -/
theorem term57_i (N ar e h : IProp) (cr : ℝ) (hc : Cons h) (hcr : PrI ar h = cr) :
    PrI (iand (iand e (inot N)) ar) h
      = cr * PrI e (iand (inot N) (iand ar h)) * (1 - PrI N (iand ar h)) := by
  rw [def_X_left_i, def_X_left_i e (inot N) (iand ar h), hcr]
  by_cases h0 : cr = 0
  · rw [h0]; ring
  · have hca : Cons (iand ar h) := cons_of_pos ar h (by rw [hcr]; exact h0) hc
    have c1 := th_13_1_i N (iand ar h) hca
    have : PrI (inot N) (iand ar h) = 1 - PrI N (iand ar h) := by linarith
    rw [this]; ring

/-- **ch17-056 (folio 190)** (57.1) の前件 aᵣ/a_sh = aᵣ/h = cᵣ (r = 1, s = 2 の場合を前提 hind に)
から、(57.1) の r = 2 の段が要る形 ā₁/a₂h = 1 − c₁ が出る (c₂ ≠ 0; a₂h は整合)。
一般の r では、印刷の対独立から ā₁…ā_{r−1}/aᵣh = Π(1 − c_s) は出ない
(KeynesI_model.model_57_pairwise_only)。 -/
theorem th_17_r056 (a₁ a₂ h : IProp) (c₁ c₂ : ℝ) (hc : Cons h)
    (hind : PrI a₁ (iand a₂ h) = PrI a₁ h ∧ PrI a₁ h = c₁)
    (hc₂ : PrI a₂ h = c₂) (h0 : c₂ ≠ 0) :
    PrI (inot a₁) (iand a₂ h) = 1 - c₁ := by
  have hca : Cons (iand a₂ h) := cons_of_pos a₂ h (by rw [hc₂]; exact h0) hc
  have c1 := th_13_1_i a₁ (iand a₂ h) hca
  rw [hind.1, hind.2] at c1
  linarith

/-- (57.1) の一段の修正形: 相互独立 ā₁…ā_{r−1}/aᵣh = Π_{s<r}(1 − c_s) の下で
e‾(ā₁…ā_{r−1})aᵣ/h = cᵣ[1 − Π_{s=1}^{r−1}(1 − c_s)] mᵣ (ch17-059 の 10d の形)。 -/
theorem term57_mut (a : ℕ → IProp) (c : ℕ → ℝ) (e h : IProp) (hc : Cons h) (r : ℕ) (m : ℝ)
    (hcr : PrI (a r) h = c r)
    (hmut : PrI (nb a (r - 1)) (iand (a r) h) = ∏ s ∈ Ico 1 r, (1 - c s))
    (hm : PrI e (iand (inot (nb a (r - 1))) (iand (a r) h)) = m) :
    PrI (iand (iand e (inot (nb a (r - 1)))) (a r)) h
      = c r * (1 - ∏ s ∈ Ico 1 r, (1 - c s)) * m := by
  rw [term57_i (nb a (r - 1)) (a r) e h (c r) hc hcr, hmut, hm]
  ring

/-- **ch17-061 (folio 190) 修正形** (57.1) e/h = Σ_{r=1}^{n} cᵣpᵣ − Σ_{r=2}^{n} cᵣ[1 − Π_{s=1}^{r−1}(1 − c_s)] mᵣ。
前提は**相互独立**の形 ā₁…ā_{r−1}/aᵣh = Π(1 − c_s) (hmut; phase7i IndepChain・phase10d
th_17_57_l059 と同じ内容)。印刷の前提 aᵣ/a_sh = aᵣ/h (対独立) だけでは成り立たない:
KeynesI_model.model_57_1_printed_fails。 -/
theorem th_17_r061 (a : ℕ → IProp) (c p m : ℕ → ℝ) (e h : IProp) (hc : Cons h)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r)
    (n : ℕ) (hn : 1 ≤ n) (hexh : PrI (iand e (nb a n)) h = 0)
    (hmut : ∀ r ∈ Icc 2 n, PrI (nb a (r - 1)) (iand (a r) h) = ∏ s ∈ Ico 1 r, (1 - c s))
    (hm : ∀ r, PrI e (iand (inot (nb a (r - 1))) (iand (a r) h)) = m r) :
    PrI e h = ∑ r ∈ Icc 1 n, c r * p r
      - ∑ r ∈ Icc 2 n, c r * (1 - ∏ s ∈ Ico 1 r, (1 - c s)) * m r := by
  rw [th_17_r053 a c p e h hc hcr hpr n hn hexh]
  congr 1
  exact sum_congr rfl (fun r hr => term57_mut a c e h hc r (m r) (hcr r) (hmut r hr) (hm r))

/-- **ch17-056 の n = 2 の場合**: 二つの原因では対独立 = 相互独立なので、印刷の前件
a₁/a₂h = a₁/h (hind) から (57.1) そのものが出る (c₂ = 0 の場合も含む)。 -/
theorem th_17_r056_n2 (a : ℕ → IProp) (c p m : ℕ → ℝ) (e h : IProp) (hc : Cons h)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r)
    (hind : PrI (a 1) (iand (a 2) h) = PrI (a 1) h)
    (hexh : PrI (iand e (nb a 2)) h = 0)
    (hm : ∀ r, PrI e (iand (inot (nb a (r - 1))) (iand (a r) h)) = m r) :
    PrI e h = ∑ r ∈ Icc 1 2, c r * p r
      - ∑ r ∈ Icc 2 2, c r * (1 - ∏ s ∈ Ico 1 r, (1 - c s)) * m r := by
  rw [th_17_r053 a c p e h hc hcr hpr 2 (by norm_num) hexh]
  congr 1
  rw [Icc_self, sum_singleton, sum_singleton,
    term57_i (nb a (2 - 1)) (a 2) e h (c 2) hc (hcr 2), hm 2,
    show Ico 1 2 = ({1} : Finset ℕ) by decide, prod_singleton]
  by_cases h0 : c 2 = 0
  · rw [h0]; ring
  · have e1 := th_17_r056 (a 1) (a 2) h (c 1) (c 2) hc ⟨hind, hcr 1⟩ (hcr 2) h0
    rw [show nb a (2 - 1) = inot (a 1) from rfl, e1]
    ring

/-- (57.1) の一段の評価 (補題): 相互独立の下で 0 ≤ nᵣ ≤ cᵣ[1 − Π(1 − c_s)]。 -/
theorem nterm_bounds (a : ℕ → IProp) (c : ℕ → ℝ) (e h : IProp) (hc : Cons h) (r : ℕ)
    (hcr : PrI (a r) h = c r)
    (hmut : PrI (nb a (r - 1)) (iand (a r) h) = ∏ s ∈ Ico 1 r, (1 - c s)) :
    0 ≤ PrI (iand (iand e (inot (nb a (r - 1)))) (a r)) h
      ∧ PrI (iand (iand e (inot (nb a (r - 1)))) (a r)) h
          ≤ c r * (1 - ∏ s ∈ Ico 1 r, (1 - c s)) := by
  have l := term57_mut a c e h hc r _ hcr hmut rfl
  have m0 := ax_range_lo_i e (iand (inot (nb a (r - 1))) (iand (a r) h))
  have m1 := ax_range_hi_i e (iand (inot (nb a (r - 1))) (iand (a r) h))
  have c0 : 0 ≤ c r := hcr ▸ ax_range_lo_i (a r) h
  have P1 : ∏ s ∈ Ico 1 r, (1 - c s) ≤ 1 := hmut ▸ ax_range_hi_i _ _
  have k0 : 0 ≤ c r * (1 - ∏ s ∈ Ico 1 r, (1 - c s)) := mul_nonneg c0 (by linarith)
  rw [l]
  exact ⟨mul_nonneg k0 m0, mul_le_of_le_one_right k0 m1⟩

/-! ### (57.2)–(57.4) (folio 191) -/

/-- (57.2) の下限 (補題): e/h ⩾ cᵣpᵣ ((i.) と範囲)。 -/
theorem bound57_lo (ar e h : IProp) (cᵣ pᵣ : ℝ) (hcr : PrI ar h = cᵣ)
    (hpr : PrI e (iand ar h) = pᵣ) :
    cᵣ * pᵣ ≤ PrI e h := by
  have s := def_IX_i e ar h
  have x := def_X_left_i e ar h
  have l := ax_range_lo_i (iand e (inot ar)) h
  rw [hpr, hcr] at x
  linarith

/-- (57.2) の上限 (補題): e/h ⩽ 1 − cᵣ(1 − pᵣ) ((i.)、Def. X、(1)、範囲)。 -/
theorem bound57_hi (ar e h : IProp) (cᵣ pᵣ : ℝ) (hc : Cons h) (hcr : PrI ar h = cᵣ)
    (hpr : PrI e (iand ar h) = pᵣ) :
    PrI e h ≤ 1 - cᵣ * (1 - pᵣ) := by
  have s := def_IX_i e ar h
  have x := def_X_left_i e ar h
  have x' := def_X_left_i e (inot ar) h
  have hle := ax_range_hi_i e (iand (inot ar) h)
  have hlo := ax_range_lo_i (inot ar) h
  have c1 := th_13_1_i ar h hc
  rw [hpr, hcr] at x
  rw [hcr] at c1
  have : PrI e (iand (inot ar) h) * PrI (inot ar) h ≤ PrI (inot ar) h :=
    mul_le_of_le_one_left hlo hle
  linarith

/-- **ch17-062 (folio 191)** (57.2) From equation (i.) it follows that e/h ⩾ c₁p₁。 -/
theorem th_17_r062 (a₁ e h : IProp) (c₁ p₁ : ℝ) (hc₁ : PrI a₁ h = c₁)
    (hp₁ : PrI e (iand a₁ h) = p₁) :
    PrI e h ≥ c₁ * p₁ :=
  bound57_lo a₁ e h c₁ p₁ hc₁ hp₁

/-- **ch17-063 (folio 191)** and e/h ⩽ 1 − c₁(1 − p₁)。 -/
theorem th_17_r063 (a₁ e h : IProp) (c₁ p₁ : ℝ) (hc : Cons h) (hc₁ : PrI a₁ h = c₁)
    (hp₁ : PrI e (iand a₁ h) = p₁) :
    PrI e h ≤ 1 - c₁ * (1 - p₁) :=
  bound57_hi a₁ e h c₁ p₁ hc hc₁ hp₁

/-- **ch17-064 (folio 191)** and from equation (ii.) that e/h ⩽ Σ₁ⁿ cᵣpᵣ。 -/
theorem th_17_r064 (a : ℕ → IProp) (c p : ℕ → ℝ) (e h : IProp) (hc : Cons h)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r)
    (n : ℕ) (hn : 1 ≤ n) (hexh : PrI (iand e (nb a n)) h = 0) :
    PrI e h ≤ ∑ r ∈ Icc 1 n, c r * p r := by
  have l := th_17_r053 a c p e h hc hcr hpr n hn hexh
  have : 0 ≤ ∑ r ∈ Icc 2 n, PrI (iand (iand e (inot (nb a (r - 1)))) (a r)) h :=
    sum_nonneg (fun r _ => ax_range_lo_i _ _)
  linarith

/-- **ch17-065 (folio 191)** ∴ e/h lies between the greatest of {c₁p₁, …, cₙpₙ} and the
least of {Σ₁ⁿ cᵣpᵣ, 1 − c₁(1 − p₁), …, 1 − cₙ(1 − pₙ)} (語の between を連言で)。 -/
theorem th_17_r065 (a : ℕ → IProp) (c p : ℕ → ℝ) (e h : IProp) (hc : Cons h)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r)
    (n : ℕ) (hn : 1 ≤ n) (hexh : PrI (iand e (nb a n)) h = 0) :
    (∀ r ∈ Icc 1 n, c r * p r ≤ PrI e h)
      ∧ PrI e h ≤ ∑ r ∈ Icc 1 n, c r * p r
      ∧ (∀ r ∈ Icc 1 n, PrI e h ≤ 1 - c r * (1 - p r)) :=
  ⟨fun r _ => bound57_lo (a r) e h (c r) (p r) (hcr r) (hpr r),
   th_17_r064 a c p e h hc hcr hpr n hn hexh,
   fun r _ => bound57_hi (a r) e h (c r) (p r) hc (hcr r) (hpr r)⟩

/-- **ch17-066 (folio 191) 修正形** (57.3) if the causes are independent it follows from
(57.1) that e/h ⩾ Σ₁ⁿ cᵣpᵣ − Σ₂ⁿ cᵣ[1 − Π₁^{r−1}(1 − c_s)]。「independent」は (57.1) と同じく
相互独立 hmut で。印刷の対独立だけでは下限が e/h を超える: KeynesI_model.model_57_3_printed_fails。 -/
theorem th_17_r066 (a : ℕ → IProp) (c p : ℕ → ℝ) (e h : IProp) (hc : Cons h)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r)
    (n : ℕ) (hn : 1 ≤ n) (hexh : PrI (iand e (nb a n)) h = 0)
    (hmut : ∀ r ∈ Icc 2 n, PrI (nb a (r - 1)) (iand (a r) h) = ∏ s ∈ Ico 1 r, (1 - c s)) :
    PrI e h ≥ ∑ r ∈ Icc 1 n, c r * p r
      - ∑ r ∈ Icc 2 n, c r * (1 - ∏ s ∈ Ico 1 r, (1 - c s)) := by
  have l := th_17_r053 a c p e h hc hcr hpr n hn hexh
  have : ∑ r ∈ Icc 2 n, PrI (iand (iand e (inot (nb a (r - 1)))) (a r)) h
      ≤ ∑ r ∈ Icc 2 n, c r * (1 - ∏ s ∈ Ico 1 r, (1 - c s)) :=
    sum_le_sum (fun r hr => (nterm_bounds a c e h hc r (hcr r) (hmut r hr)).2)
  linarith

/-- (57.4) の一段 (補題): e/aᵣh = 1 なら e N̄ aᵣ/h = cᵣ . N̄/aᵣh (Def. IX・X と (1))。 -/
theorem term57_4_i (N ar e h : IProp) (cr : ℝ) (hc : Cons h) (hcr : PrI ar h = cr)
    (hp1 : PrI e (iand ar h) = 1) :
    PrI (iand (iand e (inot N)) ar) h = cr * (1 - PrI N (iand ar h)) := by
  rw [def_X_left_i, hcr]
  by_cases h0 : cr = 0
  · rw [h0]; ring
  · have hca : Cons (iand ar h) := cons_of_pos ar h (by rw [hcr]; exact h0) hc
    have c1 := th_13_1_i e (iand ar h) hca
    have cN := th_13_1_i N (iand ar h) hca
    rw [hp1] at c1
    have s := def_IX_i (inot N) e (iand ar h)
    have x1 := def_X_left_i (inot N) (inot e) (iand ar h)
    have x2 := def_X_right_i (inot N) e (iand ar h)
    have x3 := def_X_left_i e (inot N) (iand ar h)
    have hne : PrI (inot e) (iand ar h) = 0 := by linarith
    rw [hne, mul_zero] at x1
    have : PrI (iand e (inot N)) (iand ar h) = 1 - PrI N (iand ar h) := by
      rw [x3, ← x2]; linarith
    rw [this]; ring

/-- (57.4) の第 1 行 (ch17-070 の 10d の修正形): p₁ = … = pₙ = 1 と相互独立の下で
e/h = Σ_{r=1}^{n} cᵣ − Σ_{r=2}^{n} cᵣ[1 − Π_{s=1}^{r−1}(1 − c_s)]。 -/
theorem line57_4 (a : ℕ → IProp) (c p : ℕ → ℝ) (e h : IProp) (hc : Cons h)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r)
    (n : ℕ) (hn : 1 ≤ n) (hexh : PrI (iand e (nb a n)) h = 0)
    (hmut : ∀ r ∈ Icc 2 n, PrI (nb a (r - 1)) (iand (a r) h) = ∏ s ∈ Ico 1 r, (1 - c s))
    (h068 : ∀ r ∈ Icc 1 n, p r = 1) :
    PrI e h = ∑ r ∈ Icc 1 n, c r - ∑ r ∈ Icc 2 n, c r * (1 - ∏ s ∈ Ico 1 r, (1 - c s)) := by
  rw [th_17_r053 a c p e h hc hcr hpr n hn hexh]
  have e1 : ∑ r ∈ Icc 1 n, c r * p r = ∑ r ∈ Icc 1 n, c r :=
    sum_congr rfl (fun r hr => by rw [h068 r hr, mul_one])
  have e2 : ∑ r ∈ Icc 2 n, PrI (iand (iand e (inot (nb a (r - 1)))) (a r)) h
      = ∑ r ∈ Icc 2 n, c r * (1 - ∏ s ∈ Ico 1 r, (1 - c s)) := by
    refine sum_congr rfl (fun r hr => ?_)
    have hr1 : r ∈ Icc 1 n := by simp only [mem_Icc] at hr ⊢; omega
    have hp1 : PrI e (iand (a r) h) = 1 := by rw [hpr r, h068 r hr1]
    rw [term57_4_i (nb a (r - 1)) (a r) e h (c r) hc (hcr r) hp1, hmut r hr]
  rw [e1, e2]

/-- (57.4) の第 2 行の代数 (補題): Σ_{r=1}^{n} cᵣ − Σ_{r=2}^{n} cᵣ[1 − Π_{s<r}(1 − c_s)]
= 1 − (1 − c₁)(1 − c₂) … (1 − cₙ) (望遠鏡和)。 -/
theorem telescope57 (c : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ r ∈ Icc 1 n, c r - ∑ r ∈ Icc 2 n, c r * (1 - ∏ s ∈ Ico 1 r, (1 - c s))
      = 1 - ∏ r ∈ Icc 1 n, (1 - c r) := by
  induction n, hn using Nat.le_induction with
  | base =>
      simp only [Icc_self, sum_singleton, prod_singleton,
        show Icc 2 1 = (∅ : Finset ℕ) by rfl, sum_empty]
      ring
  | succ n hn ih =>
      have hI : Ico 1 (n + 1) = Icc 1 n := by
        ext r; simp only [mem_Ico, mem_Icc]; omega
      rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), prod_Icc_succ_top (by omega),
        hI]
      linear_combination ih

/-- **ch17-071 (folio 191) 修正形** (57.4) の第 2 行 = 1 − (1 − c₁)(1 − c₂) … (1 − cₙ):
直前の項との等式 (代数) と、先頭 e/h との等式 (相互独立 hmut の下で)。印刷の対独立だけでは
e/h = 3/4 ≠ 7/8 = 1 − Π(1 − cᵣ): KeynesI_model.model_57_4_printed_fails。 -/
theorem th_17_r071 (a : ℕ → IProp) (c p : ℕ → ℝ) (e h : IProp) (hc : Cons h)
    (hcr : ∀ r, PrI (a r) h = c r) (hpr : ∀ r, PrI e (iand (a r) h) = p r)
    (n : ℕ) (hn : 1 ≤ n) (hexh : PrI (iand e (nb a n)) h = 0)
    (hmut : ∀ r ∈ Icc 2 n, PrI (nb a (r - 1)) (iand (a r) h) = ∏ s ∈ Ico 1 r, (1 - c s))
    (h068 : ∀ r ∈ Icc 1 n, p r = 1) :
    (∑ r ∈ Icc 1 n, c r - ∑ r ∈ Icc 2 n, c r * (1 - ∏ s ∈ Ico 1 r, (1 - c s))
        = 1 - ∏ r ∈ Icc 1 n, (1 - c r))
      ∧ PrI e h = 1 - ∏ r ∈ Icc 1 n, (1 - c r) := by
  have alg := telescope57 c n hn
  exact ⟨alg, by rw [line57_4 a c p e h hc hcr hpr n hn hexh hmut h068, alg]⟩

/-! ### (57.6) (folio 191) -/

/-- **ch17-073 (folio 191)** (57.6) aᵣ/eh = e/aᵣh . aᵣ/h ÷ e/h (Def. X 左右; 除法の但し書き
e/h ≠ 0)。 -/
theorem th_17_r073 (ar e h : IProp) (hE : PrI e h ≠ 0) :
    PrI ar (iand e h) = PrI e (iand ar h) * PrI ar h / PrI e h := by
  have l := def_X_left_i ar e h
  have r := def_X_right_i ar e h
  rw [eq_div_iff hE, ← r, l]

/-- **ch17-074 (folio 191)** = pᵣcᵣ ÷ e/h (直前の項との等式と、先頭 aᵣ/eh との等式)。 -/
theorem th_17_r074 (ar e h : IProp) (cᵣ pᵣ : ℝ) (hE : PrI e h ≠ 0)
    (hcr : PrI ar h = cᵣ) (hpr : PrI e (iand ar h) = pᵣ) :
    PrI e (iand ar h) * PrI ar h / PrI e h = pᵣ * cᵣ / PrI e h
      ∧ PrI ar (iand e h) = pᵣ * cᵣ / PrI e h := by
  refine ⟨by rw [hcr, hpr], ?_⟩
  rw [th_17_r073 ar e h hE, hcr, hpr]

/-! ## 第 17 章 (folio 192–193): (58)–(58.2) — Boole の問題 X

x₁x₂ … x_k を xc x k (左入れ子、k ≥ 1) で書く。Keynes は前提側の並置を二つの順で書く
(ch17-078 は x_s/x_r … x_t t̄h、ch17-081 は xᵣ/t̄x₁ … x_{r−1}h)。本公理系には前提側の置換が
無いので、Boole の暗黙の仮定 (ch17-078 脚注) とその確実側の対応物を、Keynes が使う二つの順で
それぞれ仮定に置く (構造体 Boole58)。

B65 r1 (読み手役の指摘): 旧形 (phase10d の Boole58 と同形; 付録 Boole58_old) の neg078 は
x_s の添字 s を連鎖 x₁ … x_k の中にもとれたので、s = k = 1 で x₁/x₁t̄h = x₁/t̄h となり、
Def. X と x₁x₁/t̄h = x₁/t̄h から q = q² (q = (p − a)/(1 − a)) を強制していた
(boole58_old_degenerate)。a < p < 1 と合わせると前提が矛盾する (boole58_old_inconsistent)。
印刷 (folio 192)「x_s/xᵣ … x_t t̄h = x_s/t̄h」は、本文「if there is no permanent cause the
probability of x_s is not affected by the observations xᵣ, etc.」のとおり x_s が観測
xᵣ … x_t に入らない場合の式なので、連鎖を先頭からの x₁ … x_k にとる本ファイルでは k < s に限る。
印刷の読みは二通りある: (A) 連鎖に入らない後の試行 x_s のすべて (k < s ≤ N; neg078_general・
neg081_general)、(B) Keynes が証明 (ch17-081–082 の xᵣ/t̄x₁ … x_{r−1}h) で使う次の試行
s = k + 1 だけ。構造体には弱い側 (B) を置いて定理をその上で証明し、(A) ⇒ (B) を
neg078_of_general・neg081_of_general で示す。試行の数 N (「observed n times, will occur the
n + 1th」の n + 1) を添え、添字の範囲を 1 ≤ r ≤ N に限る: 範囲を ℕ 全体にとると 0 < q < 1 では
x₁ … x_k/t̄h = q^k がすべての k で正でなければならず、有限の世界集合の上のモデルは作れない
(第 III 部 boole58_satisfiable は N = 3 の 16 世界モデル)。 -/

/-- (58) の前提 (ch17-076 の xᵣ/h = p, t/h = a, xᵣ/th = 1 (1 ≤ r ≤ N) と、Keynes が証明の中で
使う Boole の仮定)。neg078 は ch17-078 の印刷の形を x_s が連鎖 x₁ … x_k に入らない場合
(s = k + 1) に限ったもの、neg081 は同じ仮定の t̄ が先の順 (ch17-081)、certX・certC は確実側の
対応物。 -/
structure Boole58 (x : ℕ → IProp) (t h : IProp) (p a : ℝ) (N : ℕ) : Prop where
  cons : Cons h
  ha1 : a ≠ 1
  hxh : ∀ r, 1 ≤ r → r ≤ N → PrI (x r) h = p
  hta : PrI t h = a
  hxt : ∀ r, 1 ≤ r → r ≤ N → PrI (x r) (iand t h) = 1
  certX : ∀ r k, 1 ≤ r → r ≤ N → 1 ≤ k → k ≤ N → PrI (x r) (iand t (iand (xc x k) h)) = 1
  certC : ∀ k, 1 ≤ k → k ≤ N → PrI (xc x k) (iand t h) = 1
  neg078 : ∀ k, 1 ≤ k → k < N →
    PrI (x (k + 1)) (iand (xc x k) (iand (inot t) h)) = PrI (x (k + 1)) (iand (inot t) h)
  neg081 : ∀ k, 1 ≤ k → k < N →
    PrI (x (k + 1)) (iand (inot t) (iand (xc x k) h)) = PrI (x (k + 1)) (iand (inot t) h)

/-- ch17-078 の印刷の一般形 (読み A): 連鎖 x₁ … x_k に入らない後の試行 x_s (k < s ≤ N) の
すべてについて x_s/x₁ … x_k t̄h = x_s/t̄h。 -/
def neg078_general (x : ℕ → IProp) (t h : IProp) (N : ℕ) : Prop :=
  ∀ s k, 1 ≤ k → k < s → s ≤ N →
    PrI (x s) (iand (xc x k) (iand (inot t) h)) = PrI (x s) (iand (inot t) h)

/-- ch17-081 の順 (t̄ が先) の一般形 (読み A)。 -/
def neg081_general (x : ℕ → IProp) (t h : IProp) (N : ℕ) : Prop :=
  ∀ s k, 1 ≤ k → k < s → s ≤ N →
    PrI (x s) (iand (inot t) (iand (xc x k) h)) = PrI (x s) (iand (inot t) h)

/-- (A) ⇒ (B): 一般形は構造体の欄 neg078 (s = k + 1) を含む。 -/
theorem neg078_of_general {x : ℕ → IProp} {t h : IProp} {N : ℕ} (H : neg078_general x t h N) :
    ∀ k, 1 ≤ k → k < N →
      PrI (x (k + 1)) (iand (xc x k) (iand (inot t) h)) = PrI (x (k + 1)) (iand (inot t) h) :=
  fun k hk hkN => H (k + 1) k hk (by omega) hkN

theorem neg081_of_general {x : ℕ → IProp} {t h : IProp} {N : ℕ} (H : neg081_general x t h N) :
    ∀ k, 1 ≤ k → k < N →
      PrI (x (k + 1)) (iand (inot t) (iand (xc x k) h)) = PrI (x (k + 1)) (iand (inot t) h) :=
  fun k hk hkN => H (k + 1) k hk (by omega) hkN

/-- **ch17-076 (folio 192)** xᵣ/h = p, t/h = a, xᵣ/th = 1 (前提 hxh, hta, hxt) から
x_s/t̄h = (p − a)/(1 − a) (ch17-079 の結論; 但し書き a ≠ 1 = t̄/h ≠ 0)。 -/
theorem th_17_r076 (xs t h : IProp) (p a : ℝ) (hc : Cons h) (ha1 : a ≠ 1)
    (hxh : PrI xs h = p) (hta : PrI t h = a) (hxt : PrI xs (iand t h) = 1) :
    PrI xs (iand (inot t) h) = (p - a) / (1 - a) := by
  have c1 := th_13_1_i t h hc
  have hnt : PrI (inot t) h = 1 - a := by rw [hta] at c1; linarith
  have hnt0 : (1 - a) ≠ 0 := fun h0 => ha1 (by linarith)
  have xl := def_X_left_i xs (inot t) h
  have s := def_IX_i xs t h
  have x2 := def_X_left_i xs t h
  rw [hxt, hta, one_mul] at x2
  rw [hnt] at xl
  rw [eq_div_iff hnt0, ← xl]
  linarith

theorem q58 {x : ℕ → IProp} {t h : IProp} {p a : ℝ} {N : ℕ} (B : Boole58 x t h p a N)
    (s : ℕ) (hs : 1 ≤ s) (hsN : s ≤ N) :
    PrI (x s) (iand (inot t) h) = (p - a) / (1 - a) :=
  th_17_r076 (x s) t h p a B.cons B.ha1 (B.hxh s hs hsN) B.hta (B.hxt s hs hsN)

theorem chain_neg58 {x : ℕ → IProp} {t h : IProp} {p a : ℝ} {N : ℕ} (B : Boole58 x t h p a N) :
    ∀ k, 1 ≤ k → k ≤ N → PrI (xc x k) (iand (inot t) h) = ((p - a) / (1 - a)) ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro h1; rw [pow_one]; exact q58 B 1 le_rfl h1
  | succ k hk ih =>
      intro hkN
      rw [xc_succ x k hk, def_X_right_i, B.neg078 k hk (by omega), q58 B (k + 1) (by omega) hkN,
        ih (by omega), pow_succ]
      ring

/-- **ch17-078 (folio 192)** Boole の仮定 x_s/xᵣ … x_t t̄h = x_s/t̄h (x_s が連鎖に入らない場合;
前提 Boole58.neg078) の下で、(58) の閉形式 x₁…x_k/h = a + (p − a)((p − a)/(1 − a))^{k−1}
(1 ≤ k ≤ N)。(others/tp17x20 とは独立にここで証明する。) -/
theorem th_17_r078 {x : ℕ → IProp} {t h : IProp} {p a : ℝ} {N : ℕ} (B : Boole58 x t h p a N) :
    ∀ k, 1 ≤ k → k ≤ N → PrI (xc x k) h = a + (p - a) * ((p - a) / (1 - a)) ^ (k - 1) := by
  intro k hk hkN
  have s := def_IX_i (xc x k) t h
  have x1 := def_X_left_i (xc x k) t h
  have x2 := def_X_left_i (xc x k) (inot t) h
  have c1 := th_13_1_i t h B.cons
  rw [B.certC k hk hkN, B.hta, one_mul] at x1
  rw [chain_neg58 B k hk hkN] at x2
  have hnt : PrI (inot t) h = 1 - a := by rw [B.hta] at c1; linarith
  rw [hnt] at x2
  have h1a : (1 - a) ≠ 0 := fun h0 => B.ha1 (by linarith)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ] at *
  have : ((p - a) / (1 - a)) ^ j * ((p - a) / (1 - a)) * (1 - a)
      = (p - a) * ((p - a) / (1 - a)) ^ j := by field_simp
  linarith

/-- 補題: yₙ = x₁…xₙ/h ÷ x₁…x_{n−1}/h (n ≥ 2; Def. X 右形; yₙ の約束 ch17-077 は前提 hy)。 -/
theorem y_ratio58 (x : ℕ → IProp) (h : IProp) (y : ℕ → ℝ)
    (hy : ∀ r, 2 ≤ r → PrI (x r) (iand (xc x (r - 1)) h) = y r)
    (n : ℕ) (hn : 2 ≤ n) (hC : PrI (xc x (n - 1)) h ≠ 0) :
    y n = PrI (xc x n) h / PrI (xc x (n - 1)) h := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hC ⊢
  rw [eq_div_iff hC, xc_succ x j (by omega), def_X_right_i]
  have := hy (j + 1) hn
  rw [Nat.add_sub_cancel] at this
  rw [this]

/-- **ch17-086 (folio 193)** y_{n+1} = (a + (p − a)((p − a)/(1 − a))ⁿ) ÷ (a + (p − a)((p − a)/(1 − a))^{n−1})
(1 ≤ n, n + 1 ≤ N; 但し書き x₁…xₙ/h ≠ 0 = y_{n+1} の存在)。 -/
theorem th_17_r086 {x : ℕ → IProp} {t h : IProp} {p a : ℝ} {N : ℕ} (B : Boole58 x t h p a N)
    (y : ℕ → ℝ) (hy : ∀ r, 2 ≤ r → PrI (x r) (iand (xc x (r - 1)) h) = y r)
    (n : ℕ) (hn : 1 ≤ n) (hN : n + 1 ≤ N) (hC : PrI (xc x n) h ≠ 0) :
    y (n + 1) = (a + (p - a) * ((p - a) / (1 - a)) ^ n)
      / (a + (p - a) * ((p - a) / (1 - a)) ^ (n - 1)) := by
  have hr := y_ratio58 x h y hy (n + 1) (by omega) (by rw [Nat.add_sub_cancel]; exact hC)
  rw [Nat.add_sub_cancel] at hr
  rw [hr, th_17_r078 B (n + 1) (by omega) hN, th_17_r078 B n hn (by omega), Nat.add_sub_cancel]

/-- **ch17-087, 088 (folio 193)** (58.1) If p = a (前提 h087), yₙ = 1 (2 ≤ n ≤ N; 但し書き a ≠ 0 は
yₙ の存在 = x₁…x_{n−1}/h ≠ 0、公理 (i))。 -/
theorem th_17_r088 {x : ℕ → IProp} {t h : IProp} {p a : ℝ} {N : ℕ} (B : Boole58 x t h p a N)
    (y : ℕ → ℝ) (hy : ∀ r, 2 ≤ r → PrI (x r) (iand (xc x (r - 1)) h) = y r)
    (h087 : p = a) (ha0 : a ≠ 0) (n : ℕ) (hn : 2 ≤ n) (hN : n ≤ N) : y n = 1 := by
  have hC : PrI (xc x (n - 1)) h ≠ 0 := by
    rw [th_17_r078 B (n - 1) (by omega) (by omega), h087]
    simpa using ha0
  rw [y_ratio58 x h y hy n hn hC, th_17_r078 B n (by omega) hN,
    th_17_r078 B (n - 1) (by omega) (by omega), h087]
  simp [ha0]

/-- **ch17-090, 092 (folio 193)** (58.2) p is always > a and < 1 (前提 h090) のとき
∴ y_{n+1} > yₙ (2 ≤ n, n + 1 ≤ N)。a ≠ 0 は本文 folio 193「so long as a is not zero」の条件
(a = 0 では y_{n+1} = yₙ = p で狭義にならない)。(58.2) の差の分子 a(p − a)q^{n−2}(1 − q)²
(phase7i th_17_58_2_numerator の形) が正。 -/
theorem th_17_r092 {x : ℕ → IProp} {t h : IProp} {p a : ℝ} {N : ℕ} (B : Boole58 x t h p a N)
    (y : ℕ → ℝ) (hy : ∀ r, 2 ≤ r → PrI (x r) (iand (xc x (r - 1)) h) = y r)
    (h090 : a < p ∧ p < 1) (ha0 : 0 < a) (n : ℕ) (hn : 2 ≤ n) (hN : n + 1 ≤ N) :
    y (n + 1) > y n := by
  obtain ⟨hap, hp1⟩ := h090
  have h1a : 0 < 1 - a := by linarith
  have hb : 0 < p - a := by linarith
  have hq0 : 0 < (p - a) / (1 - a) := div_pos hb h1a
  have hq1 : (p - a) / (1 - a) < 1 := by rw [div_lt_one h1a]; linarith
  have F : ∀ k, 0 < a + (p - a) * ((p - a) / (1 - a)) ^ k :=
    fun k => add_pos ha0 (mul_pos hb (pow_pos hq0 k))
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have hC1 : PrI (xc x (j + 1)) h ≠ 0 := by
    rw [th_17_r078 B (j + 1) (by omega) (by omega)]; exact (F _).ne'
  have hC2 : PrI (xc x (j + 2)) h ≠ 0 := by
    rw [th_17_r078 B (j + 2) (by omega) (by omega)]; exact (F _).ne'
  have e1 : y (j + 2) = (a + (p - a) * ((p - a) / (1 - a)) ^ (j + 1))
      / (a + (p - a) * ((p - a) / (1 - a)) ^ j) := by
    have := th_17_r086 B y hy (j + 1) (by omega) (by omega) hC1
    rwa [show j + 1 + 1 = j + 2 by omega, show j + 1 - 1 = j by omega] at this
  have e2 : y (j + 2 + 1) = (a + (p - a) * ((p - a) / (1 - a)) ^ (j + 2))
      / (a + (p - a) * ((p - a) / (1 - a)) ^ (j + 1)) := by
    have := th_17_r086 B y hy (j + 2) (by omega) (by omega) hC2
    rwa [show j + 2 - 1 = j + 1 by omega] at this
  rw [e1, e2, gt_iff_lt, div_lt_div_iff₀ (F j) (F (j + 1))]
  have key : (a + (p - a) * ((p - a) / (1 - a)) ^ (j + 2))
        * (a + (p - a) * ((p - a) / (1 - a)) ^ j)
      - (a + (p - a) * ((p - a) / (1 - a)) ^ (j + 1)) ^ 2
      = a * (p - a) * ((p - a) / (1 - a)) ^ j * (1 - (p - a) / (1 - a)) ^ 2 := by ring
  have pos : 0 < a * (p - a) * ((p - a) / (1 - a)) ^ j * (1 - (p - a) / (1 - a)) ^ 2 :=
    mul_pos (mul_pos (mul_pos ha0 hb) (pow_pos hq0 j)) (pow_pos (by linarith) 2)
  nlinarith [key, pos]

/-! ## 付録: 旧形の前提 Boole58_old (B65 第 1 回、phase10d の Boole58 と同形) が退化していた
ことの記録 (B65 r1)

neg078 の添字 s に範囲が無く、連鎖 x₁ … x_k の中の添字もとれた。s = k = 1 で
x₁/x₁t̄h = x₁/t̄h = q、他方 Def. X (右形) から x₁x₁/t̄h = x₁/x₁t̄h . x₁/t̄h = q²、公理 (iii) から
x₁x₁/t̄h = x₁/t̄h = q。ゆえに q = q²、つまり q ∈ {0, 1} が強制され、(58.2) の a < p < 1
(0 < q < 1) と両立しない。本節の定理は Boole58_old だけを前提にし、本文の定理には使わない。 -/

/-- 旧形 (B65 第 1 回のまま; phase10d の Boole58 と同じ文)。 -/
structure Boole58_old (x : ℕ → IProp) (t h : IProp) (p a : ℝ) : Prop where
  cons : Cons h
  ha1 : a ≠ 1
  hxh : ∀ r, PrI (x r) h = p
  hta : PrI t h = a
  hxt : ∀ r, PrI (x r) (iand t h) = 1
  certX : ∀ r k, 1 ≤ k → PrI (x r) (iand t (iand (xc x k) h)) = 1
  certC : ∀ k, 1 ≤ k → PrI (xc x k) (iand t h) = 1
  neg078 : ∀ s k, 1 ≤ k →
    PrI (x s) (iand (xc x k) (iand (inot t) h)) = PrI (x s) (iand (inot t) h)
  neg081 : ∀ s k, 1 ≤ k →
    PrI (x s) (iand (inot t) (iand (xc x k) h)) = PrI (x s) (iand (inot t) h)

/-- **旧形の退化**: Boole58_old から q = q · q (q = (p − a)/(1 − a))。neg078 の s = k = 1 の
場合と Def. X (右形)、公理 (iii) の x₁x₁ ≡ x₁、cons_of_pos (t̄/h = 1 − a ≠ 0) だけを使う。 -/
theorem boole58_old_degenerate {x : ℕ → IProp} {t h : IProp} {p a : ℝ}
    (B : Boole58_old x t h p a) :
    (p - a) / (1 - a) = (p - a) / (1 - a) * ((p - a) / (1 - a)) := by
  have hq : ∀ s, PrI (x s) (iand (inot t) h) = (p - a) / (1 - a) := fun s =>
    th_17_r076 (x s) t h p a B.cons B.ha1 (B.hxh s) B.hta (B.hxt s)
  have c1 := th_13_1_i t h B.cons
  have hnt : PrI (inot t) h = 1 - a := by rw [B.hta] at c1; linarith
  have hcons : Cons (iand (inot t) h) :=
    cons_of_pos (inot t) h (by rw [hnt]; exact fun h0 => B.ha1 (by linarith)) B.cons
  have idem : PrI (iand (x 1) (x 1)) (iand (inot t) h) = PrI (x 1) (iand (inot t) h) :=
    subst_taut (Form.conj (.var 0) (.var 0)) (.var 0) (fun _ => x 1) _ hcons
      (by intro v; cases h0 : v 0 <;> simp [evalB, h0])
  have X := def_X_right_i (x 1) (x 1) (iand (inot t) h)
  have n := B.neg078 1 1 le_rfl
  change PrI (x 1) (iand (x 1) (iand (inot t) h)) = PrI (x 1) (iand (inot t) h) at n
  rw [idem, n, hq 1] at X
  exact X

/-- **旧形の前提は (58.2) の場合 a < p < 1 と矛盾する**: 0 < q < 1 と q = q² は両立しない。 -/
theorem boole58_old_inconsistent {x : ℕ → IProp} {t h : IProp} {p a : ℝ}
    (B : Boole58_old x t h p a) (h090 : a < p ∧ p < 1) : False := by
  have hq := boole58_old_degenerate B
  have h1a : 0 < 1 - a := by linarith [h090.1, h090.2]
  have hq0 : 0 < (p - a) / (1 - a) := div_pos (by linarith [h090.1]) h1a
  have hq1 : (p - a) / (1 - a) < 1 := by rw [div_lt_one h1a]; linarith [h090.2]
  nlinarith [mul_pos hq0 (sub_pos.mpr hq1)]

end KeynesI

/-! # 第 III 部: 修復版の公理群を満たす有限モデルと、印刷形の反例

phase6c_model と同形: 公理群 13 本を構造 Sys に写し、4 世界 (Fin 4) の相対頻度モデルが
それをすべて満たすことを示す。世界集合を 2 から 4 に増やしたのは、(57.1)(57.3)(57.4) の
対独立の反例 (phase10d の Erratum57 と同じ a₁ = {2, 3}, a₂ = {1, 3}, a₃ = {1, 2}) を
同じモデルの中に置くため。公理群から導ける命題はすべてのモデルで真なので、ここで偽な
命題 ((52)(53) の狭義形、対独立だけからの (57.1)(57.3)(57.4)) は修復版の公理群から導けない。 -/

namespace KeynesI_model

/-! ## 構文 (phase6c.lean と同一の複製) -/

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

/-! ## 公理群の構造化 (phase6c.lean の axiom 宣言の写し) -/

/-- 結合子・確率関係・整合性述語の組。 -/
structure Ops where
  IProp : Type
  iand : IProp → IProp → IProp
  ior  : IProp → IProp → IProp
  inot : IProp → IProp
  iiff : IProp → IProp → IProp
  itrue : IProp
  PrI : IProp → IProp → ℝ
  Cons : IProp → Prop

/-- 構文の解釈 (phase6c.lean の interp と同じ形)。 -/
def Ops.interp (S : Ops) (env : ℕ → S.IProp) : Form → S.IProp
  | .var n    => env n
  | .tru      => S.itrue
  | .fls      => S.inot S.itrue
  | .conj f g => S.iand (S.interp env f) (S.interp env g)
  | .disj f g => S.ior (S.interp env f) (S.interp env g)
  | .neg f    => S.inot (S.interp env f)
  | .iffF f g => S.iiff (S.interp env f) (S.interp env g)

/-- **修復後の公理群** (phase6c.lean の axiom の文をそのまま場に写したもの、13 本)。 -/
structure Sys (S : Ops) : Prop where
  def_IX_i : ∀ p q h, S.PrI (S.iand p (S.inot q)) h + S.PrI (S.iand p q) h = S.PrI p h
  def_X_left_i : ∀ p q h, S.PrI (S.iand p q) h = S.PrI p (S.iand q h) * S.PrI q h
  def_X_right_i : ∀ p q h, S.PrI (S.iand p q) h = S.PrI q (S.iand p h) * S.PrI p h
  def_XI_i : ∀ (P Q R : ℝ), Q ≠ 0 → P * Q = R → P = R / Q
  ax_range_lo_i : ∀ p h, 0 ≤ S.PrI p h
  ax_range_hi_i : ∀ p h, S.PrI p h ≤ 1
  def_VIII_i : ∀ a b h, S.Cons (S.iand a h) → S.Cons (S.iand b h) →
    (S.PrI (S.iiff a b) h = 1 ↔ (S.PrI b (S.iand a h) = 1 ∧ S.PrI a (S.iand b h) = 1))
  def_VIII_i_src : ∀ a b h,
    S.PrI b (S.iand a h) = 1 → S.PrI a (S.iand b h) = 1 → S.PrI (S.iiff a b) h = 1
  ax_iii_taut : ∀ (f : Form) (env : ℕ → S.IProp) (h : S.IProp),
    S.Cons h → Taut f → S.PrI (S.interp env f) h = 1
  cons_true : S.Cons S.itrue
  cons_of_pos_src : ∀ a h, S.Cons (S.iand a h) → S.PrI a h ≠ 0
  cons_of_pos : ∀ a h, S.PrI a h ≠ 0 → S.Cons h → S.Cons (S.iand a h)
  cons_iff_taut : ∀ (f g : Form) (env : ℕ → S.IProp),
    Taut (Form.iffF f g) → (S.Cons (S.interp env f) ↔ S.Cons (S.interp env g))

/-! ## (58) の前提 Boole58 の場への写し (KeynesI.Boole58 と同じ文; B65 r1) -/

/-- x₁x₂ … x_k の場への写し (KeynesI.xc と同じ形)。 -/
def Ops.xc (S : Ops) (x : ℕ → S.IProp) : ℕ → S.IProp
  | 0 => S.itrue
  | 1 => x 1
  | (k + 2) => S.iand (S.xc x (k + 1)) (x (k + 2))

/-- KeynesI.Boole58 の場への写し (欄の文は同じ)。 -/
structure Ops.Boole58 (S : Ops) (x : ℕ → S.IProp) (t h : S.IProp) (p a : ℝ) (N : ℕ) :
    Prop where
  cons : S.Cons h
  ha1 : a ≠ 1
  hxh : ∀ r, 1 ≤ r → r ≤ N → S.PrI (x r) h = p
  hta : S.PrI t h = a
  hxt : ∀ r, 1 ≤ r → r ≤ N → S.PrI (x r) (S.iand t h) = 1
  certX : ∀ r k, 1 ≤ r → r ≤ N → 1 ≤ k → k ≤ N →
    S.PrI (x r) (S.iand t (S.iand (S.xc x k) h)) = 1
  certC : ∀ k, 1 ≤ k → k ≤ N → S.PrI (S.xc x k) (S.iand t h) = 1
  neg078 : ∀ k, 1 ≤ k → k < N →
    S.PrI (x (k + 1)) (S.iand (S.xc x k) (S.iand (S.inot t) h))
      = S.PrI (x (k + 1)) (S.iand (S.inot t) h)
  neg081 : ∀ k, 1 ≤ k → k < N →
    S.PrI (x (k + 1)) (S.iand (S.inot t) (S.iand (S.xc x k) h))
      = S.PrI (x (k + 1)) (S.iand (S.inot t) h)

/-- 読み A (KeynesI.neg078_general の写し)。 -/
def Ops.neg078_general (S : Ops) (x : ℕ → S.IProp) (t h : S.IProp) (N : ℕ) : Prop :=
  ∀ s k, 1 ≤ k → k < s → s ≤ N →
    S.PrI (x s) (S.iand (S.xc x k) (S.iand (S.inot t) h)) = S.PrI (x s) (S.iand (S.inot t) h)

/-- 読み A、t̄ が先の順 (KeynesI.neg081_general の写し)。 -/
def Ops.neg081_general (S : Ops) (x : ℕ → S.IProp) (t h : S.IProp) (N : ℕ) : Prop :=
  ∀ s k, 1 ≤ k → k < s → s ≤ N →
    S.PrI (x s) (S.iand (S.inot t) (S.iand (S.xc x k) h)) = S.PrI (x s) (S.iand (S.inot t) h)

/-! ## 有限モデル (世界 n 個の相対頻度モデル; n は後で 4 と 16 にとる) -/

/-- 命題 = 世界 (Fin n) の集合。 -/
abbrev M (n : ℕ) := Finset (Fin n)

variable {n : ℕ}

def mand (p q : M n) : M n := p ∩ q
def mor  (p q : M n) : M n := p ∪ q
def mnot (p : M n) : M n := pᶜ
def miff (p q : M n) : M n := (p ∩ q) ∪ (pᶜ ∩ qᶜ)
def mtrue : M n := Finset.univ

/-- 条件付き相対頻度。h.card = 0 のときは 0 と約定。 -/
noncomputable def pr (p h : M n) : ℝ :=
  if h.card = 0 then 0 else ((p ∩ h).card : ℝ) / h.card

/-- 整合性 = 充足可能性。 -/
def Cons (h : M n) : Prop := h.Nonempty

/-! ### 基本補題 -/

theorem pr_of_card_zero {p h : M n} (hh : h.card = 0) : pr p h = 0 := by
  simp [pr, hh]

theorem pr_of_card_ne_zero {p h : M n} (hh : h.card ≠ 0) :
    pr p h = ((p ∩ h).card : ℝ) / h.card := by
  simp [pr, hh]

theorem cons_iff_card {h : M n} : Cons h ↔ h.card ≠ 0 :=
  Finset.card_ne_zero.symm

/-- 前提が整合なとき、確実 ⟺ 前提が結論を含む。 -/
theorem pr_eq_one_iff {p h : M n} (hh : h.card ≠ 0) : pr p h = 1 ↔ h ⊆ p := by
  have hpos : (0 : ℝ) < h.card := by exact_mod_cast Nat.pos_of_ne_zero hh
  rw [pr_of_card_ne_zero hh, div_eq_one_iff_eq hpos.ne']
  constructor
  · intro H
    have hc : (p ∩ h).card = h.card := by exact_mod_cast H
    have e : p ∩ h = h := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hc.ge
    exact Finset.inter_eq_right.mp e
  · intro H
    rw [Finset.inter_eq_right.mpr H]

/-- 確実ならば h.card ≠ 0 (約定 0 ≠ 1)。 -/
theorem card_ne_zero_of_pr_eq_one {p h : M n} (H : pr p h = 1) : h.card ≠ 0 := by
  intro hh
  rw [pr_of_card_zero hh] at H
  exact zero_ne_one H

theorem card_ne_zero_of_inter {a h : M n} (hc : (a ∩ h).card ≠ 0) : h.card ≠ 0 := by
  intro hh
  apply hc
  exact Nat.eq_zero_of_le_zero (hh ▸ Finset.card_le_card Finset.inter_subset_right)

/-- Def. VIII の集合論的中身: h ⊆ (a ≡ b) ⟺ (a ∩ h ⊆ b ∧ b ∩ h ⊆ a)。 -/
theorem subset_miff_iff (a b h : M n) :
    h ⊆ miff a b ↔ (a ∩ h ⊆ b ∧ b ∩ h ⊆ a) := by
  simp only [miff, Finset.subset_iff, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
  constructor
  · intro H
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · rcases H hw.2 with ⟨_, hb⟩ | ⟨hna, _⟩
      · exact hb
      · exact absurd hw.1 hna
    · rcases H hw.2 with ⟨ha, _⟩ | ⟨_, hnb⟩
      · exact ha
      · exact absurd hw.1 hnb
  · rintro ⟨H1, H2⟩ w hw
    by_cases ha : w ∈ a
    · exact Or.inl ⟨ha, H1 ⟨ha, hw⟩⟩
    · exact Or.inr ⟨ha, fun hb => ha (H2 ⟨hb, hw⟩)⟩

/-! ### 各公理の成立 (公理の文をそのまま命題として証明) -/

theorem model_def_IX_i (p q h : M n) :
    pr (mand p (mnot q)) h + pr (mand p q) h = pr p h := by
  by_cases hh : h.card = 0
  · simp [pr, hh]
  · have key : (mand (mand p (mnot q)) h).card + (mand (mand p q) h).card
        = (mand p h).card := by
      have e1 : mand (mand p q) h = (mand p h).filter (fun w => w ∈ q) := by
        ext w; simp [mand, Finset.mem_filter]; tauto
      have e2 : mand (mand p (mnot q)) h = (mand p h).filter (fun w => ¬ w ∈ q) := by
        ext w; simp [mand, mnot, Finset.mem_filter]; tauto
      rw [e1, e2, add_comm]
      exact Finset.card_filter_add_card_filter_not _
    simp only [pr, if_neg hh]
    rw [← add_div]
    congr 1
    exact_mod_cast key

theorem model_def_X_left_i (p q h : M n) :
    pr (mand p q) h = pr p (mand q h) * pr q h := by
  by_cases hh : h.card = 0
  · simp [pr, hh]
  by_cases hqh : (mand q h).card = 0
  · have hz : (mand (mand p q) h).card = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [← hqh]
      apply Finset.card_le_card
      intro w hw
      simp only [mand, Finset.mem_inter] at hw ⊢
      exact ⟨hw.1.2, hw.2⟩
    simp only [pr, if_neg hh, if_pos hqh]
    simp [mand] at hz
    simp [mand, hz]
  · simp only [mand] at hqh
    have hpos : (0 : ℝ) < h.card := by exact_mod_cast Nat.pos_of_ne_zero hh
    have hqpos : (0 : ℝ) < (q ∩ h).card := by exact_mod_cast Nat.pos_of_ne_zero hqh
    simp only [pr, mand, if_neg hh, if_neg hqh, Finset.inter_assoc]
    field_simp

theorem model_def_X_right_i (p q h : M n) :
    pr (mand p q) h = pr q (mand p h) * pr p h := by
  have e : mand p q = mand q p := by simp [mand, Finset.inter_comm]
  rw [e]
  exact model_def_X_left_i q p h

theorem model_def_XI_i (P Q R : ℝ) (hQ : Q ≠ 0) : P * Q = R → P = R / Q :=
  fun H => (eq_div_iff hQ).mpr H

theorem model_ax_range_lo_i (p h : M n) : 0 ≤ pr p h := by
  unfold pr
  split_ifs
  · exact le_refl 0
  · positivity

theorem model_ax_range_hi_i (p h : M n) : pr p h ≤ 1 := by
  by_cases hh : h.card = 0
  · simp [pr, hh]
  · have hpos : (0 : ℝ) < h.card := by exact_mod_cast Nat.pos_of_ne_zero hh
    rw [pr_of_card_ne_zero hh, div_le_one hpos]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right

theorem model_def_VIII_i (a b h : M n) (hca : Cons (mand a h)) (hcb : Cons (mand b h)) :
    pr (miff a b) h = 1 ↔ (pr b (mand a h) = 1 ∧ pr a (mand b h) = 1) := by
  have hca' : (mand a h).card ≠ 0 := cons_iff_card.mp hca
  have hcb' : (mand b h).card ≠ 0 := cons_iff_card.mp hcb
  have hh : h.card ≠ 0 := card_ne_zero_of_inter hca'
  rw [pr_eq_one_iff hh, pr_eq_one_iff hca', pr_eq_one_iff hcb']
  exact subset_miff_iff a b h

theorem model_def_VIII_i_src (a b h : M n) :
    pr b (mand a h) = 1 → pr a (mand b h) = 1 → pr (miff a b) h = 1 := by
  intro H1 H2
  have hca' := card_ne_zero_of_pr_eq_one H1
  have hcb' := card_ne_zero_of_pr_eq_one H2
  have hh : h.card ≠ 0 := card_ne_zero_of_inter hca'
  rw [pr_eq_one_iff hca'] at H1
  rw [pr_eq_one_iff hcb'] at H2
  rw [pr_eq_one_iff hh]
  exact (subset_miff_iff a b h).mpr ⟨H1, H2⟩

/-- 有限モデルの結合子の組。 -/
noncomputable def finOps (n : ℕ) : Ops where
  IProp := M n
  iand := mand
  ior := mor
  inot := mnot
  iiff := miff
  itrue := mtrue
  PrI := pr
  Cons := Cons

/-- 構文の有限モデル解釈。 -/
def finInterp (env : ℕ → M n) : Form → M n
  | .var n    => env n
  | .tru      => mtrue
  | .fls      => mnot mtrue
  | .conj f g => mand (finInterp env f) (finInterp env g)
  | .disj f g => mor (finInterp env f) (finInterp env g)
  | .neg f    => mnot (finInterp env f)
  | .iffF f g => miff (finInterp env f) (finInterp env g)

theorem finOps_interp (env : ℕ → M n) (f : Form) : (finOps n).interp env f = finInterp env f := by
  induction f with
  | var n => rfl
  | tru => rfl
  | fls => rfl
  | conj f g ihf ihg => simp only [Ops.interp]; rw [ihf, ihg]; rfl
  | disj f g ihf ihg => simp only [Ops.interp]; rw [ihf, ihg]; rfl
  | neg f ihf => simp only [Ops.interp]; rw [ihf]; rfl
  | iffF f g ihf ihg => simp only [Ops.interp]; rw [ihf, ihg]; rfl

theorem mem_finInterp (env : ℕ → M n) (f : Form) (w : Fin n) :
    w ∈ finInterp env f ↔ evalB (fun n => decide (w ∈ env n)) f = true := by
  induction f with
  | var n => simp [finInterp, evalB]
  | tru => simp [finInterp, evalB, mtrue]
  | fls => simp [finInterp, evalB, mtrue, mnot]
  | conj f g ihf ihg => simp [finInterp, evalB, mand, ihf, ihg]
  | disj f g ihf ihg => simp [finInterp, evalB, mor, ihf, ihg]
  | neg f ihf => simp [finInterp, evalB, mnot, ihf]
  | iffF f g ihf ihg =>
    simp only [finInterp, evalB, miff, Finset.mem_union, Finset.mem_inter, Finset.mem_compl,
      ihf, ihg]
    cases evalB (fun n => decide (w ∈ env n)) f <;> cases evalB (fun n => decide (w ∈ env n)) g <;>
      simp

theorem model_ax_iii_taut (f : Form) (env : ℕ → M n) (h : M n) (hc : Cons h) (ht : Taut f) :
    pr (finInterp env f) h = 1 := by
  rw [pr_eq_one_iff (cons_iff_card.mp hc)]
  intro w _
  rw [mem_finInterp]
  exact ht _

theorem model_cons_true [NeZero n] : Cons (mtrue : M n) := Finset.univ_nonempty

theorem model_cons_of_pos_src (a h : M n) : Cons (mand a h) → pr a h ≠ 0 := by
  intro hca
  have hca' : (mand a h).card ≠ 0 := cons_iff_card.mp hca
  have hh : h.card ≠ 0 := card_ne_zero_of_inter hca'
  rw [pr_of_card_ne_zero hh]
  have hpos : (0 : ℝ) < (a ∩ h).card := by
    exact_mod_cast Nat.pos_of_ne_zero hca'
  have hhpos : (0 : ℝ) < h.card := by exact_mod_cast Nat.pos_of_ne_zero hh
  exact (div_pos hpos hhpos).ne'

theorem model_cons_of_pos (a h : M n) : pr a h ≠ 0 → Cons h → Cons (mand a h) := by
  intro hne _
  rw [cons_iff_card]
  intro hz
  apply hne
  by_cases hh : h.card = 0
  · exact pr_of_card_zero hh
  · rw [pr_of_card_ne_zero hh]
    simp only [mand] at hz
    simp [hz]

theorem model_cons_iff_taut (f g : Form) (env : ℕ → M n) (ht : Taut (Form.iffF f g)) :
    Cons (finInterp env f) ↔ Cons (finInterp env g) := by
  have e : finInterp env f = finInterp env g := by
    ext w
    rw [mem_finInterp, mem_finInterp]
    have H := ht (fun n => decide (w ∈ env n))
    simp only [evalB, beq_iff_eq] at H
    rw [H]
  rw [e]

/-- **世界 n 個の有限モデルは修復後の公理群をすべて満たす** (n ≥ 1; ⊤ が整合であるため)。 -/
theorem finSys (n : ℕ) [NeZero n] : Sys (finOps n) where
  def_IX_i := model_def_IX_i
  def_X_left_i := model_def_X_left_i
  def_X_right_i := model_def_X_right_i
  def_XI_i := model_def_XI_i
  ax_range_lo_i := model_ax_range_lo_i
  ax_range_hi_i := model_ax_range_hi_i
  def_VIII_i := model_def_VIII_i
  def_VIII_i_src := model_def_VIII_i_src
  ax_iii_taut := fun f env h hc ht => by
    show pr ((finOps n).interp env f) h = 1
    rw [finOps_interp]
    exact model_ax_iii_taut f env h hc ht
  cons_true := model_cons_true
  cons_of_pos_src := model_cons_of_pos_src
  cons_of_pos := model_cons_of_pos
  cons_iff_taut := fun f g env ht => by
    show Cons ((finOps n).interp env f) ↔ Cons ((finOps n).interp env g)
    rw [finOps_interp, finOps_interp]
    exact model_cons_iff_taut f g env ht

/-! ## 値の計算 -/

theorem pr_eq (p h : M n) (k l : ℕ) (hk : (p ∩ h).card = k) (hl : h.card = l) (hl0 : l ≠ 0) :
    pr p h = (k : ℝ) / l := by
  rw [pr_of_card_ne_zero (by rw [hl]; exact hl0), hk, hl]

theorem pr_top : pr (mtrue : M 4) (mtrue : M 4) = 1 := by
  rw [pr_eq (mtrue : M 4) (mtrue : M 4) 4 4 (by decide) (by decide) (by norm_num)]; norm_num

/-! ## (52)(53) の印刷形 (狭義の不等号) の反例: x = y = h = ⊤ で等号 -/

/-- **ch15-041 (52) の等号の場合**: x₁ = x₂ = ⊤ で x₁x₂/h = x₁/h + x₂/h − 1 (両辺 1)。 -/
theorem model_52_eq :
    pr (mand (mtrue : M 4) (mtrue : M 4)) (mtrue : M 4) = pr (mtrue : M 4) (mtrue : M 4) + pr (mtrue : M 4) (mtrue : M 4) - 1 := by
  rw [pr_eq (mand (mtrue : M 4) (mtrue : M 4)) (mtrue : M 4) 4 4 (by decide) (by decide) (by norm_num), pr_top]
  norm_num

/-- **ch15-044, 045 (53) の等号の場合**: x = y = ⊤ で xy/h + x̄ȳ/h = x/h − y/h + 1 (両辺 1)。 -/
theorem model_53_eq :
    pr (mand (mtrue : M 4) (mtrue : M 4)) (mtrue : M 4) + pr (mand (mnot (mtrue : M 4)) (mnot (mtrue : M 4))) (mtrue : M 4)
      = pr (mtrue : M 4) (mtrue : M 4) - pr (mtrue : M 4) (mtrue : M 4) + 1 := by
  rw [pr_eq (mand (mtrue : M 4) (mtrue : M 4)) (mtrue : M 4) 4 4 (by decide) (by decide) (by norm_num),
    pr_eq (mand (mnot (mtrue : M 4)) (mnot (mtrue : M 4))) (mtrue : M 4) 0 4 (by decide) (by decide) (by norm_num), pr_top]
  norm_num

/-- **(52) の狭義形は修復版の公理群から導けない** (Lean 内部の非導出性): 公理群 Sys を満たす
任意の構造で x₁x₂/h > x₁/h + x₂/h − 1、という主張は偽。 -/
theorem not_52_strict :
    ¬ ∀ (S : Ops), Sys S → ∀ x y h : S.IProp, S.Cons h →
      S.PrI (S.iand x y) h > S.PrI x h + S.PrI y h - 1 := by
  intro H
  have s := H (finOps 4) (finSys 4) (mtrue : M 4) (mtrue : M 4) (mtrue : M 4) model_cons_true
  change pr (mand (mtrue : M 4) (mtrue : M 4)) (mtrue : M 4) > pr (mtrue : M 4) (mtrue : M 4) + pr (mtrue : M 4) (mtrue : M 4) - 1 at s
  rw [model_52_eq] at s
  exact lt_irrefl _ s

/-- **(53) 第 1 の狭義形は導けない**: xy/h + x̄ȳ/h < x/h − y/h + 1 は偽の場合がある。 -/
theorem not_53_strict :
    ¬ ∀ (S : Ops), Sys S → ∀ x y h : S.IProp, S.Cons h →
      S.PrI (S.iand x y) h + S.PrI (S.iand (S.inot x) (S.inot y)) h
        < S.PrI x h - S.PrI y h + 1 := by
  intro H
  have s := H (finOps 4) (finSys 4) (mtrue : M 4) (mtrue : M 4) (mtrue : M 4) model_cons_true
  change pr (mand (mtrue : M 4) (mtrue : M 4)) (mtrue : M 4) + pr (mand (mnot (mtrue : M 4)) (mnot (mtrue : M 4))) (mtrue : M 4)
    < pr (mtrue : M 4) (mtrue : M 4) - pr (mtrue : M 4) (mtrue : M 4) + 1 at s
  rw [model_53_eq] at s
  exact lt_irrefl _ s

/-- **(53) 第 2 の狭義形は導けない**: xy/h + x̄ȳ/h < y/h − x/h + 1 も同じ場合で偽。 -/
theorem not_53_strict_second :
    ¬ ∀ (S : Ops), Sys S → ∀ x y h : S.IProp, S.Cons h →
      S.PrI (S.iand x y) h + S.PrI (S.iand (S.inot x) (S.inot y)) h
        < S.PrI y h - S.PrI x h + 1 := by
  intro H
  have s := H (finOps 4) (finSys 4) (mtrue : M 4) (mtrue : M 4) (mtrue : M 4) model_cons_true
  change pr (mand (mtrue : M 4) (mtrue : M 4)) (mtrue : M 4) + pr (mand (mnot (mtrue : M 4)) (mnot (mtrue : M 4))) (mtrue : M 4)
    < pr (mtrue : M 4) (mtrue : M 4) - pr (mtrue : M 4) (mtrue : M 4) + 1 at s
  rw [model_53_eq] at s
  exact lt_irrefl _ s

/-! ## (57.1)(57.3)(57.4) の対独立の反例 (folio 190–191)

phase10d の Erratum57 と同じ: a₁ = {2, 3}, a₂ = {1, 3}, a₃ = {1, 2} (a₃ は a₁ と a₂ の
排他的論理和)、e = a₁ ∨ a₂ ∨ a₃、h = ⊤。印刷の (57.1) の前提 aᵣ/a_sh = aᵣ/h (r ≠ s) は
すべて成り立つが、相互独立 ā₁ā₂/a₃h = (1 − c₁)(1 − c₂) は成り立たない。 -/

def A1 : M 4 := {2, 3}
def A2 : M 4 := {1, 3}
def A3 : M 4 := {1, 2}
/-- e = a₁ ∨ a₂ ∨ a₃ (原因のどれかがあれば事象は必ず生じる: pᵣ = 1)。 -/
def E57 : M 4 := A1 ∪ A2 ∪ A3
/-- ā₁ā₂ (nb a 2 の対応物)。 -/
def N2 : M 4 := mand (mnot A1) (mnot A2)
/-- ā₁ā₂ā₃ (nb a 3 の対応物)。 -/
def N3 : M 4 := mand N2 (mnot A3)

theorem vA1 : pr A1 mtrue = 1 / 2 := by
  rw [pr_eq A1 mtrue 2 4 (by decide) (by decide) (by norm_num)]; norm_num
theorem vA2 : pr A2 mtrue = 1 / 2 := by
  rw [pr_eq A2 mtrue 2 4 (by decide) (by decide) (by norm_num)]; norm_num
theorem vA3 : pr A3 mtrue = 1 / 2 := by
  rw [pr_eq A3 mtrue 2 4 (by decide) (by decide) (by norm_num)]; norm_num
theorem vA1A2 : pr A1 (mand A2 mtrue) = 1 / 2 := by
  rw [pr_eq A1 (mand A2 mtrue) 1 2 (by decide) (by decide) (by norm_num)]; norm_num
theorem vA2A1 : pr A2 (mand A1 mtrue) = 1 / 2 := by
  rw [pr_eq A2 (mand A1 mtrue) 1 2 (by decide) (by decide) (by norm_num)]; norm_num
theorem vA1A3 : pr A1 (mand A3 mtrue) = 1 / 2 := by
  rw [pr_eq A1 (mand A3 mtrue) 1 2 (by decide) (by decide) (by norm_num)]; norm_num
theorem vA3A1 : pr A3 (mand A1 mtrue) = 1 / 2 := by
  rw [pr_eq A3 (mand A1 mtrue) 1 2 (by decide) (by decide) (by norm_num)]; norm_num
theorem vA2A3 : pr A2 (mand A3 mtrue) = 1 / 2 := by
  rw [pr_eq A2 (mand A3 mtrue) 1 2 (by decide) (by decide) (by norm_num)]; norm_num
theorem vA3A2 : pr A3 (mand A2 mtrue) = 1 / 2 := by
  rw [pr_eq A3 (mand A2 mtrue) 1 2 (by decide) (by decide) (by norm_num)]; norm_num
theorem vN2A3 : pr N2 (mand A3 mtrue) = 0 := by
  rw [pr_eq N2 (mand A3 mtrue) 0 2 (by decide) (by decide) (by norm_num)]; norm_num
theorem vE : pr E57 mtrue = 3 / 4 := by
  rw [pr_eq E57 mtrue 3 4 (by decide) (by decide) (by norm_num)]; norm_num
theorem vEA1 : pr E57 (mand A1 mtrue) = 1 := by
  rw [pr_eq E57 (mand A1 mtrue) 2 2 (by decide) (by decide) (by norm_num)]; norm_num
theorem vEA2 : pr E57 (mand A2 mtrue) = 1 := by
  rw [pr_eq E57 (mand A2 mtrue) 2 2 (by decide) (by decide) (by norm_num)]; norm_num
theorem vEA3 : pr E57 (mand A3 mtrue) = 1 := by
  rw [pr_eq E57 (mand A3 mtrue) 2 2 (by decide) (by decide) (by norm_num)]; norm_num
theorem vEN3 : pr (mand E57 N3) mtrue = 0 := by
  rw [pr_eq (mand E57 N3) mtrue 0 4 (by decide) (by decide) (by norm_num)]; norm_num
/-- m₂ = e/‾(ā₁)a₂h = 1。 -/
theorem vM2 : pr E57 (mand (mnot (mnot A1)) (mand A2 mtrue)) = 1 := by
  rw [pr_eq E57 (mand (mnot (mnot A1)) (mand A2 mtrue)) 1 1 (by decide) (by decide) (by norm_num)]
  norm_num
/-- m₃ = e/‾(ā₁ā₂)a₃h = 1。 -/
theorem vM3 : pr E57 (mand (mnot N2) (mand A3 mtrue)) = 1 := by
  rw [pr_eq E57 (mand (mnot N2) (mand A3 mtrue)) 2 2 (by decide) (by decide) (by norm_num)]
  norm_num

/-- **ch17-056 の前提はこのモデルで成り立つ**: 印刷の対独立 aᵣ/a_sh = aᵣ/h (r ≠ s) の 6 本。
一方 ā₁ā₂/a₃h = 0 ≠ 1/4 = (1 − c₁)(1 − c₂) で、th_17_r061 の前提 hmut (相互独立) は r = 3 で
成り立たない。 -/
theorem model_57_pairwise_only :
    (pr A1 (mand A2 mtrue) = pr A1 mtrue ∧ pr A2 (mand A1 mtrue) = pr A2 mtrue
      ∧ pr A1 (mand A3 mtrue) = pr A1 mtrue ∧ pr A3 (mand A1 mtrue) = pr A3 mtrue
      ∧ pr A2 (mand A3 mtrue) = pr A2 mtrue ∧ pr A3 (mand A2 mtrue) = pr A3 mtrue)
    ∧ pr N2 (mand A3 mtrue) = 0 ∧ (1 - pr A1 mtrue) * (1 - pr A2 mtrue) = 1 / 4 := by
  rw [vA1A2, vA2A1, vA1A3, vA3A1, vA2A3, vA3A2, vN2A3, vA1, vA2, vA3]
  norm_num

/-- **ch17-061 印刷形の反駁** (57.1): 網羅 eā₁ā₂ā₃/h = 0、p₁ = p₂ = p₃ = 1、m₂ = m₃ = 1 と
対独立 (model_57_pairwise_only) の下で、e/h = 3/4 だが印刷の右辺
Σ₁³ cᵣpᵣ − Σ₂³ cᵣ[1 − Π_{s<r}(1 − c_s)] mᵣ = 7/8。 -/
theorem model_57_1_printed_fails :
    pr (mand E57 N3) mtrue = 0
    ∧ pr E57 (mand A1 mtrue) = 1 ∧ pr E57 (mand A2 mtrue) = 1 ∧ pr E57 (mand A3 mtrue) = 1
    ∧ pr E57 (mand (mnot (mnot A1)) (mand A2 mtrue)) = 1
    ∧ pr E57 (mand (mnot N2) (mand A3 mtrue)) = 1
    ∧ pr E57 mtrue = 3 / 4
    ∧ (pr A1 mtrue * pr E57 (mand A1 mtrue) + pr A2 mtrue * pr E57 (mand A2 mtrue)
          + pr A3 mtrue * pr E57 (mand A3 mtrue))
        - (pr A2 mtrue * (1 - (1 - pr A1 mtrue))
              * pr E57 (mand (mnot (mnot A1)) (mand A2 mtrue))
          + pr A3 mtrue * (1 - (1 - pr A1 mtrue) * (1 - pr A2 mtrue))
              * pr E57 (mand (mnot N2) (mand A3 mtrue))) = 7 / 8
    ∧ pr E57 mtrue
        ≠ (pr A1 mtrue * pr E57 (mand A1 mtrue) + pr A2 mtrue * pr E57 (mand A2 mtrue)
          + pr A3 mtrue * pr E57 (mand A3 mtrue))
        - (pr A2 mtrue * (1 - (1 - pr A1 mtrue))
              * pr E57 (mand (mnot (mnot A1)) (mand A2 mtrue))
          + pr A3 mtrue * (1 - (1 - pr A1 mtrue) * (1 - pr A2 mtrue))
              * pr E57 (mand (mnot N2) (mand A3 mtrue))) := by
  rw [vEN3, vEA1, vEA2, vEA3, vM2, vM3, vE, vA1, vA2, vA3]
  norm_num

/-- **ch17-066 印刷形の反駁** (57.3): 対独立だけでは印刷の下限
Σ₁³ cᵣpᵣ − Σ₂³ cᵣ[1 − Π_{s<r}(1 − c_s)] = 7/8 が e/h = 3/4 を超える。 -/
theorem model_57_3_printed_fails :
    (pr A1 mtrue * pr E57 (mand A1 mtrue) + pr A2 mtrue * pr E57 (mand A2 mtrue)
          + pr A3 mtrue * pr E57 (mand A3 mtrue))
        - (pr A2 mtrue * (1 - (1 - pr A1 mtrue))
          + pr A3 mtrue * (1 - (1 - pr A1 mtrue) * (1 - pr A2 mtrue))) = 7 / 8
    ∧ ¬ ((pr A1 mtrue * pr E57 (mand A1 mtrue) + pr A2 mtrue * pr E57 (mand A2 mtrue)
          + pr A3 mtrue * pr E57 (mand A3 mtrue))
        - (pr A2 mtrue * (1 - (1 - pr A1 mtrue))
          + pr A3 mtrue * (1 - (1 - pr A1 mtrue) * (1 - pr A2 mtrue))) ≤ pr E57 mtrue) := by
  rw [vEA1, vEA2, vEA3, vE, vA1, vA2, vA3]
  norm_num

/-- **ch17-071 印刷形の反駁** (57.4): p₁ = p₂ = p₃ = 1 と対独立の下で、
e/h = 3/4 だが 1 − (1 − c₁)(1 − c₂)(1 − c₃) = 7/8。 -/
theorem model_57_4_printed_fails :
    1 - (1 - pr A1 mtrue) * (1 - pr A2 mtrue) * (1 - pr A3 mtrue) = 7 / 8
    ∧ pr E57 mtrue ≠ 1 - (1 - pr A1 mtrue) * (1 - pr A2 mtrue) * (1 - pr A3 mtrue) := by
  rw [vE, vA1, vA2, vA3]
  norm_num

/-! ## (58) の直した前提 Boole58 を満たす 16 世界モデル (B65 r1; 充足可能性)

世界 w : Fin 16。w < 8 は t (恒久的原因あり) の世界で、そこでは x₁, x₂, x₃ が全部真。
w ≥ 8 は t̄ の世界で、x₁, x₂, x₃ はそれぞれ w − 8 の 2⁰, 2¹, 2² の桁 (独立な 3 つの硬貨)。
h = ⊤、N = 3 (試行 x₁, x₂, x₃)。t/h = 8/16 = 1/2 = a、xᵣ/h = 12/16 = 3/4 = p、
q = (p − a)/(1 − a) = 1/2、x_s/x₁ … x_k t̄h = 1/2 = x_s/t̄h (k < s ≤ 3)。
旧形 (Boole58_old) はこのモデルで成り立たない (x₁/x₁t̄h = 1 ≠ 1/2 = x₁/t̄h)。 -/

def T16 : M 16 := {0, 1, 2, 3, 4, 5, 6, 7}
def X1 : M 16 := {0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15}
def X2 : M 16 := {0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 14, 15}
def X3 : M 16 := {0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15}
/-- 試行の列 (1 ≤ r ≤ 3 だけ使う; 他の添字は t に置く)。 -/
def xB : ℕ → M 16
  | 1 => X1
  | 2 => X2
  | 3 => X3
  | _ => T16

/-- 確実性の場合: 前提が結論に含まれる (pr_eq_one_iff の decide 版)。 -/
theorem pr_one_of_subset {p h : M 16} (hh : h.card ≠ 0) (hs : h ⊆ p) : pr p h = 1 :=
  (pr_eq_one_iff hh).mpr hs

/-- **直した前提はこのモデルで成り立つ** (N = 3, p = 3/4, a = 1/2)。 -/
theorem model_boole58 : (finOps 16).Boole58 xB T16 mtrue (3 / 4) (1 / 2) 3 where
  cons := Finset.univ_nonempty
  ha1 := by norm_num
  hxh := by
    intro r hr hrN
    interval_cases r
    · show pr X1 mtrue = 3 / 4
      rw [pr_eq X1 mtrue 12 16 (by decide) (by decide) (by norm_num)]; norm_num
    · show pr X2 mtrue = 3 / 4
      rw [pr_eq X2 mtrue 12 16 (by decide) (by decide) (by norm_num)]; norm_num
    · show pr X3 mtrue = 3 / 4
      rw [pr_eq X3 mtrue 12 16 (by decide) (by decide) (by norm_num)]; norm_num
  hta := by
    show pr T16 mtrue = 1 / 2
    rw [pr_eq T16 mtrue 8 16 (by decide) (by decide) (by norm_num)]; norm_num
  hxt := by
    intro r hr hrN
    interval_cases r
    · exact pr_one_of_subset (p := X1) (h := mand T16 mtrue) (by decide) (by decide)
    · exact pr_one_of_subset (p := X2) (h := mand T16 mtrue) (by decide) (by decide)
    · exact pr_one_of_subset (p := X3) (h := mand T16 mtrue) (by decide) (by decide)
  certX := by
    intro r k hr hrN hk hkN
    interval_cases r <;> interval_cases k
    · exact pr_one_of_subset (p := X1) (h := mand T16 (mand X1 mtrue)) (by decide) (by decide)
    · exact pr_one_of_subset (p := X1) (h := mand T16 (mand (mand X1 X2) mtrue))
        (by decide) (by decide)
    · exact pr_one_of_subset (p := X1) (h := mand T16 (mand (mand (mand X1 X2) X3) mtrue))
        (by decide) (by decide)
    · exact pr_one_of_subset (p := X2) (h := mand T16 (mand X1 mtrue)) (by decide) (by decide)
    · exact pr_one_of_subset (p := X2) (h := mand T16 (mand (mand X1 X2) mtrue))
        (by decide) (by decide)
    · exact pr_one_of_subset (p := X2) (h := mand T16 (mand (mand (mand X1 X2) X3) mtrue))
        (by decide) (by decide)
    · exact pr_one_of_subset (p := X3) (h := mand T16 (mand X1 mtrue)) (by decide) (by decide)
    · exact pr_one_of_subset (p := X3) (h := mand T16 (mand (mand X1 X2) mtrue))
        (by decide) (by decide)
    · exact pr_one_of_subset (p := X3) (h := mand T16 (mand (mand (mand X1 X2) X3) mtrue))
        (by decide) (by decide)
  certC := by
    intro k hk hkN
    interval_cases k
    · exact pr_one_of_subset (p := X1) (h := mand T16 mtrue) (by decide) (by decide)
    · exact pr_one_of_subset (p := mand X1 X2) (h := mand T16 mtrue) (by decide) (by decide)
    · exact pr_one_of_subset (p := mand (mand X1 X2) X3) (h := mand T16 mtrue)
        (by decide) (by decide)
  neg078 := by
    intro k hk hkN
    interval_cases k
    · show pr X2 (mand X1 (mand (mnot T16) mtrue)) = pr X2 (mand (mnot T16) mtrue)
      rw [pr_eq X2 (mand X1 (mand (mnot T16) mtrue)) 2 4 (by decide) (by decide) (by norm_num),
        pr_eq X2 (mand (mnot T16) mtrue) 4 8 (by decide) (by decide) (by norm_num)]
      norm_num
    · show pr X3 (mand (mand X1 X2) (mand (mnot T16) mtrue)) = pr X3 (mand (mnot T16) mtrue)
      rw [pr_eq X3 (mand (mand X1 X2) (mand (mnot T16) mtrue)) 1 2 (by decide) (by decide)
          (by norm_num),
        pr_eq X3 (mand (mnot T16) mtrue) 4 8 (by decide) (by decide) (by norm_num)]
      norm_num
  neg081 := by
    intro k hk hkN
    interval_cases k
    · show pr X2 (mand (mnot T16) (mand X1 mtrue)) = pr X2 (mand (mnot T16) mtrue)
      rw [pr_eq X2 (mand (mnot T16) (mand X1 mtrue)) 2 4 (by decide) (by decide) (by norm_num),
        pr_eq X2 (mand (mnot T16) mtrue) 4 8 (by decide) (by decide) (by norm_num)]
      norm_num
    · show pr X3 (mand (mnot T16) (mand (mand X1 X2) mtrue)) = pr X3 (mand (mnot T16) mtrue)
      rw [pr_eq X3 (mand (mnot T16) (mand (mand X1 X2) mtrue)) 1 2 (by decide) (by decide)
          (by norm_num),
        pr_eq X3 (mand (mnot T16) mtrue) 4 8 (by decide) (by decide) (by norm_num)]
      norm_num

/-- 読み A (一般形 k < s ≤ 3) もこのモデルで成り立つ: 残る場合は (s, k) = (3, 1)。 -/
theorem model_neg078_general : (finOps 16).neg078_general xB T16 mtrue 3 := by
  intro s k hk hks hsN
  interval_cases s <;> interval_cases k
  · exact model_boole58.neg078 1 le_rfl (by norm_num)
  · show pr X3 (mand X1 (mand (mnot T16) mtrue)) = pr X3 (mand (mnot T16) mtrue)
    rw [pr_eq X3 (mand X1 (mand (mnot T16) mtrue)) 2 4 (by decide) (by decide) (by norm_num),
      pr_eq X3 (mand (mnot T16) mtrue) 4 8 (by decide) (by decide) (by norm_num)]
    norm_num
  · exact model_boole58.neg078 2 (by norm_num) (by norm_num)

theorem model_neg081_general : (finOps 16).neg081_general xB T16 mtrue 3 := by
  intro s k hk hks hsN
  interval_cases s <;> interval_cases k
  · exact model_boole58.neg081 1 le_rfl (by norm_num)
  · show pr X3 (mand (mnot T16) (mand X1 mtrue)) = pr X3 (mand (mnot T16) mtrue)
    rw [pr_eq X3 (mand (mnot T16) (mand X1 mtrue)) 2 4 (by decide) (by decide) (by norm_num),
      pr_eq X3 (mand (mnot T16) mtrue) 4 8 (by decide) (by decide) (by norm_num)]
    norm_num
  · exact model_boole58.neg081 2 (by norm_num) (by norm_num)

/-- **直した前提 Boole58 は 0 < q < 1 で充足可能**: 修復版の公理群 13 本をすべて満たす
16 世界モデルの上に、N = 3, p = 3/4, a = 1/2 (q = 1/2、a < p < 1) の Boole58 があり、
読み A の一般形 (neg078_general・neg081_general) も成り立つ。 -/
theorem boole58_satisfiable :
    ∃ (S : Ops), Sys S ∧ ∃ (x : ℕ → S.IProp) (t h : S.IProp) (p a : ℝ) (N : ℕ),
      S.Boole58 x t h p a N ∧ S.neg078_general x t h N ∧ S.neg081_general x t h N
        ∧ a < p ∧ p < 1 ∧ 0 < (p - a) / (1 - a) ∧ (p - a) / (1 - a) < 1 :=
  ⟨finOps 16, finSys 16, xB, T16, (mtrue : M 16), 3 / 4, 1 / 2, 3, model_boole58,
    model_neg078_general, model_neg081_general, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- **旧形はこのモデルで成り立たない**: s = k = 1 の場合 x₁/x₁t̄h = 1 ≠ 1/2 = x₁/t̄h
(退化 q = q² の反対側からの確認)。 -/
theorem model_old_neg078_fails :
    pr X1 (mand X1 (mand (mnot T16) mtrue)) ≠ pr X1 (mand (mnot T16) mtrue) := by
  rw [pr_eq X1 (mand X1 (mand (mnot T16) mtrue)) 4 4 (by decide) (by decide) (by norm_num),
    pr_eq X1 (mand (mnot T16) mtrue) 4 8 (by decide) (by decide) (by norm_num)]
  norm_num

end KeynesI_model

/-! ## 監査クエリ (Phase 10l) -/

-- 第 15 章
#print axioms KeynesI.th_15_r031
#print axioms KeynesI.th_15_r032
#print axioms KeynesI.th_15_51_i
#print axioms KeynesI.th_15_r041
#print axioms KeynesI.th_15_r041_strict_fails
#print axioms KeynesI.th_15_r044
#print axioms KeynesI.th_15_r045
#print axioms KeynesI.th_15_r044_strict_fails
#print axioms KeynesI.th_15_r045_strict_fails
#print axioms KeynesI.th_15_r049
-- 第 16 章
#print axioms KeynesI.th_16_r002
-- 第 17 章 (57)
#print axioms KeynesI.th_17_r053
#print axioms KeynesI.th_17_r055
#print axioms KeynesI.th_17_r056
#print axioms KeynesI.th_17_r056_n2
#print axioms KeynesI.th_17_r061
#print axioms KeynesI.th_17_r062
#print axioms KeynesI.th_17_r063
#print axioms KeynesI.th_17_r064
#print axioms KeynesI.th_17_r065
#print axioms KeynesI.th_17_r066
#print axioms KeynesI.th_17_r071
#print axioms KeynesI.th_17_r073
#print axioms KeynesI.th_17_r074
-- 第 17 章 (58)
#print axioms KeynesI.th_17_r076
#print axioms KeynesI.th_17_r078
#print axioms KeynesI.th_17_r086
#print axioms KeynesI.th_17_r088
#print axioms KeynesI.th_17_r092
-- (58) の前提の読み A ⇒ B と、旧形の退化 (B65 r1)
#print axioms KeynesI.neg078_of_general
#print axioms KeynesI.neg081_of_general
#print axioms KeynesI.boole58_old_degenerate
#print axioms KeynesI.boole58_old_inconsistent
-- 有限モデル (修復版の公理群の成立と、印刷形の反例)
#print axioms KeynesI_model.finSys
#print axioms KeynesI_model.model_52_eq
#print axioms KeynesI_model.model_53_eq
#print axioms KeynesI_model.not_52_strict
#print axioms KeynesI_model.not_53_strict
#print axioms KeynesI_model.not_53_strict_second
#print axioms KeynesI_model.model_57_pairwise_only
#print axioms KeynesI_model.model_57_1_printed_fails
#print axioms KeynesI_model.model_57_3_printed_fails
#print axioms KeynesI_model.model_57_4_printed_fails
-- (58) の直した前提の充足可能性 (16 世界モデル; B65 r1)
#print axioms KeynesI_model.model_boole58
#print axioms KeynesI_model.model_neg078_general
#print axioms KeynesI_model.model_neg081_general
#print axioms KeynesI_model.boole58_satisfiable
#print axioms KeynesI_model.model_old_neg078_fails
