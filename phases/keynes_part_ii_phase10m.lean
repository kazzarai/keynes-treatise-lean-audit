/-
# Keynes (1921) *A Treatise on Probability* Part II — Lean 4 Phase 10m
#
# 第13章 (16) の証明の行 ch13-117 (folio 142、「by (1.3),」の行) について、印刷の字面の形を調べる。
#
# ## 頁の印刷
#   原寸画像 img_all/hires/folio_142.png の枠 560 660 920 780。h₁ の上に短いバーがあり、
#   長い横線は h₁ の字の右 (添字 1 の上) から始まって h₂ を越え、斜線の上まで延びる。
#   字面どおりに読めば h̄₁ と h̄₂ の連言で、行は「∴ h̄₁h̄₂/h = 1」になる。
#   導出 (前行 ch13-116 の h̄₁h₂/h = 0 から (1.3) による) が与えるのは h̄₁h₂ の全体の否定で、
#   その形は phase10b の th_13_16_r117 に述べてある (修正形: 横線を h̄₁h₂ の全体に)。
#
# ## このファイルが示すこと
#   1. 字面の形 h̄₁h̄₂/h = 1 が成り立てば、h₁/h = 0 かつ h₂/h = 0 (th_13_16_r117_printed_imp)。
#      したがって h₂/h ≠ 0 のとき字面の形は成り立たない (th_13_16_r117_printed_ne)。
#   2. 字面の形は、(16) の前件 h₁/h₂h = 1 と前行 h̄₁h₂/h = 0 から出ない。
#      公理からの導出 (h₁ = h₂ = h = ⊤ の場合; th_13_16_r117_printed_fails) と、
#      公理群 13 本を満たす 4 世界の有限モデル (KeynesI_model; not_13_16_r117_printed) の両方で示す。
#   3. 同じ有限モデルで、前件・前行・修正形・次の行 ch13-118 は成り立つ (model_13_16_r117)。
#
# ## 公理
#   phase6c (B09 修復後) の KeynesI の公理群をそのまま写す (phase10b の冒頭と同一)。
#   新しい公理は置かない。`Prop → Prop → ℝ` 型の Pr も置かない。
#
# ## 実行方法
#   lake env lean phases/keynes_part_ii_phase10m.lean
-/

import Mathlib

namespace KeynesI

/-! ## 公理群 (phase6c と同一) -/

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
axiom ax_range_hi_i (p h : IProp) : PrI p h ≤ 1

/-- Def. VIII 双条件読み、但し書き付き (phase6c と同一)。 -/
axiom def_VIII_i (a b h : IProp) (hca : Cons (iand a h)) (hcb : Cons (iand b h)) :
    PrI (iiff a b) h = 1 ↔ (PrI b (iand a h) = 1 ∧ PrI a (iand b h) = 1)

/-- Def. VIII 印刷どおり (→ のみ、phase6c と同一)。 -/
axiom def_VIII_i_src (a b h : IProp) :
    PrI b (iand a h) = 1 → PrI a (iand b h) = 1 → PrI (iiff a b) h = 1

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
/-- Def. VI 印刷の向きの対偶 (folio 134)。 -/
axiom cons_of_pos_src (a h : IProp) : Cons (iand a h) → PrI a h ≠ 0
/-- Def. VI の逆向き ((10) folio 140 の用法)。 -/
axiom cons_of_pos (a h : IProp) : PrI a h ≠ 0 → Cons h → Cons (iand a h)
axiom cons_iff_taut (f g : Form) (env : ℕ → IProp) :
    Taut (Form.iffF f g) → (Cons (interp env f) ↔ Cons (interp env g))

/-! ## 補助定理 (phase6c・phase10b の再掲) -/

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

/-- pq/h = 1 ならば p/h = 1 (Def. IX と範囲)。 -/
theorem cert_of_conj_cert_left (p q h : IProp) (H : PrI (iand p q) h = 1) : PrI p h = 1 := by
  have e := def_IX_i p q h
  have l := ax_range_lo_i (iand p (inot q)) h
  have u := ax_range_hi_i p h
  linarith

/-- pq/h = 1 ならば q/h = 1 (Def. X と範囲)。 -/
theorem cert_of_conj_cert_right (p q h : IProp) (H : PrI (iand p q) h = 1) : PrI q h = 1 := by
  have e := def_X_left_i p q h
  rw [H] at e
  have a1 := ax_range_hi_i p (iand q h)
  have b0 := ax_range_lo_i q h
  have b1 := ax_range_hi_i q h
  have m : PrI p (iand q h) * PrI q h ≤ 1 * PrI q h := mul_le_mul_of_nonneg_right a1 b0
  linarith

/-! ## ch13-117 (folio 142): 印刷の字面の形 ∴ h̄₁h̄₂/h = 1

頁では h₁ の上に短いバーがあり、長い横線は添字 1 の上から h₂ を越えて斜線の上まで延びる。
字面どおりの形は h̄₁ と h̄₂ の連言の確率が 1。修正形 (横線を h̄₁h₂ の全体に) は
phase10b の th_13_16_r117。 -/

/-- **ch13-117 字面の形の帰結**: h̄₁h̄₂/h = 1 ならば h₁/h = 0 かつ h₂/h = 0
(h が整合のとき)。 -/
theorem th_13_16_r117_printed_imp (h₁ h₂ h : IProp) (hc : Cons h)
    (hp : PrI (iand (inot h₁) (inot h₂)) h = 1) : PrI h₁ h = 0 ∧ PrI h₂ h = 0 := by
  have n1 := cert_of_conj_cert_left (inot h₁) (inot h₂) h hp
  have n2 := cert_of_conj_cert_right (inot h₁) (inot h₂) h hp
  have c1 := th_13_1_i h₁ h hc
  have c2 := th_13_1_i h₂ h hc
  constructor <;> linarith

/-- **ch13-117 字面の形は h₂/h ≠ 0 のとき成り立たない** (h が整合のとき)。 -/
theorem th_13_16_r117_printed_ne (h₁ h₂ h : IProp) (hc : Cons h) (h2 : PrI h₂ h ≠ 0) :
    PrI (iand (inot h₁) (inot h₂)) h ≠ 1 :=
  fun hp => h2 (th_13_16_r117_printed_imp h₁ h₂ h hc hp).2

/-- **ch13-117 印刷の字面の形の反駁** (公理からの導出): (16) の前件 h₁/h₂h = 1 と
前行 ch13-116 の h̄₁h₂/h = 0 から h̄₁h̄₂/h = 1 は出ない。h₁ = h₂ = h = ⊤ とすると、
前件と前行は成り立ち、h̄₁h̄₂/h = 0。 -/
theorem th_13_16_r117_printed_fails :
    ¬ ∀ (h₁ h₂ h : IProp), Cons h → Cons (iand h₂ h) → PrI h₁ (iand h₂ h) = 1 →
      PrI (iand (inot h₁) h₂) h = 0 → PrI (iand (inot h₁) (inot h₂)) h = 1 := by
  intro H
  have c1 : PrI itrue itrue = 1 := itrue_certain itrue cons_true
  have cc : Cons (iand itrue itrue) :=
    cons_of_pos itrue itrue (by rw [c1]; norm_num) cons_true
  have p1 : PrI itrue (iand itrue itrue) = 1 := itrue_certain (iand itrue itrue) cc
  have n0 : PrI (inot itrue) itrue = 0 := by
    have := th_13_1_i itrue itrue cons_true
    linarith
  have z : PrI (iand (inot itrue) itrue) itrue = 0 := by
    rw [def_X_right_i, n0, mul_zero]
  exact th_13_16_r117_printed_ne itrue itrue itrue cons_true (by rw [c1]; norm_num)
    (H itrue itrue itrue cons_true cc p1 z)

end KeynesI

/-! # 公理群を満たす有限モデルと、ch13-117 の字面の形

phase6c_model・phase10l と同形: 公理群 13 本を構造 Sys に写し、4 世界 (Fin 4) の相対頻度モデルが
それをすべて満たすことを示す。公理群から導ける命題はすべてのモデルで真なので、このモデルで
偽な命題 ((16) の前件と前行から h̄₁h̄₂/h = 1) は公理群から導けない。 -/

namespace KeynesI_model

open KeynesI (Form evalB Taut)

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

/-! ## 有限モデル (世界 n 個の相対頻度モデル; n は後で 4 にとる) -/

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

/-! ## ch13-117 (folio 142): (16) の証明の行

世界 w : Fin 4、h = ⊤、h₁ = {0, 1, 2}、h₂ = {0, 1} (h₂ ⊆ h₁)。(16) の前件 h₁/h₂h = 1 と
前行 h̄₁h₂/h = 0 が成り立ち、h̄₁h₂ の全体の否定は ⊤ で確率 1、(h₁ + h̄₂)/h = 1。
一方 h̄₁h̄₂ = {3} で、h̄₁h̄₂/h = 1/4。 -/

def H1 : M 4 := {0, 1, 2}
def H2 : M 4 := {0, 1}

theorem consH2 : Cons (mand H2 (mtrue : M 4)) := ⟨0, by decide⟩

/-- (16) の前件 h₁/h₂h = 1。 -/
theorem vH1H2 : pr H1 (mand H2 mtrue) = 1 := by
  rw [pr_eq H1 (mand H2 mtrue) 2 2 (by decide) (by decide) (by norm_num)]; norm_num

/-- 前行 ch13-116: h̄₁h₂/h = 0。 -/
theorem vPrev : pr (mand (mnot H1) H2) mtrue = 0 := by
  rw [pr_eq (mand (mnot H1) H2) mtrue 0 4 (by decide) (by decide) (by norm_num)]; norm_num

/-- 修正形 (横線を h̄₁h₂ の全体に): (h̄₁h₂ の全体の否定)/h = 1。 -/
theorem vCor : pr (mnot (mand (mnot H1) H2)) mtrue = 1 := by
  rw [pr_eq (mnot (mand (mnot H1) H2)) mtrue 4 4 (by decide) (by decide) (by norm_num)]; norm_num

/-- 次の行 ch13-118: (h₁ + h̄₂)/h = 1。 -/
theorem vNext : pr (mor H1 (mnot H2)) mtrue = 1 := by
  rw [pr_eq (mor H1 (mnot H2)) mtrue 4 4 (by decide) (by decide) (by norm_num)]; norm_num

/-- 字面の形の左辺: h̄₁h̄₂/h = 1/4。 -/
theorem vPrinted : pr (mand (mnot H1) (mnot H2)) mtrue = 1 / 4 := by
  rw [pr_eq (mand (mnot H1) (mnot H2)) mtrue 1 4 (by decide) (by decide) (by norm_num)]; norm_num

/-- **ch13-117 のモデルでの値**: (16) の前件 h₁/h₂h = 1、前行 h̄₁h₂/h = 0、修正形
(h̄₁h₂ の全体の否定)/h = 1、次の行 (h₁ + h̄₂)/h = 1 は成り立ち、字面の形の左辺は
h̄₁h̄₂/h = 1/4 ≠ 1。 -/
theorem model_13_16_r117 :
    pr H1 (mand H2 mtrue) = 1
    ∧ pr (mand (mnot H1) H2) mtrue = 0
    ∧ pr (mnot (mand (mnot H1) H2)) mtrue = 1
    ∧ pr (mor H1 (mnot H2)) mtrue = 1
    ∧ pr (mand (mnot H1) (mnot H2)) mtrue = 1 / 4
    ∧ pr (mand (mnot H1) (mnot H2)) mtrue ≠ 1 := by
  rw [vH1H2, vPrev, vCor, vNext, vPrinted]
  norm_num

/-- **ch13-117 の字面の形は公理群から導けない** (Lean 内部の非導出性): 公理群 Sys を満たす
任意の構造で、(16) の前件 h₁/h₂h = 1 と前行 h̄₁h₂/h = 0 から h̄₁h̄₂/h = 1、という主張は偽。 -/
theorem not_13_16_r117_printed :
    ¬ ∀ (S : Ops), Sys S → ∀ h₁ h₂ h : S.IProp, S.Cons h → S.Cons (S.iand h₂ h) →
      S.PrI h₁ (S.iand h₂ h) = 1 → S.PrI (S.iand (S.inot h₁) h₂) h = 0 →
      S.PrI (S.iand (S.inot h₁) (S.inot h₂)) h = 1 := by
  intro H
  have s := H (finOps 4) (finSys 4) H1 H2 (mtrue : M 4) model_cons_true consH2 vH1H2 vPrev
  change pr (mand (mnot H1) (mnot H2)) mtrue = 1 at s
  rw [vPrinted] at s
  norm_num at s

end KeynesI_model

namespace KeynesI

/-! ## KeynesI の公理群は `Sys` を満たす (公理と欄の対応の機械検査) -/

/-- KeynesI の組 (公理 IProp, iand, ior, inot, iiff, itrue, PrI, Cons)。 -/
noncomputable def keynesOps : KeynesI_model.Ops :=
  ⟨IProp, iand, ior, inot, iiff, itrue, PrI, Cons⟩

theorem keynesOps_interp (env : ℕ → IProp) (f : Form) :
    keynesOps.interp env f = interp env f := by
  induction f with
  | var i => rfl
  | tru => rfl
  | fls => rfl
  | conj f g ihf ihg => simp only [KeynesI_model.Ops.interp]; rw [ihf, ihg]; rfl
  | disj f g ihf ihg => simp only [KeynesI_model.Ops.interp]; rw [ihf, ihg]; rfl
  | neg f ihf => simp only [KeynesI_model.Ops.interp]; rw [ihf]; rfl
  | iffF f g ihf ihg => simp only [KeynesI_model.Ops.interp]; rw [ihf, ihg]; rfl

/-- **`Sys` の 13 欄と本ファイルの 13 本の公理の対応に欠けが無い**: KeynesI の組は、各欄を
同名の公理ちょうど一つで埋めて `Sys` を満たす。 -/
theorem keynesSys : KeynesI_model.Sys keynesOps where
  def_IX_i := def_IX_i
  def_X_left_i := def_X_left_i
  def_X_right_i := def_X_right_i
  def_XI_i := def_XI_i
  ax_range_lo_i := ax_range_lo_i
  ax_range_hi_i := ax_range_hi_i
  def_VIII_i := def_VIII_i
  def_VIII_i_src := def_VIII_i_src
  ax_iii_taut := fun f env h hc ht => by
    rw [keynesOps_interp]
    exact ax_iii_taut f env h hc ht
  cons_true := cons_true
  cons_of_pos_src := cons_of_pos_src
  cons_of_pos := cons_of_pos
  cons_iff_taut := fun f g env ht => by
    rw [keynesOps_interp, keynesOps_interp]
    exact cons_iff_taut f g env ht

/-- **二つの反駁の言明が同じ形であることの検査**: KeynesI の組は `Sys` を満たすので、
not_13_16_r117_printed が否定している主張を KeynesI の組に当てると、
th_13_16_r117_printed_fails が否定している主張になる。 -/
theorem th_13_16_r117_printed_of_sys
    (H : ∀ (S : KeynesI_model.Ops), KeynesI_model.Sys S → ∀ h₁ h₂ h : S.IProp, S.Cons h →
      S.Cons (S.iand h₂ h) → S.PrI h₁ (S.iand h₂ h) = 1 → S.PrI (S.iand (S.inot h₁) h₂) h = 0 →
      S.PrI (S.iand (S.inot h₁) (S.inot h₂)) h = 1) :
    ∀ (h₁ h₂ h : IProp), Cons h → Cons (iand h₂ h) → PrI h₁ (iand h₂ h) = 1 →
      PrI (iand (inot h₁) h₂) h = 0 → PrI (iand (inot h₁) (inot h₂)) h = 1 :=
  fun h₁ h₂ h => H keynesOps keynesSys h₁ h₂ h

end KeynesI

/-! ## 監査クエリ (Phase 10m) -/

#print axioms KeynesI.th_13_1_i
#print axioms KeynesI.cert_of_conj_cert_left
#print axioms KeynesI.cert_of_conj_cert_right
#print axioms KeynesI.th_13_16_r117_printed_imp
#print axioms KeynesI.th_13_16_r117_printed_ne
#print axioms KeynesI.th_13_16_r117_printed_fails
#print axioms KeynesI_model.finSys
#print axioms KeynesI_model.model_13_16_r117
#print axioms KeynesI_model.not_13_16_r117_printed
#print axioms KeynesI.keynesSys
#print axioms KeynesI.th_13_16_r117_printed_of_sys
