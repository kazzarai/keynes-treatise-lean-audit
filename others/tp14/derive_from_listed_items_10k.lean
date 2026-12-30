/-
# others/tp14/derive_from_listed_items_10k.lean — 第 14 章の (24.2)・(24.4)・(24.6)・(44.1) は、
# 挙げた項目の言明だけを前提にして導けるか (B95)

**Keynes の式の検証そのものではなく、報告者が足した定理。台帳の行は無く、判定数にも数えない。**
phase10k の定理 th_14_r011 ((24.2)、folio 144)・th_14_r016 ((24.4) 第 2 行、folio 145)・th_14_r019
((24.6)、folio 145)・th_14_r155 ((44.1)、folio 151) と**同じ型**の言明を、項目の言明だけを仮定に置いて
証明する。法則の公理 (def_IX_i・def_X_left_i・def_X_right_i・ax_range_lo_i・ax_range_hi_i・ax_iii_taut・
cons_of_pos_src・cons_of_pos・cons_iff_taut) と、それに依る補題・定理は証明に使わない。要る項目は
どれも、その項目の宣言の型 (全称のまま) を仮定に置く (`type_of% @名前`)。使うのは、仮定、Lean の論理、
実数の算術 (Mathlib)、定義の展開、記号の宣言 (IProp・iand・ior・inot・iiff・itrue・PrI・Cons) だけ。
末尾の run_cmd が、置いた定理のそれぞれについて (1) 型が「仮定の言明 → 目標の定理の型」に構文上一致する
こと、(2) 依存公理が Lean 標準の 3 本と記号の宣言だけであること、(3) どの仮定の束縛変数が証明項に
現れるか、を検査する。

## 構成
  § 0 phase10k に無い項目の言明の写し ((8)・(19) は phase10j、(44)・(24.4) 第 1 行は phase10c)
  § 1 (iii.)・(19)・(24.1) から出る三つの段 (補完の式、否定が恒真な式の 0、恒真な同値の両辺の等しさ)
  § 2 (24.2)   § 3 (24.4)   § 4 (24.6)   § 5 (44.1)
  § 6 写した言明が phase10k の公理から証明できること、仮定を phase10k の宣言で埋めた形
  § 7 仮定をみたして式をみたさない構造 (導けないことの証明)
  § 8 検査 (run_cmd)

## 実行方法
  bash tools/check_all.sh others/tp14/derive_from_listed_items_10k.lean
-/

import phases.keynes_part_ii_phase10k

/-! ## § 0 phase10k に無い項目の言明の写し -/

namespace KeynesI

/-- phases/keynes_part_ii_phase10c.lean 1023 行の定義 `coef1` の写し ((44) の {ab}; phase10k に無い)。
phase10c と phase10k は同時に import できないので、同じ名前で置く。 -/
noncomputable def coef1 (X h : IProp) : ℝ := PrI X h / PrI X h

end KeynesI

namespace TP14.Derive

open KeynesI

/-- (8) 前半 If a/h = 0, ab/h = 0 (folio 140、台帳 ch13-049・050)。
phases/keynes_part_ii_phase10j.lean 279 行 `th_13_r050` の文の写し。 -/
def Stmt8a : Prop := ∀ (a b h : IProp), PrI a h = 0 → PrI (iand a b) h = 0

/-- (8) 後半 a/bh = 0 if bh is not inconsistent (folio 140、台帳 ch13-049・051)。
phases/keynes_part_ii_phase10j.lean 286 行 `th_13_r051` の文の写し。 -/
def Stmt8b : Prop :=
  ∀ (a b h : IProp), PrI a h = 0 → Cons (iand b h) → PrI a (iand b h) = 0

/-- (19) aā/h = 0 (folio 142、台帳 ch13-138)。
phases/keynes_part_ii_phase10j.lean 450 行 `th_13_r138` の文の写し。 -/
def Stmt19 : Prop := ∀ (a h : IProp), Cons h → PrI (iand a (inot a)) h = 0

/-- (44) {aʰb} . {ab} = {aʰb} (folio 151、台帳 ch14-152)。
phases/keynes_part_ii_phase10c.lean 1143 行 `th_14_r152` の文の写し。 -/
def Stmt44a : Prop := ∀ (a b h : IProp), coef2 a b h * coef1 (iand a b) h = coef2 a b h

/-- (44) For ab/h = {ab}ab/h (folio 151、台帳 ch14-153)。
phases/keynes_part_ii_phase10c.lean 1150 行 `th_14_r153` の文の写し。 -/
def Stmt44b : Prop :=
  ∀ (a b h : IProp), PrI (iand a b) h = coef1 (iand a b) h * PrI (iand a b) h

/-- (44) we may put {ab} = 1 (folio 151、台帳 ch14-154)。
phases/keynes_part_ii_phase10c.lean 1157 行 `th_14_r154` の文の写し。 -/
def Stmt44c : Prop := ∀ (a b h : IProp), PrI (iand a b) h ≠ 0 → coef1 (iand a b) h = 1

/-- (24.4) 第 1 行 (a + b + c)/h = (a + b)/h + c/h − (ac + bc)/h (folio 145、台帳 ch14-015)。
phases/keynes_part_ii_phase10c.lean 358 行 `th_14_r015` の文の写し。 -/
def Stmt24_4_line1 : Prop :=
  ∀ (a b c h : IProp), Cons h →
    PrI (ior (ior a b) c) h
      = PrI (ior a b) h + PrI c h - PrI (ior (iand a c) (iand b c)) h

local notation "v₀" => Form.var 0
local notation "v₁" => Form.var 1
local notation "v₂" => Form.var 2

/-! ## § 1 (iii.)・(19)・(24.1) から出る三つの段

頁は (iii.) で得た同値 ab + āb ≡ b を確率の等式に移す段に番号を挙げていない (folio 144)。その段を、
挙げた項目 (iii.)・(19)・(24.1) だけから出す。`ax_iii_taut` の型は式 f について全称なので、頁に印刷
された同値のほかの恒真式 (g + ḡ、f + ḡ、f ḡ の否定) にも当てはめる。 -/

/-- a/h + ā/h = 1。(iii.) を a + ā に、(19)、(24.1)。 -/
theorem compl_from_iii_19_24_1 (h_iii : type_of% @ax_iii_taut) (h19 : Stmt19)
    (h24_1 : type_of% @th_14_r010) (x h : IProp) (hc : Cons h) :
    PrI x h + PrI (inot x) h = 1 := by
  have t : PrI (ior x (inot x)) h = 1 :=
    h_iii (Form.disj v₀ (Form.neg v₀)) (fun _ => x) h hc
      (by intro v; cases h0 : v 0 <;> simp [evalB, h0])
  have e := h24_1 x (inot x) h hc (h19 x h hc)
  linarith

/-- 否定が恒真な式の確率は 0。(iii.) を否定に、上の補完の式。 -/
theorem zero_from_iii_19_24_1 (h_iii : type_of% @ax_iii_taut) (h19 : Stmt19)
    (h24_1 : type_of% @th_14_r010) (f : Form) (env : ℕ → IProp) (h : IProp) (hc : Cons h)
    (ht : Taut (Form.neg f)) : PrI (interp env f) h = 0 := by
  have h1 : PrI (inot (interp env f)) h = 1 := h_iii (Form.neg f) env h hc ht
  have h2 := compl_from_iii_19_24_1 h_iii h19 h24_1 (interp env f) h hc
  linarith

/-- 恒真な同値 f ≡ g の両辺は同じ確率。(iii.) を f + ḡ に、f ḡ/h = 0、(24.1)、補完の式。 -/
theorem subst_from_iii_19_24_1 (h_iii : type_of% @ax_iii_taut) (h19 : Stmt19)
    (h24_1 : type_of% @th_14_r010) (f g : Form) (env : ℕ → IProp) (h : IProp) (hc : Cons h)
    (ht : Taut (Form.iffF f g)) : PrI (interp env f) h = PrI (interp env g) h := by
  have t1 : PrI (ior (interp env f) (inot (interp env g))) h = 1 :=
    h_iii (Form.disj f (Form.neg g)) env h hc (by
      intro v
      have hv := ht v
      simp only [evalB] at hv ⊢
      revert hv
      cases evalB v f <;> cases evalB v g <;> simp)
  have z : PrI (iand (interp env f) (inot (interp env g))) h = 0 :=
    zero_from_iii_19_24_1 h_iii h19 h24_1 (Form.conj f (Form.neg g)) env h hc (by
      intro v
      have hv := ht v
      simp only [evalB] at hv ⊢
      revert hv
      cases evalB v f <;> cases evalB v g <;> simp)
  have e := h24_1 _ _ h hc z
  have c := compl_from_iii_19_24_1 h_iii h19 h24_1 (interp env g) h hc
  linarith

/-- (24) からは (24.1) の言明が出る (算術だけ)。 -/
theorem f24_1_from_24 (h24 : type_of% @th_24_i) : type_of% @th_14_r010 := by
  intro a b h hc hexcl
  have e := h24 a b h hc
  linarith

/-! ## § 2 (24.2) ab/h + āb/h = b/h (folio 144、台帳 ch14-011)

頁の導出 (台帳 ch14-012・013): 「since ab + āb ≡ b by (iii.), and aāb/h = 0 by (19) and (8).」 -/

/-- (24.2) を (iii.)・(19)・(24.1) から。b/h = (ab + āb)/h (恒真な同値)、(ab)(āb)/h = 0 (否定が恒真)、
(24.1)。(8) と (24) は使わない。 -/
theorem f24_2_from_iii_19_24_1 (h_iii : type_of% @ax_iii_taut) (h19 : Stmt19)
    (h24_1 : type_of% @th_14_r010) : type_of% @th_14_r011 := by
  intro a b h hc
  have e1 : PrI (ior (iand a b) (iand (inot a) b)) h = PrI b h :=
    subst_from_iii_19_24_1 h_iii h19 h24_1
      (Form.disj (Form.conj v₀ v₁) (Form.conj (Form.neg v₀) v₁)) v₁ (env3 a b a) h hc (by taut3)
  have z : PrI (iand (iand a b) (iand (inot a) b)) h = 0 :=
    zero_from_iii_19_24_1 h_iii h19 h24_1
      (Form.conj (Form.conj v₀ v₁) (Form.conj (Form.neg v₀) v₁)) (env3 a b a) h hc (by taut3)
  have e2 := h24_1 (iand a b) (iand (inot a) b) h hc z
  linarith

/-- (24.2) を (iii.)・(19)・(24) から ((24.1) の代わりに (24))。 -/
theorem f24_2_from_iii_19_24 (h_iii : type_of% @ax_iii_taut) (h19 : Stmt19)
    (h24 : type_of% @th_24_i) : type_of% @th_14_r011 :=
  f24_2_from_iii_19_24_1 h_iii h19 (f24_1_from_24 h24)

/-- (24.2) を (iii.)・(8) 前半・(19)・(24.1) から、頁の段の順に寄せて。第 2 段 aāb/h = 0 は頁どおり
(19) と (8) から ((aā)b の形)。第 1 段の同値 ab + āb ≡ b は、この組では確率 1 の言明としては使えず
(確率 1 の同値から等式へ移す (12) が組に無い)、恒真な同値の両辺の等しさ (§ 1) として使う。 -/
theorem f24_2_from_iii_8_19_24_1 (h_iii : type_of% @ax_iii_taut) (h8a : Stmt8a) (h19 : Stmt19)
    (h24_1 : type_of% @th_14_r010) : type_of% @th_14_r011 := by
  intro a b h hc
  -- 頁の第 2 段: aāb/h = 0  by (19) and (8)
  have s2 : PrI (iand (iand a (inot a)) b) h = 0 := h8a (iand a (inot a)) b h (h19 a h hc)
  -- 印刷に無い段: (ab)(āb)/h = (aā)b/h
  have s4 : PrI (iand (iand a b) (iand (inot a) b)) h = PrI (iand (iand a (inot a)) b) h :=
    subst_from_iii_19_24_1 h_iii h19 h24_1
      (Form.conj (Form.conj v₀ v₁) (Form.conj (Form.neg v₀) v₁))
      (Form.conj (Form.conj v₀ (Form.neg v₀)) v₁) (env3 a b a) h hc (by taut3)
  -- 印刷に無い段: (24.1) に ab と āb を入れる
  have s5 := h24_1 (iand a b) (iand (inot a) b) h hc (by rw [s4, s2])
  -- 頁の第 1 段: ab + āb ≡ b  by (iii.)  (等式へ移す段は § 1)
  have s3 : PrI (ior (iand a b) (iand (inot a) b)) h = PrI b h :=
    subst_from_iii_19_24_1 h_iii h19 h24_1
      (Form.disj (Form.conj v₀ v₁) (Form.conj (Form.neg v₀) v₁)) v₁ (env3 a b a) h hc (by taut3)
  linarith

set_option linter.unusedVariables false in
/-- (24.2) を組ア (公理 (iii.)・(8) の 2 本・(19)・(24)・(24.1)) の全部を仮定に置いて。証明は上の定理
そのもので、(8) 後半と (24) の仮定は証明項に現れない (§ 8 の検査)。 -/
theorem f24_2_from_A (h_iii : type_of% @ax_iii_taut) (h8a : Stmt8a) (h8b : Stmt8b) (h19 : Stmt19)
    (h24 : type_of% @th_24_i) (h24_1 : type_of% @th_14_r010) : type_of% @th_14_r011 :=
  f24_2_from_iii_8_19_24_1 h_iii h8a h19 h24_1

/-- (24.2) の頁の段の順に沿った導出 (folio 144)。組アに (12) (`th_12_i_short`) を足し、(24) を外した組
(iii.)・(8) 前半・(19)・(12)・(24.1) から。(iii.) に渡す式は 2 つだけ: 頁に印刷された ab + āb ≡ b と、
印刷に無い (ab)(āb) ≡ (aā)b。 -/
theorem f24_2_page_from_iii_8_19_12_24_1 (h_iii : type_of% @ax_iii_taut) (h8a : Stmt8a)
    (h19 : Stmt19) (h12 : type_of% @th_12_i_short) (h24_1 : type_of% @th_14_r010) :
    type_of% @th_14_r011 := by
  intro a b h hc
  -- 頁の第 1 段: since ab + āb ≡ b  by (iii.)
  have s1 : PrI (iiff (ior (iand a b) (iand (inot a) b)) b) h = 1 :=
    h_iii (Form.iffF (Form.disj (Form.conj v₀ v₁) (Form.conj (Form.neg v₀) v₁)) v₁)
      (env3 a b a) h hc (by taut3)
  -- 頁の第 2 段: and aāb/h = 0  by (19) and (8)
  have s2 : PrI (iand (iand a (inot a)) b) h = 0 := h8a (iand a (inot a)) b h (h19 a h hc)
  -- 印刷に無い段: 第 1 段を (12) で等式に
  have s3 : PrI (ior (iand a b) (iand (inot a) b)) h = PrI b h := h12 _ _ h hc s1
  -- 印刷に無い段: (ab)(āb) ≡ (aā)b を (iii.) と (12) で
  have s4 : PrI (iand (iand a b) (iand (inot a) b)) h = PrI (iand (iand a (inot a)) b) h :=
    h12 _ _ h hc
      (h_iii (Form.iffF (Form.conj (Form.conj v₀ v₁) (Form.conj (Form.neg v₀) v₁))
        (Form.conj (Form.conj v₀ (Form.neg v₀)) v₁)) (env3 a b a) h hc (by taut3))
  -- 印刷に無い段: (24.1) に ab と āb を入れる
  have s5 := h24_1 (iand a b) (iand (inot a) b) h hc (by rw [s4, s2])
  linarith

/-! ## § 3 (24.4) (folio 145、台帳 ch14-015・016)

頁は (24.4) の導出に番号を挙げていない。 -/

/-- (24.4) 第 2 行を、(24) と「恒真な同値の両辺は同じ確率」から (下の二つの定理が使う段)。 -/
theorem f24_4_of_subst_24
    (hsub : ∀ (f g : Form) (env : ℕ → IProp) (h : IProp), Cons h → Taut (Form.iffF f g) →
      PrI (interp env f) h = PrI (interp env g) h)
    (h24 : type_of% @th_24_i) : type_of% @th_14_r016 := by
  intro a b c h hc
  have e0 := h24 (ior a b) c h hc
  have e1 := h24 a b h hc
  have e2 : PrI (iand (ior a b) c) h = PrI (ior (iand a c) (iand b c)) h :=
    hsub (Form.conj (Form.disj v₀ v₁) v₂) (Form.disj (Form.conj v₀ v₂) (Form.conj v₁ v₂))
      (env3 a b c) h hc (by taut3)
  have e3 := h24 (iand a c) (iand b c) h hc
  have e4 : PrI (iand (iand a c) (iand b c)) h = PrI (iand a (iand b c)) h :=
    hsub (Form.conj (Form.conj v₀ v₂) (Form.conj v₁ v₂)) (Form.conj v₀ (Form.conj v₁ v₂))
      (env3 a b c) h hc (by taut3)
  have e5 : PrI (iand a c) h = PrI (iand c a) h :=
    hsub (Form.conj v₀ v₂) (Form.conj v₂ v₀) (env3 a b c) h hc (by taut3)
  linarith

/-- (24.4) 第 2 行を (iii.)・(12)・(24) から。(iii.) に渡す式は 3 つ: (a + b)c ≡ ac + bc、
(ac)(bc) ≡ a(bc)、ac ≡ ca。 -/
theorem f24_4_from_iii_12_24 (h_iii : type_of% @ax_iii_taut) (h12 : type_of% @th_12_i_short)
    (h24 : type_of% @th_24_i) : type_of% @th_14_r016 :=
  f24_4_of_subst_24
    (fun f g env h hc ht => h12 _ _ h hc (h_iii (Form.iffF f g) env h hc ht)) h24

/-- (24.4) 第 2 行を (iii.)・(19)・(24) から ((12) の代わりに § 1 の段)。 -/
theorem f24_4_from_iii_19_24 (h_iii : type_of% @ax_iii_taut) (h19 : Stmt19)
    (h24 : type_of% @th_24_i) : type_of% @th_14_r016 :=
  f24_4_of_subst_24 (subst_from_iii_19_24_1 h_iii h19 (f24_1_from_24 h24)) h24

set_option linter.unusedVariables false in
/-- (24.4) 第 2 行を、組ア ((24.3)) に (iii.)・(12)・(24) を足した組を仮定に置いて。(24.3) の仮定は
証明項に現れない (§ 8 の検査)。 -/
theorem f24_4_from_A_iii_12_24 (h24_3 : type_of% @th_14_r014) (h_iii : type_of% @ax_iii_taut)
    (h12 : type_of% @th_12_i_short) (h24 : type_of% @th_24_i) : type_of% @th_14_r016 :=
  f24_4_from_iii_12_24 h_iii h12 h24

/-- (24.4) 第 1 行 (台帳 ch14-015) を (iii.)・(12)・(24) から。(24) に a + b と c を入れ、
(a + b)c ≡ ac + bc を (iii.) と (12) で。 -/
theorem f24_4_line1_from_iii_12_24 (h_iii : type_of% @ax_iii_taut)
    (h12 : type_of% @th_12_i_short) (h24 : type_of% @th_24_i) : Stmt24_4_line1 := by
  intro a b c h hc
  have e0 := h24 (ior a b) c h hc
  have e1 : PrI (iand (ior a b) c) h = PrI (ior (iand a c) (iand b c)) h :=
    h12 _ _ h hc
      (h_iii (Form.iffF (Form.conj (Form.disj v₀ v₁) v₂)
        (Form.disj (Form.conj v₀ v₂) (Form.conj v₁ v₂))) (env3 a b c) h hc (by taut3))
  rw [e0, e1]

/-- (24.4) 第 1 行を (iii.)・(19)・(24) から。 -/
theorem f24_4_line1_from_iii_19_24 (h_iii : type_of% @ax_iii_taut) (h19 : Stmt19)
    (h24 : type_of% @th_24_i) : Stmt24_4_line1 := by
  intro a b c h hc
  have e0 := h24 (ior a b) c h hc
  have e1 : PrI (iand (ior a b) c) h = PrI (ior (iand a c) (iand b c)) h :=
    subst_from_iii_19_24_1 h_iii h19 (f24_1_from_24 h24)
      (Form.conj (Form.disj v₀ v₁) v₂) (Form.disj (Form.conj v₀ v₂) (Form.conj v₁ v₂))
      (env3 a b c) h hc (by taut3)
  rw [e0, e1]

/-- (24.4) の頁の行の順に沿った導出 (folio 145): 第 1 行を仮定に受け取り、第 2 行を (iii.)・(12)・(24)
から。(24) を a, b と ac, bc に入れ、(ac)(bc) ≡ a(bc) と ac ≡ ca を (iii.) と (12) で。 -/
theorem f24_4_page_line2_from_line1_iii_12_24 (hline1 : Stmt24_4_line1)
    (h_iii : type_of% @ax_iii_taut) (h12 : type_of% @th_12_i_short) (h24 : type_of% @th_24_i) :
    type_of% @th_14_r016 := by
  intro a b c h hc
  have l1 := hline1 a b c h hc
  have e1 := h24 a b h hc
  have e3 := h24 (iand a c) (iand b c) h hc
  have e4 : PrI (iand (iand a c) (iand b c)) h = PrI (iand a (iand b c)) h :=
    h12 _ _ h hc
      (h_iii (Form.iffF (Form.conj (Form.conj v₀ v₂) (Form.conj v₁ v₂))
        (Form.conj v₀ (Form.conj v₁ v₂))) (env3 a b c) h hc (by taut3))
  have e5 : PrI (iand a c) h = PrI (iand c a) h :=
    h12 _ _ h hc
      (h_iii (Form.iffF (Form.conj v₀ v₂) (Form.conj v₂ v₀)) (env3 a b c) h hc (by taut3))
  linarith

/-! ## § 4 (24.6) (folio 145、台帳 ch14-018・019)

頁の文: 「If p_sp_t/h = 0 for all pairs of values of s and t, it follows by repeated application of X.
that …」。(24.5) の右辺 (空でない部分リストごとの符号付きの和 ieSum) で、2 個以上の連言の項が定義 X の
繰り返しで 0 になる。 -/

/-- 空でない部分リストの一覧 subsNE の元は、もとのリストの部分列 (リストの事実だけ)。 -/
theorem mem_subsNE_sublist : ∀ (l S : List IProp), S ∈ subsNE l → S.Sublist l
  | [], S, hS => by simp [subsNE] at hS
  | p :: l, S, hS => by
      simp only [subsNE, List.mem_append, List.mem_cons, List.mem_map] at hS
      rcases hS with h1 | h1 | ⟨T, hT, rfl⟩
      · exact (mem_subsNE_sublist l S h1).cons p
      · subst h1; exact (List.nil_sublist l).cons₂ p
      · exact (mem_subsNE_sublist l T hT).cons₂ p

/-- 定義 X の左形を繰り返して: p_sp_t/h = 0 (全ての対) ならば、2 個以上の連言 p(q(r …))/h = 0
(末尾の 2 個の対から始めて、前の命題を 1 つずつ掛ける)。 -/
theorem conjL_zero_from_Xleft (hXl : type_of% @def_X_left_i) (h : IProp) :
    ∀ (p q : IProp) (l : List IProp),
      (p :: q :: l).Pairwise (fun x y => PrI (iand x y) h = 0) →
        PrI (conjL (p :: q :: l)) h = 0
  | p, q, [], hpw =>
      (List.rel_of_pairwise_cons hpw (List.mem_singleton.mpr rfl) : PrI (iand p q) h = 0)
  | p, q, r :: l, hpw => by
      have ih := conjL_zero_from_Xleft hXl h q r l (List.Pairwise.of_cons hpw)
      have e := hXl p (conjL (q :: r :: l)) h
      show PrI (iand p (conjL (q :: r :: l))) h = 0
      rw [e, ih, mul_zero]

/-- 定義 X の右形を繰り返して: pq/h = 0 ならば、p, q で始まる 2 個以上の連言 p(q(r …))/h = 0
(先頭の 2 個の対だけを使う)。 -/
theorem conjL_zero_from_Xright (hXr : type_of% @def_X_right_i) (h p q : IProp) :
    ∀ (l : List IProp), PrI (iand p q) h = 0 → PrI (conjL (p :: q :: l)) h = 0
  | [], hz => hz
  | r :: l, hz => by
      have e1 := hXr p (iand q (conjL (r :: l))) h
      have e2 := hXr q (conjL (r :: l)) (iand p h)
      have e3 := hXr p q h
      show PrI (iand p (iand q (conjL (r :: l)))) h = 0
      rw [e1, e2, mul_assoc, ← e3, hz, mul_zero]

/-- 2 個以上の連言の項が 0 ならば、(24.5) の右辺 ieSum は Σ pᵣ/h (リストの和の事実と算術だけ)。 -/
theorem ieSum_eq_sum_of_conjL_zero (h : IProp)
    (hz : ∀ (p q : IProp) (l : List IProp),
      (p :: q :: l).Pairwise (fun x y => PrI (iand x y) h = 0) →
        PrI (conjL (p :: q :: l)) h = 0) :
    ∀ l : List IProp, l.Pairwise (fun x y => PrI (iand x y) h = 0) →
      ieSum l h = (l.map (fun p => PrI p h)).sum
  | [], _ => by simp [ieSum, subsNE]
  | p :: l, hpw => by
      have ih := ieSum_eq_sum_of_conjL_zero h hz l (List.Pairwise.of_cons hpw)
      have hzero : ((subsNE l).map
          ((fun S => (-1 : ℝ) ^ (S.length - 1) * PrI (conjL S) h) ∘ (fun S => p :: S))).sum = 0 := by
        apply list_sum_zero
        intro S hS
        obtain ⟨q, S', rfl⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_subsNE l S hS)
        have hsub : (p :: q :: S').Sublist (p :: l) := (mem_subsNE_sublist l _ hS).cons₂ p
        show (-1 : ℝ) ^ ((p :: q :: S').length - 1) * PrI (conjL (p :: q :: S')) h = 0
        rw [hz p q S' (List.Pairwise.sublist hsub hpw), mul_zero]
      have e1 : (-1 : ℝ) ^ ([p].length - 1) * PrI (conjL [p]) h = PrI p h := by simp [conjL]
      unfold ieSum at ih ⊢
      rw [show subsNE (p :: l) = subsNE l ++ ([p] :: (subsNE l).map (fun S => p :: S)) from rfl,
        List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map, hzero, ih,
        e1, List.map_cons, List.sum_cons]
      ring

/-- (24.6) を定義 X の左形と (24.5) から。右形は使わない。 -/
theorem f24_6_from_Xleft_24_5 (hXl : type_of% @def_X_left_i) (h24_5 : type_of% @th_14_r017) :
    type_of% @th_14_r019 := by
  intro ps h hc hexcl
  rw [h24_5 ps h hc]
  exact ieSum_eq_sum_of_conjL_zero h (conjL_zero_from_Xleft hXl h) ps hexcl

/-- (24.6) を定義 X の右形と (24.5) から。左形は使わない。 -/
theorem f24_6_from_Xright_24_5 (hXr : type_of% @def_X_right_i) (h24_5 : type_of% @th_14_r017) :
    type_of% @th_14_r019 := by
  intro ps h hc hexcl
  rw [h24_5 ps h hc]
  exact ieSum_eq_sum_of_conjL_zero h
    (fun p q l hpw => conjL_zero_from_Xright hXr h p q l (List.rel_of_pairwise_cons hpw (by simp)))
    ps hexcl

set_option linter.unusedVariables false in
/-- (24.6) を組ア (定義 X の 2 本・(24.5)) の全部を仮定に置いて。証明は左形の定理そのもので、右形の
仮定は証明項に現れない (§ 8 の検査)。 -/
theorem f24_6_from_A (hXl : type_of% @def_X_left_i) (hXr : type_of% @def_X_right_i)
    (h24_5 : type_of% @th_14_r017) : type_of% @th_14_r019 :=
  f24_6_from_Xleft_24_5 hXl h24_5

/-! ## § 5 (44.1) (folio 151、台帳 ch14-155)

頁は (44.1) の導出に番号を挙げていない。目標の言明は `coef2` (定義 XV の {aʰb}; ab/h ÷ (a/h . b/h) と
定義してある) と `Independent` (定義 XIII) を定義の展開で開く。 -/

/-- (44.1) を定義 XV (`coef2` の展開) と定義 X の 2 本から。(44) は使わない。 -/
theorem f44_1_from_Xleft_Xright (hXl : type_of% @def_X_left_i) (hXr : type_of% @def_X_right_i) :
    type_of% @th_14_r155 := by
  intro a b h hinfl
  unfold coef2 at hinfl
  have hprod : PrI a h * PrI b h ≠ 0 := by
    intro hz; rw [hz, div_zero] at hinfl; exact zero_ne_one hinfl
  have ha : PrI a h ≠ 0 := left_ne_zero_of_mul hprod
  have hb : PrI b h ≠ 0 := right_ne_zero_of_mul hprod
  have hab : PrI (iand a b) h = PrI a h * PrI b h := (div_eq_one_iff_eq hprod).mp hinfl
  constructor
  · have e := hXl a b h
    rw [hab] at e
    exact (mul_right_cancel₀ hb e.symm)
  · have e := hXr a b h
    rw [hab] at e
    exact (mul_right_cancel₀ ha (by rw [← e]; ring))

set_option linter.unusedVariables false in
/-- (44.1) を、組ア (定義 XV の展開・(44) の 3 本) に定義 X の 2 本を足した組を仮定に置いて。
(44) の 3 本の仮定は証明項に現れない (§ 8 の検査)。 -/
theorem f44_1_from_A_Xleft_Xright (h44a : Stmt44a) (h44b : Stmt44b) (h44c : Stmt44c)
    (hXl : type_of% @def_X_left_i) (hXr : type_of% @def_X_right_i) : type_of% @th_14_r155 :=
  f44_1_from_Xleft_Xright hXl hXr

/-- 目標の型とは別の形 (bh が整合という但し書きつきの前半だけ): 定義 XV を頁に印刷された形
a/bh = {aʰb}a/h (台帳 ch14-129、`th_14_r129`) で仮定に置くと、{aʰb} = 1 から a/bh = a/h。 -/
theorem f44_1_first_half_from_XV_printed (hXV : type_of% @th_14_r129) (a b h : IProp)
    (hcb : Cons (iand b h)) (hinfl : coef2 a b h = 1) : PrI a (iand b h) = PrI a h := by
  rw [hXV a b h hcb, hinfl, one_mul]

/-- 目標の型とは別の形 (h・ah・bh が整合という但し書きつき): 定義 XV の印刷された形と (42)
{aʰb} = {bʰa} (台帳 ch14-141、`th_14_r141`) から、{aʰb} = 1 ならば定義 XIII の両式。 -/
theorem f44_1_cons_from_XV_printed_42 (hXV : type_of% @th_14_r129) (h42 : type_of% @th_14_r141)
    (a b h : IProp) (hc : Cons h) (hca : Cons (iand a h)) (hcb : Cons (iand b h))
    (hinfl : coef2 a b h = 1) : Independent a b h := by
  constructor
  · rw [hXV a b h hcb, hinfl, one_mul]
  · rw [hXV b a h hca, ← h42 a b h hc, hinfl, one_mul]

/-! ## § 6 写した言明は phase10k の公理から証明できる (ここは公理を使う。§ 8 の依存公理の検査の外)

§ 0 の写しが偽の仮定でないこと。証明は写した元の定理の証明と同じ道。 -/

theorem stmt8a_holds : Stmt8a := by
  intro a b h h0
  have h1 := conj_le_left a b h
  have h2 := ax_range_lo_i (iand a b) h
  linarith

theorem stmt8b_holds : Stmt8b := fun a b h h0 hcb => th_8_i a b h h0 hcb

theorem stmt19_holds : Stmt19 := fun a h hc =>
  taut_neg_zero (Form.conj v₀ (Form.neg v₀)) (fun _ => a) h hc
    (by intro v; cases h0 : v 0 <;> simp [evalB, h0])

/-- (44) の 3 本の写しは、定義の展開と実数の算術だけで成り立つ (法則の公理に依らない; § 8 で検査)。 -/
theorem stmt44a_holds : Stmt44a := by
  intro a b h
  unfold coef1 coef2
  by_cases hz : PrI (iand a b) h = 0
  · rw [hz]; simp
  · rw [div_self hz, mul_one]

theorem stmt44b_holds : Stmt44b := by
  intro a b h
  unfold coef1
  by_cases hz : PrI (iand a b) h = 0
  · rw [hz]; simp
  · rw [div_self hz, one_mul]

theorem stmt44c_holds : Stmt44c := fun _ _ _ hz => div_self hz

theorem stmt24_4_line1_holds : Stmt24_4_line1 :=
  f24_4_line1_from_iii_12_24 ax_iii_taut th_12_i_short th_24_i

/-- 仮定を phase10k の宣言 (と上の写しの証明) で埋めると、目標の定理の言明が出る
(仮定の束は phase10k の公理のもとで同時に成り立つ)。 -/
theorem f24_2_closed : type_of% @th_14_r011 :=
  f24_2_from_A ax_iii_taut stmt8a_holds stmt8b_holds stmt19_holds th_24_i th_14_r010

theorem f24_2_page_closed : type_of% @th_14_r011 :=
  f24_2_page_from_iii_8_19_12_24_1 ax_iii_taut stmt8a_holds stmt19_holds th_12_i_short th_14_r010

theorem f24_4_closed : type_of% @th_14_r016 :=
  f24_4_from_A_iii_12_24 th_14_r014 ax_iii_taut th_12_i_short th_24_i

theorem f24_4_page_closed : type_of% @th_14_r016 :=
  f24_4_page_line2_from_line1_iii_12_24 stmt24_4_line1_holds ax_iii_taut th_12_i_short th_24_i

theorem f24_6_closed : type_of% @th_14_r019 :=
  f24_6_from_A def_X_left_i def_X_right_i th_14_r017

theorem f44_1_closed : type_of% @th_14_r155 :=
  f44_1_from_A_Xleft_Xright stmt44a_holds stmt44b_holds stmt44c_holds def_X_left_i def_X_right_i

/-! ## § 7 仮定をみたして式をみたさない構造 (導けないことの証明)

phase10k の IProp・PrI などは公理として宣言された記号なので、そのままでは別の値を入れられない。
記号の組を欄にもつ構造 `Ops` の上に同じ言明を書き (`Ops.S…`)、記号の宣言そのものを欄に入れた
`keynesOps` で、それが phase10k の宣言の型 (または § 0 の写し) と同じ言明であることを確かめる
(`…_keynes`)。そのうえで、仮定の言明をみたし目標の言明をみたさない `Ops` を示す。 -/

/-- 記号の組 (命題の型、連言・選言・否定・同値・⊤、確率、整合)。 -/
structure Ops where
  T : Type
  and : T → T → T
  or : T → T → T
  not : T → T
  iff : T → T → T
  tru : T
  Pr : T → T → ℝ
  Cons : T → Prop

namespace Ops

variable (O : Ops)

/-- phase10k の `interp` と同じ形。 -/
def interp (env : ℕ → O.T) : Form → O.T
  | .var n    => env n
  | .tru      => O.tru
  | .fls      => O.not O.tru
  | .conj f g => O.and (interp env f) (interp env g)
  | .disj f g => O.or (interp env f) (interp env g)
  | .neg f    => O.not (interp env f)
  | .iffF f g => O.iff (interp env f) (interp env g)

/-- phase10k の `disjL` と同じ形。 -/
def disjL : List O.T → O.T
  | [] => O.not O.tru
  | [a] => a
  | a :: b :: l => O.or a (disjL (b :: l))

noncomputable def coef1 (X h : O.T) : ℝ := O.Pr X h / O.Pr X h
noncomputable def coef2 (a b h : O.T) : ℝ := O.Pr (O.and a b) h / (O.Pr a h * O.Pr b h)

/-- 公理 (iii.) (`ax_iii_taut` の型)。 -/
def SIII : Prop :=
  ∀ (f : Form) (env : ℕ → O.T) (h : O.T), O.Cons h → Taut f → O.Pr (O.interp env f) h = 1
/-- (8) 前半。 -/
def S8a : Prop := ∀ (a b h : O.T), O.Pr a h = 0 → O.Pr (O.and a b) h = 0
/-- (8) 後半。 -/
def S8b : Prop := ∀ (a b h : O.T), O.Pr a h = 0 → O.Cons (O.and b h) → O.Pr a (O.and b h) = 0
/-- (12) (`th_12_i_short` の型)。 -/
def S12 : Prop := ∀ (a b h : O.T), O.Cons h → O.Pr (O.iff a b) h = 1 → O.Pr a h = O.Pr b h
/-- (19)。 -/
def S19 : Prop := ∀ (a h : O.T), O.Cons h → O.Pr (O.and a (O.not a)) h = 0
/-- (24) (`th_24_i` の型)。 -/
def S24 : Prop :=
  ∀ (a b h : O.T), O.Cons h → O.Pr (O.or a b) h = O.Pr a h + O.Pr b h - O.Pr (O.and a b) h
/-- (24.1) (`th_14_r010` の型)。 -/
def S24_1 : Prop :=
  ∀ (a b h : O.T), O.Cons h → O.Pr (O.and a b) h = 0 → O.Pr (O.or a b) h = O.Pr a h + O.Pr b h
/-- (24.2) (`th_14_r011` の型)。 -/
def S24_2 : Prop :=
  ∀ (a b h : O.T), O.Cons h → O.Pr (O.and a b) h + O.Pr (O.and (O.not a) b) h = O.Pr b h
/-- (24.3) (`th_14_r014` の型)。 -/
def S24_3 : Prop :=
  ∀ (a b h : O.T), O.Cons h → O.Pr (O.or a b) h = O.Pr a h + O.Pr (O.and b (O.not a)) h
/-- (24.4) 第 2 行 (`th_14_r016` の型)。 -/
def S24_4 : Prop :=
  ∀ (a b c h : O.T), O.Cons h →
    O.Pr (O.or (O.or a b) c) h
      = O.Pr a h + O.Pr b h + O.Pr c h - O.Pr (O.and a b) h - O.Pr (O.and b c) h
        - O.Pr (O.and c a) h + O.Pr (O.and a (O.and b c)) h
/-- 定義 X の左形 (`def_X_left_i` の型)。 -/
def SXl : Prop := ∀ (p q h : O.T), O.Pr (O.and p q) h = O.Pr p (O.and q h) * O.Pr q h
/-- 定義 X の右形 (`def_X_right_i` の型)。 -/
def SXr : Prop := ∀ (p q h : O.T), O.Pr (O.and p q) h = O.Pr q (O.and p h) * O.Pr p h
/-- (24.6) (`th_14_r019` の型)。 -/
def S24_6 : Prop :=
  ∀ (ps : List O.T) (h : O.T), O.Cons h → ps.Pairwise (fun p q => O.Pr (O.and p q) h = 0) →
    O.Pr (O.disjL ps) h = (ps.map (fun p => O.Pr p h)).sum
/-- (44) の 3 本。 -/
def S44a : Prop := ∀ (a b h : O.T), O.coef2 a b h * O.coef1 (O.and a b) h = O.coef2 a b h
def S44b : Prop := ∀ (a b h : O.T), O.Pr (O.and a b) h = O.coef1 (O.and a b) h * O.Pr (O.and a b) h
def S44c : Prop := ∀ (a b h : O.T), O.Pr (O.and a b) h ≠ 0 → O.coef1 (O.and a b) h = 1
/-- (44.1) (`th_14_r155` の型; `Independent` を開いた形)。 -/
def S44_1 : Prop :=
  ∀ (a b h : O.T), O.coef2 a b h = 1 →
    O.Pr a (O.and b h) = O.Pr a h ∧ O.Pr b (O.and a h) = O.Pr b h

/-- (44) の 3 本は、どの `Ops` でも成り立つ (定義の展開と実数の算術だけ)。 -/
theorem s44_all : O.S44a ∧ O.S44b ∧ O.S44c := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    unfold coef1 coef2
    by_cases hz : O.Pr (O.and a b) h = 0
    · rw [hz]; simp
    · rw [div_self hz, mul_one]
  · intro a b h
    unfold coef1
    by_cases hz : O.Pr (O.and a b) h = 0
    · rw [hz]; simp
    · rw [div_self hz, one_mul]
  · intro a b h hz
    exact div_self hz

end Ops

/-! ### `Ops` の上の言明と phase10k の言明の対応 -/

/-- phase10k の記号の宣言そのものを欄に入れた組。 -/
noncomputable def keynesOps : Ops where
  T := IProp
  and := iand
  or := ior
  not := inot
  iff := iiff
  tru := itrue
  Pr := PrI
  Cons := Cons

theorem interp_keynes (env : ℕ → IProp) :
    ∀ f : Form, keynesOps.interp env f = KeynesI.interp env f
  | .var _ => rfl
  | .tru => rfl
  | .fls => rfl
  | .conj f g => by rw [Ops.interp, interp_keynes env f, interp_keynes env g]; rfl
  | .disj f g => by rw [Ops.interp, interp_keynes env f, interp_keynes env g]; rfl
  | .neg f => by rw [Ops.interp, interp_keynes env f]; rfl
  | .iffF f g => by rw [Ops.interp, interp_keynes env f, interp_keynes env g]; rfl

theorem disjL_keynes : ∀ l : List IProp, keynesOps.disjL l = KeynesI.disjL l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => congrArg (ior a) (disjL_keynes (b :: l))

theorem sIII_keynes : keynesOps.SIII ↔ type_of% @ax_iii_taut :=
  ⟨fun H f env h hc ht => by
      have e := H f env h hc ht
      rw [interp_keynes] at e
      exact e,
   fun H f env h hc ht => by
      rw [interp_keynes]
      exact H f env h hc ht⟩

theorem s8a_keynes : keynesOps.S8a ↔ Stmt8a := Iff.rfl
theorem s8b_keynes : keynesOps.S8b ↔ Stmt8b := Iff.rfl
theorem s12_keynes : keynesOps.S12 ↔ type_of% @th_12_i_short := Iff.rfl
theorem s19_keynes : keynesOps.S19 ↔ Stmt19 := Iff.rfl
theorem s24_keynes : keynesOps.S24 ↔ type_of% @th_24_i := Iff.rfl
theorem s24_1_keynes : keynesOps.S24_1 ↔ type_of% @th_14_r010 := Iff.rfl
theorem s24_2_keynes : keynesOps.S24_2 ↔ type_of% @th_14_r011 := Iff.rfl
theorem s24_3_keynes : keynesOps.S24_3 ↔ type_of% @th_14_r014 := Iff.rfl
theorem s24_4_keynes : keynesOps.S24_4 ↔ type_of% @th_14_r016 := Iff.rfl
theorem sXl_keynes : keynesOps.SXl ↔ type_of% @def_X_left_i := Iff.rfl
theorem sXr_keynes : keynesOps.SXr ↔ type_of% @def_X_right_i := Iff.rfl
theorem s44a_keynes : keynesOps.S44a ↔ Stmt44a := Iff.rfl
theorem s44b_keynes : keynesOps.S44b ↔ Stmt44b := Iff.rfl
theorem s44c_keynes : keynesOps.S44c ↔ Stmt44c := Iff.rfl
theorem s44_1_keynes : keynesOps.S44_1 ↔ type_of% @th_14_r155 := Iff.rfl

theorem s24_6_keynes : keynesOps.S24_6 ↔ type_of% @th_14_r019 :=
  ⟨fun H ps h hc hexcl => by
      have e := H ps h hc hexcl
      rw [disjL_keynes] at e
      exact e,
   fun H ps h hc hexcl => by
      rw [disjL_keynes]
      exact H ps h hc hexcl⟩

/-! ### 真理値 (Bool) の上の組 -/

/-- 命題を真理値、連言・選言・否定・同値を真理値の演算とし、確率を結論の真理値だけの関数 pr と
した組 (前提は見ない。どの前提も整合とする)。 -/
def boolOps (pr : Bool → ℝ) : Ops where
  T := Bool
  and := fun x y => x && y
  or := fun x y => x || y
  not := fun x => !x
  iff := fun x y => x == y
  tru := true
  Pr := fun x _ => pr x
  Cons := fun _ => True

theorem boolOps_interp (pr : Bool → ℝ) (env : ℕ → Bool) :
    ∀ f : Form, (boolOps pr).interp env f = evalB env f
  | .var _ => rfl
  | .tru => rfl
  | .fls => rfl
  | .conj f g => by rw [Ops.interp, boolOps_interp pr env f, boolOps_interp pr env g]; rfl
  | .disj f g => by rw [Ops.interp, boolOps_interp pr env f, boolOps_interp pr env g]; rfl
  | .neg f => by rw [Ops.interp, boolOps_interp pr env f]; rfl
  | .iffF f g => by rw [Ops.interp, boolOps_interp pr env f, boolOps_interp pr env g]; rfl

theorem boolOps_SIII (pr : Bool → ℝ) (h1 : pr true = 1) : (boolOps pr).SIII := by
  intro f (env : ℕ → Bool) h _ ht
  show pr ((boolOps pr).interp env f) = 1
  rw [boolOps_interp, ht env, h1]

/-- **(24.2) で (19) を外すと導けない。** 真理値の組で、偽な結論の確率を 1/2 としたもの。
(iii.)・(8) の 2 本・(12)・(24)・(24.1) をみたし、(19) と (24.2) をみたさない。 -/
theorem f24_2_not_without_19 :
    ∃ O : Ops, O.SIII ∧ O.S8a ∧ O.S8b ∧ O.S12 ∧ O.S24 ∧ O.S24_1 ∧ ¬ O.S19 ∧ ¬ O.S24_2 := by
  refine ⟨boolOps (fun x => if x then 1 else 1 / 2), boolOps_SIII _ (by simp), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro (a : Bool) (b : Bool) _ h0
    revert h0; cases a <;> simp [boolOps]
  · intro (a : Bool) (b : Bool) _ h0 _
    exact h0
  · intro (a : Bool) (b : Bool) _ _
    cases a <;> cases b <;> simp [boolOps]
  · intro (a : Bool) (b : Bool) _ _
    cases a <;> cases b <;> simp [boolOps]
  · intro (a : Bool) (b : Bool) _ _
    cases a <;> cases b <;> simp [boolOps]
  · intro H
    have e := H true true trivial
    simp [boolOps] at e
  · intro H
    have e := H true true true trivial
    simp [boolOps] at e

/-- **(24.2) で (iii.) を外すと導けない。** 真理値の組で、否定だけを「いつも偽」に替えたもの。
(8) の 2 本・(12)・(19)・(24)・(24.1) をみたし、(24.2) をみたさない。 -/
theorem f24_2_not_without_iii :
    ∃ O : Ops, O.S8a ∧ O.S8b ∧ O.S12 ∧ O.S19 ∧ O.S24 ∧ O.S24_1 ∧ ¬ O.S24_2 := by
  refine ⟨{ boolOps (fun x => if x then 1 else 0) with not := fun _ => false },
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro (a : Bool) (b : Bool) _ h0
    revert h0; cases a <;> simp [boolOps]
  · intro (a : Bool) (b : Bool) _ h0 _
    exact h0
  · intro (a : Bool) (b : Bool) _ _
    cases a <;> cases b <;> simp [boolOps]
  · intro (a : Bool) _ _
    simp [boolOps]
  · intro (a : Bool) (b : Bool) _ _
    cases a <;> cases b <;> simp [boolOps]
  · intro (a : Bool) (b : Bool) _ _
    cases a <;> cases b <;> simp [boolOps]
  · intro H
    have e := H false true true trivial
    simp [boolOps] at e

/-! ### 真理値の対 (Bool × Bool) の上の組 -/

/-- 命題を真理値の対 (4 個の元)、演算を成分ごととし、確率を結論だけの関数 pr とした組。 -/
def sqOps (pr : Bool × Bool → ℝ) : Ops where
  T := Bool × Bool
  and := fun x y => (x.1 && y.1, x.2 && y.2)
  or := fun x y => (x.1 || y.1, x.2 || y.2)
  not := fun x => (!x.1, !x.2)
  iff := fun x y => (x.1 == y.1, x.2 == y.2)
  tru := (true, true)
  Pr := fun x _ => pr x
  Cons := fun _ => True

theorem sqOps_interp (pr : Bool × Bool → ℝ) (env : ℕ → Bool × Bool) :
    ∀ f : Form, (sqOps pr).interp env f
      = (evalB (fun n => (env n).1) f, evalB (fun n => (env n).2) f)
  | .var _ => rfl
  | .tru => rfl
  | .fls => rfl
  | .conj f g => by rw [Ops.interp, sqOps_interp pr env f, sqOps_interp pr env g]; rfl
  | .disj f g => by rw [Ops.interp, sqOps_interp pr env f, sqOps_interp pr env g]; rfl
  | .neg f => by rw [Ops.interp, sqOps_interp pr env f]; rfl
  | .iffF f g => by rw [Ops.interp, sqOps_interp pr env f, sqOps_interp pr env g]; rfl

/-- (真, 真) に 1、(偽, 偽) に 0、残りの 2 個に 1/3 (加法的でない)。 -/
noncomputable def prThird (x : Bool × Bool) : ℝ :=
  if x = (true, true) then 1 else if x = (false, false) then 0 else 1 / 3

theorem sqThird_SIII : (sqOps prThird).SIII := by
  intro f (env : ℕ → Bool × Bool) h _ ht
  show prThird ((sqOps prThird).interp env f) = 1
  rw [sqOps_interp, ht, ht]
  simp [prThird]

/-- **(24.2) は組イ ((iii.)・(8)・(19)) だけからは導けない ((12) を足しても)。(24.4) は (iii.)・(12)・
(19) だけからは導けない。** 真理値の対の組で、確率を上の prThird としたもの。(iii.)・(8) の 2 本・
(12)・(19) をみたし、(24.2) も (24.4) もみたさない ((24)・(24.1) はみたさない)。 -/
theorem not_from_iii_8_12_19 :
    ∃ O : Ops, O.SIII ∧ O.S8a ∧ O.S8b ∧ O.S12 ∧ O.S19 ∧ ¬ O.S24_2 ∧ ¬ O.S24_4 := by
  refine ⟨sqOps prThird, sqThird_SIII, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ _ h0
    revert h0
    cases a1 <;> cases a2 <;> simp [sqOps, prThird]
  · intro a b _ h0 _
    exact h0
  · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ _ _
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [sqOps, prThird]
  · rintro ⟨a1, a2⟩ _ _
    cases a1 <;> cases a2 <;> simp [sqOps, prThird]
  · intro H
    have e := H (true, false) (true, true) (true, true) trivial
    simp [sqOps, prThird] at e
    norm_num at e
  · intro H
    have e := H (true, false) (false, true) (false, false) (true, true) trivial
    simp [sqOps, prThird] at e
    norm_num at e

/-! ### (24.4)・(24.6) の組 -/

/-- **(24.4) は組ア ((24.3)) だけからは導けない。** 真理値の組で、連言を「いつも偽」、選言を
「左の命題」に替えたもの。(24.3) をみたし、(24.4) をみたさない。 -/
theorem f24_4_not_from_24_3 : ∃ O : Ops, O.S24_3 ∧ ¬ O.S24_4 := by
  refine ⟨{ boolOps (fun x => if x then 1 else 0) with
    and := fun _ _ => false, or := fun x _ => x }, ?_, ?_⟩
  · intro (a : Bool) (b : Bool) _ _
    cases a <;> simp [boolOps]
  · intro H
    have e := H false true false true trivial
    simp [boolOps] at e

/-- **(24.4) で (iii.) を外すと導けない。** 真理値の組で、連言を「右の命題」、選言を「左の命題」、
否定を「いつも偽」に替えたもの。(12)・(19)・(24)・(24.1)・(24.3) をみたし、(24.4) をみたさない。 -/
theorem f24_4_not_without_iii :
    ∃ O : Ops, O.S12 ∧ O.S19 ∧ O.S24 ∧ O.S24_1 ∧ O.S24_3 ∧ ¬ O.S24_4 := by
  refine ⟨{ boolOps (fun x => if x then 1 else 0) with
    and := fun _ y => y, or := fun x _ => x, not := fun _ => false }, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro (a : Bool) (b : Bool) _ _
    cases a <;> cases b <;> simp [boolOps]
  · intro (a : Bool) _ _
    simp [boolOps]
  · intro (a : Bool) (b : Bool) _ _
    simp [boolOps]
  · intro (a : Bool) (b : Bool) _ _ h0
    revert h0; cases b <;> simp [boolOps]
  · intro (a : Bool) (b : Bool) _ _
    simp [boolOps]
  · intro H
    have e := H true false false true trivial
    simp [boolOps] at e

/-- **(24.6) は組イ (定義 X) だけからは導けない。** 真理値の組で、選言を「いつも偽」に替えたもの。
定義 X の 2 本をみたし、(24.6) をみたさない (p₁ = 真、p₂ = 偽)。 -/
theorem f24_6_not_from_X : ∃ O : Ops, O.SXl ∧ O.SXr ∧ ¬ O.S24_6 := by
  refine ⟨{ boolOps (fun x => if x then 1 else 0) with or := fun _ _ => false }, ?_, ?_, ?_⟩
  · intro (p : Bool) (q : Bool) _
    cases p <;> cases q <;> simp [boolOps]
  · intro (p : Bool) (q : Bool) _
    cases p <;> cases q <;> simp [boolOps]
  · intro H
    have e := H [true, false] true trivial (by simp [boolOps])
    simp [boolOps, Ops.disjL] at e

/-! ### (44.1) の組: 連言の木の上で、定義 X の片方の形を確率の定義にしたもの -/

/-- 番号つきの命題と、その連言だけから作った式。 -/
inductive Tm : Type where
  | atom : ℕ → Tm
  | and : Tm → Tm → Tm
  deriving DecidableEq

/-- 連言の確率を定義 X の左形 pq/h = p/qh . q/h で決める (連言でない命題の確率は τ)。 -/
noncomputable def prLeft (τ : ℕ → Tm → ℝ) : Tm → Tm → ℝ
  | .atom n, h => τ n h
  | .and p q, h => prLeft τ p (.and q h) * prLeft τ q h

/-- 連言の確率を定義 X の右形 pq/h = q/ph . p/h で決める。 -/
noncomputable def prRight (τ : ℕ → Tm → ℝ) : Tm → Tm → ℝ
  | .atom n, h => τ n h
  | .and p q, h => prRight τ q (.and p h) * prRight τ p h

/-- 連言の木の上の組 (選言・否定・同値・⊤ は (44.1) の言明に現れないので、仮に置く)。 -/
noncomputable def tmOps (pr : Tm → Tm → ℝ) : Ops where
  T := Tm
  and := Tm.and
  or := Tm.and
  not := id
  iff := Tm.and
  tru := Tm.atom 0
  Pr := pr
  Cons := fun _ => True

/-- 命題 1 の確率を、前提がちょうど「命題 0 と命題 2 の連言」のときだけ 1/2、ほかは 1。 -/
noncomputable def tauLeft (n : ℕ) (h : Tm) : ℝ :=
  if n = 1 ∧ h = Tm.and (Tm.atom 0) (Tm.atom 2) then 1 / 2 else 1

/-- 命題 0 の確率を、前提がちょうど「命題 1 と命題 2 の連言」のときだけ 1/2、ほかは 1。 -/
noncomputable def tauRight (n : ℕ) (h : Tm) : ℝ :=
  if n = 0 ∧ h = Tm.and (Tm.atom 1) (Tm.atom 2) then 1 / 2 else 1

/-- **(44.1) は、定義 XV の展開・(44) に定義 X の左形だけを足しても導けない。** とくに組ア
(定義 XV の展開・(44)) だけからは導けない。定義 X の左形と (44) の 3 本をみたし、(44.1) をみたさない
({aʰb} = 1 だが b/ah ≠ b/h)。 -/
theorem f44_1_not_from_Xleft :
    ∃ O : Ops, O.SXl ∧ O.S44a ∧ O.S44b ∧ O.S44c ∧ ¬ O.S44_1 := by
  refine ⟨tmOps (prLeft tauLeft), fun _ _ _ => rfl, (Ops.s44_all _).1, (Ops.s44_all _).2.1,
    (Ops.s44_all _).2.2, ?_⟩
  intro H
  have e := (H (Tm.atom 0) (Tm.atom 1) (Tm.atom 2)
    (by simp [Ops.coef2, tmOps, prLeft, tauLeft])).2
  simp [tmOps, prLeft, tauLeft] at e

/-- **(44.1) は、定義 XV の展開・(44) に定義 X の右形だけを足しても導けない。** 定義 X の右形と
(44) の 3 本をみたし、(44.1) をみたさない ({aʰb} = 1 だが a/bh ≠ a/h)。 -/
theorem f44_1_not_from_Xright :
    ∃ O : Ops, O.SXr ∧ O.S44a ∧ O.S44b ∧ O.S44c ∧ ¬ O.S44_1 := by
  refine ⟨tmOps (prRight tauRight), fun _ _ _ => rfl, (Ops.s44_all _).1, (Ops.s44_all _).2.1,
    (Ops.s44_all _).2.2, ?_⟩
  intro H
  have e := (H (Tm.atom 0) (Tm.atom 1) (Tm.atom 2)
    (by simp [Ops.coef2, tmOps, prRight, tauRight])).1
  simp [tmOps, prRight, tauRight] at e

end TP14.Derive

/-! ## § 8 検査 (外れればコンパイルが落ちる) -/

namespace TP14.Derive

open Lean in
/-- 依存公理のうち、Lean 標準の 3 本と phase10k の記号の宣言を除いた残り。 -/
def restAxioms (n : Name) : CoreM (List Name) := do
  let axs ← collectAxioms n
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound,
    ``KeynesI.IProp, ``KeynesI.iand, ``KeynesI.ior, ``KeynesI.inot, ``KeynesI.iiff,
    ``KeynesI.itrue, ``KeynesI.PrI, ``KeynesI.Cons]
  return axs.toList.filter (fun a => !allowed.contains a)

open Lean in
/-- 定理 thm について:
(1) 型が「hyps の言明 (この順) → goal の言明」に構文上一致する (言明は、宣言の型か、Prop の定義の名前)、
(2) 依存公理が Lean 標準の 3 本と記号の宣言だけ、
(3) 仮定の束縛変数が証明項に現れるかどうかが used (hyps と同じ順) のとおり。 -/
def checkEntry (thm : Name) (hyps : List Name) (goal : Name) (used : List Bool) : CoreM Unit := do
  let env ← getEnv
  let some ci := env.find? thm | throwError "{thm} が無い"
  let some v := ci.value? | throwError "{thm} に証明項が無い"
  let mut ty := ci.type
  let mut body := v
  for n in hyps do
    let some cn := env.find? n | throwError "{n} が無い"
    match ty, body with
    | .forallE _ d b _, .lam _ _ b' _ =>
        unless d == cn.type || d == mkConst n do
          throwError "{thm}: 仮定の型が {n} の言明と構文上一致しない"
        if b.hasLooseBVars then throwError "{thm}: 型が仮定の変数に依っている"
        ty := b
        body := b'
    | _, _ => throwError "{thm}: 仮定の数が合わない ({n} のところ)"
  let some cg := env.find? goal | throwError "{goal} が無い"
  unless ty == cg.type || ty == mkConst goal do
    throwError "{thm}: 結論が {goal} の言明と構文上一致しない"
  let rest ← restAxioms thm
  unless rest.isEmpty do
    throwError "{thm} が法則の公理に依存している: {rest}"
  let k := hyps.length
  let flags := (List.range k).map (fun i => body.hasLooseBVar (k - 1 - i))
  unless flags == used do
    throwError "{thm}: 証明項に現れる仮定が申告と違う。仮定 {hyps}、現れる {flags}、申告 {used}"
  let shown := (hyps.zip flags).filter (·.2) |>.map (·.1)
  let hidden := (hyps.zip flags).filter (!·.2) |>.map (·.1)
  logInfo m!"{thm} : {goal} の言明。証明項に現れる仮定 {shown}、現れない仮定 {hidden}"

end TP14.Derive

open Lean Elab Command in
run_cmd liftCoreM do
  let iii := ``KeynesI.ax_iii_taut
  let s8a := ``TP14.Derive.Stmt8a
  let s8b := ``TP14.Derive.Stmt8b
  let s19 := ``TP14.Derive.Stmt19
  let t12 := ``KeynesI.th_12_i_short
  let t24 := ``KeynesI.th_24_i
  let t241 := ``KeynesI.th_14_r010
  let t243 := ``KeynesI.th_14_r014
  let t245 := ``KeynesI.th_14_r017
  let xl := ``KeynesI.def_X_left_i
  let xr := ``KeynesI.def_X_right_i
  let g242 := ``KeynesI.th_14_r011
  let g244 := ``KeynesI.th_14_r016
  let g246 := ``KeynesI.th_14_r019
  let g441 := ``KeynesI.th_14_r155
  let line1 := ``TP14.Derive.Stmt24_4_line1
  -- (24.2)
  TP14.Derive.checkEntry ``TP14.Derive.f24_2_from_A [iii, s8a, s8b, s19, t24, t241] g242
    [true, true, false, true, false, true]
  TP14.Derive.checkEntry ``TP14.Derive.f24_2_from_iii_8_19_24_1 [iii, s8a, s19, t241] g242
    [true, true, true, true]
  TP14.Derive.checkEntry ``TP14.Derive.f24_2_from_iii_19_24_1 [iii, s19, t241] g242
    [true, true, true]
  TP14.Derive.checkEntry ``TP14.Derive.f24_2_from_iii_19_24 [iii, s19, t24] g242
    [true, true, true]
  TP14.Derive.checkEntry ``TP14.Derive.f24_2_page_from_iii_8_19_12_24_1 [iii, s8a, s19, t12, t241]
    g242 [true, true, true, true, true]
  -- (24.4)
  TP14.Derive.checkEntry ``TP14.Derive.f24_4_from_A_iii_12_24 [t243, iii, t12, t24] g244
    [false, true, true, true]
  TP14.Derive.checkEntry ``TP14.Derive.f24_4_from_iii_12_24 [iii, t12, t24] g244
    [true, true, true]
  TP14.Derive.checkEntry ``TP14.Derive.f24_4_from_iii_19_24 [iii, s19, t24] g244
    [true, true, true]
  TP14.Derive.checkEntry ``TP14.Derive.f24_4_line1_from_iii_12_24 [iii, t12, t24] line1
    [true, true, true]
  TP14.Derive.checkEntry ``TP14.Derive.f24_4_line1_from_iii_19_24 [iii, s19, t24] line1
    [true, true, true]
  TP14.Derive.checkEntry ``TP14.Derive.f24_4_page_line2_from_line1_iii_12_24
    [line1, iii, t12, t24] g244 [true, true, true, true]
  -- (24.6)
  TP14.Derive.checkEntry ``TP14.Derive.f24_6_from_A [xl, xr, t245] g246 [true, false, true]
  TP14.Derive.checkEntry ``TP14.Derive.f24_6_from_Xleft_24_5 [xl, t245] g246 [true, true]
  TP14.Derive.checkEntry ``TP14.Derive.f24_6_from_Xright_24_5 [xr, t245] g246 [true, true]
  -- (44.1)
  TP14.Derive.checkEntry ``TP14.Derive.f44_1_from_A_Xleft_Xright
    [``TP14.Derive.Stmt44a, ``TP14.Derive.Stmt44b, ``TP14.Derive.Stmt44c, xl, xr] g441
    [false, false, false, true, true]
  TP14.Derive.checkEntry ``TP14.Derive.f44_1_from_Xleft_Xright [xl, xr] g441 [true, true]
  -- 補助の定理と、目標の型とは別の形の 2 本、(44) の写しの証明も、法則の公理に依存しない
  for n in [``TP14.Derive.compl_from_iii_19_24_1, ``TP14.Derive.zero_from_iii_19_24_1,
      ``TP14.Derive.subst_from_iii_19_24_1, ``TP14.Derive.f24_1_from_24,
      ``TP14.Derive.f24_4_of_subst_24, ``TP14.Derive.mem_subsNE_sublist,
      ``TP14.Derive.conjL_zero_from_Xleft, ``TP14.Derive.conjL_zero_from_Xright,
      ``TP14.Derive.ieSum_eq_sum_of_conjL_zero, ``TP14.Derive.f44_1_first_half_from_XV_printed,
      ``TP14.Derive.f44_1_cons_from_XV_printed_42, ``TP14.Derive.stmt44a_holds,
      ``TP14.Derive.stmt44b_holds, ``TP14.Derive.stmt44c_holds] do
    let rest ← TP14.Derive.restAxioms n
    unless rest.isEmpty do
      throwError "{n} が法則の公理に依存している: {rest}"
  -- § 7 の構造の定理は phase10k の公理 (記号の宣言も) に依存しない
  for n in [``TP14.Derive.f24_2_not_without_19, ``TP14.Derive.f24_2_not_without_iii,
      ``TP14.Derive.not_from_iii_8_12_19, ``TP14.Derive.f24_4_not_from_24_3,
      ``TP14.Derive.f24_4_not_without_iii, ``TP14.Derive.f24_6_not_from_X,
      ``TP14.Derive.f44_1_not_from_Xleft, ``TP14.Derive.f44_1_not_from_Xright] do
    let axs ← collectAxioms n
    unless axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound) do
      throwError "{n} が Lean 標準以外の公理に依存している: {axs}"
  -- § 0 の写しの言明の、型の構造のハッシュ値 (付属の statement_check_10j・statement_check_10c が
  -- 同じ定数と突き合わせる)
  let env ← getEnv
  let mut bad : List (Name × UInt64) := []
  for (n, hsh) in [(``TP14.Derive.Stmt8a, (1990290077 : UInt64)),
      (``TP14.Derive.Stmt8b, 3043767899), (``TP14.Derive.Stmt19, 2689996362),
      (``TP14.Derive.Stmt44a, 1683039966), (``TP14.Derive.Stmt44b, 2209064195),
      (``TP14.Derive.Stmt44c, 1907673120), (``TP14.Derive.Stmt24_4_line1, 2404091767),
      (``KeynesI.coef1, 4226100773)] do
    let some c := env.find? n | throwError "{n} が無い"
    let some v := c.value? | throwError "{n} に値が無い"
    unless v.hash == hsh do
      bad := bad ++ [(n, v.hash)]
  unless bad.isEmpty do
    throwError "値のハッシュ値が定数と違う: {bad}"

/-! # 監査クエリ (判定数には数えない) -/

#print axioms TP14.Derive.f24_2_from_A
#print axioms TP14.Derive.f24_2_from_iii_8_19_24_1
#print axioms TP14.Derive.f24_2_from_iii_19_24_1
#print axioms TP14.Derive.f24_2_from_iii_19_24
#print axioms TP14.Derive.f24_2_page_from_iii_8_19_12_24_1
#print axioms TP14.Derive.f24_4_from_A_iii_12_24
#print axioms TP14.Derive.f24_4_from_iii_12_24
#print axioms TP14.Derive.f24_4_from_iii_19_24
#print axioms TP14.Derive.f24_4_line1_from_iii_12_24
#print axioms TP14.Derive.f24_4_line1_from_iii_19_24
#print axioms TP14.Derive.f24_4_page_line2_from_line1_iii_12_24
#print axioms TP14.Derive.f24_6_from_A
#print axioms TP14.Derive.f24_6_from_Xleft_24_5
#print axioms TP14.Derive.f24_6_from_Xright_24_5
#print axioms TP14.Derive.f44_1_from_A_Xleft_Xright
#print axioms TP14.Derive.f44_1_from_Xleft_Xright
#print axioms TP14.Derive.f44_1_first_half_from_XV_printed
#print axioms TP14.Derive.f44_1_cons_from_XV_printed_42
-- § 6 (phase10k の公理を使う)
#print axioms TP14.Derive.stmt8a_holds
#print axioms TP14.Derive.stmt8b_holds
#print axioms TP14.Derive.stmt19_holds
#print axioms TP14.Derive.stmt44a_holds
#print axioms TP14.Derive.stmt44b_holds
#print axioms TP14.Derive.stmt44c_holds
#print axioms TP14.Derive.stmt24_4_line1_holds
#print axioms TP14.Derive.f24_2_closed
#print axioms TP14.Derive.f24_2_page_closed
#print axioms TP14.Derive.f24_4_closed
#print axioms TP14.Derive.f24_4_page_closed
#print axioms TP14.Derive.f24_6_closed
#print axioms TP14.Derive.f44_1_closed
-- § 7
#print axioms TP14.Derive.f24_2_not_without_19
#print axioms TP14.Derive.f24_2_not_without_iii
#print axioms TP14.Derive.not_from_iii_8_12_19
#print axioms TP14.Derive.f24_4_not_from_24_3
#print axioms TP14.Derive.f24_4_not_without_iii
#print axioms TP14.Derive.f24_6_not_from_X
#print axioms TP14.Derive.f44_1_not_from_Xleft
#print axioms TP14.Derive.f44_1_not_from_Xright
