/-
# others/tp15x17/limits_57_2_sharp.lean — 原因が n 個の場合の限界 (57.2) は実現するか

**比較用。docs/全数台帳 に対応する行は無く、判定数 (check_all の [3]) にも数えない。**
**ここに置くのは Keynes の式ではなく、報告者が足した定理である (B85)。** 2 個の場合 ((56.1) の限界の
なかのどの値も、公理 13 本を満たす構造で起こる) は B69・B74 の limits_55_sharp.lean にある。
本ファイルはその n 個版である。構造の枠 (`Ops`、`Boole.SysK`、0 以上の重みのモデル `nnOps`) は
limits_55_sharp.lean のものをそのまま使う。新しい公理は置かない。どの定理も Lean 標準の公理
(propext, Classical.choice, Quot.sound) だけに依る (末尾の run_cmd が検査)。

## 原文 (1921 年版の頁画像 img_all/folio_190・191 で照合; folio 188 の式は台帳 ch17-013 の転記による)
  folio 190 (第17章 (57)): "But since the n causes are supposed to be exhaustive eā₁ … āₙ/h = 0"
  folio 191 (第17章 (57.2)): "∴ e/h lies between the greatest of {c₁p₁, ⋮, cₙpₙ} and the least of
    {Σ₁ⁿ cᵣpᵣ, 1 − c₁(1 − p₁), ⋮, 1 − cₙ(1 − pₙ)}."
  folio 188 (第17章 (56); 2 個の場合の与件): "e/ā₁ā₂h = 0"

## 設定
  `Data57 S n a e h c p` = 構造 S の上の (57) の与件: h は整合、aᵣ/h = cᵣ、e/aᵣh = pᵣ
  (r = 1, …, n)、eā₁…āₙ/h = 0 (印刷の形; 前提は h)。`nbS S a k` = ā₁…ā_k (phase10l の nb と同じ形)。
  `Lim57_2 n c p u` = (57.2) の限界 (limits_57_2_arith.lean)。
  「起こる」= 公理 13 本を満たす構造 (`Boole.SysK S`) と、その上で与件 `Data57` を満たす a, e, h が
  あって e/h = u となること。
  **与件の形**: 2 個の場合の `GT12.DataS` は (56) の形 e/ā₁ā₂h = 0 (前提 ā₁ā₂h) を使う。本ファイルの
  `Data57` は (57) の形 eā₁…āₙ/h = 0 (前提 h) を使う。(56) の形からは (57) の形が出る
  (exh_57_of_56_s)。§ 3 のモデルは両方の形を満たす (every_value_realized57_form56)。ただし
  ā₁…āₙh が整合でないモデル (上限 1 − cᵣ(1 − pᵣ) に届く場合) では、(56) の形は約定の 0 で満たされ、
  (57) の形は約定によらずに満たされる (前提 h は整合)。

## 対応表: 依頼の項目と定理
  | 項目 | 定理 | 言明 |
  |---|---|---|
  | 1 (構造の上) | lim57_2_of_data | 公理 13 本を満たすどの構造でも、与件 `Data57` から (57.2) (1 ⩽ n) |
  | 1 | data_range57 | その構造では 0 ⩽ cᵣ ⩽ 1、0 ⩽ pᵣ ⩽ 1 |
  | 2 (構造の上) | stmt56_1_from_57_2 | lim57_2_of_data に n := 2 を入れると phase16a の `Stmt56_1` |
  | 3 モデル | model57 | 1 ⩽ n、0 < cᵣ、0 ⩽ pᵣ ⩽ 1、u が限界のなか ⇒ 3n + 1 世界のモデルで e/h = u |
  | 3 | realized57_iff | u が起こる ⇔ 0 ⩽ pᵣ ⩽ 1 かつ u が (57.2) の限界のなか (0 < cᵣ、1 ⩽ n) |
  | 3 | realized57_cons_iff | ā₁…āₙh が整合な構造で起こる ⇔ そのうえ u < 1 − cᵣ(1 − pᵣ) (どの r でも) |
  | 3 | model_exists57_iff | 与件を満たす構造がある ⇔ 0 ⩽ pᵣ ⩽ 1 かつ どの r, s でも cᵣpᵣ ⩽ 1 − c_s(1 − p_s) |
  | 3 下限 | lower_end_realized57 | 与件を満たす構造があれば、下限のうち最大の c_m p_m は起こる |
  | 3 下限 | lower_realized57_cons_iff | ā₁…āₙh が整合な構造で起こる ⇔ c_m p_m < 1 − cᵣ(1 − pᵣ) (どの r でも) |
  | 3 上限 (和) | sum_realized57_iff | Σcᵣpᵣ が起こる ⇔ どの r でも Σc_sp_s ⩽ 1 − cᵣ(1 − pᵣ) |
  | 3 上限 (和) | sum_realized57_cons_iff | ā₁…āₙh が整合な構造で起こる ⇔ どの r でも Σc_sp_s < 1 − cᵣ(1 − pᵣ) |
  | 3 上限 (r) | upper_r_realized57_iff | 1 − cᵣ(1 − pᵣ) が起こる ⇔ その値が限界のなか |
  | 3 上限 (r) | strict_of_cons_nb, upper_r_never_cons | ā₁…āₙh が整合な構造では e/h < 1 − cᵣ(1 − pᵣ) |
  | 3 上限 (r) | nb_zero_of_upper | e/h = 1 − cᵣ(1 − pᵣ) となる構造では ā₁…āₙ/h = 0 |
  | 4 (57.5) | eq_57_5_not_forced | 2 ⩽ n、0 < cᵣ、0 < pᵣ で構造があれば、e/h < Σcᵣpᵣ となる構造がある |
  | 数値例 | three_half_lim, three_half_iff, three_half_cons_iff, three_half_upper_end | n = 3、cᵣ = pᵣ = 1/2 |
  | n = 2 | lim57_2_two_LU, realized57_two_iff_realized56 | 2 個の場合の realized_iff と同じ値の集まり |

## 2 個の場合と n 個の場合 (定理の対)
  | | 2 個の場合 (limits_55_sharp.lean ほか) | n 個の場合 (本ファイルほか) | 条件の形 |
  |---|---|---|---|
  | 下限 max cᵣpᵣ が出る | phase16a th_17_56_1_i、interval_56_1_from_55 | limits_57_2_from_55、lim57_2_of_data | 同じ |
  | 下限が実現する | lower_end_realized | lower_end_realized57 | 同じ (与件を満たす構造があれば実現する) |
  | 下限、ā₁…āₙh 整合 | lower_cons_iff | lower_realized57_cons_iff | 同じ (下限 < 1 − cᵣ(1 − pᵣ)) |
  | 上限 Σcᵣpᵣ が出る | 同上 | 同上 | 同じ |
  | 上限 Σcᵣpᵣ が実現する | realized_iff (u に和を入れる) | sum_realized57_iff | 同じ (和 ⩽ 1 − cᵣ(1 − pᵣ)) |
  | 上限 Σcᵣpᵣ、ā₁…āₙh 整合 | sum_cons_iff | sum_realized57_cons_iff | 同じ (和 < 1 − cᵣ(1 − pᵣ)) |
  | 上限 1 − cᵣ(1 − pᵣ) が出る | 同上 | 同上 | 同じ |
  | 上限 1 − cᵣ(1 − pᵣ) が実現する | realized_iff (u にその値を入れる) | upper_r_realized57_iff | 同じ (その値が限界のなか) |
  | 上限 1 − cᵣ(1 − pᵣ)、ā₁…āₙh 整合 | strict_of_cons_absent | strict_of_cons_nb、upper_r_never_cons | 同じ (届かない) |
  | 上端 (上限のうち最小のもの U) が実現する | upper_end_realized | upper_end_realized57 (limits_57_2_addenda.lean) | 同じ (与件を満たす構造があれば実現する) |
  | 上端 U、ā₁…āₙh 整合 | upper_cons_iff、upper_end_cons_iff | upper_end_realized57_cons_iff (limits_57_2_addenda.lean) | 同じ (和 < 1 − cᵣ(1 − pᵣ)) |
  | 起こる値の全体 | realized_iff | realized57_iff | n = 2 で一致 (realized57_two_iff_realized56) |
  | 与件を満たす構造がある条件 | model_exists_iff (TwoConds) | model_exists57_iff | 同じ形: 二つずつの組 r, s の条件だけ |
  n ⩾ 3 でも、三つ以上の原因にまたがる新しい条件は現れない (model_exists57_iff)。
  (B86 の直し。上の表の「上端」の 2 行について) 前の版は upper_end_realized を「上限 Σcᵣpᵣ が実現する」
  「上限 1 − cᵣ(1 − pᵣ) が実現する」の行に、upper_end_cons_iff を「上限 Σcᵣpᵣ、ā₁…āₙh 整合」の行に
  並べ、sum_realized57_iff・upper_r_realized57_iff・sum_realized57_cons_iff と「同じ」としていた。
  upper_end_realized・upper_end_cons_iff は e/h = U (三つの上限のうち最小のもの) についての文で、
  e/h = Σcᵣpᵣ、e/h = 1 − cᵣ(1 − pᵣ) についての n 個版の 3 本とは文が違う。U についての n 個版は
  本ファイルに無かったので、limits_57_2_addenda.lean に置いた。そこでは U を、upper_end_realized57 では
  「上限の候補のひとつで、どの上限よりも大きくない値」、upper_end_realized57_cons_iff では「上限の
  候補のひとつで、和よりも大きくない値」として述べる。n = 2 では GT12.U が後者に当たる
  (upper_two_is_least)。

## (57) の形の与件のもとでの上限 1 − cᵣ(1 − pᵣ)
  e/h = 1 − cᵣ(1 − pᵣ) となる構造では ā₁…āₙ/h = 0 で、ā₁…āₙh は整合でない (nb_zero_of_upper;
  数値例 three_half_upper_end)。(57) の与件 eā₁…āₙ/h = 0 は前提が h なので、この構造でも約定の 0 に
  よらずに成り立つ。2 個の場合の B69 の記録 (COLLATION_INDEX_1921 の (56.1) の行の注記) は (56) の形
  e/ā₁ā₂h = 0 についてのもので、(57) の形については記録が無い。どちらに数えるかは裁定事項である
  (本ファイルは「起こる」(realized57_iff) と「ā₁…āₙh が整合な構造で起こる」(realized57_cons_iff) を
  別の定理として両方示す)。

## 数値例 (n = 3、c₁ = c₂ = c₃ = p₁ = p₂ = p₃ = 1/2)
  下限 cᵣpᵣ = 1/4、和 Σcᵣpᵣ = 3/4、1 − cᵣ(1 − pᵣ) = 3/4。起こる e/h はちょうど 1/4 ⩽ u ⩽ 3/4
  (three_half_iff)、ā₁ā₂ā₃h が整合な構造ではちょうど 1/4 ⩽ u < 3/4 (three_half_cons_iff)。

## 扱っていない範囲
  - cᵣ = 0 となる原因がある場合 (aᵣh が整合でなく、e/aᵣh = pᵣ が約定で決まる)。2 個の場合の
    limits_55_sharp.lean と同じ扱い。「どの構造でも (57.2) が成り立つ」(lim57_2_of_data) の側は
    cᵣ = 0 も含む。
  - n = 0。
  - 相互に独立な原因 (ch17-066〜071、(57.3)・(57.4))。

## 実行方法
  bash tools/check_all.sh others/tp15x17/limits_57_2_arith.lean others/tp15x17/limits_57_2_sharp.lean
-/

import others.tp15x17.limits_55_sharp
import others.tp15x17.limits_57_2_arith

namespace TP15x17.Lim57.Sharp

open KeynesI KeynesI.NoX TP15x17.Sharp TP15x17.Lim57 Finset

/-! ## § 1 構造の上の記号: ā₁ā₂ … ā_k と (57) の与件 -/

/-- ā₁ā₂ … ā_k を構造 S の上で (phase10l の nb と同じ形: 左から順に連言を重ねる)。 -/
def nbS (S : Ops) (a : ℕ → S.P) : ℕ → S.P
  | 0 => S.tru
  | 1 => S.not_ (a 1)
  | (k + 2) => S.and_ (nbS S a (k + 1)) (S.not_ (a (k + 2)))

theorem nbS_succ (S : Ops) (a : ℕ → S.P) (k : ℕ) (hk : 1 ≤ k) :
    nbS S a (k + 1) = S.and_ (nbS S a k) (S.not_ (a (k + 1))) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rfl

/-- (57) の与件を構造 S の上で: h は整合、aᵣ/h = cᵣ、e/aᵣh = pᵣ (r = 1, …, n)、
eā₁…āₙ/h = 0 (folio 190 の「the n causes are supposed to be exhaustive」の式; ch17-052)。 -/
def Data57 (S : Ops) (n : ℕ) (a : ℕ → S.P) (e h : S.P) (c p : ℕ → ℝ) : Prop :=
  S.cons h ∧ (∀ r ∈ Icc 1 n, S.pr (a r) h = c r)
    ∧ (∀ r ∈ Icc 1 n, S.pr e (S.and_ (a r) h) = p r)
    ∧ S.pr (S.and_ e (nbS S a n)) h = 0

/-! ## § 2 公理 13 本を満たすどの構造でも (57.2) が成り立つ -/

section Generic

variable {S : Ops}

theorem conj_le_left_s (hS : Boole.SysK S) (p q h : S.P) :
    S.pr (S.and_ p q) h ≤ S.pr p h := by
  have e := (noX_of_sysK hS).def_IX p q h
  have l := (noX_of_sysK hS).range_lo (S.and_ p (S.not_ q)) h
  linarith

theorem conj_le_right_s (hS : Boole.SysK S) (p q h : S.P) :
    S.pr (S.and_ p q) h ≤ S.pr q h := by
  rw [conj_comm_s hS p q h]
  exact conj_le_left_s hS q p h

/-- 連言の結合 (公理 (iii) と (12))。 -/
theorem assoc_s (hS : Boole.SysK S) (x y z h : S.P) (hc : S.cons h) :
    S.pr (S.and_ (S.and_ x y) z) h = S.pr (S.and_ x (S.and_ y z)) h :=
  subst_taut_s hS (Form.conj (Form.conj (.var 0) (.var 1)) (.var 2))
    (Form.conj (.var 0) (Form.conj (.var 1) (.var 2)))
    (fun n => match n with | 0 => x | 1 => y | _ => z) h hc
    (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
          simp [evalB, h0, h1, h2])

/-- e/h ⩽ eā₁…ā_k/h + Σ_{r=1}^{k} (aᵣ/h)(e/aᵣh) (k ⩾ 1)。Def. IX・X、結合、範囲。 -/
theorem sum_bound_s (hS : Boole.SysK S) (a : ℕ → S.P) (e h : S.P) (hc : S.cons h) (k : ℕ)
    (hk : 1 ≤ k) :
    S.pr e h ≤ S.pr (S.and_ e (nbS S a k)) h
      + ∑ r ∈ Icc 1 k, S.pr (a r) h * S.pr e (S.and_ (a r) h) := by
  have hN := noX_of_sysK hS
  induction k, hk using Nat.le_induction with
  | base =>
      rw [Icc_self, sum_singleton]
      have s := hN.def_IX e (a 1) h
      have x := xl_of_sysK hS e (a 1) h
      show S.pr e h ≤ S.pr (S.and_ e (S.not_ (a 1))) h + S.pr (a 1) h * S.pr e (S.and_ (a 1) h)
      linarith
  | succ k hk ih =>
      rw [sum_Icc_succ_top (by omega), nbS_succ S a k hk]
      have s := hN.def_IX (S.and_ e (nbS S a k)) (a (k + 1)) h
      have as := assoc_s hS e (nbS S a k) (S.not_ (a (k + 1))) h hc
      have x := xl_of_sysK hS (S.and_ e (nbS S a k)) (a (k + 1)) h
      have le := conj_le_left_s hS e (nbS S a k) (S.and_ (a (k + 1)) h)
      have m := mul_le_mul_of_nonneg_right le (hN.range_lo (a (k + 1)) h)
      linarith

/-- **公理 13 本と (57) の与件を満たすどの構造でも、e/h は (57.2) の限界のなかにある** (1 ⩽ n)。 -/
theorem lim57_2_of_data (hS : Boole.SysK S) {n : ℕ} {a : ℕ → S.P} {e h : S.P} {c p : ℕ → ℝ}
    (hn : 1 ≤ n) (hd : Data57 S n a e h c p) : Lim57_2 n c p (S.pr e h) := by
  have hN := noX_of_sysK hS
  obtain ⟨hc, hcr, hpr, hx⟩ := hd
  refine ⟨fun r hr => ?_, ?_, fun r hr => ?_⟩
  · have s := hN.def_IX e (a r) h
    have x := xl_of_sysK hS e (a r) h
    have l := hN.range_lo (S.and_ e (S.not_ (a r))) h
    rw [hpr r hr, hcr r hr] at x
    linarith
  · have b := sum_bound_s hS a e h hc n hn
    rw [hx, zero_add] at b
    have e1 : ∑ r ∈ Icc 1 n, S.pr (a r) h * S.pr e (S.and_ (a r) h)
        = ∑ r ∈ Icc 1 n, c r * p r :=
      sum_congr rfl (fun r hr => by rw [hcr r hr, hpr r hr])
    linarith
  · have s := hN.def_IX e (a r) h
    have x := xl_of_sysK hS e (a r) h
    have y := xl_of_sysK hS e (S.not_ (a r)) h
    have n1 := compl_law hS (a r) h hc
    have b1 : S.pr e (S.and_ (S.not_ (a r)) h) * S.pr (S.not_ (a r)) h ≤ S.pr (S.not_ (a r)) h :=
      mul_le_of_le_one_left (hN.range_lo _ _) (hN.range_hi _ _)
    rw [hpr r hr, hcr r hr] at x
    rw [hcr r hr] at n1
    linarith

/-- 与件は範囲内 (範囲の公理)。 -/
theorem data_range57 (hS : Boole.SysK S) {n : ℕ} {a : ℕ → S.P} {e h : S.P} {c p : ℕ → ℝ}
    (hd : Data57 S n a e h c p) :
    ∀ r ∈ Icc 1 n, (0 ≤ c r ∧ c r ≤ 1) ∧ (0 ≤ p r ∧ p r ≤ 1) := by
  have hN := noX_of_sysK hS
  obtain ⟨-, hcr, hpr, -⟩ := hd
  intro r hr
  rw [← hcr r hr, ← hpr r hr]
  exact ⟨⟨hN.range_lo _ _, hN.range_hi _ _⟩, hN.range_lo _ _, hN.range_hi _ _⟩

/-- ā₁…āₙ/k ⩽ āᵣ/k (1 ⩽ r ⩽ n; どの前提 k でも)。 -/
theorem nbS_le_not (hS : Boole.SysK S) (a : ℕ → S.P) (k : S.P) (r n : ℕ) (hr1 : 1 ≤ r)
    (hrn : r ≤ n) : S.pr (nbS S a n) k ≤ S.pr (S.not_ (a r)) k := by
  induction n, hrn using Nat.le_induction with
  | base =>
      rcases Nat.lt_or_ge r 2 with h2 | h2
      · have h1 : r = 1 := by omega
        subst h1
        exact le_refl _
      · obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
        rw [nbS_succ S a j (by omega)]
        exact conj_le_right_s hS _ _ _
  | succ n hrn ih =>
      rw [nbS_succ S a n (by omega)]
      exact le_trans (conj_le_left_s hS _ _ _) ih

/-- **ā₁…āₙh が整合な構造では、上限 1 − cᵣ(1 − pᵣ) はどれも達せられない**: 公理 13 本と (57) の
与件を満たし、ā₁…āₙh が整合ならば、r = 1, …, n のすべてで e/h < 1 − cᵣ(1 − pᵣ)。
2 個の場合の strict_of_cons_absent (limits_55_sharp.lean) と同じ形。 -/
theorem strict_of_cons_nb (hS : Boole.SysK S) {n : ℕ} {a : ℕ → S.P} {e h : S.P} {c p : ℕ → ℝ}
    (hd : Data57 S n a e h c p) (hcq : S.cons (S.and_ (nbS S a n) h)) :
    ∀ r ∈ Icc 1 n, S.pr e h < 1 - c r * (1 - p r) := by
  have hN := noX_of_sysK hS
  obtain ⟨hc, hcr, hpr, hx⟩ := hd
  intro r hr
  have hq0 := hN.pos_src _ _ hcq
  have hqpos : 0 < S.pr (nbS S a n) h := lt_of_le_of_ne (hN.range_lo _ _) (Ne.symm hq0)
  have d1 := hN.def_IX (nbS S a n) e h
  have z : S.pr (S.and_ (nbS S a n) e) h = 0 := by
    rw [conj_comm_s hS, hx]
  have k := xl_of_sysK hS (nbS S a n) (S.not_ e) h
  have A := neg_e_neg_cause hS (a r) e h hc
  have le := nbS_le_not hS a (S.and_ (S.not_ e) h) r n (mem_Icc.mp hr).1 (mem_Icc.mp hr).2
  have m := mul_le_mul_of_nonneg_right le (hN.range_lo (S.not_ e) h)
  rw [hcr r hr, hpr r hr] at A
  linarith

/-- 上の対偶の形: 上限 1 − cᵣ(1 − pᵣ) のどれかに e/h が等しい構造では ā₁…āₙ/h = 0。 -/
theorem nb_zero_of_upper (hS : Boole.SysK S) {n : ℕ} {a : ℕ → S.P} {e h : S.P} {c p : ℕ → ℝ}
    (hd : Data57 S n a e h c p) {r : ℕ} (hr : r ∈ Icc 1 n)
    (heq : S.pr e h = 1 - c r * (1 - p r)) : S.pr (nbS S a n) h = 0 := by
  by_contra hne
  have hcq : S.cons (S.and_ (nbS S a n) h) := (noX_of_sysK hS).pos _ _ hne hd.1
  have := strict_of_cons_nb hS hd hcq r hr
  linarith

/-- (56) の形の与件 e/ā₁…āₙh = 0 からは (57) の形の与件 eā₁…āₙ/h = 0 が出る (Def. X 左形)。 -/
theorem exh_57_of_56_s (hS : Boole.SysK S) (N e h : S.P) (hexh : S.pr e (S.and_ N h) = 0) :
    S.pr (S.and_ e N) h = 0 := by
  rw [xl_of_sysK hS e N h, hexh, zero_mul]

/-- **n = 2 への特殊化 (構造の上)**: lim57_2_of_data に n := 2 を入れると、phase16a の `Stmt56_1`
(th_17_56_1_i と同じ文を構造の上で書いたもの) が出る。 -/
theorem stmt56_1_from_57_2 (hS : Boole.SysK S) : Stmt56_1 S := by
  intro a₁ a₂ e h hc hexh
  have ha1 : (fun r : ℕ => if r = 1 then a₁ else a₂) 1 = a₁ := if_pos rfl
  have ha2 : (fun r : ℕ => if r = 1 then a₁ else a₂) 2 = a₂ := if_neg (by norm_num)
  have hx : S.pr (S.and_ e (nbS S (fun r : ℕ => if r = 1 then a₁ else a₂) 2)) h = 0 := by
    show S.pr (S.and_ e (S.and_ (S.not_ ((fun r : ℕ => if r = 1 then a₁ else a₂) 1))
      (S.not_ ((fun r : ℕ => if r = 1 then a₁ else a₂) 2)))) h = 0
    rw [ha1, ha2]
    exact exh_57_of_56_s hS _ e h hexh
  have L := lim57_2_of_data hS (n := 2) (a := fun r : ℕ => if r = 1 then a₁ else a₂)
    (c := fun r => S.pr ((fun r : ℕ => if r = 1 then a₁ else a₂) r) h)
    (p := fun r => S.pr e (S.and_ ((fun r : ℕ => if r = 1 then a₁ else a₂) r) h))
    (by norm_num) ⟨hc, fun _ _ => rfl, fun _ _ => rfl, hx⟩
  have L' := (lim57_2_two_iff _ _ _).mp L
  rw [ha1, ha2] at L'
  exact L'

end Generic

/-! ## § 3 モデル: 3n + 1 個の世界 (重みは limits_57_2_arith.lean の wt) -/

section Model

variable {n : ℕ}

/-- 0 以上の重みのモデル nnOps ω の上の ā₁…ā_k (世界の集合として)。 -/
noncomputable def nbM {W : Type} [Fintype W] [DecidableEq W] (ω : W → ℝ) (a : ℕ → Finset W) (k : ℕ) :
    Finset W := nbS (nnOps ω) a k

/-- 0 以上の重みのモデルの上で、ā₁…ā_k はどの原因も成り立たない世界の集合。 -/
theorem mem_nbM {W : Type} [Fintype W] [DecidableEq W] (ω : W → ℝ) (a : ℕ → Finset W) (k : ℕ)
    (w : W) : w ∈ nbM ω a k ↔ ∀ r ∈ Icc 1 k, w ∉ a r := by
  induction k with
  | zero =>
      show w ∈ (Finset.univ : Finset W) ↔ _
      simp
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        show w ∈ (a 1)ᶜ ↔ _
        simp
      · have e : nbM ω a (k + 1) = nbM ω a k ∩ (a (k + 1))ᶜ := nbS_succ (nnOps ω) a k hk
        rw [e, mem_inter, ih, mem_compl]
        constructor
        · rintro ⟨h1, h2⟩ r hr
          rcases Nat.lt_or_ge r (k + 1) with hlt | hge
          · exact h1 r (mem_Icc.mpr ⟨(mem_Icc.mp hr).1, by omega⟩)
          · have : r = k + 1 := by have := (mem_Icc.mp hr).2; omega
            rw [this]
            exact h2
        · intro H
          exact ⟨fun r hr =>
              H r (mem_Icc.mpr ⟨(mem_Icc.mp hr).1, by have := (mem_Icc.mp hr).2; omega⟩),
            H (k + 1) (mem_Icc.mpr ⟨by omega, le_refl _⟩)⟩

/-- 原因 aᵣ の世界の集合 (r = i + 1; r が 1, …, n の外なら空)。 -/
def causeSet (σ τ : Equiv.Perm (Fin n)) (r : ℕ) : Finset (Wn n) :=
  univ.filter (fun w => ∃ i : Fin n, i.val + 1 = r ∧ causeAt σ τ i w)

/-- 結果 e の世界の集合。 -/
def evSet : Finset (Wn n) := univ.filter evAt

theorem causeSet_eq (σ τ : Equiv.Perm (Fin n)) (i : Fin n) :
    causeSet σ τ (i.val + 1) = univ.filter (causeAt σ τ i) := by
  ext w
  simp only [causeSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, hw⟩
    have : j = i := Fin.ext (by omega)
    rw [← this]
    exact hw
  · intro hw
    exact ⟨i, rfl, hw⟩

theorem ev_inter_cause (σ τ : Equiv.Perm (Fin n)) (i : Fin n) :
    (evSet : Finset (Wn n)) ∩ (causeSet σ τ (i.val + 1) ∩ univ)
      = univ.filter (fun w => evAt w ∧ causeAt σ τ i w) := by
  rw [causeSet_eq]
  ext w
  simp [evSet]

/-- ā₁…āₙ の世界は inr (inr ()) だけ。 -/
theorem nb_model (ω : Wn n → ℝ) (σ τ : Equiv.Perm (Fin n)) :
    nbM ω (causeSet σ τ) n = {Sum.inr (Sum.inr ())} := by
  ext w
  rw [mem_nbM, mem_singleton, ← no_cause_iff σ τ w]
  constructor
  · intro H i hi
    have := H (i.val + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [causeSet_eq] at this
    exact this (mem_filter.mpr ⟨mem_univ _, hi⟩)
  · intro H r hr hw
    obtain ⟨i, -, hi⟩ := (mem_filter.mp hw).2
    exact H i hi

theorem ev_inter_nb (ω : Wn n → ℝ) (σ τ : Equiv.Perm (Fin n)) :
    (evSet : Finset (Wn n)) ∩ nbM ω (causeSet σ τ) n = ∅ := by
  rw [nb_model]
  ext w
  simp [evSet, evAt]

/-- **モデル**: 1 ⩽ n、0 < cᵣ、0 ⩽ pᵣ ⩽ 1 で、u が (57.2) の限界のなかにあれば、3n + 1 個の世界の
0 以上の重みのモデルで、公理 13 本と (57) の与件を満たし、e/h = u となるものがある。このモデルは
(56) の形の与件 e/ā₁…āₙh = 0 も満たし、ā₁…āₙh が整合なのは u < 1 − cᵣ(1 − pᵣ) (r = 1, …, n)
のとき、かつそのときに限る。 -/
theorem model57 (hn : 1 ≤ n) {c p : ℕ → ℝ} {u : ℝ} (hc : ∀ r ∈ Icc 1 n, 0 < c r)
    (hp : ∀ r ∈ Icc 1 n, 0 ≤ p r ∧ p r ≤ 1) (L : Lim57_2 n c p u) :
    ∃ (ω : Wn n → ℝ) (a : ℕ → Finset (Wn n)) (e : Finset (Wn n)),
      Boole.SysK (nnOps ω) ∧ Data57 (nnOps ω) n a e Finset.univ c p
        ∧ (nnOps ω).pr e Finset.univ = u
        ∧ (nnOps ω).pr e ((nnOps ω).and_ (nbS (nnOps ω) a n) Finset.univ) = 0
        ∧ ((nnOps ω).cons ((nnOps ω).and_ (nbS (nnOps ω) a n) Finset.univ)
            ↔ ∀ r ∈ Icc 1 n, u < 1 - c r * (1 - p r)) := by
  obtain ⟨l1, l2, l3⟩ := L
  -- 与件の積 α i = cᵣpᵣ、β i = cᵣ(1 − pᵣ) (r = i + 1) と、小さい順に並べる置換
  set α : Fin n → ℝ := fun i => c (i.val + 1) * p (i.val + 1) with hα
  set β : Fin n → ℝ := fun i => c (i.val + 1) * (1 - p (i.val + 1)) with hβ
  have hI : ∀ i : Fin n, i.val + 1 ∈ Icc 1 n := fun i => mem_Icc.mpr ⟨by omega, by omega⟩
  have α0 : ∀ i, 0 ≤ α i := fun i => mul_nonneg (hc _ (hI i)).le (hp _ (hI i)).1
  have β0 : ∀ i, 0 ≤ β i := fun i =>
    mul_nonneg (hc _ (hI i)).le (by linarith [(hp _ (hI i)).2])
  have αu : ∀ i, α i ≤ u := fun i => l1 _ (hI i)
  have βu : ∀ i, β i ≤ 1 - u := fun i => by
    have := l3 _ (hI i)
    show c (i.val + 1) * (1 - p (i.val + 1)) ≤ 1 - u
    linarith
  have i0 : Fin n := ⟨0, by omega⟩
  have u0 : 0 ≤ u := le_trans (α0 i0) (αu i0)
  have u1 : 0 ≤ 1 - u := le_trans (β0 i0) (βu i0)
  have hsum : ∑ j, α j = ∑ r ∈ Icc 1 n, c r * p r := by
    rw [Fin.sum_univ_eq_sum_range (fun i => c (i + 1) * p (i + 1)) n]
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun r => c r * p r) 0 n 1]
    congr 1
  -- 混ぜる割合 t と、原因がどれも成り立たない世界の重み z
  have hM : stair (α ∘ Tuple.sort α) n ≤ u := stair_le _ u0 (fun i => αu _) n
  obtain ⟨t, t0, t1, ht⟩ := exists_mix hM (hsum ▸ l2 : u ≤ ∑ j, α j)
  set z : ℝ := 1 - u - stair (β ∘ Tuple.sort β) n with hz
  have z0 : 0 ≤ z := by
    have := stair_le (β ∘ Tuple.sort β) u1 (fun i => βu _) n
    linarith
  set ω : Wn n → ℝ := wt α β (Tuple.sort α) (Tuple.sort β) t z with hω
  have ω0 : ∀ w, 0 ≤ ω w :=
    wt_nonneg α β _ _ t z α0 β0 (Tuple.monotone_sort α) (Tuple.monotone_sort β) t0 t1 z0
  -- 重みの和
  have tot : wsum ω Finset.univ = 1 := by
    show ∑ w, ω w = 1
    rw [hω, sum_all, ht, hz]
    ring
  have htot : 0 < wsum ω Finset.univ := by rw [tot]; exact one_pos
  have sA : ∀ i : Fin n, wsum ω (causeSet (Tuple.sort α) (Tuple.sort β) (i.val + 1) ∩ univ)
      = c (i.val + 1) := by
    intro i
    rw [inter_univ, causeSet_eq]
    show ∑ w ∈ univ.filter _, ω w = _
    rw [sum_filter, hω, sum_cause]
    show c (i.val + 1) * p (i.val + 1) + c (i.val + 1) * (1 - p (i.val + 1)) = c (i.val + 1)
    ring
  have sEA : ∀ i : Fin n,
      wsum ω (evSet ∩ (causeSet (Tuple.sort α) (Tuple.sort β) (i.val + 1) ∩ univ))
        = c (i.val + 1) * p (i.val + 1) := by
    intro i
    rw [ev_inter_cause]
    show ∑ w ∈ univ.filter _, ω w = _
    rw [sum_filter, hω, sum_ev_cause]
  have sE : wsum ω (evSet ∩ univ) = u := by
    rw [inter_univ]
    show ∑ w ∈ univ.filter evAt, ω w = _
    rw [sum_filter, hω, sum_ev, ht]
  have sN : wsum ω (nbM ω (causeSet (Tuple.sort α) (Tuple.sort β)) n ∩ univ) = z := by
    rw [inter_univ, nb_model]
    show ∑ w ∈ {Sum.inr (Sum.inr ())}, ω w = z
    rw [sum_singleton]
    rfl
  refine ⟨ω, causeSet (Tuple.sort α) (Tuple.sort β), evSet, sysK_nn ω0 htot,
    ⟨htot, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, rfl⟩ : ∃ i : Fin n, i.val + 1 = r :=
      ⟨⟨r - 1, by have := mem_Icc.mp hr; omega⟩, by have := mem_Icc.mp hr; simp; omega⟩
    show wpr ω (causeSet (Tuple.sort α) (Tuple.sort β) (i.val + 1)) univ = c (i.val + 1)
    unfold wpr
    rw [sA, tot, div_one]
  · intro r hr
    obtain ⟨i, rfl⟩ : ∃ i : Fin n, i.val + 1 = r :=
      ⟨⟨r - 1, by have := mem_Icc.mp hr; omega⟩, by have := mem_Icc.mp hr; simp; omega⟩
    show wpr ω evSet (causeSet (Tuple.sort α) (Tuple.sort β) (i.val + 1) ∩ univ) = p (i.val + 1)
    unfold wpr
    rw [sEA, sA]
    exact mul_div_cancel_left₀ _ (hc _ (hI i)).ne'
  · show wpr ω (evSet ∩ nbM ω (causeSet (Tuple.sort α) (Tuple.sort β)) n) univ = 0
    unfold wpr
    rw [ev_inter_nb, empty_inter]
    show (∑ w ∈ (∅ : Finset (Wn n)), ω w) / _ = 0
    rw [sum_empty, zero_div]
  · show wpr ω evSet univ = u
    unfold wpr
    rw [sE, tot, div_one]
  · show wpr ω evSet (nbM ω (causeSet (Tuple.sort α) (Tuple.sort β)) n ∩ univ) = 0
    unfold wpr
    rw [← inter_assoc, ev_inter_nb, empty_inter]
    show (∑ w ∈ (∅ : Finset (Wn n)), ω w) / _ = 0
    rw [sum_empty, zero_div]
  · show 0 < wsum ω (nbM ω (causeSet (Tuple.sort α) (Tuple.sort β)) n ∩ univ) ↔ _
    rw [sN]
    constructor
    · intro hpos r hr
      obtain ⟨i, rfl⟩ : ∃ i : Fin n, i.val + 1 = r :=
        ⟨⟨r - 1, by have := mem_Icc.mp hr; omega⟩, by have := mem_Icc.mp hr; simp; omega⟩
      -- β i ⩽ stair (β ∘ σ) n: 最大の段
      have hle : β i ≤ stair (β ∘ Tuple.sort β) n := by
        have hlast : stair (β ∘ Tuple.sort β) n = (β ∘ Tuple.sort β) ⟨n - 1, by omega⟩ := by
          have := stair_succ (β ∘ Tuple.sort β) ⟨n - 1, by omega⟩
          rw [← this]
          congr 1
          show n = n - 1 + 1
          omega
        rw [hlast]
        have hm := Tuple.monotone_sort β
          (show (Tuple.sort β).symm i ≤ ⟨n - 1, by omega⟩ from by
            rw [Fin.le_def]
            show ((Tuple.sort β).symm i).val ≤ n - 1
            have := ((Tuple.sort β).symm i).isLt
            omega)
        simpa using hm
      have : c (i.val + 1) * (1 - p (i.val + 1)) ≤ stair (β ∘ Tuple.sort β) n := hle
      rw [hz] at hpos
      linarith
    · intro H
      have hlt : stair (β ∘ Tuple.sort β) n < 1 - u := by
        refine stair_lt _ ?_ (fun i => ?_) n
        · have := H _ (hI i0)
          have b := β0 i0
          have : c ((i0 : Fin n).val + 1) * (1 - p ((i0 : Fin n).val + 1)) < 1 - u := by linarith
          exact lt_of_le_of_lt b this
        · have := H _ (hI ((Tuple.sort β) i))
          show c (((Tuple.sort β) i).val + 1) * (1 - p (((Tuple.sort β) i).val + 1)) < 1 - u
          linarith
      rw [hz]
      linarith

end Model

/-! ## § 4 起こる値はちょうど (57.2) の限界のなか (項目 3) -/

/-- **どの値も起こる**: 1 ⩽ n、0 < cᵣ、0 ⩽ pᵣ ⩽ 1 (r = 1, …, n) で、u が (57.2) の限界のなかに
あれば、公理 13 本を満たす構造 S と、そのなかの a, e, h で、(57) の与件を満たし e/h = u と
なるものがある。ā₁…āₙh の整合性は求めていない。 -/
theorem every_value_realized57 {n : ℕ} (hn : 1 ≤ n) {c p : ℕ → ℝ} {u : ℝ}
    (hc : ∀ r ∈ Icc 1 n, 0 < c r) (hp : ∀ r ∈ Icc 1 n, 0 ≤ p r ∧ p r ≤ 1)
    (L : Lim57_2 n c p u) :
    ∃ (S : Ops) (a : ℕ → S.P) (e h : S.P), Boole.SysK S ∧ Data57 S n a e h c p
      ∧ S.pr e h = u := by
  obtain ⟨ω, a, e, hS, hD, hu, -, -⟩ := model57 hn hc hp L
  exact ⟨nnOps ω, a, e, Finset.univ, hS, hD, hu⟩

/-- **(56) の形の与件でも同じ**: 上の構造は e/ā₁…āₙh = 0 も満たすように取れる (ā₁…āₙh が整合で
ないときは、約定の 0 で満たす)。 -/
theorem every_value_realized57_form56 {n : ℕ} (hn : 1 ≤ n) {c p : ℕ → ℝ} {u : ℝ}
    (hc : ∀ r ∈ Icc 1 n, 0 < c r) (hp : ∀ r ∈ Icc 1 n, 0 ≤ p r ∧ p r ≤ 1)
    (L : Lim57_2 n c p u) :
    ∃ (S : Ops) (a : ℕ → S.P) (e h : S.P), Boole.SysK S ∧ Data57 S n a e h c p
      ∧ S.pr e h = u ∧ S.pr e (S.and_ (nbS S a n) h) = 0 := by
  obtain ⟨ω, a, e, hS, hD, hu, h56, -⟩ := model57 hn hc hp L
  exact ⟨nnOps ω, a, e, Finset.univ, hS, hD, hu, h56⟩

/-- **ā₁…āₙh も整合な形**: さらに u < 1 − cᵣ(1 − pᵣ) (r = 1, …, n) ならば、構造は ā₁…āₙh が
整合なものに取れる。 -/
theorem every_value_realized57_cons {n : ℕ} (hn : 1 ≤ n) {c p : ℕ → ℝ} {u : ℝ}
    (hc : ∀ r ∈ Icc 1 n, 0 < c r) (hp : ∀ r ∈ Icc 1 n, 0 ≤ p r ∧ p r ≤ 1)
    (L : Lim57_2 n c p u) (hs : ∀ r ∈ Icc 1 n, u < 1 - c r * (1 - p r)) :
    ∃ (S : Ops) (a : ℕ → S.P) (e h : S.P), Boole.SysK S ∧ Data57 S n a e h c p
      ∧ S.pr e h = u ∧ S.cons (S.and_ (nbS S a n) h) := by
  obtain ⟨ω, a, e, hS, hD, hu, -, hcons⟩ := model57 hn hc hp L
  exact ⟨nnOps ω, a, e, Finset.univ, hS, hD, hu, hcons.mpr hs⟩

/-- **同値 (起こる値はちょうど限界のなか)**: 1 ⩽ n、0 < cᵣ のとき、公理 13 本と (57) の与件を
満たし e/h = u となる構造がある ⇔ 0 ⩽ pᵣ ⩽ 1 (r = 1, …, n)、かつ u が (57.2) の限界のなかにある。
2 個の場合の realized_iff (limits_55_sharp.lean) の n 個版。 -/
theorem realized57_iff {n : ℕ} (hn : 1 ≤ n) {c p : ℕ → ℝ} {u : ℝ}
    (hc : ∀ r ∈ Icc 1 n, 0 < c r) :
    (∃ (S : Ops) (a : ℕ → S.P) (e h : S.P), Boole.SysK S ∧ Data57 S n a e h c p
        ∧ S.pr e h = u)
      ↔ ((∀ r ∈ Icc 1 n, 0 ≤ p r ∧ p r ≤ 1) ∧ Lim57_2 n c p u) := by
  constructor
  · rintro ⟨S, a, e, h, hS, hD, rfl⟩
    exact ⟨fun r hr => (data_range57 hS hD r hr).2, lim57_2_of_data hS hn hD⟩
  · rintro ⟨h1, h2⟩
    exact every_value_realized57 hn hc h1 h2

/-- **同値 (ā₁…āₙh も整合な構造)**: 1 ⩽ n、0 < cᵣ のとき、公理 13 本と (57) の与件を満たし、
ā₁…āₙh が整合で e/h = u となる構造がある ⇔ 0 ⩽ pᵣ ⩽ 1、u が (57.2) の限界のなかにあり、かつ
r = 1, …, n のすべてで u < 1 − cᵣ(1 − pᵣ)。2 個の場合の realized_cons_iff の n 個版で、条件の形は
同じ (上限 1 − cᵣ(1 − pᵣ) のそれぞれが狭義になる)。 -/
theorem realized57_cons_iff {n : ℕ} (hn : 1 ≤ n) {c p : ℕ → ℝ} {u : ℝ}
    (hc : ∀ r ∈ Icc 1 n, 0 < c r) :
    (∃ (S : Ops) (a : ℕ → S.P) (e h : S.P), Boole.SysK S ∧ Data57 S n a e h c p
        ∧ S.pr e h = u ∧ S.cons (S.and_ (nbS S a n) h))
      ↔ ((∀ r ∈ Icc 1 n, 0 ≤ p r ∧ p r ≤ 1) ∧ Lim57_2 n c p u
          ∧ ∀ r ∈ Icc 1 n, u < 1 - c r * (1 - p r)) := by
  constructor
  · rintro ⟨S, a, e, h, hS, hD, rfl, hcq⟩
    exact ⟨fun r hr => (data_range57 hS hD r hr).2, lim57_2_of_data hS hn hD,
      strict_of_cons_nb hS hD hcq⟩
  · rintro ⟨h1, h2, h3⟩
    exact every_value_realized57_cons hn hc h1 h2 h3

/-- **与件を満たす構造がある条件**: 1 ⩽ n、0 < cᵣ のとき、公理 13 本と (57) の与件を満たす構造が
ある ⇔ 0 ⩽ pᵣ ⩽ 1、かつどの r, s についても cᵣpᵣ ⩽ 1 − c_s(1 − p_s)。2 個の場合の
model_exists_iff (`TwoConds`) の n 個版で、n ⩾ 3 でも条件は二つずつの組のものだけである
(r = s の場合は cᵣ ⩽ 1)。 -/
theorem model_exists57_iff {n : ℕ} (hn : 1 ≤ n) {c p : ℕ → ℝ} (hc : ∀ r ∈ Icc 1 n, 0 < c r) :
    (∃ (S : Ops) (a : ℕ → S.P) (e h : S.P), Boole.SysK S ∧ Data57 S n a e h c p)
      ↔ ((∀ r ∈ Icc 1 n, 0 ≤ p r ∧ p r ≤ 1)
          ∧ ∀ r ∈ Icc 1 n, ∀ s ∈ Icc 1 n, c r * p r ≤ 1 - c s * (1 - p s)) := by
  constructor
  · rintro ⟨S, a, e, h, hS, hD⟩
    have hp := fun r hr => (data_range57 hS hD r hr).2
    have h0 : ∀ r ∈ Icc 1 n, 0 ≤ c r * p r := fun r hr => mul_nonneg (hc r hr).le (hp r hr).1
    exact ⟨hp, (lim57_2_nonempty_iff hn h0).mp ⟨_, lim57_2_of_data hS hn hD⟩⟩
  · rintro ⟨hp, H⟩
    have h0 : ∀ r ∈ Icc 1 n, 0 ≤ c r * p r := fun r hr => mul_nonneg (hc r hr).le (hp r hr).1
    obtain ⟨u, L⟩ := (lim57_2_nonempty_iff hn h0).mpr H
    obtain ⟨S, a, e, h, hS, hD, -⟩ := every_value_realized57 hn hc hp L
    exact ⟨S, a, e, h, hS, hD⟩

/-! ## § 5 両端と (57.5) の値 (項目 3・4) -/

/-- **下限は届く**: 与件を満たす構造があるならば、下限のうち最大のもの c_m p_m に e/h が等しい
構造がある。 -/
theorem lower_end_realized57 {n : ℕ} (hn : 1 ≤ n) {c p : ℕ → ℝ} (hc : ∀ r ∈ Icc 1 n, 0 < c r)
    (hp : ∀ r ∈ Icc 1 n, 0 ≤ p r ∧ p r ≤ 1)
    (H : ∀ r ∈ Icc 1 n, ∀ s ∈ Icc 1 n, c r * p r ≤ 1 - c s * (1 - p s)) :
    ∃ m ∈ Icc 1 n, (∀ r ∈ Icc 1 n, c r * p r ≤ c m * p m)
      ∧ ∃ (S : Ops) (a : ℕ → S.P) (e h : S.P), Boole.SysK S ∧ Data57 S n a e h c p
          ∧ S.pr e h = c m * p m := by
  have hne : (Icc 1 n).Nonempty := ⟨1, mem_Icc.mpr ⟨le_refl 1, hn⟩⟩
  obtain ⟨m, hm, hmax⟩ := exists_max_image (Icc 1 n) (fun r => c r * p r) hne
  have h0 : ∀ r ∈ Icc 1 n, 0 ≤ c r * p r := fun r hr => mul_nonneg (hc r hr).le (hp r hr).1
  exact ⟨m, hm, hmax, every_value_realized57 hn hc hp
    ⟨hmax, single_le_sum (f := fun r => c r * p r) h0 hm, fun s hs => H m hm s hs⟩⟩

/-- **(57.5) の値 Σcᵣpᵣ が起こる条件**: 1 ⩽ n、0 < cᵣ、0 ⩽ pᵣ ⩽ 1 のとき、公理 13 本と (57) の
与件を満たし e/h = Σ₁ⁿ cᵣpᵣ となる構造がある ⇔ 和がどの 1 − cᵣ(1 − pᵣ) よりも大きくない。 -/
theorem sum_realized57_iff {n : ℕ} (hn : 1 ≤ n) {c p : ℕ → ℝ} (hc : ∀ r ∈ Icc 1 n, 0 < c r)
    (hp : ∀ r ∈ Icc 1 n, 0 ≤ p r ∧ p r ≤ 1) :
    (∃ (S : Ops) (a : ℕ → S.P) (e h : S.P), Boole.SysK S ∧ Data57 S n a e h c p
        ∧ S.pr e h = ∑ r ∈ Icc 1 n, c r * p r)
      ↔ ∀ r ∈ Icc 1 n, ∑ s ∈ Icc 1 n, c s * p s ≤ 1 - c r * (1 - p r) := by
  have h0 : ∀ r ∈ Icc 1 n, 0 ≤ c r * p r := fun r hr => mul_nonneg (hc r hr).le (hp r hr).1
  rw [realized57_iff hn hc]
  constructor
  · rintro ⟨-, -, -, l3⟩
    exact l3
  · intro H
    exact ⟨hp, fun r hr => single_le_sum (f := fun r => c r * p r) h0 hr, le_refl _, H⟩

/-- **(57.5) の等式は与件からは出ない**: n ⩾ 2、0 < cᵣ、0 < pᵣ ⩽ 1 で、与件を満たす構造が
あるならば、e/h < Σ₁ⁿ cᵣpᵣ となる構造がある (e/h が下限 c_m p_m に等しい構造)。 -/
theorem eq_57_5_not_forced {n : ℕ} (hn : 2 ≤ n) {c p : ℕ → ℝ} (hc : ∀ r ∈ Icc 1 n, 0 < c r)
    (hp : ∀ r ∈ Icc 1 n, 0 < p r ∧ p r ≤ 1)
    (H : ∀ r ∈ Icc 1 n, ∀ s ∈ Icc 1 n, c r * p r ≤ 1 - c s * (1 - p s)) :
    ∃ (S : Ops) (a : ℕ → S.P) (e h : S.P), Boole.SysK S ∧ Data57 S n a e h c p
      ∧ S.pr e h < ∑ r ∈ Icc 1 n, c r * p r := by
  obtain ⟨m, hm, -, S, a, e, h, hS, hD, hu⟩ :=
    lower_end_realized57 (by omega) hc (fun r hr => ⟨(hp r hr).1.le, (hp r hr).2⟩) H
  refine ⟨S, a, e, h, hS, hD, ?_⟩
  rw [hu]
  -- m と違う添字 s を一つ取ると、和は c_m p_m + c_s p_s 以上
  obtain ⟨s, hs, hsm⟩ : ∃ s ∈ Icc 1 n, s ≠ m := by
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · exact ⟨2, mem_Icc.mpr ⟨by omega, hn⟩, by omega⟩
    · exact ⟨1, mem_Icc.mpr ⟨le_refl 1, by omega⟩, by omega⟩
  have hpos : ∀ r ∈ Icc 1 n, 0 < c r * p r := fun r hr => mul_pos (hc r hr) (hp r hr).1
  have hsub : ({m, s} : Finset ℕ) ⊆ Icc 1 n := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact hm
    · rw [mem_singleton.mp hr]; exact hs
  have hle : ∑ r ∈ ({m, s} : Finset ℕ), c r * p r ≤ ∑ r ∈ Icc 1 n, c r * p r :=
    sum_le_sum_of_subset_of_nonneg hsub (fun r hr _ => (hpos r hr).le)
  rw [sum_pair (Ne.symm hsm)] at hle
  have := hpos s hs
  linarith

/-- **上限 1 − cᵣ(1 − pᵣ) が届く条件 (ā₁…āₙh の整合性を求めない)**: その値が (57.2) の限界の
なかにあること、すなわちほかの上限よりも大きくなく、下限のどれよりも小さくないこと。 -/
theorem upper_r_realized57_iff {n : ℕ} (hn : 1 ≤ n) {c p : ℕ → ℝ} (hc : ∀ r ∈ Icc 1 n, 0 < c r)
    (hp : ∀ r ∈ Icc 1 n, 0 ≤ p r ∧ p r ≤ 1) (r : ℕ) :
    (∃ (S : Ops) (a : ℕ → S.P) (e h : S.P), Boole.SysK S ∧ Data57 S n a e h c p
        ∧ S.pr e h = 1 - c r * (1 - p r))
      ↔ Lim57_2 n c p (1 - c r * (1 - p r)) := by
  rw [realized57_iff hn hc]
  exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩

/-- **上限 1 − cᵣ(1 − pᵣ) は、ā₁…āₙh が整合な構造では届かない** (どの n、どの与件でも)。 -/
theorem upper_r_never_cons {n : ℕ} {c p : ℕ → ℝ} {r : ℕ} (hr : r ∈ Icc 1 n) :
    ¬ ∃ (S : Ops) (a : ℕ → S.P) (e h : S.P), Boole.SysK S ∧ Data57 S n a e h c p
        ∧ S.pr e h = 1 - c r * (1 - p r) ∧ S.cons (S.and_ (nbS S a n) h) := by
  rintro ⟨S, a, e, h, hS, hD, hu, hcq⟩
  have := strict_of_cons_nb hS hD hcq r hr
  linarith

/-- **和の上限が、ā₁…āₙh が整合な構造で届く条件**: 和がどの 1 − cᵣ(1 − pᵣ) よりも狭義に小さい
こと (2 個の場合の sum_cons_iff の n 個版)。 -/
theorem sum_realized57_cons_iff {n : ℕ} (hn : 1 ≤ n) {c p : ℕ → ℝ}
    (hc : ∀ r ∈ Icc 1 n, 0 < c r) (hp : ∀ r ∈ Icc 1 n, 0 ≤ p r ∧ p r ≤ 1) :
    (∃ (S : Ops) (a : ℕ → S.P) (e h : S.P), Boole.SysK S ∧ Data57 S n a e h c p
        ∧ S.pr e h = ∑ r ∈ Icc 1 n, c r * p r ∧ S.cons (S.and_ (nbS S a n) h))
      ↔ ∀ r ∈ Icc 1 n, ∑ s ∈ Icc 1 n, c s * p s < 1 - c r * (1 - p r) := by
  have h0 : ∀ r ∈ Icc 1 n, 0 ≤ c r * p r := fun r hr => mul_nonneg (hc r hr).le (hp r hr).1
  rw [realized57_cons_iff hn hc]
  constructor
  · rintro ⟨-, -, h3⟩
    exact h3
  · intro H
    exact ⟨hp, ⟨fun r hr => single_le_sum (f := fun r => c r * p r) h0 hr, le_refl _,
      fun r hr => (H r hr).le⟩, H⟩

/-- **下限が、ā₁…āₙh が整合な構造で届く条件**: 下限のうち最大のもの c_m p_m がどの
1 − cᵣ(1 − pᵣ) よりも狭義に小さいこと (2 個の場合の lower_cons_iff の n 個版)。 -/
theorem lower_realized57_cons_iff {n : ℕ} (hn : 1 ≤ n) {c p : ℕ → ℝ}
    (hc : ∀ r ∈ Icc 1 n, 0 < c r) (hp : ∀ r ∈ Icc 1 n, 0 ≤ p r ∧ p r ≤ 1) {m : ℕ}
    (hm : m ∈ Icc 1 n) (hmax : ∀ r ∈ Icc 1 n, c r * p r ≤ c m * p m) :
    (∃ (S : Ops) (a : ℕ → S.P) (e h : S.P), Boole.SysK S ∧ Data57 S n a e h c p
        ∧ S.pr e h = c m * p m ∧ S.cons (S.and_ (nbS S a n) h))
      ↔ ∀ r ∈ Icc 1 n, c m * p m < 1 - c r * (1 - p r) := by
  have h0 : ∀ r ∈ Icc 1 n, 0 ≤ c r * p r := fun r hr => mul_nonneg (hc r hr).le (hp r hr).1
  rw [realized57_cons_iff hn hc]
  constructor
  · rintro ⟨-, -, h3⟩
    exact h3
  · intro H
    exact ⟨hp, ⟨hmax, single_le_sum (f := fun r => c r * p r) h0 hm,
      fun r hr => (H r hr).le⟩, H⟩

/-! ### 数値例: n = 3、c₁ = c₂ = c₃ = p₁ = p₂ = p₃ = 1/2 -/

/-- この与件では (57.2) の限界は 1/4 ⩽ u ⩽ 3/4 (下限 cᵣpᵣ = 1/4、和 3/4、1 − cᵣ(1 − pᵣ) = 3/4)。 -/
theorem three_half_lim (u : ℝ) :
    Lim57_2 3 (fun _ => 1/2) (fun _ => 1/2) u ↔ (1/4 ≤ u ∧ u ≤ 3/4) := by
  have hI : Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  unfold Lim57_2
  rw [hI]
  constructor
  · rintro ⟨l1, -, l3⟩
    have a := l1 1 (by simp)
    have b := l3 1 (by simp)
    norm_num at a b
    exact ⟨a, b⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun r _ => ?_, ?_, fun r _ => ?_⟩
    · norm_num
      linarith
    · rw [sum_const]
      norm_num
      linarith
    · norm_num
      linarith

/-- **数値例 (どの値も起こる)**: 三つの原因、c = p = 1/2 で、起こる e/h はちょうど 1/4 ⩽ u ⩽ 3/4。 -/
theorem three_half_iff (u : ℝ) :
    (∃ (S : Ops) (a : ℕ → S.P) (e h : S.P), Boole.SysK S
        ∧ Data57 S 3 a e h (fun _ => 1/2) (fun _ => 1/2) ∧ S.pr e h = u)
      ↔ (1/4 ≤ u ∧ u ≤ 3/4) := by
  rw [realized57_iff (by norm_num) (fun _ _ => by norm_num), three_half_lim]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    exact ⟨fun _ _ => by norm_num, h⟩

/-- **数値例 (ā₁ā₂ā₃h が整合な構造)**: 同じ与件で、ā₁ā₂ā₃h が整合な構造で起こる e/h はちょうど
1/4 ⩽ u < 3/4。上端 3/4 は和 Σcᵣpᵣ でもあり 1 − cᵣ(1 − pᵣ) でもあって、届かない。 -/
theorem three_half_cons_iff (u : ℝ) :
    (∃ (S : Ops) (a : ℕ → S.P) (e h : S.P), Boole.SysK S
        ∧ Data57 S 3 a e h (fun _ => 1/2) (fun _ => 1/2) ∧ S.pr e h = u
        ∧ S.cons (S.and_ (nbS S a 3) h))
      ↔ (1/4 ≤ u ∧ u < 3/4) := by
  rw [realized57_cons_iff (by norm_num) (fun _ _ => by norm_num), three_half_lim]
  constructor
  · rintro ⟨-, ⟨h1, -⟩, h3⟩
    have b := h3 1 (by simp)
    norm_num at b
    exact ⟨h1, b⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun _ _ => by norm_num, ⟨h1, h2.le⟩, fun r _ => ?_⟩
    norm_num
    linarith

/-- **数値例 (上端)**: 同じ与件で e/h = 3/4 となる構造があり、そのどれでも ā₁ā₂ā₃/h = 0 で、
ā₁ā₂ā₃h は整合でない。(57) の与件 eā₁ā₂ā₃/h = 0 の前提は h で、この構造でも整合である。 -/
theorem three_half_upper_end :
    (∃ (S : Ops) (a : ℕ → S.P) (e h : S.P), Boole.SysK S
        ∧ Data57 S 3 a e h (fun _ => 1/2) (fun _ => 1/2) ∧ S.pr e h = 3/4)
      ∧ ∀ (S : Ops) (a : ℕ → S.P) (e h : S.P), Boole.SysK S
          → Data57 S 3 a e h (fun _ => 1/2) (fun _ => 1/2) → S.pr e h = 3/4
          → S.cons h ∧ S.pr (nbS S a 3) h = 0 ∧ ¬ S.cons (S.and_ (nbS S a 3) h) := by
  refine ⟨(three_half_iff (3/4)).mpr ⟨by norm_num, le_refl _⟩, ?_⟩
  intro S a e h hS hD hu
  have hz : S.pr (nbS S a 3) h = 0 :=
    nb_zero_of_upper hS hD (r := 1) (by simp) (by rw [hu]; norm_num)
  exact ⟨hD.1, hz, fun hcq => (noX_of_sysK hS).pos_src _ _ hcq hz⟩

/-! ## § 6 n = 2: 2 個の場合の定理と同じ値の集まり -/

/-- n = 2 では、(57.2) の限界は GT12 の L・U ((56.1) の区間の両端) で書ける。 -/
theorem lim57_2_two_LU (c p : ℕ → ℝ) (u : ℝ) :
    Lim57_2 2 c p u ↔ (GT12.L (c 1) (c 2) (p 1) (p 2) ≤ u ∧ u ≤ GT12.U (c 1) (c 2) (p 1) (p 2)) :=
  lim57_2_two_iff c p u

/-- **n = 2 での一致**: 0 < c₁、0 < c₂ のとき、(57) の形の与件 (eā₁ā₂/h = 0) を満たす構造で起こる
u の集まりは、(56) の形の与件 (e/ā₁ā₂h = 0) を満たす構造で起こる u の集まり (realized_iff) と
同じである。 -/
theorem realized57_two_iff_realized56 {c p : ℕ → ℝ} {u : ℝ} (hc₁ : 0 < c 1) (hc₂ : 0 < c 2) :
    (∃ (S : Ops) (a : ℕ → S.P) (e h : S.P), Boole.SysK S ∧ Data57 S 2 a e h c p
        ∧ S.pr e h = u)
      ↔ (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S
          ∧ GT12.DataS S a₁ a₂ e h (c 1) (c 2) (p 1) (p 2) ∧ S.pr e h = u) := by
  have hI : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hc : ∀ r ∈ Icc 1 2, 0 < c r := by
    intro r hr
    rw [hI] at hr
    rcases mem_insert.mp hr with rfl | hr
    · exact hc₁
    · rw [mem_singleton.mp hr]; exact hc₂
  rw [realized57_iff (by norm_num) hc, realized_iff hc₁ hc₂, lim57_2_two_LU]
  constructor
  · rintro ⟨hp, hL, hU⟩
    exact ⟨(hp 1 (by rw [hI]; simp)).2, (hp 2 (by rw [hI]; simp)).2, hL, hU⟩
  · rintro ⟨h1, h2, hL, hU⟩
    obtain ⟨hd, -⟩ := interval_data_side hc₁ hc₂ h1 h2 hL hU
    obtain ⟨-, -, -, -, k5, k6, k7, k8⟩ := hd
    refine ⟨fun r hr => ?_, hL, hU⟩
    rw [hI] at hr
    rcases mem_insert.mp hr with rfl | hr
    · exact ⟨k5, k6⟩
    · rw [mem_singleton.mp hr]; exact ⟨k7, k8⟩

end TP15x17.Lim57.Sharp

/-! ## § 7 依存公理の検査 (外れればコンパイルが落ちる) -/

open Lean Elab Command in
run_cmd liftCoreM do
  -- どの定理も Lean 標準の公理だけに依る (構造の上の定理とモデル; KeynesI の公理に依らない)
  for n in [``TP15x17.Lim57.Sharp.nbS_succ, ``TP15x17.Lim57.Sharp.conj_le_left_s,
      ``TP15x17.Lim57.Sharp.conj_le_right_s, ``TP15x17.Lim57.Sharp.assoc_s,
      ``TP15x17.Lim57.Sharp.sum_bound_s, ``TP15x17.Lim57.Sharp.lim57_2_of_data,
      ``TP15x17.Lim57.Sharp.data_range57, ``TP15x17.Lim57.Sharp.nbS_le_not,
      ``TP15x17.Lim57.Sharp.strict_of_cons_nb, ``TP15x17.Lim57.Sharp.nb_zero_of_upper,
      ``TP15x17.Lim57.Sharp.exh_57_of_56_s, ``TP15x17.Lim57.Sharp.stmt56_1_from_57_2,
      ``TP15x17.Lim57.Sharp.mem_nbM, ``TP15x17.Lim57.Sharp.causeSet_eq,
      ``TP15x17.Lim57.Sharp.ev_inter_cause, ``TP15x17.Lim57.Sharp.nb_model,
      ``TP15x17.Lim57.Sharp.ev_inter_nb, ``TP15x17.Lim57.Sharp.model57,
      ``TP15x17.Lim57.Sharp.every_value_realized57,
      ``TP15x17.Lim57.Sharp.every_value_realized57_form56,
      ``TP15x17.Lim57.Sharp.every_value_realized57_cons, ``TP15x17.Lim57.Sharp.realized57_iff,
      ``TP15x17.Lim57.Sharp.realized57_cons_iff, ``TP15x17.Lim57.Sharp.model_exists57_iff,
      ``TP15x17.Lim57.Sharp.lower_end_realized57, ``TP15x17.Lim57.Sharp.sum_realized57_iff,
      ``TP15x17.Lim57.Sharp.eq_57_5_not_forced, ``TP15x17.Lim57.Sharp.upper_r_realized57_iff,
      ``TP15x17.Lim57.Sharp.upper_r_never_cons, ``TP15x17.Lim57.Sharp.sum_realized57_cons_iff,
      ``TP15x17.Lim57.Sharp.lower_realized57_cons_iff, ``TP15x17.Lim57.Sharp.three_half_lim,
      ``TP15x17.Lim57.Sharp.three_half_iff, ``TP15x17.Lim57.Sharp.three_half_cons_iff,
      ``TP15x17.Lim57.Sharp.three_half_upper_end, ``TP15x17.Lim57.Sharp.lim57_2_two_LU,
      ``TP15x17.Lim57.Sharp.realized57_two_iff_realized56] do
    unless ← TP15x17.Lim57.onlyStd n do
      throwError "{n} が Lean 標準以外の公理に依存している"
  -- stmt56_1_from_57_2 の証明は lim57_2_of_data を通る (stmt56_1_of_sysK を使わない)
  let env ← getEnv
  let some c := env.find? ``TP15x17.Lim57.Sharp.stmt56_1_from_57_2 | throwError "not found"
  let some v := c.value? | throwError "no value"
  unless v.getUsedConstants.contains ``TP15x17.Lim57.Sharp.lim57_2_of_data do
    throwError "stmt56_1_from_57_2 の証明が lim57_2_of_data を使っていない"
  if v.getUsedConstants.contains ``TP15x17.Sharp.stmt56_1_of_sysK then
    throwError "stmt56_1_from_57_2 の証明が stmt56_1_of_sysK を使っている"

/-! # 監査クエリ (判定数には数えない) -/

-- § 2 構造の上の導出
#print axioms TP15x17.Lim57.Sharp.sum_bound_s
#print axioms TP15x17.Lim57.Sharp.lim57_2_of_data
#print axioms TP15x17.Lim57.Sharp.data_range57
#print axioms TP15x17.Lim57.Sharp.nbS_le_not
#print axioms TP15x17.Lim57.Sharp.strict_of_cons_nb
#print axioms TP15x17.Lim57.Sharp.nb_zero_of_upper
#print axioms TP15x17.Lim57.Sharp.exh_57_of_56_s
#print axioms TP15x17.Lim57.Sharp.stmt56_1_from_57_2
-- § 3 モデル
#print axioms TP15x17.Lim57.Sharp.mem_nbM
#print axioms TP15x17.Lim57.Sharp.nb_model
#print axioms TP15x17.Lim57.Sharp.model57
-- § 4 起こる値
#print axioms TP15x17.Lim57.Sharp.every_value_realized57
#print axioms TP15x17.Lim57.Sharp.every_value_realized57_form56
#print axioms TP15x17.Lim57.Sharp.every_value_realized57_cons
#print axioms TP15x17.Lim57.Sharp.realized57_iff
#print axioms TP15x17.Lim57.Sharp.realized57_cons_iff
#print axioms TP15x17.Lim57.Sharp.model_exists57_iff
-- § 5 両端と (57.5) の値、数値例
#print axioms TP15x17.Lim57.Sharp.lower_end_realized57
#print axioms TP15x17.Lim57.Sharp.sum_realized57_iff
#print axioms TP15x17.Lim57.Sharp.eq_57_5_not_forced
#print axioms TP15x17.Lim57.Sharp.upper_r_realized57_iff
#print axioms TP15x17.Lim57.Sharp.upper_r_never_cons
#print axioms TP15x17.Lim57.Sharp.sum_realized57_cons_iff
#print axioms TP15x17.Lim57.Sharp.lower_realized57_cons_iff
#print axioms TP15x17.Lim57.Sharp.three_half_lim
#print axioms TP15x17.Lim57.Sharp.three_half_iff
#print axioms TP15x17.Lim57.Sharp.three_half_cons_iff
#print axioms TP15x17.Lim57.Sharp.three_half_upper_end
-- § 6 n = 2
#print axioms TP15x17.Lim57.Sharp.lim57_2_two_LU
#print axioms TP15x17.Lim57.Sharp.realized57_two_iff_realized56
