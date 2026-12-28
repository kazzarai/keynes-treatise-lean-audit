/-
# others/tp15x17/limits_57_2_addenda.lean — 原因が n 個の場合の限界 (57.2): B85 への追補 (B86)

**比較用。docs/全数台帳 に対応する行は無く、判定数 (check_all の [3]) にも数えない。**
**ここに置くのは Keynes の式ではなく、報告者が足した定理である (B86)。** B85 の 3 本
(limits_57_2_arith.lean・limits_57_2_from_55.lean・limits_57_2_sharp.lean) の定理の文と証明は
変えず、足りなかった定理をここに足す。構造の枠 (`Ops`、`Boole.SysK`、`Data57`、`Lim57_2`) は
それらのものをそのまま使う。新しい公理は置かない。

## 原文 (1921 年版の頁画像 img_all/folio_190・191 で照合。B85 の 3 本の冒頭と同じ箇所)
  folio 190 (第17章 (57)): "But since the n causes are supposed to be exhaustive eā₁ … āₙ/h = 0"
  folio 191 (第17章 (57.2)): "∴ e/h lies between the greatest of {c₁p₁, ⋮, cₙpₙ} and the least of
    {Σ₁ⁿ cᵣpᵣ, 1 − c₁(1 − p₁), ⋮, 1 − cₙ(1 − pₙ)}."

## 対応表
  | 項目 | 定理 | 言明 |
  |---|---|---|
  | 1 上端 | upper_end_realized57 | 与件を満たす構造があれば、上限のうち最小のもの U に e/h が等しい構造がある (2 個の場合の upper_end_realized の n 個版) |
  | 1 上端 | upper_end_realized57_cons_iff | U が上限の候補のひとつで U ⩽ Σcᵣpᵣ のとき、ā₁…āₙh が整合な構造で e/h = U ⇔ どの r でも Σc_sp_s < 1 − cᵣ(1 − pᵣ) (upper_end_cons_iff の n 個版) |
  | 1 n = 2 | upper_two_is_least | n = 2 では GT12.U が、上の行の U の仮定 (上限の候補のひとつで、和よりも大きくない) を満たす |
  | 2 Def. X | lim57_2_needs_def_X | Def. X を外した 11 本を満たす構造 M₄ (phase16a) で、(57) の形の与件が成り立ち e/h = 1/2 > Σcᵣpᵣ = 8/21 |
  | 2 与件 | lim57_2_needs_exh | 公理 13 本を満たす構造で、与件から eā₁ā₂/h = 0 だけを外すと (57.2) が偽 (variants_56_sharp.lean の needs_exh の構造) |
  | 2 範囲の 0 の側 | range_lo_of_cons | 範囲の 0 の側を除いた 12 本 (`SysNoLo`) を満たす構造で、整合な前提 h の上では 0 ⩽ x/h |
  | 2 範囲の 0 の側 | lim57_2_of_data_noLo, stmt56_1_noLo | その 12 本を満たすどの構造でも (57.2) と (56.1) が成り立つ |
  | 3 注釈 | eqs57_two_iff_55 | n = 2 の一次式の組と範囲 ⇔ μ の符号を問わない (55) の組が、υ・τ・ρ を和 τ + υ、ρ + υ だけを通して解ける |
  | 3 注釈 | exh_56_of_57_s, exh_57_iff_56_s, exh_56_of_57_i | ā₁…āₙ/h ≠ 0 ならば (57) の形の与件から (56) の形が出る |
  | 3 注釈 | premiss_not_cons_of_zero | 公理 13 本を満たす構造で、N/h = 0 ならば Nh は整合でない |

## 2 の読み
  依頼の「与件を外すと (57.2) が偽になるモデル」は、挙げられた `model_56_1_fails` が Def. X を外した
  構造なので、「Def. X を外すと」(lim57_2_needs_def_X) と読んだ。字義どおり与件のひとつ
  (eā₁…āₙ/h = 0) を外した構造も置いた (lim57_2_needs_exh)。
  **範囲の 0 の側 (ax_range_lo_i) については、反例モデルは作れない。** 残りの 12 本のうち
  (Def. IX、Def. X 左形、公理 (iii) の恒真式、`pos`) の 4 つから、整合な前提 h の上では
  補完律 (1) a/h + ā/h = 1 が出る (compl_law_L)。これに範囲の 1 の側 ā/h ⩽ 1 を合わせて
  0 ⩽ a/h が出る (range_lo_of_cons。範囲の 1 の側を使うのは、この最後の段だけ)。本ファイルの証明 (sum_bound_L・lim57_2_of_data_noLo) は、0 ⩽ x/h を整合な
  前提 h の上でだけ使うように組んであるので、12 本を満たすどの構造でも (57.2) は成り立つ
  (lim57_2_of_data_noLo)。B85 の証明はそうなっていない: limits_57_2_sharp.lean の lim57_2_of_data は
  sum_bound_s を通り、sum_bound_s は conj_le_left_s で、整合とは限らない前提 a_{k+1}h の上の
  範囲の 0 の側を使う。limits_57_2_from_55.lean の
  「`axiom ax_range_lo_i` を除いた写し」の記録は、その証明が落ちることの記録である。
  整合でない前提の上で 0 ⩽ x/h が 12 本から出るかどうかは調べていない。

## 実行方法
  bash tools/check_all.sh others/tp15x17/limits_57_2_addenda.lean
-/

import others.tp15x17.limits_57_2_sharp
import others.tp15x17.variants_56_sharp

namespace TP15x17.Lim57.Addenda

open KeynesI KeynesI.NoX TP15x17.Sharp TP15x17.Lim57 TP15x17.Lim57.Sharp Finset

/-! ## § 1 上端: 上限のうち最小のもの (2 個の場合の upper_end_realized・upper_end_cons_iff の n 個版) -/

/-- **上端は届く (ā₁…āₙh の整合性を求めない)**: 1 ⩽ n、0 < cᵣ、0 ⩽ pᵣ ⩽ 1 で、与件を満たす構造が
ある (どの r, s でも cᵣpᵣ ⩽ 1 − c_s(1 − p_s)) ならば、(57.2) の上限 Σ₁ⁿ cᵣpᵣ、1 − cᵣ(1 − pᵣ)
(r = 1, …, n) のうち最小のもの U に e/h が等しい構造がある。2 個の場合の upper_end_realized
(limits_55_sharp.lean; e/h = U = min(c₁p₁ + c₂p₂, 1 − c₁(1 − p₁), 1 − c₂(1 − p₂))) の n 個版。 -/
theorem upper_end_realized57 {n : ℕ} (hn : 1 ≤ n) {c p : ℕ → ℝ} (hc : ∀ r ∈ Icc 1 n, 0 < c r)
    (hp : ∀ r ∈ Icc 1 n, 0 ≤ p r ∧ p r ≤ 1)
    (H : ∀ r ∈ Icc 1 n, ∀ s ∈ Icc 1 n, c r * p r ≤ 1 - c s * (1 - p s)) :
    ∃ U : ℝ, (U = ∑ r ∈ Icc 1 n, c r * p r ∨ ∃ m ∈ Icc 1 n, U = 1 - c m * (1 - p m))
      ∧ U ≤ ∑ r ∈ Icc 1 n, c r * p r ∧ (∀ r ∈ Icc 1 n, U ≤ 1 - c r * (1 - p r))
      ∧ ∃ (S : Ops) (a : ℕ → S.P) (e h : S.P), Boole.SysK S ∧ Data57 S n a e h c p
          ∧ S.pr e h = U := by
  have hne : (Icc 1 n).Nonempty := ⟨1, mem_Icc.mpr ⟨le_refl 1, hn⟩⟩
  obtain ⟨m, hm, hmin0⟩ := exists_min_image (Icc 1 n) (fun r => 1 - c r * (1 - p r)) hne
  have hmin : ∀ r ∈ Icc 1 n, 1 - c m * (1 - p m) ≤ 1 - c r * (1 - p r) := hmin0
  have h0 : ∀ r ∈ Icc 1 n, 0 ≤ c r * p r := fun r hr => mul_nonneg (hc r hr).le (hp r hr).1
  rcases le_total (∑ r ∈ Icc 1 n, c r * p r) (1 - c m * (1 - p m)) with hle | hle
  · refine ⟨_, Or.inl rfl, le_refl _, fun r hr => le_trans hle (hmin r hr), ?_⟩
    exact every_value_realized57 hn hc hp
      ⟨fun r hr => single_le_sum (f := fun r => c r * p r) h0 hr, le_refl _,
        fun r hr => le_trans hle (hmin r hr)⟩
  · refine ⟨_, Or.inr ⟨m, hm, rfl⟩, hle, hmin, ?_⟩
    exact every_value_realized57 hn hc hp ⟨fun r hr => H r hr m hm, hle, hmin⟩

/-- **上端が、ā₁…āₙh が整合な構造で届く条件**: U が (57.2) の上限の候補のひとつ (Σ₁ⁿ cᵣpᵣ か、ある m の
1 − c_m(1 − p_m)) で U ⩽ Σ₁ⁿ cᵣpᵣ のとき (上限のうち最小のものはこれを満たす)、公理 13 本と (57) の
与件を満たし、ā₁…āₙh が整合で e/h = U となる構造がある ⇔ 和 Σ₁ⁿ cᵣpᵣ がどの 1 − cᵣ(1 − pᵣ)
よりも狭義に小さい。2 個の場合の upper_end_cons_iff (limits_55_sharp.lean) の n 個版。
→ は upper_r_never_cons と sum_realized57_cons_iff、← は sum_realized57_cons_iff。 -/
theorem upper_end_realized57_cons_iff {n : ℕ} (hn : 1 ≤ n) {c p : ℕ → ℝ}
    (hc : ∀ r ∈ Icc 1 n, 0 < c r) (hp : ∀ r ∈ Icc 1 n, 0 ≤ p r ∧ p r ≤ 1) {U : ℝ}
    (hU : U = ∑ r ∈ Icc 1 n, c r * p r ∨ ∃ m ∈ Icc 1 n, U = 1 - c m * (1 - p m))
    (hU1 : U ≤ ∑ r ∈ Icc 1 n, c r * p r) :
    (∃ (S : Ops) (a : ℕ → S.P) (e h : S.P), Boole.SysK S ∧ Data57 S n a e h c p
        ∧ S.pr e h = U ∧ S.cons (S.and_ (nbS S a n) h))
      ↔ ∀ r ∈ Icc 1 n, ∑ s ∈ Icc 1 n, c s * p s < 1 - c r * (1 - p r) := by
  constructor
  · intro Hex
    rcases hU with hU | ⟨m, hm, hU⟩
    · rw [hU] at Hex
      exact (sum_realized57_cons_iff hn hc hp).mp Hex
    · rw [hU] at Hex
      exact absurd Hex (upper_r_never_cons hm)
  · intro Hs
    have hUs : U = ∑ r ∈ Icc 1 n, c r * p r := by
      rcases hU with hU | ⟨m, hm, hU⟩
      · exact hU
      · have := Hs m hm
        linarith
    rw [hUs]
    exact (sum_realized57_cons_iff hn hc hp).mpr Hs

/-- n = 2 では、(56.1) の区間の上端 GT12.U が、upper_end_realized57_cons_iff の U の仮定 (上限の候補の
ひとつで、和よりも大きくない) を満たす。upper_end_realized57 が U について述べる三つ目の条件
(どの 1 − cᵣ(1 − pᵣ) よりも大きくない) は、ここでは述べていない。 -/
theorem upper_two_is_least (c p : ℕ → ℝ) :
    (GT12.U (c 1) (c 2) (p 1) (p 2) = ∑ r ∈ Icc 1 2, c r * p r
        ∨ ∃ m ∈ Icc 1 2, GT12.U (c 1) (c 2) (p 1) (p 2) = 1 - c m * (1 - p m))
      ∧ GT12.U (c 1) (c 2) (p 1) (p 2) ≤ ∑ r ∈ Icc 1 2, c r * p r := by
  have hI : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hI, sum_pair (by norm_num)]
  unfold GT12.U
  refine ⟨?_, min_le_left _ _⟩
  rcases min_choice (c 1 * p 1 + c 2 * p 2) (min (1 - c 1 * (1 - p 1)) (1 - c 2 * (1 - p 2)))
    with h | h
  · exact Or.inl h
  · right
    rw [h]
    rcases min_choice (1 - c 1 * (1 - p 1)) (1 - c 2 * (1 - p 2)) with h' | h'
    · exact ⟨1, by simp, h'⟩
    · exact ⟨2, by simp, h'⟩

/-! ## § 2 (57.2) の必要性 -/

/-! ### Def. X を外した構造 (phase16a の M₄) で、(57) の形の与件のもとで (57.2) が偽 -/

/-- **(57.2) は Def. X 抜きでは導けない ((57) の形の与件で)**: Def. X を除く 11 本を満たす構造 M₄
(phase16a の model_56_1_fails の構造) で、n = 2、a₁ := {0, 1}、a₂ := {2, 3}、e := {0, 2}、h := ⊤ と
すると、(57) の与件 (h は整合、aᵣ/h = 1/2、e/a₁h = 1/3、e/a₂h = 3/7、eā₁ā₂/h = 0) が成り立つのに、
e/h = 1/2 > Σcᵣpᵣ = 8/21 で、(57.2) の限界の外にある。 -/
theorem lim57_2_needs_def_X :
    SysNoX M₄ ∧ ∃ (a : ℕ → M₄.P) (e h : M₄.P) (c p : ℕ → ℝ),
      Data57 M₄ 2 a e h c p ∧ M₄.pr e h = 1/2 ∧ ∑ r ∈ Icc 1 2, c r * p r = 8/21
        ∧ ¬ Lim57_2 2 c p (M₄.pr e h) := by
  have hI : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hsum : ∑ r ∈ Icc 1 2, (fun _ : ℕ => (1/2 : ℝ)) r * (fun r : ℕ => if r = 1 then (1/3 : ℝ) else 3/7) r
      = 8/21 := by
    rw [hI, sum_pair (by norm_num)]
    norm_num
  have hu : M₄.pr eₘ mtrue = 1/2 := m_u
  refine ⟨noX_sys, fun r => if r = 1 then a₁ₘ else a₂ₘ, eₘ, mtrue, fun _ => 1/2,
    fun r => if r = 1 then 1/3 else 3/7, ⟨model_cons_tru, ?_, ?_, ?_⟩, hu, hsum, ?_⟩
  · intro r hr
    have hr' : r = 1 ∨ r = 2 := by have := mem_Icc.mp hr; omega
    rcases hr' with rfl | rfl
    · show prw wt₄ (if (1 : ℕ) = 1 then a₁ₘ else a₂ₘ) mtrue = 1/2
      rw [if_pos rfl]
      exact m_c₁
    · show prw wt₄ (if (2 : ℕ) = 1 then a₁ₘ else a₂ₘ) mtrue = 1/2
      rw [if_neg (by norm_num)]
      exact m_c₂
  · intro r hr
    have hr' : r = 1 ∨ r = 2 := by have := mem_Icc.mp hr; omega
    rcases hr' with rfl | rfl
    · show prw wt₄ eₘ (mand (if (1 : ℕ) = 1 then a₁ₘ else a₂ₘ) mtrue)
        = (if (1 : ℕ) = 1 then (1/3 : ℝ) else 3/7)
      rw [if_pos rfl, if_pos rfl]
      exact m_p₁
    · show prw wt₄ eₘ (mand (if (2 : ℕ) = 1 then a₁ₘ else a₂ₘ) mtrue)
        = (if (2 : ℕ) = 1 then (1/3 : ℝ) else 3/7)
      rw [if_neg (by norm_num), if_neg (by norm_num)]
      exact m_p₂
  · show prw wt₄ (mand eₘ (mand (mnot (if (1 : ℕ) = 1 then a₁ₘ else a₂ₘ))
        (mnot (if (2 : ℕ) = 1 then a₁ₘ else a₂ₘ)))) mtrue = 0
    rw [if_pos rfl, if_neg (by norm_num)]
    have e0 : mand eₘ (mand (mnot a₁ₘ) (mnot a₂ₘ)) = ∅ := by decide
    rw [e0, prw_of_ne (by decide)]
    simp [mu]
  · rintro ⟨-, l2, -⟩
    rw [hu, hsum] at l2
    norm_num at l2

/-! ### 与件 eā₁…āₙ/h = 0 を外した構造 -/

/-- **与件 eā₁ā₂/h = 0 を外すと (57.2) は偽になる**: 公理 13 本を満たす構造 (variants_56_sharp.lean の
needs_exh の構造) で、h は整合、a₁/h = a₂/h = 1/4、e/a₁h = e/a₂h = 0 なのに e/h = 1/2 で、
(57.2) の上限 Σcᵣpᵣ = 0 を超える。 -/
theorem lim57_2_needs_exh :
    ∃ (S : Ops) (a : ℕ → S.P) (e h : S.P) (c p : ℕ → ℝ), Boole.SysK S ∧ S.cons h
      ∧ (∀ r ∈ Icc 1 2, S.pr (a r) h = c r) ∧ (∀ r ∈ Icc 1 2, S.pr e (S.and_ (a r) h) = p r)
      ∧ ¬ Lim57_2 2 c p (S.pr e h) := by
  obtain ⟨S, a₁, a₂, e, h, hS, hc, h1, h2, h3, h4, -, hu⟩ := TP15x17.VarSharp.needs_exh
  refine ⟨S, fun r => if r = 1 then a₁ else a₂, e, h, fun _ => 1/4, fun _ => 0, hS, hc,
    ?_, ?_, ?_⟩
  · intro r hr
    have hr' : r = 1 ∨ r = 2 := by have := mem_Icc.mp hr; omega
    rcases hr' with rfl | rfl
    · show S.pr (if (1 : ℕ) = 1 then a₁ else a₂) h = 1/4
      rw [if_pos rfl]
      exact h1
    · show S.pr (if (2 : ℕ) = 1 then a₁ else a₂) h = 1/4
      rw [if_neg (by norm_num)]
      exact h2
  · intro r hr
    have hr' : r = 1 ∨ r = 2 := by have := mem_Icc.mp hr; omega
    rcases hr' with rfl | rfl
    · show S.pr e (S.and_ (if (1 : ℕ) = 1 then a₁ else a₂) h) = 0
      rw [if_pos rfl]
      exact h3
    · show S.pr e (S.and_ (if (2 : ℕ) = 1 then a₁ else a₂) h) = 0
      rw [if_neg (by norm_num)]
      exact h4
  · rintro ⟨-, l2, -⟩
    rw [hu] at l2
    norm_num at l2

/-! ### 範囲の 0 の側: 外しても (57.2) は偽にならない -/

/-- phase16a の公理 13 本から範囲の 0 の側 (ax_range_lo_i) を除いた 12 本を場に写したもの
(`SysNoX` の欄から `range_lo` を除き、Def. X の両形を足したもの)。 -/
structure SysNoLo (S : Ops) : Prop where
  def_IX : ∀ p q h, S.pr (S.and_ p (S.not_ q)) h + S.pr (S.and_ p q) h = S.pr p h
  def_XI : ∀ (P Q R : ℝ), Q ≠ 0 → P * Q = R → P = R / Q
  range_hi : ∀ p h, S.pr p h ≤ 1
  def_VIII : ∀ a b h, S.cons (S.and_ a h) → S.cons (S.and_ b h) →
    (S.pr (S.iff_ a b) h = 1 ↔ (S.pr b (S.and_ a h) = 1 ∧ S.pr a (S.and_ b h) = 1))
  def_VIII_src : ∀ a b h,
    S.pr b (S.and_ a h) = 1 → S.pr a (S.and_ b h) = 1 → S.pr (S.iff_ a b) h = 1
  iii_taut : ∀ (f : Form) (env : ℕ → S.P) (h : S.P),
    S.cons h → Taut f → S.pr (S.interp env f) h = 1
  cons_tru : S.cons S.tru
  pos_src : ∀ a h, S.cons (S.and_ a h) → S.pr a h ≠ 0
  pos : ∀ a h, S.pr a h ≠ 0 → S.cons h → S.cons (S.and_ a h)
  iff_taut : ∀ (f g : Form) (env : ℕ → S.P),
    Taut (Form.iffF f g) → (S.cons (S.interp env f) ↔ S.cons (S.interp env g))
  x_left : ∀ p q h, S.pr (S.and_ p q) h = S.pr p (S.and_ q h) * S.pr q h
  x_right : ∀ p q h, S.pr (S.and_ p q) h = S.pr q (S.and_ p h) * S.pr p h

section NoLo

variable {S : Ops}

/-- 公理 13 本を満たす構造は、範囲の 0 の側を除いた 12 本を満たす。 -/
theorem sysNoLo_of_sysK (hS : Boole.SysK S) : SysNoLo S where
  def_IX := (noX_of_sysK hS).def_IX
  def_XI := (noX_of_sysK hS).def_XI
  range_hi := (noX_of_sysK hS).range_hi
  def_VIII := (noX_of_sysK hS).def_VIII
  def_VIII_src := (noX_of_sysK hS).def_VIII_src
  iii_taut := (noX_of_sysK hS).iii_taut
  cons_tru := (noX_of_sysK hS).cons_tru
  pos_src := (noX_of_sysK hS).pos_src
  pos := (noX_of_sysK hS).pos
  iff_taut := (noX_of_sysK hS).iff_taut
  x_left := xl_of_sysK hS
  x_right := xr_of_sysK hS

/-- 公理 13 本 = 12 本 + 範囲の 0 の側。 -/
theorem sysK_iff_noLo_and_lo : Boole.SysK S ↔ (SysNoLo S ∧ ∀ p h, 0 ≤ S.pr p h) :=
  ⟨fun hS => ⟨sysNoLo_of_sysK hS, (noX_of_sysK hS).range_lo⟩,
    fun ⟨hL, hlo⟩ =>
      ⟨{ def_IX := hL.def_IX, def_XI := hL.def_XI, range_lo := hlo, range_hi := hL.range_hi,
         def_VIII := hL.def_VIII, def_VIII_src := hL.def_VIII_src, iii_taut := hL.iii_taut,
         cons_tru := hL.cons_tru, pos_src := hL.pos_src, pos := hL.pos, iff_taut := hL.iff_taut },
        hL.x_left, hL.x_right⟩⟩

theorem tru_certain_L (hL : SysNoLo S) (h : S.P) (hc : S.cons h) : S.pr S.tru h = 1 :=
  hL.iii_taut Form.tru (fun _ => S.tru) h hc (fun _ => rfl)

theorem true_conj_L (hL : SysNoLo S) (a h : S.P) (hc : S.cons h) :
    S.pr (S.and_ S.tru a) h = S.pr a h := by
  have hr := hL.x_left S.tru a h
  by_cases ha : S.pr a h = 0
  · rw [ha, mul_zero] at hr
    rw [hr, ha]
  · have hca : S.cons (S.and_ a h) := hL.pos a h ha hc
    rw [tru_certain_L hL _ hca, one_mul] at hr
    exact hr

/-- 補完律 (1) a/h + ā/h = 1 (h は整合)。範囲の 0 の側を使わない: Def. IX、Def. X 左形、
公理 (iii) の恒真式、`pos`。 -/
theorem compl_law_L (hL : SysNoLo S) (a h : S.P) (hc : S.cons h) :
    S.pr a h + S.pr (S.not_ a) h = 1 := by
  have step := hL.def_IX S.tru a h
  rw [true_conj_L hL (S.not_ a) h hc, true_conj_L hL a h hc, tru_certain_L hL h hc] at step
  linarith

/-- **範囲の 0 の側は、整合な前提の上では残りの 12 本から出る**: 補完律 a/h + ā/h = 1 と範囲の
1 の側 ā/h ⩽ 1 から 0 ⩽ a/h。 -/
theorem range_lo_of_cons (hL : SysNoLo S) (a h : S.P) (hc : S.cons h) : 0 ≤ S.pr a h := by
  have c1 := compl_law_L hL a h hc
  have c2 := hL.range_hi (S.not_ a) h
  linarith

theorem taut_neg_zero_L (hL : SysNoLo S) (f : Form) (env : ℕ → S.P) (h : S.P) (hc : S.cons h)
    (ht : Taut (Form.neg f)) : S.pr (S.interp env f) h = 0 := by
  have h1 : S.pr (S.not_ (S.interp env f)) h = 1 := hL.iii_taut (Form.neg f) env h hc ht
  have h2 := compl_law_L hL (S.interp env f) h hc
  linarith

theorem conj_neg_cert_zero_L (hL : SysNoLo S) (x E h : S.P) (hc : S.cons h)
    (hE : S.pr E h = 1) : S.pr (S.and_ x (S.not_ E)) h = 0 := by
  have h1 := compl_law_L hL E h hc
  have hnE : S.pr (S.not_ E) h = 0 := by linarith
  rw [hL.x_left x (S.not_ E) h, hnE, mul_zero]

/-- (12): (a ≡ b)/h = 1 ならば a/h = b/h (limits_55_sharp.lean の th_12_s と同じ経路。範囲の公理を
使わない)。 -/
theorem th_12_L (hL : SysNoLo S) (a b h : S.P) (hc : S.cons h)
    (hcert : S.pr (S.iff_ a b) h = 1) : S.pr a h = S.pr b h := by
  have hba : S.pr (S.and_ b (S.not_ a)) h = 0 := by
    have s := hL.def_IX (S.and_ b (S.not_ a)) (S.iff_ a b) h
    have z1 := conj_neg_cert_zero_L hL (S.and_ b (S.not_ a)) (S.iff_ a b) h hc hcert
    have z2 : S.pr (S.and_ (S.and_ b (S.not_ a)) (S.iff_ a b)) h = 0 :=
      taut_neg_zero_L hL
        (Form.conj (Form.conj (Form.var 1) (Form.neg (Form.var 0)))
          (Form.iffF (Form.var 0) (Form.var 1)))
        (fun n => match n with | 0 => a | _ => b) h hc
        (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])
    linarith
  have hab : S.pr (S.and_ a (S.not_ b)) h = 0 := by
    have s := hL.def_IX (S.and_ a (S.not_ b)) (S.iff_ a b) h
    have z1 := conj_neg_cert_zero_L hL (S.and_ a (S.not_ b)) (S.iff_ a b) h hc hcert
    have z2 : S.pr (S.and_ (S.and_ a (S.not_ b)) (S.iff_ a b)) h = 0 :=
      taut_neg_zero_L hL
        (Form.conj (Form.conj (Form.var 0) (Form.neg (Form.var 1)))
          (Form.iffF (Form.var 0) (Form.var 1)))
        (fun n => match n with | 0 => a | _ => b) h hc
        (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])
    linarith
  have e1 := hL.def_IX a b h
  have e2 := hL.def_IX b a h
  have e3 := hL.x_left a b h
  have e4 := hL.x_right b a h
  linarith

theorem subst_taut_L (hL : SysNoLo S) (f g : Form) (env : ℕ → S.P) (h : S.P) (hc : S.cons h)
    (ht : Taut (Form.iffF f g)) : S.pr (S.interp env f) h = S.pr (S.interp env g) h :=
  th_12_L hL _ _ h hc (hL.iii_taut (Form.iffF f g) env h hc ht)

/-- 連言の結合 (公理 (iii) と (12))。 -/
theorem assoc_L (hL : SysNoLo S) (x y z h : S.P) (hc : S.cons h) :
    S.pr (S.and_ (S.and_ x y) z) h = S.pr (S.and_ x (S.and_ y z)) h :=
  subst_taut_L hL (Form.conj (Form.conj (.var 0) (.var 1)) (.var 2))
    (Form.conj (.var 0) (Form.conj (.var 1) (.var 2)))
    (fun n => match n with | 0 => x | 1 => y | _ => z) h hc
    (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
          simp [evalB, h0, h1, h2])

/-- 連言の 2 番目と 3 番目の入れ替え (公理 (iii) と (12))。 -/
theorem swap_L (hL : SysNoLo S) (x y z h : S.P) (hc : S.cons h) :
    S.pr (S.and_ (S.and_ x y) z) h = S.pr (S.and_ (S.and_ x z) y) h :=
  subst_taut_L hL (Form.conj (Form.conj (.var 0) (.var 1)) (.var 2))
    (Form.conj (Form.conj (.var 0) (.var 2)) (.var 1))
    (fun n => match n with | 0 => x | 1 => y | _ => z) h hc
    (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
          simp [evalB, h0, h1, h2])

/-- e/h ⩽ eā₁…ā_k/h + Σ_{r=1}^{k} (aᵣ/h)(e/aᵣh) (k ⩾ 1)。結論は limits_57_2_sharp.lean の sum_bound_s と
同じ文 (仮定は公理 13 本でなく、範囲の 0 の側を除いた 12 本)。範囲の 0 の側は、整合な前提 h の上の
range_lo_of_cons だけを使う。 -/
theorem sum_bound_L (hL : SysNoLo S) (a : ℕ → S.P) (e h : S.P) (hc : S.cons h) (k : ℕ)
    (hk : 1 ≤ k) :
    S.pr e h ≤ S.pr (S.and_ e (nbS S a k)) h
      + ∑ r ∈ Icc 1 k, S.pr (a r) h * S.pr e (S.and_ (a r) h) := by
  induction k, hk using Nat.le_induction with
  | base =>
      rw [Icc_self, sum_singleton]
      have s := hL.def_IX e (a 1) h
      have x := hL.x_left e (a 1) h
      show S.pr e h ≤ S.pr (S.and_ e (S.not_ (a 1))) h + S.pr (a 1) h * S.pr e (S.and_ (a 1) h)
      linarith
  | succ k hk ih =>
      rw [sum_Icc_succ_top (by omega), nbS_succ S a k hk]
      have s := hL.def_IX (S.and_ e (nbS S a k)) (a (k + 1)) h
      have as := assoc_L hL e (nbS S a k) (S.not_ (a (k + 1))) h hc
      have d := hL.def_IX (S.and_ e (a (k + 1))) (nbS S a k) h
      have sw := swap_L hL e (nbS S a k) (a (k + 1)) h hc
      have nn := range_lo_of_cons hL (S.and_ (S.and_ e (a (k + 1))) (S.not_ (nbS S a k))) h hc
      have x := hL.x_left e (a (k + 1)) h
      linarith

/-- **範囲の 0 の側を除いた 12 本と (57) の与件を満たすどの構造でも、e/h は (57.2) の限界のなかに
ある** (1 ⩽ n)。したがって、範囲の 0 の側を外して (57.2) が偽になる構造は無い。下限と上限
1 − cᵣ(1 − pᵣ) は (55) の方法の道 (下限は eāᵣ/h ⩾ 0、上限は āᵣē/h ⩾ 0 — 連言の順は Lean の項のまま) で、
どちらも前提は整合な h。 -/
theorem lim57_2_of_data_noLo (hL : SysNoLo S) {n : ℕ} {a : ℕ → S.P} {e h : S.P} {c p : ℕ → ℝ}
    (hn : 1 ≤ n) (hd : Data57 S n a e h c p) : Lim57_2 n c p (S.pr e h) := by
  obtain ⟨hc, hcr, hpr, hx⟩ := hd
  refine ⟨fun r hr => ?_, ?_, fun r hr => ?_⟩
  · have s := hL.def_IX e (a r) h
    have x := hL.x_left e (a r) h
    have l := range_lo_of_cons hL (S.and_ e (S.not_ (a r))) h hc
    rw [hpr r hr, hcr r hr] at x
    linarith
  · have b := sum_bound_L hL a e h hc n hn
    rw [hx, zero_add] at b
    have e1 : ∑ r ∈ Icc 1 n, S.pr (a r) h * S.pr e (S.and_ (a r) h)
        = ∑ r ∈ Icc 1 n, c r * p r :=
      sum_congr rfl (fun r hr => by rw [hcr r hr, hpr r hr])
    linarith
  · have s := hL.def_IX e (a r) h
    have x := hL.x_left e (a r) h
    have t := hL.def_IX (S.not_ (a r)) e h
    have k1 : S.pr (S.and_ (S.not_ (a r)) e) h = S.pr (S.and_ e (S.not_ (a r))) h := by
      rw [hL.x_left (S.not_ (a r)) e h, hL.x_right e (S.not_ (a r)) h]
    have n1 := compl_law_L hL (a r) h hc
    have l := range_lo_of_cons hL (S.and_ (S.not_ (a r)) (S.not_ e)) h hc
    rw [hpr r hr, hcr r hr] at x
    rw [hcr r hr] at n1
    linarith

/-- 同じく (56.1): 範囲の 0 の側を除いた 12 本を満たすどの構造でも phase16a の `Stmt56_1` が
成り立つ (lim57_2_of_data_noLo に n := 2 を入れる。limits_57_2_sharp.lean の stmt56_1_from_57_2 と
同じ道)。 -/
theorem stmt56_1_noLo (hL : SysNoLo S) : Stmt56_1 S := by
  intro a₁ a₂ e h hc hexh
  have ha1 : (fun r : ℕ => if r = 1 then a₁ else a₂) 1 = a₁ := if_pos rfl
  have ha2 : (fun r : ℕ => if r = 1 then a₁ else a₂) 2 = a₂ := if_neg (by norm_num)
  have hx : S.pr (S.and_ e (nbS S (fun r : ℕ => if r = 1 then a₁ else a₂) 2)) h = 0 := by
    show S.pr (S.and_ e (S.and_ (S.not_ ((fun r : ℕ => if r = 1 then a₁ else a₂) 1))
      (S.not_ ((fun r : ℕ => if r = 1 then a₁ else a₂) 2)))) h = 0
    rw [ha1, ha2, hL.x_left e _ h, hexh, zero_mul]
  have L := lim57_2_of_data_noLo hL (n := 2) (a := fun r : ℕ => if r = 1 then a₁ else a₂)
    (c := fun r => S.pr ((fun r : ℕ => if r = 1 then a₁ else a₂) r) h)
    (p := fun r => S.pr e (S.and_ ((fun r : ℕ => if r = 1 then a₁ else a₂) r) h))
    (by norm_num) ⟨hc, fun _ _ => rfl, fun _ _ => rfl, hx⟩
  have L' := (lim57_2_two_iff _ _ _).mp L
  rw [ha1, ha2] at L'
  exact L'

end NoLo

/-! ## § 3 B85 の注釈 2 か所に付ける定理 -/

/-! ### limits_57_2_arith.lean の「(55) の組で μ を消したもの」 -/

/-- **n = 2 の一次式の組と (55) の組**: 文字 x、w、nn について n = 2 の組 `Eqs57` と範囲 `Range57` が
成り立つ ⇔ (55) の (i.)–(vi.) (B68 の対応: a := c₁p₁、b := c₂p₂、c := u、d := c₁、e := c₂) を満たす
七つの文字 λ, μ, ν, ρ, σ, τ, υ で、μ のほかの六つが 0 以上、x₁ = σ、x₂ = ν、w₁ = τ + υ、
w₂ = ρ + υ、n₂ = λ となるものがある。μ の符号は問わない。→ では υ := 0、μ := c₁ − λ − ν − ρ と
取る。n = 2 の組は τ、ρ、υ を和 τ + υ、ρ + υ だけを通して含む。 -/
theorem eqs57_two_iff_55 (c p : ℕ → ℝ) (u : ℝ) (x w nn : ℕ → ℝ) :
    (Eqs57 2 c p u x w nn ∧ Range57 2 x w nn)
      ↔ ∃ lam mu nu rho sig tau ups : ℝ,
          lam + nu = c 1 * p 1 ∧ lam + sig = c 2 * p 2 ∧ lam + nu + sig = u
          ∧ lam + mu + nu + rho = c 1 ∧ lam + mu + sig + tau = c 2
          ∧ lam + mu + nu + rho + sig + tau + ups = 1
          ∧ 0 ≤ lam ∧ 0 ≤ nu ∧ 0 ≤ rho ∧ 0 ≤ sig ∧ 0 ≤ tau ∧ 0 ≤ ups
          ∧ x 1 = sig ∧ x 2 = nu ∧ w 1 = tau + ups ∧ w 2 = rho + ups ∧ nn 2 = lam := by
  have m1 : (1 : ℕ) ∈ Icc 1 2 := by decide
  have m2 : (2 : ℕ) ∈ Icc 1 2 := by decide
  have m22 : (2 : ℕ) ∈ Icc 2 2 := by decide
  have s12 : ∑ r ∈ Icc 1 2, c r * p r = c 1 * p 1 + c 2 * p 2 := by
    rw [show Icc 1 2 = ({1, 2} : Finset ℕ) by decide, sum_pair (by norm_num)]
  have s22 : ∑ r ∈ Icc 2 2, nn r = nn 2 := by
    rw [Icc_self, sum_singleton]
  constructor
  · rintro ⟨⟨e1, e2, e3⟩, ⟨r1, r2, r3⟩⟩
    have e11 := e1 1 m1
    have e12 := e1 2 m2
    have e21 := e2 1 m1
    have e22 := e2 2 m2
    rw [s12, s22] at e3
    have x1 := r1 1 m1
    have x2 := r1 2 m2
    have w1 := r2 1 m1
    have w2 := r2 2 m2
    have n2 := r3 2 m22
    refine ⟨nn 2, c 1 - nn 2 - x 2 - w 2, x 2, w 2, x 1, w 1, 0, ?_, ?_, ?_, ?_, ?_, ?_,
      n2, x2, w2, x1, w1, le_refl 0, rfl, rfl, ?_, ?_, rfl⟩
    · linarith
    · linarith
    · linarith
    · ring
    · linarith
    · linarith
    · ring
    · ring
  · rintro ⟨lam, mu, nu, rho, sig, tau, ups, h1, h2, h3, h4, h5, h6, hl, hn, hr, hs, ht, hu,
      ex1, ex2, ew1, ew2, en2⟩
    refine ⟨⟨fun r hr' => ?_, fun r hr' => ?_, ?_⟩, ⟨fun r hr' => ?_, fun r hr' => ?_,
      fun r hr' => ?_⟩⟩
    · have hr2 : r = 1 ∨ r = 2 := by have := mem_Icc.mp hr'; omega
      rcases hr2 with rfl | rfl
      · rw [ex1]; linarith
      · rw [ex2]; linarith
    · have hr2 : r = 1 ∨ r = 2 := by have := mem_Icc.mp hr'; omega
      rcases hr2 with rfl | rfl
      · rw [ex1, ew1]; linarith
      · rw [ex2, ew2]; linarith
    · rw [s12, s22, en2]
      linarith
    · have hr2 : r = 1 ∨ r = 2 := by have := mem_Icc.mp hr'; omega
      rcases hr2 with rfl | rfl
      · rw [ex1]; exact hs
      · rw [ex2]; exact hn
    · have hr2 : r = 1 ∨ r = 2 := by have := mem_Icc.mp hr'; omega
      rcases hr2 with rfl | rfl
      · rw [ew1]; linarith
      · rw [ew2]; linarith
    · have hr2 : r = 2 := by have := mem_Icc.mp hr'; omega
      rw [hr2, en2]
      exact hl

/-! ### limits_57_2_from_55.lean の「逆向きは ā₁…āₙ/h ≠ 0 のときに限る」 -/

/-- **(57) の形から (56) の形へ**: 公理 13 本を満たす構造で、N/h ≠ 0 ならば、eN/h = 0 から
e/Nh = 0 が出る (Def. X 左形。N に ā₁…āₙ を入れる)。 -/
theorem exh_56_of_57_s {S : Ops} (hS : Boole.SysK S) (N e h : S.P) (hN : S.pr N h ≠ 0)
    (h57 : S.pr (S.and_ e N) h = 0) : S.pr e (S.and_ N h) = 0 := by
  have x := xl_of_sysK hS e N h
  rw [h57] at x
  rcases mul_eq_zero.mp x.symm with h0 | h0
  · exact h0
  · exact absurd h0 hN

/-- N/h ≠ 0 のとき、(57) の形の与件 eN/h = 0 と (56) の形の与件 e/Nh = 0 は同値。 -/
theorem exh_57_iff_56_s {S : Ops} (hS : Boole.SysK S) (N e h : S.P) (hN : S.pr N h ≠ 0) :
    S.pr (S.and_ e N) h = 0 ↔ S.pr e (S.and_ N h) = 0 :=
  ⟨exh_56_of_57_s hS N e h hN, exh_57_of_56_s hS N e h⟩

/-- 公理 13 本を満たす構造で、N/h = 0 ならば前提 Nh は整合でない (`pos_src`; 定義 VI の印刷の向き)。このとき Def. X 左形
eN/h = e/Nh · N/h は e/Nh がどの値でも成り立ち、e/Nh の値を定めない。 -/
theorem premiss_not_cons_of_zero {S : Ops} (hS : Boole.SysK S) (N h : S.P) (h0 : S.pr N h = 0) :
    ¬ S.cons (S.and_ N h) :=
  fun hc => (noX_of_sysK hS).pos_src N h hc h0

/-- 同じことを KeynesI の担体 (phase16a の公理) の上で: N/h ≠ 0 ならば eN/h = 0 から e/Nh = 0。
`def_X_left_i` だけに依る。 -/
theorem exh_56_of_57_i (N e h : IProp) (hN : PrI N h ≠ 0) (h57 : PrI (iand e N) h = 0) :
    PrI e (iand N h) = 0 := by
  have x := def_X_left_i e N h
  rw [h57] at x
  rcases mul_eq_zero.mp x.symm with h0 | h0
  · exact h0
  · exact absurd h0 hN

end TP15x17.Lim57.Addenda

/-! ## § 4 依存公理の検査 (外れればコンパイルが落ちる) -/

open Lean Elab Command in
run_cmd liftCoreM do
  -- 構造の上の定理・モデル・算術は Lean 標準の公理だけに依る (KeynesI の公理に依らない)
  for n in [``TP15x17.Lim57.Addenda.upper_end_realized57,
      ``TP15x17.Lim57.Addenda.upper_end_realized57_cons_iff,
      ``TP15x17.Lim57.Addenda.upper_two_is_least,
      ``TP15x17.Lim57.Addenda.lim57_2_needs_def_X,
      ``TP15x17.Lim57.Addenda.lim57_2_needs_exh,
      ``TP15x17.Lim57.Addenda.sysNoLo_of_sysK,
      ``TP15x17.Lim57.Addenda.sysK_iff_noLo_and_lo,
      ``TP15x17.Lim57.Addenda.tru_certain_L, ``TP15x17.Lim57.Addenda.true_conj_L,
      ``TP15x17.Lim57.Addenda.compl_law_L, ``TP15x17.Lim57.Addenda.range_lo_of_cons,
      ``TP15x17.Lim57.Addenda.taut_neg_zero_L, ``TP15x17.Lim57.Addenda.conj_neg_cert_zero_L,
      ``TP15x17.Lim57.Addenda.th_12_L, ``TP15x17.Lim57.Addenda.subst_taut_L,
      ``TP15x17.Lim57.Addenda.assoc_L, ``TP15x17.Lim57.Addenda.swap_L,
      ``TP15x17.Lim57.Addenda.sum_bound_L, ``TP15x17.Lim57.Addenda.lim57_2_of_data_noLo,
      ``TP15x17.Lim57.Addenda.stmt56_1_noLo, ``TP15x17.Lim57.Addenda.eqs57_two_iff_55,
      ``TP15x17.Lim57.Addenda.exh_56_of_57_s, ``TP15x17.Lim57.Addenda.exh_57_iff_56_s,
      ``TP15x17.Lim57.Addenda.premiss_not_cons_of_zero] do
    unless ← TP15x17.Lim57.onlyStd n do
      throwError "{n} が Lean 標準以外の公理に依存している"
  -- KeynesI の担体の上の 1 本は、Lean 標準と KeynesI の公理だけに依り、def_X_left_i を使う
  unless ← TP15x17.Lim57.onlyStdAnd `KeynesI ``TP15x17.Lim57.Addenda.exh_56_of_57_i do
    throwError "exh_56_of_57_i が Lean 標準と KeynesI 以外の公理に依存している"
  let axs ← Lean.collectAxioms ``TP15x17.Lim57.Addenda.exh_56_of_57_i
  unless axs.contains ``KeynesI.def_X_left_i do
    throwError "exh_56_of_57_i が def_X_left_i に依っていない"
  if axs.contains ``KeynesI.ax_range_lo_i then
    throwError "exh_56_of_57_i が ax_range_lo_i に依っている"
  -- 範囲の 0 の側を除いた 12 本の上の定理の証明は、13 本の上の定理 lim57_2_of_data を通らない
  let env ← getEnv
  let some c := env.find? ``TP15x17.Lim57.Addenda.lim57_2_of_data_noLo | throwError "not found"
  let some v := c.value? | throwError "no value"
  if v.getUsedConstants.contains ``TP15x17.Lim57.Sharp.lim57_2_of_data then
    throwError "lim57_2_of_data_noLo の証明が lim57_2_of_data を使っている"

/-! # 監査クエリ (判定数には数えない) -/

-- § 1 上端
#print axioms TP15x17.Lim57.Addenda.upper_end_realized57
#print axioms TP15x17.Lim57.Addenda.upper_end_realized57_cons_iff
#print axioms TP15x17.Lim57.Addenda.upper_two_is_least
-- § 2 必要性
#print axioms TP15x17.Lim57.Addenda.lim57_2_needs_def_X
#print axioms TP15x17.Lim57.Addenda.lim57_2_needs_exh
#print axioms TP15x17.Lim57.Addenda.sysNoLo_of_sysK
#print axioms TP15x17.Lim57.Addenda.sysK_iff_noLo_and_lo
#print axioms TP15x17.Lim57.Addenda.compl_law_L
#print axioms TP15x17.Lim57.Addenda.range_lo_of_cons
#print axioms TP15x17.Lim57.Addenda.sum_bound_L
#print axioms TP15x17.Lim57.Addenda.lim57_2_of_data_noLo
#print axioms TP15x17.Lim57.Addenda.stmt56_1_noLo
-- § 3 注釈に付ける定理
#print axioms TP15x17.Lim57.Addenda.eqs57_two_iff_55
#print axioms TP15x17.Lim57.Addenda.exh_56_of_57_s
#print axioms TP15x17.Lim57.Addenda.exh_57_iff_56_s
#print axioms TP15x17.Lim57.Addenda.premiss_not_cons_of_zero
#print axioms TP15x17.Lim57.Addenda.exh_56_of_57_i
