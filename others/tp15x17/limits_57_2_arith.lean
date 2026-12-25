/-
# others/tp15x17/limits_57_2_arith.lean — (57.2) の限界の算術と、原因が n 個の場合のモデルの重み

**比較用。docs/全数台帳 に対応する行は無く、判定数 (check_all の [3]) にも数えない。**
**ここに置くのは Keynes の式ではなく、報告者が足した定理である (B85)。** import は Mathlib だけ。
phase10l の側 (limits_57_2_from_55.lean) と phase16a の側 (limits_57_2_sharp.lean) は同じ名前
`KeynesI.IProp` … をそれぞれ公理として宣言するので同時に import できない。両方が使う実数の算術と、
モデルの重みの和の計算をここに分けた (B76 の variants_56_arith.lean と同じ分け方)。

## 原文 (1921 年版の頁画像 img_all/folio_163・190・191 で照合)
  folio 163 (第15章 (55)): "A general method of solving these problems when we can throw our equations
    into a linear shape so far as all symbols of probability are concerned, is best shown in the
    following example … where λ, μ, ν, ρ, σ, τ, υ represent probabilities which are to be eliminated …
    λ, μ, etc., must all lie between 0 and 1."
  folio 190 (第17章 (57)): "But since the n causes are supposed to be exhaustive eā₁ … āₙ/h = 0,
    ∴ e/h = Σ₁ⁿ cᵣpᵣ − Σ₂ⁿ e‾(ā₁ … ā_{r−1})aᵣ/h (ii.). Let e‾(ā₁ … ā_{r−1})aᵣ/h = nᵣ ; then
    e/h = Σ₁ⁿ cᵣpᵣ − Σ₂ⁿ nᵣ (iii.)."
  folio 191 (第17章 (57.2)): "From equation (i.) it follows that e/h ⩾ c₁p₁ and e/h ⩽ 1 − c₁(1 − p₁) ;
    and from equation (ii.) that e/h ⩽ Σ₁ⁿ cᵣpᵣ ; ∴ e/h lies between the greatest of {c₁p₁, ⋮, cₙpₙ}
    and the least of {Σ₁ⁿ cᵣpᵣ, 1 − c₁(1 − p₁), ⋮, 1 − cₙ(1 − pₙ)}."

## 記号
  添字は印刷どおり 1 から n (Finset の Icc 1 n; phase10l と同じ)。c r = cᵣ、p r = pᵣ、u = e/h。
  `Lim57_2 n c p u` = (57.2) の限界 (phase10l の th_17_r065 の結論で e/h を u と書いたもの)。
  `Eqs57` = (57) から立てる一次式の組、`Range57` = 消去する文字が 0 以上であること。
  消去する文字 (どれも確率): x r = eāᵣ/h、w r = ēāᵣ/h、nn r = nᵣ = e‾(ā₁…ā_{r−1})aᵣ/h。

## 一次式の組 ((55) の方法の当てはめ; 報告者の立て方)
  | 式 | 出どころ |
  |---|---|
  | u = x r + cᵣpᵣ (r = 1, …, n) | (57) の (i.) を aᵣ について書いたもの (印刷は r = 1) |
  | x r + w r = 1 − cᵣ (r = 1, …, n) | (1) āᵣ/h = 1 − cᵣ を e で分けたもの (Def. IX) |
  | u = Σ₁ⁿ cᵣpᵣ − Σ₂ⁿ nn r | (57) の (iii.) |
  | 0 ⩽ x r、0 ⩽ w r、0 ⩽ nn r | 範囲 ((55) の「must all lie between 0 and 1」の 0 の側) |
  消去: x r = u − cᵣpᵣ ⩾ 0 から下限 cᵣpᵣ ⩽ u、w r = 1 − cᵣ − u + cᵣpᵣ ⩾ 0 から上限
  u ⩽ 1 − cᵣ(1 − pᵣ)、Σ₂ⁿ nn r = Σ₁ⁿ cᵣpᵣ − u ⩾ 0 から上限 u ⩽ Σ₁ⁿ cᵣpᵣ (rows57・elimination57)。
  範囲の 1 の側は使わない。逆に u が限界のなかにあれば、0 以上の文字で組が解ける
  (solvable57_iff; 1 ⩽ n)。**この組は (i.)–(iii.) と (1) から立てたもので、原因の組み合わせの全部
  (2ⁿ⁺¹ 通り) を文字にしたものではない。組が解けることは、公理を満たす構造があることとは別で、
  構造の上の定理は limits_57_2_sharp.lean にある。**
  n = 2 では、(55) の七つの文字 (B68 の対応) から x₁ = σ、x₂ = ν、w₁ = τ + υ、w₂ = ρ + υ、n₂ = λ と
  取れる (eqs57_two_of_55・range57_two_of_55)。逆に、n = 2 の組と範囲を満たす文字からは、μ の符号を
  問わなければ、(55) の (i.)–(vi.) を満たし μ のほかの六つが 0 以上の七つの文字が取れる
  (limits_57_2_addenda.lean の eqs57_two_iff_55; υ := 0 と取る。B86)。n = 2 の組は μ を含まず、
  τ・ρ・υ を和 τ + υ、ρ + υ だけを通して含む。

## モデルの材料 (§ 4・§ 5)
  世界は 3n + 1 個 (`Wn n`)。α i := cᵣpᵣ、β i := cᵣ(1 − pᵣ) (r = i + 1) を小さい順に並べる置換を
  σ・τ とする。`stair g k` は小さい順に並べた値の k 番目まで (stair g 0 = 0、stair g (k + 1) = g k)。
  | 世界 | 結果 e | 成り立つ原因 | 重み |
  |---|---|---|---|
  | inl (inl j) | 成り立つ | a_{j+1} だけ | t · α j |
  | inl (inr k) | 成り立つ | α の小さい順で k 番目以降の原因すべて | (1 − t) · (α の k 番目と k − 1 番目の差) |
  | inr (inl k) | 成り立たない | β の小さい順で k 番目以降の原因すべて | β の k 番目と k − 1 番目の差 |
  | inr (inr ()) | 成り立たない | 無し | z |
  t は 0 以上 1 以下で、e の重み t·Σα + (1 − t)·(α の最大) が u になるように取る (exists_mix)。
  原因 a_{i+1} の重みは α i + β i = cᵣ、e と a_{i+1} がともに成り立つ世界の重みは α i = cᵣpᵣ
  (sum_cause・sum_ev_cause)。どの原因も成り立たない世界は inr (inr ()) だけ (no_cause_iff)。

## 定理の一覧 (どれも Lean 標準の公理だけに依る; 末尾の run_cmd が検査)
  | 節 | 定理 | 言明 |
  |---|---|---|
  | § 1 | rows57, elimination57 | 一次式の組と範囲から (57.2) の限界 |
  | § 1 | solvable57_of_lim, solvable57_iff | 組が 0 以上の文字で解ける ⇔ u が限界のなか (1 ⩽ n) |
  | § 2 | lim57_2_two_iff | n = 2 の限界は (56.1) の max・min の形と同じ |
  | § 2 | eqs57_two_of_55, range57_two_of_55 | n = 2 の組は (55) の七つの文字から取れる |
  | § 3 | lim57_2_nonempty_iff | 限界のなかに値がある ⇔ どの r, s でも cᵣpᵣ ⩽ 1 − c_s(1 − p_s) |
  | § 3 | sum_le_each_of_sum_le_one | Σcᵣ ⩽ 1 ならば和 Σcᵣpᵣ が上限のうち最小 |
  | § 3 | exists_mix | M ⩽ u ⩽ S ならば u = t·S + (1 − t)·M (0 ⩽ t ⩽ 1) |
  | § 4 | stair_*, step_nonneg, sum_steps_le, sum_steps | 小さい順に並べた値の差とその和 |
  | § 5 | wt_nonneg, sum_all, sum_ev, sum_cause, sum_ev_cause, no_cause_iff, ev_has_cause | 重みの和 |

## 実行方法
  lake env lean others/tp15x17/limits_57_2_arith.lean
  bash tools/check_all.sh others/tp15x17/limits_57_2_arith.lean
-/

import Mathlib

namespace TP15x17.Lim57

open Finset

/-! ## § 1 (57.2) の限界と、(57) の (i.)–(iii.) から立てる一次式の組 -/

/-- (57.2) の限界 (folio 191; phase10l の th_17_r065 の結論で e/h を u と書いたもの):
u は c₁p₁, …, cₙpₙ のどれよりも小さくなく、Σ₁ⁿ cᵣpᵣ と 1 − cᵣ(1 − pᵣ) のどれよりも大きくない。 -/
def Lim57_2 (n : ℕ) (c p : ℕ → ℝ) (u : ℝ) : Prop :=
  (∀ r ∈ Icc 1 n, c r * p r ≤ u)
    ∧ u ≤ ∑ r ∈ Icc 1 n, c r * p r
    ∧ (∀ r ∈ Icc 1 n, u ≤ 1 - c r * (1 - p r))

/-- (57) から立てる一次式の組。消去する文字は x r (= eāᵣ/h)、w r (= ēāᵣ/h)、nn r (= Keynes の nᵣ)。
第 1 成分は (i.) を aᵣ について書いたもの、第 2 成分は (1) āᵣ/h = 1 − cᵣ を e で分けたもの、
第 3 成分は (iii.)。 -/
def Eqs57 (n : ℕ) (c p : ℕ → ℝ) (u : ℝ) (x w nn : ℕ → ℝ) : Prop :=
  (∀ r ∈ Icc 1 n, u = x r + c r * p r)
    ∧ (∀ r ∈ Icc 1 n, x r + w r = 1 - c r)
    ∧ u = ∑ r ∈ Icc 1 n, c r * p r - ∑ r ∈ Icc 2 n, nn r

/-- 消去する文字の範囲 (下限だけ; (55) の「must all lie between 0 and 1」の 0 の側)。 -/
def Range57 (n : ℕ) (x w nn : ℕ → ℝ) : Prop :=
  (∀ r ∈ Icc 1 n, 0 ≤ x r) ∧ (∀ r ∈ Icc 1 n, 0 ≤ w r) ∧ (∀ r ∈ Icc 2 n, 0 ≤ nn r)

variable {n : ℕ} {c p : ℕ → ℝ} {u : ℝ} {x w nn : ℕ → ℝ}

/-- 消去の第一段 ((55) の「σ = c − a」「ρ = d − a − μ」に当たる段): 文字を与件と u で表す。 -/
theorem rows57 (E : Eqs57 n c p u x w nn) :
    (∀ r ∈ Icc 1 n, x r = u - c r * p r)
      ∧ (∀ r ∈ Icc 1 n, w r = 1 - c r - u + c r * p r)
      ∧ ∑ r ∈ Icc 2 n, nn r = ∑ r ∈ Icc 1 n, c r * p r - u := by
  obtain ⟨e1, e2, e3⟩ := E
  refine ⟨fun r hr => ?_, fun r hr => ?_, ?_⟩
  · have := e1 r hr
    linarith
  · have h1 := e1 r hr
    have h2 := e2 r hr
    linarith
  · linarith

/-- 消去の第二段 ((55) の「c − a ⩾ 0」「d − a − μ ⩾ 0」に当たる段): 文字が 0 以上であることから
u の限界 (57.2) が出る。 -/
theorem elimination57 (E : Eqs57 n c p u x w nn) (R : Range57 n x w nn) : Lim57_2 n c p u := by
  obtain ⟨r1, r2, r3⟩ := rows57 E
  obtain ⟨hx, hw, hn⟩ := R
  refine ⟨fun r hr => ?_, ?_, fun r hr => ?_⟩
  · have := hx r hr
    rw [r1 r hr] at this
    linarith
  · have : 0 ≤ ∑ r ∈ Icc 2 n, nn r := sum_nonneg hn
    linarith
  · have := hw r hr
    rw [r2 r hr] at this
    linarith

/-- 逆向き: u が (57.2) の限界のなかにあれば、0 以上の文字で一次式の組が解ける (1 ⩽ n)。
この組は (57) の (i.)–(iii.) と (1) から立てたもので、原因の組み合わせ全部を尽くしてはいない。
構造の上で起こるかどうかは limits_57_2_sharp.lean の定理が示す。 -/
theorem solvable57_of_lim (hn : 1 ≤ n) (L : Lim57_2 n c p u) :
    ∃ x w nn : ℕ → ℝ, Range57 n x w nn ∧ Eqs57 n c p u x w nn := by
  obtain ⟨l1, l2, l3⟩ := L
  refine ⟨fun r => u - c r * p r, fun r => 1 - c r - u + c r * p r,
    fun r => if r = 2 then ∑ r ∈ Icc 1 n, c r * p r - u else 0, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro r hr
    have := l1 r hr
    show 0 ≤ u - c r * p r
    linarith
  · intro r hr
    have := l3 r hr
    show 0 ≤ 1 - c r - u + c r * p r
    linarith
  · intro r _
    show 0 ≤ (if r = 2 then ∑ r ∈ Icc 1 n, c r * p r - u else 0)
    split_ifs
    · linarith
    · exact le_refl 0
  · intro r _
    show u = u - c r * p r + c r * p r
    ring
  · intro r _
    show u - c r * p r + (1 - c r - u + c r * p r) = 1 - c r
    ring
  · show u = ∑ r ∈ Icc 1 n, c r * p r
      - ∑ r ∈ Icc 2 n, (if r = 2 then ∑ r ∈ Icc 1 n, c r * p r - u else 0)
    rw [sum_ite_eq']
    by_cases h2 : 2 ≤ n
    · rw [if_pos (mem_Icc.mpr ⟨le_refl 2, h2⟩)]
      ring
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [if_neg (by simp)]
      have a1 := l1 1 (by simp)
      simp only [Icc_self, sum_singleton] at l2 ⊢
      linarith

/-- 一次式の組が 0 以上の文字で解ける ⇔ u が (57.2) の限界のなかにある (1 ⩽ n)。 -/
theorem solvable57_iff (hn : 1 ≤ n) :
    (∃ x w nn : ℕ → ℝ, Range57 n x w nn ∧ Eqs57 n c p u x w nn) ↔ Lim57_2 n c p u :=
  ⟨fun ⟨_, _, _, R, E⟩ => elimination57 E R, solvable57_of_lim hn⟩

/-! ## § 2 n = 2: (55) の七つの文字と (56.1) の区間 -/

/-- n = 2 のとき (57.2) の限界は (56.1) の区間 (th_17_56_1_i の結論) と同じ。 -/
theorem lim57_2_two_iff (c p : ℕ → ℝ) (u : ℝ) :
    Lim57_2 2 c p u
      ↔ (max (c 1 * p 1) (c 2 * p 2) ≤ u
          ∧ u ≤ min (c 1 * p 1 + c 2 * p 2) (min (1 - c 1 * (1 - p 1)) (1 - c 2 * (1 - p 2)))) := by
  have hI : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  unfold Lim57_2
  rw [hI, sum_pair (by norm_num)]
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, max_le_iff, le_min_iff,
    and_assoc]

/-- n = 2 のとき、(55) の (i.)–(vi.) を満たす七つの文字 (B68 の対応: a := c₁p₁、b := c₂p₂、c := u、
d := c₁、e := c₂) から、上の一次式の組の文字が取れる: x₁ = σ、x₂ = ν、w₁ = τ + υ、w₂ = ρ + υ、
n₂ = λ。この定理が示すのは (55) の組から n = 2 の組への向きである。逆向き (n = 2 の組と範囲から、
μ の符号を問わない (55) の組の七つの文字) を合わせた同値は limits_57_2_addenda.lean の
eqs57_two_iff_55 (B86)。 -/
theorem eqs57_two_of_55 (c p : ℕ → ℝ) (u lam mu nu rho sig tau ups : ℝ)
    (h1 : lam + nu = c 1 * p 1) (h2 : lam + sig = c 2 * p 2) (h3 : lam + nu + sig = u)
    (h4 : lam + mu + nu + rho = c 1) (h5 : lam + mu + sig + tau = c 2)
    (h6 : lam + mu + nu + rho + sig + tau + ups = 1) :
    Eqs57 2 c p u (fun r => if r = 1 then sig else nu)
      (fun r => if r = 1 then tau + ups else rho + ups) (fun _ => lam) := by
  have hI : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  unfold Eqs57
  rw [hI, sum_pair (by norm_num), Icc_self, sum_singleton]
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith

/-- 同じ対応で、文字の範囲も移る (μ ⩾ 0 は要らない)。 -/
theorem range57_two_of_55 (lam nu rho sig tau ups : ℝ)
    (hlam : 0 ≤ lam) (hnu : 0 ≤ nu) (hrho : 0 ≤ rho) (hsig : 0 ≤ sig) (htau : 0 ≤ tau)
    (hups : 0 ≤ ups) :
    Range57 2 (fun r => if r = 1 then sig else nu)
      (fun r => if r = 1 then tau + ups else rho + ups) (fun _ => lam) := by
  refine ⟨fun r _ => ?_, fun r _ => ?_, fun _ _ => hlam⟩
  · show 0 ≤ (if r = 1 then sig else nu)
    split_ifs <;> assumption
  · show 0 ≤ (if r = 1 then tau + ups else rho + ups)
    split_ifs <;> linarith

/-! ## § 3 限界の区間が空でない条件、和の上限が最小になる条件 -/

/-- 与件の積 cᵣpᵣ が 0 以上のとき、(57.2) の限界のなかに値がある ⇔ どの r, s についても
cᵣpᵣ ⩽ 1 − c_s(1 − p_s)。n ⩾ 3 でも条件は二つずつの組のものだけである。 -/
theorem lim57_2_nonempty_iff (hn : 1 ≤ n) (h0 : ∀ r ∈ Icc 1 n, 0 ≤ c r * p r) :
    (∃ u, Lim57_2 n c p u)
      ↔ ∀ r ∈ Icc 1 n, ∀ s ∈ Icc 1 n, c r * p r ≤ 1 - c s * (1 - p s) := by
  constructor
  · rintro ⟨u, l1, -, l3⟩ r hr s hs
    exact le_trans (l1 r hr) (l3 s hs)
  · intro H
    have hne : (Icc 1 n).Nonempty := ⟨1, mem_Icc.mpr ⟨le_refl 1, hn⟩⟩
    obtain ⟨m, hm, hmax⟩ := exists_max_image (Icc 1 n) (fun r => c r * p r) hne
    exact ⟨c m * p m, hmax, single_le_sum (f := fun r => c r * p r) h0 hm, fun s hs => H m hm s hs⟩

/-- 与件が範囲内で Σ₁ⁿ cᵣ ⩽ 1 ならば、和 Σ₁ⁿ cᵣpᵣ は 1 − cᵣ(1 − pᵣ) のどれよりも大きくない:
(57.2) の上限のうち最小のものは和である ((57.5) の値 Σcᵣpᵣ の位置)。 -/
theorem sum_le_each_of_sum_le_one (hc : ∀ r ∈ Icc 1 n, 0 ≤ c r)
    (hp : ∀ r ∈ Icc 1 n, 0 ≤ p r ∧ p r ≤ 1) (hs : ∑ r ∈ Icc 1 n, c r ≤ 1) :
    ∀ r ∈ Icc 1 n, ∑ s ∈ Icc 1 n, c s * p s ≤ 1 - c r * (1 - p r) := by
  intro r hr
  have h1 : c r * (1 - p r) ≤ ∑ s ∈ Icc 1 n, c s * (1 - p s) :=
    single_le_sum (f := fun s => c s * (1 - p s))
      (fun s hs => mul_nonneg (hc s hs) (by linarith [(hp s hs).2])) hr
  have h2 : ∑ s ∈ Icc 1 n, c s * (1 - p s) = ∑ s ∈ Icc 1 n, c s - ∑ s ∈ Icc 1 n, c s * p s := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun s _ => by ring)
  linarith

/-- M ⩽ u ⩽ S のとき、u は S と M を t : (1 − t) に混ぜた値である (0 ⩽ t ⩽ 1)。 -/
theorem exists_mix {M u S : ℝ} (h1 : M ≤ u) (h2 : u ≤ S) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * S + (1 - t) * M = u := by
  by_cases h : S = M
  · exact ⟨0, le_refl 0, zero_le_one, by rw [h] at h2; linarith⟩
  · have hpos : 0 < S - M := by
      rcases lt_or_eq_of_le (le_trans h1 h2) with h' | h'
      · linarith
      · exact absurd h'.symm h
    refine ⟨(u - M) / (S - M), div_nonneg (by linarith) hpos.le,
      (div_le_one hpos).mpr (by linarith), ?_⟩
    field_simp
    ring

/-! ## § 4 小さい順に並べた値の、隣り合う値の差 (重みに使う) -/

section Stair

variable {m : ℕ}

/-- stair g 0 = 0、stair g (k + 1) = g k (k < m)。 -/
def stair (g : Fin m → ℝ) (k : ℕ) : ℝ :=
  if h : 0 < k ∧ k - 1 < m then g ⟨k - 1, h.2⟩ else 0

theorem stair_zero (g : Fin m → ℝ) : stair g 0 = 0 := by
  simp [stair]

theorem stair_succ (g : Fin m → ℝ) (k : Fin m) : stair g (k.val + 1) = g k := by
  simp [stair]

theorem stair_nonneg (g : Fin m → ℝ) (h0 : ∀ i, 0 ≤ g i) (k : ℕ) : 0 ≤ stair g k := by
  unfold stair
  split_ifs
  · exact h0 _
  · exact le_refl 0

theorem stair_le (g : Fin m → ℝ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, g i ≤ B) (k : ℕ) :
    stair g k ≤ B := by
  unfold stair
  split_ifs
  · exact hb _
  · exact hB

theorem stair_lt (g : Fin m → ℝ) {B : ℝ} (hB : 0 < B) (hb : ∀ i, g i < B) (k : ℕ) :
    stair g k < B := by
  unfold stair
  split_ifs
  · exact hb _
  · exact hB

/-- 隣り合う値の差は 0 以上 (g が単調で 0 以上のとき)。 -/
theorem step_nonneg (g : Fin m → ℝ) (hm : Monotone g) (h0 : ∀ i, 0 ≤ g i) (k : Fin m) :
    0 ≤ stair g (k.val + 1) - stair g k.val := by
  rw [stair_succ]
  rcases Nat.eq_zero_or_pos k.val with hk | hk
  · rw [hk, stair_zero, sub_zero]
    exact h0 k
  · have hlt : k.val - 1 < m := by omega
    have e : stair g k.val = g ⟨k.val - 1, hlt⟩ := by
      unfold stair
      rw [dif_pos ⟨hk, hlt⟩]
    rw [e, sub_nonneg]
    exact hm (by rw [Fin.le_def]; show k.val - 1 ≤ k.val; omega)

/-- j までの隣り合う値の差の和は g j。 -/
theorem sum_steps_le (g : Fin m → ℝ) (j : Fin m) :
    ∑ k : Fin m, (if k ≤ j then stair g (k.val + 1) - stair g k.val else 0) = g j := by
  have h1 := Fin.sum_univ_eq_sum_range
    (fun i => if i ≤ j.val then stair g (i + 1) - stair g i else 0) m
  simp only [Fin.le_def]
  rw [h1, ← sum_filter]
  have hf : (range m).filter (fun i => i ≤ j.val) = range (j.val + 1) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [hf, sum_range_sub, stair_zero, sub_zero, stair_succ]

/-- 隣り合う値の差の和の全体は stair g m。 -/
theorem sum_steps (g : Fin m → ℝ) :
    ∑ k : Fin m, (stair g (k.val + 1) - stair g k.val) = stair g m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => stair g (i + 1) - stair g i) m, sum_range_sub,
    stair_zero, sub_zero]

end Stair

/-! ## § 5 世界と重み: 原因が n 個の場合のモデルの材料

世界は 3n + 1 個。α i := cᵣpᵣ、β i := cᵣ(1 − pᵣ) (r = i + 1) とし、σ・τ を α・β を小さい順に並べる
置換とする。
  | 世界 | 結果 e | 成り立つ原因 | 重み |
  |---|---|---|---|
  | inl (inl j) | 成り立つ | a_{j+1} だけ | t · α j |
  | inl (inr k) | 成り立つ | α の小さい順で k 番目以降の原因すべて | (1 − t) · (α の k 番目と k − 1 番目の差) |
  | inr (inl k) | 成り立たない | β の小さい順で k 番目以降の原因すべて | β の k 番目と k − 1 番目の差 |
  | inr (inr ()) | 成り立たない | 無し | z |
-/

section Worlds

variable {m : ℕ}

/-- 世界の型。 -/
abbrev Wn (m : ℕ) := (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Unit)

/-- 重み。 -/
def wt (α β : Fin m → ℝ) (σ τ : Equiv.Perm (Fin m)) (t z : ℝ) : Wn m → ℝ
  | .inl (.inl j) => t * α j
  | .inl (.inr k) => (1 - t) * (stair (α ∘ σ) (k.val + 1) - stair (α ∘ σ) k.val)
  | .inr (.inl k) => stair (β ∘ τ) (k.val + 1) - stair (β ∘ τ) k.val
  | .inr (.inr _) => z

/-- 原因 a_{i+1} が世界 w で成り立つ。 -/
def causeAt (σ τ : Equiv.Perm (Fin m)) (i : Fin m) : Wn m → Prop
  | .inl (.inl j) => j = i
  | .inl (.inr k) => k ≤ σ.symm i
  | .inr (.inl k) => k ≤ τ.symm i
  | .inr (.inr _) => False

instance (σ τ : Equiv.Perm (Fin m)) (i : Fin m) : DecidablePred (causeAt σ τ i) := fun w =>
  match w with
  | .inl (.inl j) => inferInstanceAs (Decidable (j = i))
  | .inl (.inr k) => inferInstanceAs (Decidable (k ≤ σ.symm i))
  | .inr (.inl k) => inferInstanceAs (Decidable (k ≤ τ.symm i))
  | .inr (.inr _) => inferInstanceAs (Decidable False)

/-- 結果 e が世界 w で成り立つ。 -/
def evAt : Wn m → Prop
  | .inl _ => True
  | .inr _ => False

instance : DecidablePred (evAt (m := m)) := fun w =>
  match w with
  | .inl _ => inferInstanceAs (Decidable True)
  | .inr _ => inferInstanceAs (Decidable False)

variable (α β : Fin m → ℝ) (σ τ : Equiv.Perm (Fin m)) (t z : ℝ)

/-- 重みは 0 以上。 -/
theorem wt_nonneg (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) (hσ : Monotone (α ∘ σ))
    (hτ : Monotone (β ∘ τ)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz : 0 ≤ z) (w : Wn m) :
    0 ≤ wt α β σ τ t z w := by
  rcases w with (j | k) | (k | _)
  · exact mul_nonneg ht0 (hα j)
  · exact mul_nonneg (by linarith) (step_nonneg _ hσ (fun i => hα _) k)
  · exact step_nonneg _ hτ (fun i => hβ _) k
  · exact hz

theorem mul_ite_zero' (P : Prop) [Decidable P] (a b : ℝ) :
    (if P then a * b else 0) = a * (if P then b else 0) := by
  split_ifs
  · rfl
  · rw [mul_zero]

/-- 重みの合計。 -/
theorem sum_all :
    ∑ w : Wn m, wt α β σ τ t z w
      = t * ∑ j, α j + (1 - t) * stair (α ∘ σ) m + stair (β ∘ τ) m + z := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [wt, univ_unique, sum_singleton]
  rw [← mul_sum, ← mul_sum, sum_steps, sum_steps]
  ring

/-- 結果 e の重み。 -/
theorem sum_ev :
    ∑ w : Wn m, (if evAt w then wt α β σ τ t z w else 0)
      = t * ∑ j, α j + (1 - t) * stair (α ∘ σ) m := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [wt, evAt, if_true, if_false, sum_const_zero, add_zero]
  rw [← mul_sum, ← mul_sum, sum_steps]

/-- 原因 a_{i+1} の重み。 -/
theorem sum_cause (i : Fin m) :
    ∑ w : Wn m, (if causeAt σ τ i w then wt α β σ τ t z w else 0) = α i + β i := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [wt, causeAt, if_false, sum_const_zero, add_zero, mul_ite_zero']
  rw [← mul_sum, ← mul_sum, sum_ite_eq' univ i α, if_pos (mem_univ i), sum_steps_le,
    sum_steps_le]
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  ring

/-- 結果 e と原因 a_{i+1} がともに成り立つ世界の重み。 -/
theorem sum_ev_cause (i : Fin m) :
    ∑ w : Wn m, (if evAt w ∧ causeAt σ τ i w then wt α β σ τ t z w else 0) = α i := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [wt, causeAt, evAt, true_and, false_and, if_false, sum_const_zero, add_zero,
    mul_ite_zero']
  rw [← mul_sum, ← mul_sum, sum_ite_eq' univ i α, if_pos (mem_univ i), sum_steps_le]
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  ring

/-- どの原因も成り立たない世界は inr (inr ()) だけ。 -/
theorem no_cause_iff (w : Wn m) : (∀ i, ¬ causeAt σ τ i w) ↔ w = .inr (.inr ()) := by
  constructor
  · intro H
    rcases w with (j | k) | (k | _)
    · exact absurd rfl (H j)
    · exact absurd (show k ≤ σ.symm (σ k) by rw [Equiv.symm_apply_apply]) (H (σ k))
    · exact absurd (show k ≤ τ.symm (τ k) by rw [Equiv.symm_apply_apply]) (H (τ k))
    · rfl
  · rintro rfl i
    exact id

/-- 結果 e が成り立つ世界では、どれかの原因が成り立つ。 -/
theorem ev_has_cause (w : Wn m) (hw : evAt w) : ∃ i, causeAt σ τ i w := by
  by_contra H
  have := (no_cause_iff σ τ w).mp (fun i hi => H ⟨i, hi⟩)
  rw [this] at hw
  exact hw

end Worlds

end TP15x17.Lim57

/-! ## § 6 依存公理の検査の道具と検査 (外れればコンパイルが落ちる) -/

open Lean in
/-- 定数 n の依存公理が Lean 標準の 3 本だけか。 -/
def TP15x17.Lim57.onlyStd (n : Name) : CoreM Bool := do
  let axs ← collectAxioms n
  return axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound)

open Lean in
/-- 定数 n の依存公理が Lean 標準の 3 本と名前空間 ns の公理だけか。 -/
def TP15x17.Lim57.onlyStdAnd (ns n : Name) : CoreM Bool := do
  let axs ← collectAxioms n
  return axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound
    || ns.isPrefixOf a)

open Lean Elab Command in
run_cmd liftCoreM do
  for n in [``TP15x17.Lim57.rows57, ``TP15x17.Lim57.elimination57,
      ``TP15x17.Lim57.solvable57_of_lim, ``TP15x17.Lim57.solvable57_iff,
      ``TP15x17.Lim57.lim57_2_two_iff, ``TP15x17.Lim57.eqs57_two_of_55,
      ``TP15x17.Lim57.range57_two_of_55, ``TP15x17.Lim57.lim57_2_nonempty_iff,
      ``TP15x17.Lim57.sum_le_each_of_sum_le_one, ``TP15x17.Lim57.exists_mix,
      ``TP15x17.Lim57.stair_zero, ``TP15x17.Lim57.stair_succ, ``TP15x17.Lim57.stair_nonneg,
      ``TP15x17.Lim57.stair_le, ``TP15x17.Lim57.stair_lt, ``TP15x17.Lim57.step_nonneg,
      ``TP15x17.Lim57.sum_steps_le, ``TP15x17.Lim57.sum_steps, ``TP15x17.Lim57.wt_nonneg,
      ``TP15x17.Lim57.sum_all, ``TP15x17.Lim57.sum_ev, ``TP15x17.Lim57.sum_cause,
      ``TP15x17.Lim57.sum_ev_cause, ``TP15x17.Lim57.no_cause_iff,
      ``TP15x17.Lim57.ev_has_cause] do
    unless ← TP15x17.Lim57.onlyStd n do
      throwError "{n} が Lean 標準以外の公理に依存している"

/-! # 監査クエリ (判定数には数えない) -/

-- § 1 一次式の組と消去
#print axioms TP15x17.Lim57.rows57
#print axioms TP15x17.Lim57.elimination57
#print axioms TP15x17.Lim57.solvable57_of_lim
#print axioms TP15x17.Lim57.solvable57_iff
-- § 2 n = 2
#print axioms TP15x17.Lim57.lim57_2_two_iff
#print axioms TP15x17.Lim57.eqs57_two_of_55
#print axioms TP15x17.Lim57.range57_two_of_55
-- § 3 区間が空でない条件、和が最小になる条件
#print axioms TP15x17.Lim57.lim57_2_nonempty_iff
#print axioms TP15x17.Lim57.sum_le_each_of_sum_le_one
#print axioms TP15x17.Lim57.exists_mix
-- § 4 隣り合う値の差
#print axioms TP15x17.Lim57.step_nonneg
#print axioms TP15x17.Lim57.sum_steps_le
#print axioms TP15x17.Lim57.sum_steps
-- § 5 世界と重み
#print axioms TP15x17.Lim57.wt_nonneg
#print axioms TP15x17.Lim57.sum_all
#print axioms TP15x17.Lim57.sum_ev
#print axioms TP15x17.Lim57.sum_cause
#print axioms TP15x17.Lim57.sum_ev_cause
#print axioms TP15x17.Lim57.no_cause_iff
#print axioms TP15x17.Lim57.ev_has_cause
