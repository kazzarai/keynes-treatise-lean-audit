/-
# others/tp15x17/variants_56_arith.lean — (56.2)〜(56.5) の限界の算術 (実数だけ)

**比較用。docs/全数台帳 に対応する行は無く、判定数 (check_all の [3]) にも数えない。**
**ここに置くのは Keynes の式ではなく、報告者が足した定理である (B76)。** 本ファイルは実数の
算術だけを置く (import Mathlib のみ)。二つの本体がこれを import する:
  - variants_56_2_to_56_5.lean (KeynesI 担体; phase10e の側。問い 1 と等号の条件)
  - variants_56_sharp.lean (公理 13 本を満たす構造; phase16a の側。問い 2・3 と数値例)
phase10e と phase16a は同じ名前 `KeynesI.IProp` … を公理として宣言するので同時には import
できない (B57・B68 と同じ事情)。二つの本体が同じ算術を使えるよう、算術だけを本ファイルに分けた。

## 記号
  a := c₁p₁、b := c₂p₂ (B68 の対応)。`Five c₁ c₂ p₁ p₂ u` = (56.1) の五つの不等式
  (folio 188–189)。`StrictTwo` = u < 1 − c₁(1 − p₁) かつ u < 1 − c₂(1 − p₂) (B69: ā₁ā₂h が整合な
  構造で起こる u の条件)。`M2 p₁ p₂` = (p₁ + p₂ − 2p₁p₂)/(1 − p₁p₂) ((56.2) の与件だけから言える
  最も狭い上限)。`Lim5` = 独立 a₁/a₂h = a₁/h のもとでの最も狭い限界 (六つの不等式)。

## 定理の一覧 (どれも Lean 標準の公理だけに依る; 末尾の run_cmd が検査する)
  | 式 | 定理 | 言明 |
  |---|---|---|
  | (56.2) | printed_56_2 | 五つの不等式と 0 ⩽ p_r から u ⩽ p₁ + p₂ (印刷の限界の非狭義形) |
  | (56.2) | narrow_56_2, narrow_56_2_strict, narrow_56_2_strict' | u(1 − p₁p₂) ⩽ p₁ + p₂ − 2p₁p₂ (c₁, c₂ を消去した残り) と、その狭義形 |
  | (56.2) | le_M2_iff, lt_M2_iff, M2_le_sum, M2_lt_sum, M2_le_one | M2 ⩽ p₁ + p₂、0 < p₁, p₂ なら M2 < p₁ + p₂、M2 ⩽ 1 |
  | (56.2) | five_of_k, strictTwo_of_k, exists_c_56_2 | 0 < u ⩽ M2 なら c₁, c₂ > 0 が取れる |
  | (56.2) | eq_56_2_letters, eq_56_2_exists_iff | u = p₁ + p₂ となる与件の条件 |
  | (56.3) | exists_56_3A | c₁p₁ ⩽ u ⩽ 1 − c₁(1 − p₁) なら c₂ > 0, p₂ ⩽ 1 が取れる (c₂ と p₂ が未知の読み) |
  | (56.3) | narrow_56_3B, narrow_56_3B_strict, pos_lt_one_56_3B, exists_c2_56_3B | p₂ が既知の読み (頁の文): u ⩽ p₂ + c₁p₁(1 − p₂) |
  | (56.4) | forward_56_4, exists_p2_56_4 | c₁p₁ ⩽ u ⩽ c₁p₁ + c₂、u ⩽ 1 − c₁(1 − p₁) ちょうど |
  | (56.5) | lim5_of_letters, letters_of_lim5, lim5_lower_iff | 独立のもとでの限界と、下端 c₁p₁ + c₂p₂ − c₁c₂ が限界のなかにある条件 |
  | 数値例 | five_numeric, M2_numeric, narrow3B_numeric, lim4_numeric, chain_56_4_numeric, lim5_numeric | c₁ = c₂ = 4/5、p₁ = p₂ = 9/10 |

## 実行方法
  lake env lean others/tp15x17/variants_56_arith.lean
-/

import Mathlib

namespace TP15x17.Variants

/-! ## § 0 (56.1) の五つの不等式 -/

/-- (56.1) の五つの不等式 (folio 188–189): c₁p₁ ⩽ u、c₂p₂ ⩽ u、u ⩽ c₁p₁ + c₂p₂、
u ⩽ 1 − c₁(1 − p₁)、u ⩽ 1 − c₂(1 − p₂)。 -/
def Five (c₁ c₂ p₁ p₂ u : ℝ) : Prop :=
  (c₁ * p₁ ≤ u ∧ c₂ * p₂ ≤ u)
    ∧ (u ≤ c₁ * p₁ + c₂ * p₂ ∧ u ≤ 1 - c₁ * (1 - p₁) ∧ u ≤ 1 - c₂ * (1 - p₂))

/-- 上限のうち 1 − c_r(1 − p_r) の形の二つより狭義に小さい (B69 realized_cons_iff の条件)。 -/
def StrictTwo (c₁ c₂ p₁ p₂ u : ℝ) : Prop :=
  u < 1 - c₁ * (1 - p₁) ∧ u < 1 - c₂ * (1 - p₂)

/-- 二つの原因の入れ替え。 -/
theorem five_symm {c₁ c₂ p₁ p₂ u : ℝ} (h : Five c₁ c₂ p₁ p₂ u) : Five c₂ c₁ p₂ p₁ u := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
  exact ⟨⟨h2, h1⟩, by linarith, h5, h4⟩

/-- 五つの不等式から c₁ ⩽ 1、c₂ ⩽ 1。 -/
theorem c_le_one_of_five {c₁ c₂ p₁ p₂ u : ℝ} (h : Five c₁ c₂ p₁ p₂ u) : c₁ ≤ 1 ∧ c₂ ≤ 1 := by
  obtain ⟨⟨h1, h2⟩, -, h4, h5⟩ := h
  constructor <;> linarith

/-! ## § 1 (56.2): c₁, c₂ を消去する -/

/-- **(56.2) 印刷の限界 (非狭義形)**: 五つの不等式と 0 ⩽ p₁、0 ⩽ p₂ から u ⩽ p₁ + p₂
(u ⩽ c₁p₁ + c₂p₂ と c_r ⩽ 1)。 -/
theorem printed_56_2 {c₁ c₂ p₁ p₂ u : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (h : Five c₁ c₂ p₁ p₂ u) : u ≤ p₁ + p₂ := by
  obtain ⟨k1, k2⟩ := c_le_one_of_five h
  obtain ⟨-, h3, -, -⟩ := h
  have m1 : c₁ * p₁ ≤ p₁ := mul_le_of_le_one_left hp₁ k1
  have m2 : c₂ * p₂ ≤ p₂ := mul_le_of_le_one_left hp₂ k2
  linarith

/-- **(56.2) c₁, c₂ を消去した残り**: 五つの不等式と 0 ⩽ p_r ⩽ 1 から
u(1 − p₁p₂) ⩽ p₁ + p₂ − 2p₁p₂。c₁(1 − p₁) ⩽ 1 − u に p₁ を掛け、u − c₁p₁ ⩽ c₂p₂ と
c₂(1 − p₂) ⩽ 1 − u から (u − c₁p₁)(1 − p₂) ⩽ p₂(1 − u) を出して足す。 -/
theorem narrow_56_2 {c₁ c₂ p₁ p₂ u : ℝ} (hp₁ : 0 ≤ p₁) (hp₁' : p₁ ≤ 1) (hp₂ : 0 ≤ p₂)
    (hp₂' : p₂ ≤ 1) (h : Five c₁ c₂ p₁ p₂ u) :
    u * (1 - p₁ * p₂) ≤ p₁ + p₂ - 2 * p₁ * p₂ := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
  have e1 : p₁ * (c₁ * (1 - p₁)) ≤ p₁ * (1 - u) :=
    mul_le_mul_of_nonneg_left (by linarith) hp₁
  have e2a : p₂ * (c₂ * (1 - p₂)) ≤ p₂ * (1 - u) :=
    mul_le_mul_of_nonneg_left (by linarith) hp₂
  have e2b : (u - c₁ * p₁) * (1 - p₂) ≤ c₂ * p₂ * (1 - p₂) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e2 : (u - c₁ * p₁) * (1 - p₂) ≤ p₂ * (1 - u) := by linarith
  have f1 := mul_le_mul_of_nonneg_right e1 (show 0 ≤ 1 - p₂ by linarith)
  have f2 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ 1 - p₁ by linarith)
  linarith

/-- (56.2) 狭義形 (その一): 0 < p₁、p₂ < 1 で u < 1 − c₁(1 − p₁) ならば
u(1 − p₁p₂) < p₁ + p₂ − 2p₁p₂。 -/
theorem narrow_56_2_strict {c₁ c₂ p₁ p₂ u : ℝ} (hp₁ : 0 < p₁) (hp₁' : p₁ ≤ 1) (hp₂ : 0 ≤ p₂)
    (hp₂' : p₂ < 1) (h : Five c₁ c₂ p₁ p₂ u) (hs : u < 1 - c₁ * (1 - p₁)) :
    u * (1 - p₁ * p₂) < p₁ + p₂ - 2 * p₁ * p₂ := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
  have e1 : p₁ * (c₁ * (1 - p₁)) < p₁ * (1 - u) :=
    mul_lt_mul_of_pos_left (by linarith) hp₁
  have e2a : p₂ * (c₂ * (1 - p₂)) ≤ p₂ * (1 - u) :=
    mul_le_mul_of_nonneg_left (by linarith) hp₂
  have e2b : (u - c₁ * p₁) * (1 - p₂) ≤ c₂ * p₂ * (1 - p₂) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e2 : (u - c₁ * p₁) * (1 - p₂) ≤ p₂ * (1 - u) := by linarith
  have f1 := mul_lt_mul_of_pos_right e1 (show 0 < 1 - p₂ by linarith)
  have f2 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ 1 - p₁ by linarith)
  linarith

/-- (56.2) 狭義形 (その二; 原因の入れ替え): 0 < p₂、p₁ < 1 で u < 1 − c₂(1 − p₂) ならば同じ結論。 -/
theorem narrow_56_2_strict' {c₁ c₂ p₁ p₂ u : ℝ} (hp₁ : 0 ≤ p₁) (hp₁' : p₁ < 1) (hp₂ : 0 < p₂)
    (hp₂' : p₂ ≤ 1) (h : Five c₁ c₂ p₁ p₂ u) (hs : u < 1 - c₂ * (1 - p₂)) :
    u * (1 - p₁ * p₂) < p₁ + p₂ - 2 * p₁ * p₂ := by
  have k := narrow_56_2_strict hp₂ hp₂' hp₁ hp₁' (five_symm h) hs
  linarith

/-- (56.2) の与件 p₁, p₂ だけから言える最も狭い上限 (p₁p₂ < 1 のとき)。 -/
noncomputable def M2 (p₁ p₂ : ℝ) : ℝ := (p₁ + p₂ - 2 * p₁ * p₂) / (1 - p₁ * p₂)

theorem prod_lt_one {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₁' : p₁ < 1) (hp₂' : p₂ ≤ 1) :
    p₁ * p₂ < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right hp₁ hp₂') hp₁'

theorem le_M2_iff {p₁ p₂ u : ℝ} (h : p₁ * p₂ < 1) :
    u ≤ M2 p₁ p₂ ↔ u * (1 - p₁ * p₂) ≤ p₁ + p₂ - 2 * p₁ * p₂ := by
  unfold M2
  rw [le_div_iff₀ (by linarith)]

theorem lt_M2_iff {p₁ p₂ u : ℝ} (h : p₁ * p₂ < 1) :
    u < M2 p₁ p₂ ↔ u * (1 - p₁ * p₂) < p₁ + p₂ - 2 * p₁ * p₂ := by
  unfold M2
  rw [lt_div_iff₀ (by linarith)]

/-- M2 ⩽ p₁ + p₂ (印刷の限界より広くはない)。 -/
theorem M2_le_sum {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₁' : p₁ ≤ 1) (hp₂ : 0 ≤ p₂) (hp₂' : p₂ ≤ 1)
    (h : p₁ * p₂ < 1) : M2 p₁ p₂ ≤ p₁ + p₂ := by
  unfold M2
  rw [div_le_iff₀ (by linarith)]
  have k := mul_nonneg (mul_nonneg hp₁ hp₂) (show 0 ≤ 2 - p₁ - p₂ by linarith)
  linarith

/-- **0 < p₁、0 < p₂ のとき M2 < p₁ + p₂**: 印刷の限界 p₁ + p₂ は最も狭い上限より狭義に大きい。 -/
theorem M2_lt_sum {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁' : p₁ ≤ 1) (hp₂ : 0 < p₂) (hp₂' : p₂ ≤ 1)
    (h : p₁ * p₂ < 1) : M2 p₁ p₂ < p₁ + p₂ := by
  unfold M2
  rw [div_lt_iff₀ (by linarith)]
  have s : p₁ + p₂ < 2 := by
    have := mul_nonneg (sub_nonneg.2 hp₁') (sub_nonneg.2 hp₂')
    linarith
  have k := mul_pos (mul_pos hp₁ hp₂) (show 0 < 2 - p₁ - p₂ by linarith)
  linarith

/-- M2 ⩽ 1。 -/
theorem M2_le_one {p₁ p₂ : ℝ} (hp₁' : p₁ ≤ 1) (hp₂' : p₂ ≤ 1) (h : p₁ * p₂ < 1) :
    M2 p₁ p₂ ≤ 1 := by
  unfold M2
  rw [div_le_one (by linarith)]
  have := mul_nonneg (sub_nonneg.2 hp₁') (sub_nonneg.2 hp₂')
  linarith

/-- 径数 k による c₁, c₂ の取り方: c₁ = k(1 − p₂)、c₂ = k(1 − p₁)、u = k(p₁ + p₂ − 2p₁p₂)。
k(1 − p₁p₂) ⩽ 1 のとき五つの不等式が成り立つ (u = c₁p₁ + c₂p₂、ēa₁a₂ だけに残りの重み)。 -/
theorem five_of_k {p₁ p₂ k : ℝ} (hp₁ : 0 ≤ p₁) (hp₁' : p₁ ≤ 1) (hp₂ : 0 ≤ p₂) (hp₂' : p₂ ≤ 1)
    (hk : 0 ≤ k) (hk1 : k * (1 - p₁ * p₂) ≤ 1) :
    Five (k * (1 - p₂)) (k * (1 - p₁)) p₁ p₂ (k * (p₁ + p₂ - 2 * p₁ * p₂)) := by
  have n1 : 0 ≤ k * (p₂ * (1 - p₁)) := mul_nonneg hk (mul_nonneg hp₂ (by linarith))
  have n2 : 0 ≤ k * (p₁ * (1 - p₂)) := mul_nonneg hk (mul_nonneg hp₁ (by linarith))
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

theorem strictTwo_of_k {p₁ p₂ k : ℝ} (hk1 : k * (1 - p₁ * p₂) < 1) :
    StrictTwo (k * (1 - p₂)) (k * (1 - p₁)) p₁ p₂ (k * (p₁ + p₂ - 2 * p₁ * p₂)) := by
  constructor <;> linarith

/-- p₁ + p₂ − 2p₁p₂ > 0 (0 ⩽ p_r < 1、p₁ + p₂ > 0)。 -/
theorem D_pos {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₁' : p₁ < 1) (hp₂ : 0 ≤ p₂) (hp₂' : p₂ < 1)
    (hpos : 0 < p₁ + p₂) : 0 < p₁ + p₂ - 2 * p₁ * p₂ := by
  have n1 := mul_nonneg hp₁ (sub_nonneg.2 hp₂'.le)
  have n2 := mul_nonneg hp₂ (sub_nonneg.2 hp₁'.le)
  rcases hp₁.eq_or_lt with h | h
  · rw [← h] at hpos ⊢
    linarith
  · have := mul_pos h (sub_pos.2 hp₂')
    linarith

/-- **(56.2) 存在**: 0 ⩽ p_r < 1、p₁ + p₂ > 0 で 0 < u、u(1 − p₁p₂) ⩽ p₁ + p₂ − 2p₁p₂ ならば、
0 < c₁、0 < c₂ で五つの不等式を満たすものがある。不等式が狭義なら `StrictTwo` も成り立つ。 -/
theorem exists_c_56_2 {p₁ p₂ u : ℝ} (hp₁ : 0 ≤ p₁) (hp₁' : p₁ < 1) (hp₂ : 0 ≤ p₂)
    (hp₂' : p₂ < 1) (hpos : 0 < p₁ + p₂) (hu : 0 < u)
    (hM : u * (1 - p₁ * p₂) ≤ p₁ + p₂ - 2 * p₁ * p₂) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ Five c₁ c₂ p₁ p₂ u
      ∧ (u * (1 - p₁ * p₂) < p₁ + p₂ - 2 * p₁ * p₂ → StrictTwo c₁ c₂ p₁ p₂ u) := by
  have hD := D_pos hp₁ hp₁' hp₂ hp₂' hpos
  have hk : u / (p₁ + p₂ - 2 * p₁ * p₂) * (p₁ + p₂ - 2 * p₁ * p₂) = u :=
    div_mul_cancel₀ u hD.ne'
  have hk0 : 0 < u / (p₁ + p₂ - 2 * p₁ * p₂) := div_pos hu hD
  have key : u / (p₁ + p₂ - 2 * p₁ * p₂) * (1 - p₁ * p₂) * (p₁ + p₂ - 2 * p₁ * p₂)
      = u * (1 - p₁ * p₂) := by
    rw [mul_right_comm, hk]
  have hk1 : u / (p₁ + p₂ - 2 * p₁ * p₂) * (1 - p₁ * p₂) ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ hD
    rw [key, one_mul]
    exact hM
  have F := five_of_k hp₁ hp₁'.le hp₂ hp₂'.le hk0.le hk1
  rw [hk] at F
  refine ⟨_, _, mul_pos hk0 (sub_pos.2 hp₂'), mul_pos hk0 (sub_pos.2 hp₁'), F, ?_⟩
  intro hs
  have hk1' : u / (p₁ + p₂ - 2 * p₁ * p₂) * (1 - p₁ * p₂) < 1 := by
    refine lt_of_mul_lt_mul_right ?_ hD.le
    rw [key, one_mul]
    exact hs
  have S := strictTwo_of_k (p₁ := p₁) (p₂ := p₂) hk1'
  rw [hk] at S
  exact S

/-- **(56.2) 等号の条件 (文字の上で)**: 0 以上の七つの文字が a := c₁p₁, b := c₂p₂ の (i.)–(vi.)
を満たし (μ ⩾ 0 は要らない)、0 ⩽ p₁、0 ⩽ p₂ のとき、c = p₁ + p₂ ⇔ (p₁ = 0 または p₂ = 0) かつ
(c₁ = 1 または p₁ = 0) かつ (c₂ = 1 または p₂ = 0)。 -/
theorem eq_56_2_letters {lam mu nu rho sig tau ups c c₁ c₂ p₁ p₂ : ℝ}
    (h1 : lam + nu = c₁ * p₁) (h2 : lam + sig = c₂ * p₂) (h3 : lam + nu + sig = c)
    (h4 : lam + mu + nu + rho = c₁) (h5 : lam + mu + sig + tau = c₂)
    (h6 : lam + mu + nu + rho + sig + tau + ups = 1)
    (hlam : 0 ≤ lam) (hnu : 0 ≤ nu) (hrho : 0 ≤ rho) (hsig : 0 ≤ sig)
    (htau : 0 ≤ tau) (hups : 0 ≤ ups) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    c = p₁ + p₂ ↔ ((p₁ = 0 ∨ p₂ = 0) ∧ (c₁ = 1 ∨ p₁ = 0) ∧ (c₂ = 1 ∨ p₂ = 0)) := by
  have k1 : c₁ ≤ 1 := by linarith
  have k2 : c₂ ≤ 1 := by linarith
  have m1 : 0 ≤ (1 - c₁) * p₁ := mul_nonneg (by linarith) hp₁
  have m2 : 0 ≤ (1 - c₂) * p₂ := mul_nonneg (by linarith) hp₂
  constructor
  · intro hc
    have z1 : (1 - c₁) * p₁ = 0 := by linarith
    have z2 : (1 - c₂) * p₂ = 0 := by linarith
    have d1 : c₁ = 1 ∨ p₁ = 0 := by
      rcases mul_eq_zero.mp z1 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr h
    have d2 : c₂ = 1 ∨ p₂ = 0 := by
      rcases mul_eq_zero.mp z2 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr h
    refine ⟨?_, d1, d2⟩
    by_contra hne
    push Not at hne
    obtain ⟨n1, n2⟩ := hne
    have e1 : c₁ = 1 := d1.resolve_right n1
    have e2 : c₂ = 1 := d2.resolve_right n2
    -- c₁ = c₂ = 1 なら ν = σ = 0 で c = λ、c = a + b − λ = p₁ + p₂ − c から c = 0
    have hp : p₁ = 0 := by
      rw [e1, one_mul] at h1
      rw [e2, one_mul] at h2
      linarith
    exact n1 hp
  · rintro ⟨d0, d1, d2⟩
    have a1 : c₁ * p₁ = p₁ := by
      rcases d1 with h | h
      · rw [h, one_mul]
      · rw [h, mul_zero]
    have a2 : c₂ * p₂ = p₂ := by
      rcases d2 with h | h
      · rw [h, one_mul]
      · rw [h, mul_zero]
    rcases d0 with h | h
    · rw [h] at a1
      linarith
    · rw [h] at a2
      linarith

/-- **(56.2) 等号が起こる与件**: 0 ⩽ p_r ⩽ 1 のとき、0 < c₁、0 < c₂ で五つの不等式が
u = p₁ + p₂ で成り立つものがある ⇔ (p₁ = 0 かつ p₂ < 1) または (p₂ = 0 かつ p₁ < 1)。 -/
theorem eq_56_2_exists_iff {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ Five c₁ c₂ p₁ p₂ (p₁ + p₂))
      ↔ ((p₁ = 0 ∧ p₂ < 1) ∨ (p₂ = 0 ∧ p₁ < 1)) := by
  constructor
  · rintro ⟨c₁, c₂, hc₁, hc₂, hF⟩
    obtain ⟨k1, k2⟩ := c_le_one_of_five hF
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hF
    have m1 : 0 ≤ (1 - c₁) * p₁ := mul_nonneg (by linarith) hp₁
    have m2 : 0 ≤ (1 - c₂) * p₂ := mul_nonneg (by linarith) hp₂
    rcases hp₁.eq_or_lt with h | h
    · left
      refine ⟨h.symm, ?_⟩
      rw [← h] at h4
      linarith
    · right
      have z1 : (1 - c₁) * p₁ = 0 := by linarith
      have e1 : c₁ = 1 := by
        rcases mul_eq_zero.mp z1 with k | k
        · linarith
        · linarith
      rw [e1] at h4
      have e2 : p₂ = 0 := by linarith
      refine ⟨e2, ?_⟩
      rw [e2] at h5
      linarith
  · rintro (⟨e, hlt⟩ | ⟨e, hlt⟩)
    · refine ⟨1 - p₂, 1, by linarith, one_pos, ?_⟩
      rw [e]
      refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
    · refine ⟨1, 1 - p₁, one_pos, by linarith, ?_⟩
      rw [e]
      refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-! ## § 2 (56.3): c₂ を消去する -/

/-- **(56.3) 存在 (c₂ も p₂ も未知の読み)**: 0 ⩽ c₁、0 ⩽ p₁ ⩽ 1 で c₁p₁ ⩽ u ⩽ 1 − c₁(1 − p₁)
ならば、0 < c₂、p₂ ⩽ 1 で五つの不等式を満たすものがある (u > 0 なら c₂ = u, p₂ = 1、
u = 0 なら c₂ = 1/2, p₂ = 0)。u < 1 − c₁(1 − p₁) なら `StrictTwo` も成り立つ。 -/
theorem exists_56_3A {c₁ p₁ u : ℝ} (hc₁ : 0 ≤ c₁) (hp₁ : 0 ≤ p₁) (hp₁' : p₁ ≤ 1)
    (h1 : c₁ * p₁ ≤ u) (h2 : u ≤ 1 - c₁ * (1 - p₁)) :
    ∃ c₂ p₂ : ℝ, 0 < c₂ ∧ p₂ ≤ 1 ∧ Five c₁ c₂ p₁ p₂ u
      ∧ (u < 1 - c₁ * (1 - p₁) → StrictTwo c₁ c₂ p₁ p₂ u) := by
  have hA : 0 ≤ c₁ * p₁ := mul_nonneg hc₁ hp₁
  have hB : 0 ≤ c₁ * (1 - p₁) := mul_nonneg hc₁ (by linarith)
  rcases lt_or_ge 0 u with hu | hu
  · exact ⟨u, 1, hu, le_refl _, ⟨⟨h1, by linarith⟩, by linarith, h2, by linarith⟩,
      fun hs => ⟨hs, by linarith⟩⟩
  · exact ⟨1 / 2, 0, by norm_num, by norm_num, ⟨⟨h1, by linarith⟩, by linarith, h2, by linarith⟩,
      fun hs => ⟨hs, by linarith⟩⟩

/-- **(56.3) p₂ が既知の読み (頁の文「c₂ is to be eliminated」): c₂ だけを消去した残り**:
五つの不等式と 0 ⩽ p₂ ⩽ 1 から u ⩽ p₂ + c₁p₁(1 − p₂)。印刷の限界には無い。 -/
theorem narrow_56_3B {c₁ c₂ p₁ p₂ u : ℝ} (hp₂ : 0 ≤ p₂) (hp₂' : p₂ ≤ 1)
    (h : Five c₁ c₂ p₁ p₂ u) : u ≤ p₂ + c₁ * p₁ * (1 - p₂) := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
  have e1 : (u - c₁ * p₁) * (1 - p₂) ≤ c₂ * p₂ * (1 - p₂) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e2 : p₂ * (c₂ * (1 - p₂)) ≤ p₂ * (1 - u) := mul_le_mul_of_nonneg_left (by linarith) hp₂
  linarith

/-- (56.3) p₂ が既知の読みの狭義形: 0 < p₂ ⩽ 1 で u < 1 − c₂(1 − p₂) ならば
u < p₂ + c₁p₁(1 − p₂)。 -/
theorem narrow_56_3B_strict {c₁ c₂ p₁ p₂ u : ℝ} (hp₂ : 0 < p₂) (hp₂' : p₂ ≤ 1)
    (h : Five c₁ c₂ p₁ p₂ u) (hs : u < 1 - c₂ * (1 - p₂)) :
    u < p₂ + c₁ * p₁ * (1 - p₂) := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
  have e1 : (u - c₁ * p₁) * (1 - p₂) ≤ c₂ * p₂ * (1 - p₂) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e2 : p₂ * (c₂ * (1 - p₂)) < p₂ * (1 - u) := mul_lt_mul_of_pos_left (by linarith) hp₂
  linarith

/-- (56.3) p₂ が既知の読み: 0 < c₂、0 < p₂ < 1 なら 0 < u < 1 (a₂h が整合で e/a₂h が 0 でも 1 でも
ないので、e は確実でも不可能でもない)。 -/
theorem pos_lt_one_56_3B {c₁ c₂ p₁ p₂ u : ℝ} (hc₂ : 0 < c₂) (hp₂ : 0 < p₂) (hp₂' : p₂ < 1)
    (h : Five c₁ c₂ p₁ p₂ u) : 0 < u ∧ u < 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
  have k1 := mul_pos hc₂ hp₂
  have k2 := mul_pos hc₂ (sub_pos.2 hp₂')
  constructor <;> linarith

/-- **(56.3) 存在 (p₂ が既知の読み)**: 0 < p₂、0 ⩽ c₁p₁ で、c₁p₁ ⩽ u ⩽ 1 − c₁(1 − p₁)、
u ⩽ p₂ + c₁p₁(1 − p₂)、0 < u < 1 ならば、0 < c₂ で五つの不等式を満たすものがある
(c₂p₂ := max(u − c₁p₁, min(u, p₂(1 − u)/2)))。二つの上限が狭義なら `StrictTwo` も成り立つ。 -/
theorem exists_c2_56_3B {c₁ p₁ p₂ u : ℝ} (hA : 0 ≤ c₁ * p₁) (hp₂ : 0 < p₂)
    (h1 : c₁ * p₁ ≤ u) (h2 : u ≤ 1 - c₁ * (1 - p₁)) (h3 : u ≤ p₂ + c₁ * p₁ * (1 - p₂))
    (hu : 0 < u) (hu' : u < 1) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ Five c₁ c₂ p₁ p₂ u
      ∧ (u < 1 - c₁ * (1 - p₁) → u < p₂ + c₁ * p₁ * (1 - p₂) → StrictTwo c₁ c₂ p₁ p₂ u) := by
  have hT : 0 < p₂ * (1 - u) / 2 := div_pos (mul_pos hp₂ (by linarith)) two_pos
  have hm0 : 0 < min u (p₂ * (1 - u) / 2) := lt_min hu hT
  have hmT : min u (p₂ * (1 - u) / 2) ≤ p₂ * (1 - u) / 2 := min_le_right _ _
  have hmp := mul_nonneg hm0.le hp₂.le
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = max (u - c₁ * p₁) (min u (p₂ * (1 - u) / 2)) := ⟨_, rfl⟩
  have b_pos : 0 < b := by
    rw [hb]; exact lt_of_lt_of_le hm0 (le_max_right _ _)
  have b_ge : u - c₁ * p₁ ≤ b := by
    rw [hb]; exact le_max_left _ _
  have b_le : b ≤ u := by
    rw [hb]; exact max_le (by linarith) (min_le_left _ _)
  have b_T : b * (1 - p₂) ≤ p₂ * (1 - u) := by
    rcases le_total (min u (p₂ * (1 - u) / 2)) (u - c₁ * p₁) with hle | hle
    · rw [hb, max_eq_left hle]; linarith
    · rw [hb, max_eq_right hle]; linarith
  have b_T' : u < p₂ + c₁ * p₁ * (1 - p₂) → b * (1 - p₂) < p₂ * (1 - u) := by
    intro hs
    rcases le_total (min u (p₂ * (1 - u) / 2)) (u - c₁ * p₁) with hle | hle
    · rw [hb, max_eq_left hle]; linarith
    · rw [hb, max_eq_right hle]; linarith
  have hcb : b / p₂ * p₂ = b := div_mul_cancel₀ b hp₂.ne'
  have key : b / p₂ * (1 - p₂) * p₂ = b * (1 - p₂) := by
    rw [mul_right_comm, hcb]
  have k5 : b / p₂ * (1 - p₂) ≤ 1 - u := by
    refine le_of_mul_le_mul_right ?_ hp₂
    rw [key]; linarith
  refine ⟨b / p₂, div_pos b_pos hp₂, ⟨⟨h1, ?_⟩, ?_, h2, ?_⟩, ?_⟩
  · rw [hcb]; exact b_le
  · rw [hcb]; linarith
  · linarith
  · intro hs1 hs2
    refine ⟨hs1, ?_⟩
    have k5' : b / p₂ * (1 - p₂) < 1 - u := by
      refine lt_of_mul_lt_mul_right ?_ hp₂.le
      rw [key]; linarith [b_T' hs2]
    linarith

/-! ## § 3 (56.4): p₂ を消去する -/

/-- **(56.4) 印刷の限界**: 五つの不等式と 0 ⩽ c₂、p₂ ⩽ 1 から c₂ ⩽ 1、c₁p₁ ⩽ u ⩽ c₁p₁ + c₂、
u ⩽ 1 − c₁(1 − p₁)。 -/
theorem forward_56_4 {c₁ c₂ p₁ p₂ u : ℝ} (hc₂ : 0 ≤ c₂) (hp₂' : p₂ ≤ 1)
    (h : Five c₁ c₂ p₁ p₂ u) :
    c₂ ≤ 1 ∧ c₁ * p₁ ≤ u ∧ u ≤ c₁ * p₁ + c₂ ∧ u ≤ 1 - c₁ * (1 - p₁) := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
  have k : c₂ * p₂ ≤ c₂ := mul_le_of_le_one_right hc₂ hp₂'
  exact ⟨by linarith, h1, by linarith, h4⟩

/-- **(56.4) 存在**: 0 < c₂ ⩽ 1、0 ⩽ c₁p₁、0 ⩽ c₁(1 − p₁) で、c₁p₁ ⩽ u ⩽ c₁p₁ + c₂、
u ⩽ 1 − c₁(1 − p₁) ならば、p₂ ⩽ 1 で五つの不等式を満たすものがある (c₂p₂ := min(u, c₂))。
c₂ < 1 で u < 1 − c₁(1 − p₁) なら `StrictTwo` も成り立つ。 -/
theorem exists_p2_56_4 {c₁ c₂ p₁ u : ℝ} (hA : 0 ≤ c₁ * p₁) (hB : 0 ≤ c₁ * (1 - p₁))
    (hc₂ : 0 < c₂) (hc₂' : c₂ ≤ 1) (h1 : c₁ * p₁ ≤ u) (h2 : u ≤ c₁ * p₁ + c₂)
    (h3 : u ≤ 1 - c₁ * (1 - p₁)) :
    ∃ p₂ : ℝ, p₂ ≤ 1 ∧ Five c₁ c₂ p₁ p₂ u
      ∧ (c₂ < 1 → u < 1 - c₁ * (1 - p₁) → StrictTwo c₁ c₂ p₁ p₂ u) := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = min u c₂ := ⟨_, rfl⟩
  have b1 : b ≤ u := by rw [hb]; exact min_le_left _ _
  have b2 : b ≤ c₂ := by rw [hb]; exact min_le_right _ _
  have b3 : u - c₁ * p₁ ≤ b := by rw [hb]; exact le_min (by linarith) (by linarith)
  have b4 : c₂ + u - 1 ≤ b := by rw [hb]; exact le_min (by linarith) (by linarith)
  have hcb : c₂ * (b / c₂) = b := by field_simp
  have hcb' : c₂ * (1 - b / c₂) = c₂ - b := by rw [mul_sub, mul_one, hcb]
  refine ⟨b / c₂, div_le_one_of_le₀ b2 hc₂.le, ⟨⟨h1, ?_⟩, ?_, h3, ?_⟩, ?_⟩
  · rw [hcb]; exact b1
  · rw [hcb]; linarith
  · rw [hcb']; linarith
  · intro hs1 hs2
    refine ⟨hs2, ?_⟩
    have b4' : c₂ + u - 1 < b := by rw [hb]; exact lt_min (by linarith) (by linarith)
    rw [hcb']; linarith

/-! ## § 4 (56.5): 独立 a₁/a₂h = a₁/h。文字の上では λ + μ = c₁c₂ -/

/-- **(56.5) 独立のもとでの最も狭い限界**: 下限 c₁p₁、c₂p₂、c₁p₁ + c₂p₂ − c₁c₂ (三つ目が印刷の
限界の非狭義形)、上限 c₁p₁ + c₂p₂、c₂p₂ + c₁(1 − c₂)、c₁p₁ + c₂(1 − c₁)。 -/
def Lim5 (c₁ c₂ p₁ p₂ u : ℝ) : Prop :=
  (c₁ * p₁ ≤ u ∧ c₂ * p₂ ≤ u ∧ c₁ * p₁ + c₂ * p₂ - c₁ * c₂ ≤ u)
    ∧ (u ≤ c₁ * p₁ + c₂ * p₂ ∧ u ≤ c₂ * p₂ + c₁ * (1 - c₂) ∧ u ≤ c₁ * p₁ + c₂ * (1 - c₁))

/-- **(56.5) 文字から限界**: 0 以上の文字が (i.)–(v.) と (vii.) λ + μ = de を満たせば
((vi.) と υ は要らない)、c は六つの不等式を満たす。a + b − de ⩽ c は μ ⩾ 0、c ⩽ b + d(1 − e) は ρ ⩾ 0、
c ⩽ a + e(1 − d) は τ ⩾ 0 から。 -/
theorem lim5_of_letters {lam mu nu rho sig tau a b c d e : ℝ}
    (h1 : lam + nu = a) (h2 : lam + sig = b) (h3 : lam + nu + sig = c)
    (h4 : lam + mu + nu + rho = d) (h5 : lam + mu + sig + tau = e)
    (h7 : lam + mu = d * e)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (hrho : 0 ≤ rho) (hsig : 0 ≤ sig)
    (htau : 0 ≤ tau) :
    (a ≤ c ∧ b ≤ c ∧ a + b - d * e ≤ c)
      ∧ (c ≤ a + b ∧ c ≤ b + d * (1 - e) ∧ c ≤ a + e * (1 - d)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- **(56.5) 限界から文字**: 0 < c₁、0 < c₂ で `Lim5` が成り立てば、λ = c₁p₁ + c₂p₂ − u、
μ = c₁c₂ − c₁p₁ − c₂p₂ + u、ν = u − c₂p₂、ρ = c₁ − c₁c₂ + c₂p₂ − u、σ = u − c₁p₁、
τ = c₂ − c₁c₂ + c₁p₁ − u、υ = (1 − c₁)(1 − c₂) はどれも 0 以上で、c₁ ⩽ 1、c₂ ⩽ 1。 -/
theorem letters_of_lim5 {c₁ c₂ p₁ p₂ u : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Lim5 c₁ c₂ p₁ p₂ u) :
    0 ≤ c₁ * p₁ + c₂ * p₂ - u ∧ 0 ≤ c₁ * c₂ - c₁ * p₁ - c₂ * p₂ + u ∧ 0 ≤ u - c₂ * p₂
      ∧ 0 ≤ c₁ - c₁ * c₂ + c₂ * p₂ - u ∧ 0 ≤ u - c₁ * p₁ ∧ 0 ≤ c₂ - c₁ * c₂ + c₁ * p₁ - u
      ∧ 0 ≤ (1 - c₁) * (1 - c₂) ∧ c₁ ≤ 1 ∧ c₂ ≤ 1 := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
  have q1 : 0 ≤ c₂ * (1 - c₁) := by linarith
  have q2 : 0 ≤ c₁ * (1 - c₂) := by linarith
  have k1 : 0 ≤ 1 - c₁ := nonneg_of_mul_nonneg_right q1 hc₂
  have k2 : 0 ≤ 1 - c₂ := nonneg_of_mul_nonneg_right q2 hc₁
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    mul_nonneg k1 k2, by linarith, by linarith⟩

/-- **(56.5) 等号が起こる与件 (算術)**: 0 < c₁、0 < c₂ のとき、下端 u = c₁p₁ + c₂p₂ − c₁c₂ が
`Lim5` のなかにある ⇔ c₁ ⩽ p₂ ⩽ 1 かつ c₂ ⩽ p₁ ⩽ 1。 -/
theorem lim5_lower_iff {c₁ c₂ p₁ p₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Lim5 c₁ c₂ p₁ p₂ (c₁ * p₁ + c₂ * p₂ - c₁ * c₂)
      ↔ (c₁ ≤ p₂ ∧ p₂ ≤ 1 ∧ c₂ ≤ p₁ ∧ p₁ ≤ 1) := by
  unfold Lim5
  constructor
  · rintro ⟨⟨h1, h2, -⟩, -, h5, h6⟩
    have q1 : 0 ≤ c₂ * (p₂ - c₁) := by linarith
    have q2 : 0 ≤ c₁ * (p₁ - c₂) := by linarith
    have q3 : 0 ≤ c₁ * (1 - p₁) := by linarith
    have q4 : 0 ≤ c₂ * (1 - p₂) := by linarith
    have k1 := nonneg_of_mul_nonneg_right q1 hc₂
    have k2 := nonneg_of_mul_nonneg_right q2 hc₁
    have k3 := nonneg_of_mul_nonneg_right q3 hc₁
    have k4 := nonneg_of_mul_nonneg_right q4 hc₂
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨k1, k2, k3, k4⟩
    have q1 : 0 ≤ c₂ * (p₂ - c₁) := mul_nonneg hc₂.le (by linarith)
    have q2 : 0 ≤ c₁ * (p₁ - c₂) := mul_nonneg hc₁.le (by linarith)
    have q3 : 0 ≤ c₁ * (1 - p₁) := mul_nonneg hc₁.le (by linarith)
    have q4 : 0 ≤ c₂ * (1 - p₂) := mul_nonneg hc₂.le (by linarith)
    have q5 : 0 ≤ c₁ * c₂ := mul_nonneg hc₁.le hc₂.le
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-! ## § 5 数値例: c₁ = c₂ = 4/5、p₁ = p₂ = 9/10 -/

/-- (56.1): 18/25 ⩽ u ⩽ 23/25。 -/
theorem five_numeric (u : ℝ) : Five (4/5) (4/5) (9/10) (9/10) u ↔ (18/25 ≤ u ∧ u ≤ 23/25) := by
  unfold Five
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- (56.2): 印刷の限界 p₁ + p₂ = 9/5 (1 を超えるので何も制限しない)、最も狭い上限 M2 = 18/19。 -/
theorem M2_numeric : ((9/10 : ℝ) + 9/10 = 9/5) ∧ M2 (9/10) (9/10) = 18/19 := by
  unfold M2
  constructor <;> norm_num

/-- (56.3): 印刷の限界 18/25 ⩽ u ⩽ 23/25。p₂ = 9/10 が既知の読みで加わる上限
p₂ + c₁p₁(1 − p₂) = 243/250 は 23/25 より大きく、この数値では限界を狭めない。 -/
theorem narrow3B_numeric :
    ((4/5 : ℝ) * (9/10) = 18/25) ∧ ((1 : ℝ) - 4/5 + 4/5 * (9/10) = 23/25)
      ∧ ((9/10 : ℝ) + 4/5 * (9/10) * (1 - 9/10) = 243/250) ∧ ((23/25 : ℝ) < 243/250) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- (56.4): 印刷の上限 c₁p₁ + c₂ = 38/25 (1 を超える)、c₁p₁ + 1 − c₁ = 23/25。 -/
theorem lim4_numeric :
    ((4/5 : ℝ) * (9/10) + 4/5 = 38/25) ∧ ((4/5 : ℝ) * (9/10) + 1 - 4/5 = 23/25) := by
  constructor <;> norm_num

/-- (56.4) の連鎖「c₁p₁ + c₂ ⩽ c₁p₁ + 1 − c₁」を二つの式のあいだの不等式として文字どおりに
読むと、この数値では偽 (38/25 ⩽ 23/25 にならない; c₁ + c₂ ⩽ 1 でないから)。 -/
theorem chain_56_4_numeric : ¬ ((4/5 : ℝ) * (9/10) + 4/5 ≤ 4/5 * (9/10) + 1 - 4/5) := by
  norm_num

/-- (56.5): 独立のもとでの最も狭い限界は 4/5 ⩽ u ⩽ 22/25 (印刷の限界は下の 4/5 だけ)。 -/
theorem lim5_numeric (u : ℝ) : Lim5 (4/5) (4/5) (9/10) (9/10) u ↔ (4/5 ≤ u ∧ u ≤ 22/25) := by
  unfold Lim5
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

end TP15x17.Variants

/-! ## § 6 依存公理の検査の道具と、本ファイルの検査 -/

open Lean in
/-- 定数 n の依存公理が Lean 標準の 3 本 (propext, Classical.choice, Quot.sound) だけか。 -/
def TP15x17.Variants.onlyStd (n : Name) : CoreM Bool := do
  let axs ← collectAxioms n
  return axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound)

open Lean in
/-- 定数 n の依存公理が Lean 標準の 3 本と名前空間 ns の公理だけか。 -/
def TP15x17.Variants.onlyStdAnd (ns n : Name) : CoreM Bool := do
  let axs ← collectAxioms n
  return axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound
    || ns.isPrefixOf a)

open Lean in
/-- 定数 n の依存公理に ax が入っているか。 -/
def TP15x17.Variants.usesAxiom (ax n : Name) : CoreM Bool := do
  let axs ← collectAxioms n
  return axs.contains ax

open Lean Elab Command in
run_cmd liftCoreM do
  for n in [``TP15x17.Variants.five_symm, ``TP15x17.Variants.c_le_one_of_five,
      ``TP15x17.Variants.printed_56_2, ``TP15x17.Variants.narrow_56_2,
      ``TP15x17.Variants.narrow_56_2_strict, ``TP15x17.Variants.narrow_56_2_strict',
      ``TP15x17.Variants.prod_lt_one, ``TP15x17.Variants.le_M2_iff,
      ``TP15x17.Variants.lt_M2_iff, ``TP15x17.Variants.M2_le_sum, ``TP15x17.Variants.M2_lt_sum,
      ``TP15x17.Variants.M2_le_one, ``TP15x17.Variants.five_of_k,
      ``TP15x17.Variants.strictTwo_of_k, ``TP15x17.Variants.D_pos,
      ``TP15x17.Variants.exists_c_56_2, ``TP15x17.Variants.eq_56_2_letters,
      ``TP15x17.Variants.eq_56_2_exists_iff, ``TP15x17.Variants.exists_56_3A,
      ``TP15x17.Variants.narrow_56_3B, ``TP15x17.Variants.narrow_56_3B_strict,
      ``TP15x17.Variants.pos_lt_one_56_3B, ``TP15x17.Variants.exists_c2_56_3B,
      ``TP15x17.Variants.forward_56_4, ``TP15x17.Variants.exists_p2_56_4,
      ``TP15x17.Variants.lim5_of_letters, ``TP15x17.Variants.letters_of_lim5,
      ``TP15x17.Variants.lim5_lower_iff, ``TP15x17.Variants.five_numeric,
      ``TP15x17.Variants.M2_numeric, ``TP15x17.Variants.narrow3B_numeric,
      ``TP15x17.Variants.lim4_numeric, ``TP15x17.Variants.chain_56_4_numeric,
      ``TP15x17.Variants.lim5_numeric] do
    unless ← TP15x17.Variants.onlyStd n do
      throwError "{n} が Lean 標準以外の公理に依存している"

/-! # 監査クエリ (判定数には数えない) -/

#print axioms TP15x17.Variants.printed_56_2
#print axioms TP15x17.Variants.narrow_56_2
#print axioms TP15x17.Variants.narrow_56_2_strict
#print axioms TP15x17.Variants.narrow_56_2_strict'
#print axioms TP15x17.Variants.M2_le_sum
#print axioms TP15x17.Variants.M2_lt_sum
#print axioms TP15x17.Variants.M2_le_one
#print axioms TP15x17.Variants.exists_c_56_2
#print axioms TP15x17.Variants.eq_56_2_letters
#print axioms TP15x17.Variants.eq_56_2_exists_iff
#print axioms TP15x17.Variants.exists_56_3A
#print axioms TP15x17.Variants.narrow_56_3B
#print axioms TP15x17.Variants.narrow_56_3B_strict
#print axioms TP15x17.Variants.pos_lt_one_56_3B
#print axioms TP15x17.Variants.exists_c2_56_3B
#print axioms TP15x17.Variants.forward_56_4
#print axioms TP15x17.Variants.exists_p2_56_4
#print axioms TP15x17.Variants.lim5_of_letters
#print axioms TP15x17.Variants.letters_of_lim5
#print axioms TP15x17.Variants.lim5_lower_iff
#print axioms TP15x17.Variants.five_numeric
#print axioms TP15x17.Variants.M2_numeric
#print axioms TP15x17.Variants.narrow3B_numeric
#print axioms TP15x17.Variants.lim4_numeric
#print axioms TP15x17.Variants.chain_56_4_numeric
#print axioms TP15x17.Variants.lim5_numeric
