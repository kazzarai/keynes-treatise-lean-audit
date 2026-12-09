/-
# others/tp17x20/problemX_pure_induction.lean — 第17章 (58) (Boole の第 X 問題) は
# 第20章の純粋帰納の式の特別な場合である

**比較用。docs/全数台帳 に対応する行は無く、判定数 (check_all の [3]) にも数えない。**
『確率論』の印刷行そのものではなく、同じ本の二つの印刷行を結ぶ比較である。

## 二つの印刷行
  (58)–(58.3) (folio 192–193、第17章 §2 の最後の例題; folio 194 冒頭に続く):
    "This is Boole's problem X. (Laws of Thought, p. 358)."
    data: x_r/h = p, t/h = a, x_r/th = 1。求めるもの x_{n+1}/x_1 … x_n h = y_{n+1}。
    folio 193 (58.3): t/x_1 … x_n h = (x_1 … x_n/th · t/h)/(x_1 … x_n/h) = a/(y_1 y_2 … y_n)。
    folio 194: "So that t_n approaches the limit unity as n increases, so long as a is not zero."
  第20章 §3 (folio 235–236):
    p_n = p_0/(y_1 y_2 … y_n) = p_0/(x_1 x_2 … x_n/h) = … = p_0/(p_0 + x_1 x_2 … x_n/ḡh (1 − p_0))。
    §5 (folio 237): x_r/x_1 x_2 … x_{r−1}ḡh < 1 − ε (ε 有限) かつ p_0 > η (η 有限) ならば
    p_n は 1 に近づく。
  途中の式 t_n = a/(y_1 y_2 … y_n) と p_n = p_0/(y_1 y_2 … y_n) は文字まで同じである。

## Keynes の脚注 (folio 192、(58) の脚注 1)
  "This assumption, which is tacitly introduced by Boole, is not generally justifiable.
   I use it here, as my main purpose is to illustrate a method. The same problem, *without*
   this assumption, will be discussed in dealing with Pure Induction."
  「この前提」は本文の x_s/x_r … x_t t̄h = x_s/t̄h (恒久的原因が無いとき、試行は互いに影響しない)。
  本ファイルは、Keynes が脚注で予告した関係 (同じ問題を、この前提なしで、純粋帰納で扱う) を
  定理にしたものである。読み替えは g := t (恒久的原因)、p_0 := a、事例 x_r はそのまま。

## 担体 (KeynesI) と phase9c を import しない理由
  第20章の式は phase9c (第22章 §3 と第20章の式) で KeynesI 担体の上に証明されている。
  しかし phase9c の §0 は phase6c の修復前 (2026-07-08 版) の公理群の写しであり、
  def_VIII_i (双条件) と ax_iii_taut に Cons (folio 135 公理 (i) の但し書き) が無い。
  この組は False を導く (phase6c_inconsistency の th_6c_old_inconsistent と同じ経路;
  phase9c を import した試しで、ax_iii_taut・def_VIII_i・def_IX_i・def_X_left_i・def_X_right_i
  から False が出ることを確かめた)。その上に比較を積むと、本ファイルの定理は何でも言えてしまう。
  また phase9c と phase6c はどちらも KeynesI.IProp 等を公理として宣言するので同時に import できない。
  そこで本ファイルは修復版 phases/keynes_part_ii_phase6c (Cons 付き; 無矛盾性は
  phase6c_model の有限モデル) を import し、phase9c §1・§3 の補題と第20章の式を、
  前提 Cons h (公理 (i) の但し書き) を足した同じ形で証明し直す (下の表の「9c の写し」)。
  (58) の側は phase7h (Prop の枠、Keynes.Pr) を KeynesI の上で証明し直す。phase7h も import し、
  その定理と言明の形を並べる (§ 9 の #check)。Prop の枠の公理 (Keynes.*) が本ファイルの
  定理に入らないことは § 10 の run_cmd で検査する。

## 定理の一覧 (依頼の項目 1〜7 との対応)
| 項目 | 定理 | 言明 |
|---|---|---|
| 1 | tn_eq_pn_form | x_r/th = 1、0 < a (と Cons h) だけから t_n = a/(a + Y_n(1 − a))、Y_n = x_1…x_n/t̄h。証明は pn_eq に g := t を入れた一行 |
| 1 | tn_prod_y / pn_prod_y | 途中の式 t_n · y_1…y_n = a と p_n · y_1…y_n = p_0 (folio 193 と folio 235 の同じ式) |
| 1 | X_decomp | x_1…x_n/h = p_0 + Y_n(1 − p_0) (folio 236 の連鎖) |
| 2 | negind_of_tacit | Boole の前提 x_s/x_1…x_{s−1}t̄h = x_s/t̄h と x_s/h = p から y_s = q := (p − a)/(1 − a) |
| 2 | Y_eq_pow | (58) に固有の前提 (q 一定) の下で Y_n = q^n |
| 2 | tn_closed | t_n = a/(a + (1 − a) q^n) |
| 2 | tn_printed_corrected / tn_printed_corrected' | t_n = a/(a + (p − a)((p − a)/(1 − a))^{n−1}) (n ≥ 1、指数 n − 1) |
| 3 | tn_tendsto_ch20 / tn_eventually_ch20 | y_n ≤ 1 − ε (ε > 0、第20章 §5) だけで t_n → 1、任意の η > 0 に 1 − t_n < η となる n がある |
| 3 | ch20_cond_of_58 / tn_tendsto_58 | (58) の前提 (q 一定、p < 1) は第20章の条件の特別な場合 (ε := 1 − q) |
| 4 | proviso_same | (58) の "a is not zero" と第20章の「p_0 が有限」は同じ条件 (a ≠ 0 ↔ 0 < p_0) |
| 4 | tn_mul_X_of_a_zero / tn_zero_of_a_zero | a = 0 なら t_n · x_1…x_n/h = 0 (前提なし)、Y_n ≠ 0 なら t_n = 0 |
| 5 | pn_mono / pn_eq_succ_iff / tn_mono | p_{n+1} ≥ p_n、等号 ⇔ y_n = 1 または p_n = 1 (y_n ≤ 1 だけを使う) |
| 6 | F_pos / F_le_one / F_antitone / F_strictAnti / F_eq_one_iff | F(A, B) = A/(A + B) (A > 0、B ≥ 0) は 0 < F ≤ 1、B について (狭義) 単調減少、F = 1 ⇔ B = 0 |
| 6 | pn_eq_F / tn_eq_F / tn_eq_F_58 / tn_le_one_eq_iff | p_n = F(p_0, (1 − p_0)Y_n)、t_n = F(a, (1 − a)Y_n)、(58) では t_n = F(a, (1 − a)q^n) |
| 7 | num_* / tn_values_* | a = 1/10、p = 1/2 (q = 4/9) と a = 1/2、p = 3/4 (q = 1/2) の t_1, t_2, t_3 |

## phase7h (Prop の枠) と言明が同じ形の定理
| phase7h | 本ファイル (KeynesI) | 違い |
|---|---|---|
| Keynes.q_value | q_value_i | 前提 Cons h を足す |
| Keynes.th_17_58_closed | X_closed | 7h の hcert (∀ n k, x_{n+1}/(x_k…x_1 ∧ t ∧ h) = 1) を x_r/th = 1 に弱める; Cons h と a < 1 を足す |
| Keynes.th_17_58_3_src | tn_mul_X | hcert を x_r/th = 1 に弱める; Cons h と 0 < a を足す |
| Keynes.chain_neg | Y_eq_pow | 同じ (hnegind ↔ NegInd) |
| (印刷の n の形が n = 1 で偽: phase7i Erratum58.printed_58_3_false) | num_printed_58_3_differs_* | 引くだけ (同じ数値を再計算) |

## 第20章の式 (phase9c) と言明が同じ形の定理 (9c の写し、前提 Cons h を足す)
| phase9c | 本ファイル |
|---|---|
| KeynesI.pn_formula | pn_formula |
| KeynesI.pn_eq | pn_eq |
| KeynesI.Y_pow | Y_eq_pow (q 一定) |
| KeynesI.Y_le_pow | Y_le_pow |
| KeynesI.cor_22_11_chXX (th_22_11_limit の不等号形) | pn_tendsto_ch20 |
| KeynesI.th_22_12_instances | pn_mono |
th_22_11_limit は印刷 (folio 254) の等号形 (y_n = 1 − ε) なので、項目 3 には不等号形
(第20章 §5 の条件; 9c の cor_22_11_chXX) を使う。等号形は不等号形の特別な場合である。

## 依存公理 (§ 11 の #print axioms)
  すべての定理の依存公理は KeynesI の公理 (phase6c) と Lean の標準公理
  (propext, Classical.choice, Quot.sound) だけ。Boole.ax_* と Keynes.* (Prop の枠) は出ない
  (§ 10 の run_cmd が検査し、外れればコンパイルが落ちる)。KeynesI の公理のうち使うのは
  (担体の記号 IProp・PrI・iand・inot・ior・iiff・itrue・Cons を除いて) 多くとも
  def_IX_i・def_X_left_i・def_X_right_i・ax_range_lo_i・ax_range_hi_i・ax_iii_taut・cons_of_pos
  の 7 本。def_VIII_i はどの定理にも出ない (§ 10 で検査。phase9c は連言の交換と itrue の
  消去を代入原理 subst_taut で行うので def_VIII_i を通る)。
  F_* と num_* は実数の算術だけ (標準公理のみ)。tn_mul_X_of_a_zero は Def. X の両形だけ。
  項目 1 が (58) に固有の前提を使わないことの確かめ方:
    (a) tn_eq_pn_form の言明の前提は Cons h、x_r/th = 1、0 < a の三つだけで、t̄h の下の
        確率 (y_n) についての前提を含まない。
    (b) 証明は pn_eq t h x hc hx ha n の一行 (9c の pn_eq に g := t を入れたもの)。
    (c) § 10 の run_cmd が、tn_eq_pn_form の型と証明項から TP17x20 の定数をたどって
        BooleTacit・NegInd に届かないこと、pn_eq には届くことを検査する。
        対照として tn_closed・tn_printed_corrected は NegInd/BooleTacit に届く。

## 作らないもの
  第6章の重み V(a/h) との関係は定理にしない (第6章は順序の規則だけで、式が無い)。
  pn_mono の説明に、第6章の規則 V(a/hh_1) ≥ V(a/h) と向きだけが同じであることを一文書くに留める。
  報告者の既刊論文の関数は置かない。『一般理論』の本文は公理化しない。
  第20章 §5 の条件が (58) の前提 (q 一定) より真に弱いこと (q 一定でないが y_n ≤ 1 − ε を
  満たす KeynesI のモデル) は示していない。示したのは含意 (ch20_cond_of_58) だけである。

## 実行方法
  check_all は phase6c と phase7h を -R . -o で一時ディレクトリに olean にし、
  LEAN_PATH に足してから lake env lean で本ファイルを検査する。
  単体: bash tools/check_all.sh others/tp17x20/problemX_pure_induction.lean
-/

import Mathlib
import phases.keynes_part_ii_phase6c
import phases.keynes_part_ii_phase7h

namespace TP17x20

open KeynesI Filter

/-! ## § 1 第 II 部の公理から導く補題 (phase9c §1 の写し、前提 Cons h を足す) -/

/-- 連言の確率は右成分の確率を超えない (Def. X 左形と値域)。 -/
theorem pr_iand_le_right (p q h : IProp) : PrI (iand p q) h ≤ PrI q h := by
  rw [def_X_left_i]
  have h0 := ax_range_lo_i q h
  have h1 := ax_range_hi_i p (iand q h)
  have h2 := ax_range_lo_i p (iand q h)
  nlinarith

/-- b/h = 1 ならば ab/h = a/h。 -/
theorem pr_iand_certain (a b h : IProp) (hc : Cons h) (hb : PrI b h = 1) :
    PrI (iand a b) h = PrI a h := by
  have hIX := def_IX_i a b h
  have hcomp := th_13_1_i b h hc
  have hle := pr_iand_le_right a (inot b) h
  have hlo := ax_range_lo_i (iand a (inot b)) h
  linarith

/-- 結論側の確実な命題 itrue は落とせる (phase9c は代入原理 subst_taut で示すが、ここでは
pr_iand_certain で示し、def_VIII_i を通さない)。 -/
theorem pr_iand_itrue (a h : IProp) (hc : Cons h) : PrI (iand a itrue) h = PrI a h :=
  pr_iand_certain a itrue h hc (itrue_certain h hc)

/-- 前提側の itrue も落とせる: a/(itrue h) = a/h。 -/
theorem pr_premiss_itrue (a h : IProp) (hc : Cons h) : PrI a (iand itrue h) = PrI a h := by
  have hX := def_X_left_i a itrue h
  rw [itrue_certain h hc, mul_one, pr_iand_itrue a h hc] at hX
  exact hX.symm

/-- 確実な二命題の連言は確実。 -/
theorem certain_iand (a b h : IProp) (hc : Cons h) (ha : PrI a h = 1) (hb : PrI b h = 1) :
    PrI (iand a b) h = 1 := by
  rw [pr_iand_certain a b h hc hb]; exact ha

/-- ḡ/h = 1 − g/h。 -/
theorem pr_inot (g h : IProp) (hc : Cons h) : PrI (inot g) h = 1 - PrI g h := by
  have := th_13_1_i g h hc; linarith

/-- 0 < g/h かつ h 整合ならば gh は整合 (cons_of_pos)。 -/
theorem cons_g (g h : IProp) (hc : Cons h) (hp0 : 0 < PrI g h) : Cons (iand g h) :=
  cons_of_pos g h hp0.ne' hc

/-- g/h < 1 かつ h 整合ならば ḡh は整合。 -/
theorem cons_ng (g h : IProp) (hc : Cons h) (hp1 : PrI g h < 1) : Cons (iand (inot g) h) :=
  cons_of_pos (inot g) h (by rw [pr_inot g h hc]; linarith) hc

/-! ## § 2 記号 (phase9c §3 と同じ定義) -/

/-- 事例の連言 x_1 x_2 … x_n (n = 0 では itrue)。 -/
noncomputable def conjInst (x : ℕ → IProp) : ℕ → IProp
  | 0 => itrue
  | n + 1 => iand (conjInst x n) (x (n + 1))

/-- p_n = g/hx_1…x_n (第20章の記法)。g := t とおくと (58.3) の t_n = t/x_1…x_n h。 -/
noncomputable def p_ (g h : IProp) (x : ℕ → IProp) (n : ℕ) : ℝ :=
  PrI g (iand (conjInst x n) h)

/-- Y_n = x_1 x_2 … x_n/ḡh。 -/
noncomputable def Y_ (g h : IProp) (x : ℕ → IProp) (n : ℕ) : ℝ :=
  PrI (conjInst x n) (iand (inot g) h)

/-- y_ g h x n = x_{n+1}/x_1…x_n ḡh (第20章 §5、第22章 folio 254 の条件の左辺)。
g := t では (58) の x_s/x_r…x_t t̄h。 -/
noncomputable def y_ (g h : IProp) (x : ℕ → IProp) (n : ℕ) : ℝ :=
  PrI (x (n + 1)) (iand (conjInst x n) (iand (inot g) h))

/-- x_1 x_2 … x_n/h (g によらない)。 -/
noncomputable def X_ (h : IProp) (x : ℕ → IProp) (n : ℕ) : ℝ :=
  PrI (conjInst x n) h

/-- yh h x n = x_{n+1}/x_1…x_n h — (58) と第20章 §3 の y_{n+1} (g によらない)。 -/
noncomputable def yh (h : IProp) (x : ℕ → IProp) (n : ℕ) : ℝ :=
  PrI (x (n + 1)) (iand (conjInst x n) h)

theorem p_zero (g h : IProp) (x : ℕ → IProp) (hc : Cons h) : p_ g h x 0 = PrI g h :=
  pr_premiss_itrue g h hc

theorem Y_zero (g h : IProp) (x : ℕ → IProp) (hcn : Cons (iand (inot g) h)) : Y_ g h x 0 = 1 :=
  itrue_certain _ hcn

theorem Y_succ (g h : IProp) (x : ℕ → IProp) (n : ℕ) :
    Y_ g h x (n + 1) = y_ g h x n * Y_ g h x n :=
  def_X_right_i _ _ _

theorem X_zero (h : IProp) (x : ℕ → IProp) (hc : Cons h) : X_ h x 0 = 1 :=
  itrue_certain _ hc

theorem X_succ (h : IProp) (x : ℕ → IProp) (n : ℕ) :
    X_ h x (n + 1) = yh h x n * X_ h x n :=
  def_X_right_i _ _ _

/-- x_1…x_n/h = y_1 y_2 … y_n (folio 236 "= y_n y_{n−1} … y_1")。 -/
theorem X_prod (h : IProp) (x : ℕ → IProp) (hc : Cons h) :
    ∀ n, X_ h x n = ∏ i ∈ Finset.range n, yh h x i
  | 0 => by rw [X_zero h x hc]; simp
  | n + 1 => by rw [X_succ, X_prod h x hc n, Finset.prod_range_succ, mul_comm]

/-- x_r/gh = 1 ならば x_1…x_n/gh = 1。 -/
theorem conjInst_certain (g h : IProp) (x : ℕ → IProp) (hcg : Cons (iand g h))
    (hx : ∀ r, PrI (x r) (iand g h) = 1) : ∀ n, PrI (conjInst x n) (iand g h) = 1
  | 0 => itrue_certain _ hcg
  | n + 1 => certain_iand _ _ _ hcg (conjInst_certain g h x hcg hx n) (hx (n + 1))

/-! ## § 3 第20章の式 (folio 235–236; phase9c pn_formula・pn_eq の写し) -/

/-- 逆確率の積の形 (前提なし): p_n · x_1…x_n/h = x_1…x_n/gh · g/h。 -/
theorem p_mul_X (g h : IProp) (x : ℕ → IProp) (n : ℕ) :
    p_ g h x n * X_ h x n = PrI (conjInst x n) (iand g h) * PrI g h := by
  have h1 := def_X_right_i (conjInst x n) g h
  have h2 := def_X_left_i (conjInst x n) g h
  unfold p_ X_
  linarith

/-- 途中の式 (第20章 §3、folio 235): p_n · y_1 y_2 … y_n = p_0。 -/
theorem pn_prod_y (g h : IProp) (x : ℕ → IProp) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand g h) = 1) (hp0 : 0 < PrI g h) (n : ℕ) :
    p_ g h x n * ∏ i ∈ Finset.range n, yh h x i = PrI g h := by
  rw [← X_prod h x hc n, p_mul_X, conjInst_certain g h x (cons_g g h hc hp0) hx n, one_mul]

/-- folio 236 の連鎖: x_1…x_n/h = x_1…x_n g/h + x_1…x_n ḡ/h = p_0 + x_1…x_n/ḡh (1 − p_0)。 -/
theorem X_decomp (g h : IProp) (x : ℕ → IProp) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand g h) = 1) (hp0 : 0 < PrI g h) (n : ℕ) :
    X_ h x n = PrI g h + Y_ g h x n * (1 - PrI g h) := by
  have h1 := def_X_left_i (conjInst x n) g h
  rw [conjInst_certain g h x (cons_g g h hc hp0) hx n, one_mul] at h1
  have h3 := def_IX_i (conjInst x n) g h
  have h5 := def_X_left_i (conjInst x n) (inot g) h
  rw [pr_inot g h hc] at h5
  unfold X_ Y_
  linarith

/-- 第20章 (phase9c pn_formula): p_n (p_0 + x_1…x_n/ḡh (1 − p_0)) = p_0。 -/
theorem pn_formula (g h : IProp) (x : ℕ → IProp) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand g h) = 1) (hp0 : 0 < PrI g h) (n : ℕ) :
    p_ g h x n * (PrI g h + Y_ g h x n * (1 - PrI g h)) = PrI g h := by
  rw [← X_decomp g h x hc hx hp0 n, p_mul_X, conjInst_certain g h x (cons_g g h hc hp0) hx n,
    one_mul]

theorem pn_den_pos (g h : IProp) (x : ℕ → IProp) (hp0 : 0 < PrI g h) (n : ℕ) :
    0 < PrI g h + Y_ g h x n * (1 - PrI g h) := by
  have hY := ax_range_lo_i (conjInst x n) (iand (inot g) h)
  have hp1 := ax_range_hi_i g h
  have : 0 ≤ Y_ g h x n * (1 - PrI g h) := mul_nonneg hY (by linarith)
  linarith

/-- **第20章 §3 の式 (phase9c pn_eq)**: p_n = p_0/(p_0 + x_1…x_n/ḡh (1 − p_0))。 -/
theorem pn_eq (g h : IProp) (x : ℕ → IProp) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand g h) = 1) (hp0 : 0 < PrI g h) (n : ℕ) :
    p_ g h x n = PrI g h / (PrI g h + Y_ g h x n * (1 - PrI g h)) := by
  rw [eq_div_iff (pn_den_pos g h x hp0 n).ne']
  exact pn_formula g h x hc hx hp0 n

/-! ## § 4 項目 1: (58.3) の式は第20章の式に g := t を入れたもの -/

/-- **項目 1 (tn_eq_pn_form)**: x_r/th = 1 と 0 < a (= t/h) と Cons h だけから
t_n = t/x_1…x_n h = a/(a + Y_n (1 − a))、Y_n = x_1…x_n/t̄h。
(58) に固有の前提 (x_s/x_r…x_t t̄h = x_s/t̄h) も x_r/h = p も使わない。
証明は第20章の pn_eq に g := t を入れた一行。 -/
theorem tn_eq_pn_form (t h : IProp) (x : ℕ → IProp) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand t h) = 1) (ha : 0 < PrI t h) (n : ℕ) :
    PrI t (iand (conjInst x n) h) = PrI t h / (PrI t h + Y_ t h x n * (1 - PrI t h)) :=
  pn_eq t h x hc hx ha n

/-- **項目 1 (途中の式、folio 193)**: t_n · y_1 y_2 … y_n = a (t_n = a/(y_1 y_2 … y_n) の分母を
払った形)。第20章の pn_prod_y に g := t を入れたもの。 -/
theorem tn_prod_y (t h : IProp) (x : ℕ → IProp) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand t h) = 1) (ha : 0 < PrI t h) (n : ℕ) :
    PrI t (iand (conjInst x n) h) * ∏ i ∈ Finset.range n, yh h x i = PrI t h :=
  pn_prod_y t h x hc hx ha n

/-- (phase7h th_17_58_3_src と同じ形) t_n · x_1…x_n/h = a。 -/
theorem tn_mul_X (t h : IProp) (x : ℕ → IProp) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand t h) = 1) (ha : 0 < PrI t h) (n : ℕ) :
    p_ t h x n * X_ h x n = PrI t h := by
  rw [p_mul_X, conjInst_certain t h x (cons_g t h hc ha) hx n, one_mul]

/-! ## § 5 項目 2: (58) に固有の前提は一つだけ -/

/-- **(58) に固有の前提 (印刷の形; folio 192、脚注 1 の "this assumption")**:
恒久的原因が無いとき、試行は互いに影響しない — x_s/x_1…x_{s−1} t̄h = x_s/t̄h。 -/
def BooleTacit (t h : IProp) (x : ℕ → IProp) : Prop :=
  ∀ n, y_ t h x n = PrI (x (n + 1)) (iand (inot t) h)

/-- **(58) に固有の前提 (phase7h の hnegind の形)**: x_s/x_1…x_{s−1} t̄h = q (一定)。 -/
def NegInd (t h : IProp) (x : ℕ → IProp) (q : ℝ) : Prop :=
  ∀ n, y_ t h x n = q

/-- (phase7h q_value と同じ形) x_r/h = p、x_r/th = 1、t/h = a から x_r/t̄h · (1 − a) = p − a。 -/
theorem q_value_i (xr t h : IProp) (p : ℝ) (hc : Cons h)
    (hxh : PrI xr h = p) (hxt : PrI xr (iand t h) = 1) :
    PrI xr (iand (inot t) h) * (1 - PrI t h) = p - PrI t h := by
  have hsplit := def_IX_i xr t h
  have h1 := def_X_left_i xr t h
  have h2 := def_X_left_i xr (inot t) h
  rw [hxt, one_mul] at h1
  rw [pr_inot t h hc] at h2
  linarith

/-- Boole の前提 (印刷の形) と x_s/h = p から、phase7h の形 (q 一定) が出る:
y_s = q := (p − a)/(1 − a) (folio 192 "x_s/t̄h = (p − a)/(1 − a)")。 -/
theorem negind_of_tacit (t h : IProp) (x : ℕ → IProp) (p : ℝ) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand t h) = 1) (hp : ∀ r, PrI (x r) h = p) (ha1 : PrI t h < 1)
    (htac : BooleTacit t h x) :
    NegInd t h x ((p - PrI t h) / (1 - PrI t h)) := by
  intro n
  rw [htac n, eq_div_iff (by linarith)]
  exact q_value_i (x (n + 1)) t h p hc (hp (n + 1)) (hx (n + 1))

/-- (phase7h chain_neg と同じ形) q 一定の下で Y_n = x_1…x_n/t̄h = q^n
(phase9c Y_pow の q := 1 − ε の形)。 -/
theorem Y_eq_pow (t h : IProp) (x : ℕ → IProp) (q : ℝ) (hcn : Cons (iand (inot t) h))
    (hneg : NegInd t h x q) : ∀ n, Y_ t h x n = q ^ n
  | 0 => by rw [Y_zero t h x hcn]; simp
  | n + 1 => by rw [Y_succ, hneg n, Y_eq_pow t h x q hcn hneg n, pow_succ]; ring

/-- (phase7h th_17_58_closed と同じ形) x_1…x_n/h = a + (1 − a) q^n。 -/
theorem X_closed (t h : IProp) (x : ℕ → IProp) (q : ℝ) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand t h) = 1) (ha : 0 < PrI t h) (ha1 : PrI t h < 1)
    (hneg : NegInd t h x q) (n : ℕ) :
    X_ h x n = PrI t h + (1 - PrI t h) * q ^ n := by
  rw [X_decomp t h x hc hx ha n, Y_eq_pow t h x q (cons_ng t h hc ha1) hneg n]; ring

/-- **項目 2 (tn_closed)**: (58) に固有の前提 (q 一定) を足すと t_n = a/(a + (1 − a) q^n)。 -/
theorem tn_closed (t h : IProp) (x : ℕ → IProp) (q : ℝ) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand t h) = 1) (ha : 0 < PrI t h) (ha1 : PrI t h < 1)
    (hneg : NegInd t h x q) (n : ℕ) :
    p_ t h x n = PrI t h / (PrI t h + (1 - PrI t h) * q ^ n) := by
  rw [show p_ t h x n = _ from tn_eq_pn_form t h x hc hx ha n,
    Y_eq_pow t h x q (cons_ng t h hc ha1) hneg n, mul_comm]

/-- **項目 2 (印刷の形、指数 n − 1)**: Boole の前提 (印刷の形) と x_r/h = p から、n + 1 回の
観察の後 t_{n+1} = a/(a + (p − a)((p − a)/(1 − a))^n)。照合表 (58.3) の誤植判定
(印刷の指数 n は n − 1 が正しい) の形。印刷の n の形が n = 1 で偽であることは
phase7i Erratum58.printed_58_3_false (ここでは引くだけ)。 -/
theorem tn_printed_corrected (t h : IProp) (x : ℕ → IProp) (p : ℝ) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand t h) = 1) (hp : ∀ r, PrI (x r) h = p)
    (ha : 0 < PrI t h) (ha1 : PrI t h < 1) (htac : BooleTacit t h x) (n : ℕ) :
    p_ t h x (n + 1)
      = PrI t h / (PrI t h + (p - PrI t h) * ((p - PrI t h) / (1 - PrI t h)) ^ n) := by
  rw [tn_closed t h x _ hc hx ha ha1 (negind_of_tacit t h x p hc hx hp ha1 htac) (n + 1)]
  have hne : (1 - PrI t h) ≠ 0 := by linarith
  congr 2
  rw [pow_succ]
  field_simp

/-- 同じ式を n ≥ 1、指数 n − 1 で。 -/
theorem tn_printed_corrected' (t h : IProp) (x : ℕ → IProp) (p : ℝ) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand t h) = 1) (hp : ∀ r, PrI (x r) h = p)
    (ha : 0 < PrI t h) (ha1 : PrI t h < 1) (htac : BooleTacit t h x) (n : ℕ) (hn : 1 ≤ n) :
    p_ t h x n
      = PrI t h / (PrI t h + (p - PrI t h) * ((p - PrI t h) / (1 - PrI t h)) ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using tn_printed_corrected t h x p hc hx hp ha ha1 htac m

/-! ## § 6 項目 3: 第20章のほうが弱い前提で済む (folio 237 §5) -/

/-- 実数の補題 (phase9c lower_bound_tendsto の写し)。 -/
theorem lower_bound_tendsto (p0 ε : ℝ) (hp0 : 0 < p0) (hε0 : 0 ≤ 1 - ε) (hε1 : 1 - ε < 1) :
    Tendsto (fun n : ℕ => p0 / (p0 + (1 - ε) ^ n * (1 - p0))) atTop (nhds 1) := by
  have h1 : Tendsto (fun n : ℕ => (1 - ε) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hε0 hε1
  have h2 : Tendsto (fun n : ℕ => p0 + (1 - ε) ^ n * (1 - p0)) atTop
      (nhds (p0 + 0 * (1 - p0))) :=
    tendsto_const_nhds.add (h1.mul_const _)
  have h3 : Tendsto (fun n : ℕ => p0 / (p0 + (1 - ε) ^ n * (1 - p0))) atTop
      (nhds (p0 / (p0 + 0 * (1 - p0)))) :=
    tendsto_const_nhds.div h2 (by simp [hp0.ne'])
  simpa [hp0.ne'] using h3

/-- (phase9c Y_le_pow の写し) y_n ≤ 1 − ε ならば Y_n ≤ (1 − ε)^n。 -/
theorem Y_le_pow (g h : IProp) (x : ℕ → IProp) (ε : ℝ) (hcn : Cons (iand (inot g) h))
    (hy : ∀ n, y_ g h x n ≤ 1 - ε) (hε : 0 ≤ 1 - ε) : ∀ n, Y_ g h x n ≤ (1 - ε) ^ n
  | 0 => by rw [Y_zero g h x hcn]; simp
  | n + 1 => by
      rw [Y_succ, pow_succ]
      have hY0 : 0 ≤ Y_ g h x n := ax_range_lo_i _ _
      have ih := Y_le_pow g h x ε hcn hy hε n
      calc y_ g h x n * Y_ g h x n ≤ (1 - ε) * (1 - ε) ^ n := mul_le_mul (hy n) ih hY0 hε
        _ = (1 - ε) ^ n * (1 - ε) := by ring

/-- **第20章 §5 (folio 237; phase9c cor_22_11_chXX の写し)**: x_r/gh = 1、0 < p_0、
x_r/x_1…x_{r−1}ḡh ≤ 1 − ε (ε > 0) ならば p_n → 1。p_0 = 1 の場合も含む。 -/
theorem pn_tendsto_ch20 (g h : IProp) (x : ℕ → IProp) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand g h) = 1) (hp0 : 0 < PrI g h) (ε : ℝ) (hε : 0 < ε)
    (hy : ∀ n, y_ g h x n ≤ 1 - ε) :
    Tendsto (p_ g h x) atTop (nhds 1) := by
  have hp1 := ax_range_hi_i g h
  rcases eq_or_lt_of_le hp1 with heq | hlt
  · -- p_0 = 1: p_n = 1 (すべての n)
    refine tendsto_const_nhds.congr ?_
    intro n
    rw [pn_eq g h x hc hx hp0 n, heq]; simp
  have hcn := cons_ng g h hc hlt
  have hε0 : 0 ≤ 1 - ε := le_trans (ax_range_lo_i _ _) (hy 0)
  have hε1 : 1 - ε < 1 := by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (lower_bound_tendsto (PrI g h) ε hp0 hε0 hε1) tendsto_const_nhds ?_ ?_
  · intro n
    show PrI g h / (PrI g h + (1 - ε) ^ n * (1 - PrI g h)) ≤ p_ g h x n
    rw [pn_eq g h x hc hx hp0 n]
    have hY := Y_le_pow g h x ε hcn hy hε0 n
    have hd1 := pn_den_pos g h x hp0 n
    have hd2 : 0 < PrI g h + (1 - ε) ^ n * (1 - PrI g h) := by
      have : 0 ≤ (1 - ε) ^ n * (1 - PrI g h) := mul_nonneg (pow_nonneg hε0 n) (by linarith)
      linarith
    rw [div_le_div_iff₀ hd2 hd1]
    have : Y_ g h x n * (1 - PrI g h) ≤ (1 - ε) ^ n * (1 - PrI g h) :=
      mul_le_mul_of_nonneg_right hY (by linarith)
    nlinarith
  · intro n
    exact ax_range_hi_i _ _

/-- **項目 3 (tn_tendsto_ch20)**: (58) の q 一定を第20章 §5 の y_n ≤ 1 − ε に弱めても
t_n → 1 (pn_tendsto_ch20 に g := t)。 -/
theorem tn_tendsto_ch20 (t h : IProp) (x : ℕ → IProp) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand t h) = 1) (ha : 0 < PrI t h) (ε : ℝ) (hε : 0 < ε)
    (hy : ∀ n, y_ t h x n ≤ 1 - ε) :
    Tendsto (p_ t h x) atTop (nhds 1) :=
  pn_tendsto_ch20 t h x hc hx ha ε hε hy

/-- **項目 3 (tn_eventually_ch20)**: 同じ前提で、任意の η > 0 に対し、ある N 以降のすべての n で
1 − t_n < η (folio 193 "for any value of η however small a value of n can be found")。 -/
theorem tn_eventually_ch20 (t h : IProp) (x : ℕ → IProp) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand t h) = 1) (ha : 0 < PrI t h) (ε : ℝ) (hε : 0 < ε)
    (hy : ∀ n, y_ t h x n ≤ 1 - ε) (η : ℝ) (hη : 0 < η) :
    ∃ N, ∀ n, N ≤ n → 1 - p_ t h x n < η := by
  have hT := tn_tendsto_ch20 t h x hc hx ha ε hε hy
  have hev : ∀ᶠ n in atTop, 1 - η < p_ t h x n :=
    (tendsto_order.1 hT).1 (1 - η) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact ⟨N, fun n hn => by have := hN n hn; linarith⟩

/-- **項目 3 (ch20_cond_of_58)**: (58) の前提 (q 一定) で q < 1 ならば、第20章 §5 の条件が
ε := 1 − q で成り立つ。 -/
theorem ch20_cond_of_58 (t h : IProp) (x : ℕ → IProp) (q : ℝ) (hneg : NegInd t h x q)
    (hq1 : q < 1) : 0 < 1 - q ∧ ∀ n, y_ t h x n ≤ 1 - (1 - q) :=
  ⟨by linarith, fun n => by rw [hneg n]; linarith⟩

/-- **項目 3 (tn_tendsto_58)**: (58) の data (x_r/h = p < 1、0 < a < 1、Boole の前提) の下の
"t_n approaches the limit unity" (folio 194) は第20章の定理 (tn_tendsto_ch20) の特別な場合。 -/
theorem tn_tendsto_58 (t h : IProp) (x : ℕ → IProp) (p : ℝ) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand t h) = 1) (hp : ∀ r, PrI (x r) h = p) (hp1 : p < 1)
    (ha : 0 < PrI t h) (ha1 : PrI t h < 1) (htac : BooleTacit t h x) :
    Tendsto (p_ t h x) atTop (nhds 1) := by
  have hneg := negind_of_tacit t h x p hc hx hp ha1 htac
  have hq1 : (p - PrI t h) / (1 - PrI t h) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  obtain ⟨hε, hy⟩ := ch20_cond_of_58 t h x _ hneg hq1
  exact tn_tendsto_ch20 t h x hc hx ha _ hε hy

/-! ## § 7 項目 4: 「a が 0 でないかぎり」 -/

/-- **項目 4 (proviso_same)**: (58) の "so long as a is not zero" (folio 194) と第20章の
「p_0 が有限」(0 < p_0、folio 237 p_0 > η) は、g := t、p_0 := a の読み替えで同じ条件。 -/
theorem proviso_same (t h : IProp) (x : ℕ → IProp) (hc : Cons h) :
    PrI t h ≠ 0 ↔ 0 < p_ t h x 0 := by
  rw [p_zero t h x hc]
  exact ⟨fun hne => lt_of_le_of_ne (ax_range_lo_i t h) (Ne.symm hne), fun hpos => hpos.ne'⟩

/-- **項目 4 (tn_mul_X_of_a_zero)**: a = 0 なら、すべての n で t_n · x_1…x_n/h = 0
(分母を払った形)。他の前提 (x_r/th = 1、Cons h) を要しない。 -/
theorem tn_mul_X_of_a_zero (t h : IProp) (x : ℕ → IProp) (ha0 : PrI t h = 0) (n : ℕ) :
    p_ t h x n * X_ h x n = 0 := by
  rw [p_mul_X, ha0, mul_zero]

/-- a = 0 かつ x_1…x_n/t̄h ≠ 0 なら t_n = 0 (t_n は 1 に近づかない)。 -/
theorem tn_zero_of_a_zero (t h : IProp) (x : ℕ → IProp) (hc : Cons h) (ha0 : PrI t h = 0)
    (n : ℕ) (hY : Y_ t h x n ≠ 0) : p_ t h x n = 0 := by
  have hX : X_ h x n = Y_ t h x n := by
    have h1 := def_X_left_i (conjInst x n) t h
    rw [ha0, mul_zero] at h1
    have h3 := def_IX_i (conjInst x n) t h
    have h5 := def_X_left_i (conjInst x n) (inot t) h
    rw [pr_inot t h hc, ha0, sub_zero, mul_one] at h5
    unfold X_ Y_
    linarith
  have := tn_mul_X_of_a_zero t h x ha0 n
  rw [hX] at this
  rcases mul_eq_zero.1 this with h0 | h0
  · exact h0
  · exact absurd h0 hY

/-! ## § 8 項目 5・6: 事例が増えると下がらない、共通の形 F(A, B) = A/(A + B) -/

/-- **項目 5 (pn_mono)**: x_r/gh = 1 と 0 < p_0 だけから p_n ≤ p_{n+1}
(使う y についての事実は値域公理の y_n ≤ 1 だけ。q 一定も ε も要らない)。
証拠が増えると下がらない、という点だけが第6章の重みの規則 V(a/hh_1) ≥ V(a/h) と同じ向きである。
ただしこの定理は g から従う事例 (x_r/gh = 1) に限る。 -/
theorem pn_mono (g h : IProp) (x : ℕ → IProp) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand g h) = 1) (hp0 : 0 < PrI g h) (n : ℕ) :
    p_ g h x n ≤ p_ g h x (n + 1) := by
  rw [pn_eq g h x hc hx hp0 n, pn_eq g h x hc hx hp0 (n + 1)]
  have hY0 : 0 ≤ Y_ g h x n := ax_range_lo_i _ _
  have hy1 : y_ g h x n ≤ 1 := ax_range_hi_i _ _
  have hYle : Y_ g h x (n + 1) ≤ Y_ g h x n := by
    rw [Y_succ]; nlinarith
  have hp1 := ax_range_hi_i g h
  have hd1 := pn_den_pos g h x hp0 n
  have hd2 := pn_den_pos g h x hp0 (n + 1)
  rw [div_le_div_iff₀ hd1 hd2]
  have : Y_ g h x (n + 1) * (1 - PrI g h) ≤ Y_ g h x n * (1 - PrI g h) :=
    mul_le_mul_of_nonneg_right hYle (by linarith)
  nlinarith

/-- **項目 5 (pn_eq_succ_iff)**: 等号 p_{n+1} = p_n は y_n = 1 または p_n = 1 のときに限る
(第20章 §3 "p_n > p_{n−1} so long as y_n ≠ 1"、folio 236)。 -/
theorem pn_eq_succ_iff (g h : IProp) (x : ℕ → IProp) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand g h) = 1) (hp0 : 0 < PrI g h) (n : ℕ) :
    p_ g h x (n + 1) = p_ g h x n ↔ y_ g h x n = 1 ∨ p_ g h x n = 1 := by
  have hd1 := pn_den_pos g h x hp0 n
  have hd2 := pn_den_pos g h x hp0 (n + 1)
  rw [pn_eq g h x hc hx hp0 n, pn_eq g h x hc hx hp0 (n + 1)] at *
  rw [Y_succ] at hd2 ⊢
  set A := PrI g h
  set Y := Y_ g h x n
  set y := y_ g h x n
  rw [div_eq_div_iff hd2.ne' hd1.ne', div_eq_one_iff_eq hd1.ne']
  constructor
  · intro H
    have hk : A * ((1 - y) * (Y * (1 - A))) = 0 := by linarith
    rcases mul_eq_zero.1 hk with h0 | h0
    · exact absurd h0 hp0.ne'
    rcases mul_eq_zero.1 h0 with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (H | H)
    · rw [H]; ring
    · have h1 : Y * (1 - A) = 0 := by linarith
      have : y * Y * (1 - A) = 0 := by rw [mul_assoc, h1, mul_zero]
      rw [this, h1]

/-- **項目 5 (tn_mono)**: g := t で t_n ≤ t_{n+1}。 -/
theorem tn_mono (t h : IProp) (x : ℕ → IProp) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand t h) = 1) (ha : 0 < PrI t h) (n : ℕ) :
    p_ t h x n ≤ p_ t h x (n + 1) :=
  pn_mono t h x hc hx ha n

/-- 共通の形 F(A, B) := A/(A + B)。 -/
noncomputable def F (A B : ℝ) : ℝ := A / (A + B)

/-- **項目 6**: 0 < F。 -/
theorem F_pos (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) : 0 < F A B :=
  div_pos hA (by linarith)

/-- **項目 6**: F ≤ 1。 -/
theorem F_le_one (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) : F A B ≤ 1 := by
  unfold F; rw [div_le_one (by linarith)]; linarith

/-- **項目 6**: F は B について単調減少 (B ≤ B′ ⇒ F(A, B′) ≤ F(A, B))。 -/
theorem F_antitone (A B B' : ℝ) (hA : 0 < A) (hB : 0 ≤ B) (hBB : B ≤ B') :
    F A B' ≤ F A B := by
  unfold F
  exact div_le_div_of_nonneg_left hA.le (by linarith) (by linarith)

/-- **項目 6**: F は B について狭義単調減少。 -/
theorem F_strictAnti (A B B' : ℝ) (hA : 0 < A) (hB : 0 ≤ B) (hBB : B < B') :
    F A B' < F A B := by
  unfold F
  exact div_lt_div_of_pos_left hA (by linarith) (by linarith)

/-- **項目 6**: F = 1 ⇔ B = 0。 -/
theorem F_eq_one_iff (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) : F A B = 1 ↔ B = 0 := by
  unfold F
  rw [div_eq_one_iff_eq (by linarith)]
  constructor <;> intro H <;> linarith

/-- **項目 6**: p_n = F(p_0, (1 − p_0) Y_n) (第20章)。 -/
theorem pn_eq_F (g h : IProp) (x : ℕ → IProp) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand g h) = 1) (hp0 : 0 < PrI g h) (n : ℕ) :
    p_ g h x n = F (PrI g h) ((1 - PrI g h) * Y_ g h x n) := by
  rw [pn_eq g h x hc hx hp0 n, F, mul_comm]

/-- **項目 6**: t_n = F(a, (1 − a) Y_n) (g := t)。 -/
theorem tn_eq_F (t h : IProp) (x : ℕ → IProp) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand t h) = 1) (ha : 0 < PrI t h) (n : ℕ) :
    p_ t h x n = F (PrI t h) ((1 - PrI t h) * Y_ t h x n) :=
  pn_eq_F t h x hc hx ha n

/-- **項目 6**: (58) では Y_n = q^n なので t_n = F(a, (1 − a) q^n)。 -/
theorem tn_eq_F_58 (t h : IProp) (x : ℕ → IProp) (q : ℝ) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand t h) = 1) (ha : 0 < PrI t h) (ha1 : PrI t h < 1)
    (hneg : NegInd t h x q) (n : ℕ) :
    p_ t h x n = F (PrI t h) ((1 - PrI t h) * q ^ n) := by
  rw [tn_closed t h x q hc hx ha ha1 hneg n, F]

/-- 項目 5 と 6 を合わせた形: t_n ≤ 1、t_n = 1 ⇔ (1 − a) Y_n = 0。 -/
theorem tn_le_one_eq_iff (t h : IProp) (x : ℕ → IProp) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand t h) = 1) (ha : 0 < PrI t h) (n : ℕ) :
    p_ t h x n ≤ 1 ∧ (p_ t h x n = 1 ↔ (1 - PrI t h) * Y_ t h x n = 0) := by
  have hB : 0 ≤ (1 - PrI t h) * Y_ t h x n :=
    mul_nonneg (by linarith [ax_range_hi_i t h]) (ax_range_lo_i _ _)
  rw [tn_eq_F t h x hc hx ha n]
  exact ⟨F_le_one _ _ ha hB, F_eq_one_iff _ _ ha hB⟩

/-! ## § 9 項目 7: 数値例 (図用) -/

/-- 閉形式 a/(a + (1 − a) q^n)。 -/
noncomputable def tClosed (a q : ℝ) (n : ℕ) : ℝ := a / (a + (1 - a) * q ^ n)

/-- 印刷の形 (指数 n − 1 に正したもの): a/(a + (p − a)((p − a)/(1 − a))^{n−1})。 -/
noncomputable def tCorr (a p : ℝ) (n : ℕ) : ℝ := a / (a + (p - a) * ((p - a) / (1 - a)) ^ (n - 1))

/-- 印刷どおりの形 (指数 n): a/(a + (p − a)((p − a)/(1 − a))^n) (folio 193)。 -/
noncomputable def tSrc (a p : ℝ) (n : ℕ) : ℝ := a / (a + (p - a) * ((p - a) / (1 - a)) ^ n)

/-- a = 1/10、p = 1/2 のとき q = 4/9。 -/
theorem num_q_1 : ((1 / 2 : ℝ) - 1 / 10) / (1 - 1 / 10) = 4 / 9 := by norm_num

/-- a = 1/10、q = 4/9: t_1 = 1/5、t_2 = 9/25、t_3 = 81/145。 -/
theorem num_t_1 : tClosed (1 / 10) (4 / 9) 1 = 1 / 5 ∧ tClosed (1 / 10) (4 / 9) 2 = 9 / 25 ∧
    tClosed (1 / 10) (4 / 9) 3 = 81 / 145 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [tClosed]

/-- 同じ値は指数 n − 1 の印刷の形からも出る。 -/
theorem num_corr_1 : tCorr (1 / 10) (1 / 2) 1 = 1 / 5 ∧ tCorr (1 / 10) (1 / 2) 2 = 9 / 25 ∧
    tCorr (1 / 10) (1 / 2) 3 = 81 / 145 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [tCorr]

/-- 印刷どおりの指数 n の形は n = 1 で 9/25 (正しい値 1/5 と異なる)。 -/
theorem num_printed_58_3_differs_1 : tSrc (1 / 10) (1 / 2) 1 = 9 / 25 ∧ (9 / 25 : ℝ) ≠ 1 / 5 := by
  refine ⟨?_, ?_⟩ <;> norm_num [tSrc]

/-- a = 1/2、p = 3/4 (phase7i Erratum58 と同じ値) のとき q = 1/2。 -/
theorem num_q_2 : ((3 / 4 : ℝ) - 1 / 2) / (1 - 1 / 2) = 1 / 2 := by norm_num

/-- a = 1/2、q = 1/2: t_1 = 2/3、t_2 = 4/5、t_3 = 8/9。 -/
theorem num_t_2 : tClosed (1 / 2) (1 / 2) 1 = 2 / 3 ∧ tClosed (1 / 2) (1 / 2) 2 = 4 / 5 ∧
    tClosed (1 / 2) (1 / 2) 3 = 8 / 9 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [tClosed]

theorem num_corr_2 : tCorr (1 / 2) (3 / 4) 1 = 2 / 3 ∧ tCorr (1 / 2) (3 / 4) 2 = 4 / 5 ∧
    tCorr (1 / 2) (3 / 4) 3 = 8 / 9 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [tCorr]

/-- 印刷どおりの指数 n の形は n = 1 で 4/5 (正しい値 2/3; phase7i printed_58_3_false と同じ数値)。 -/
theorem num_printed_58_3_differs_2 : tSrc (1 / 2) (3 / 4) 1 = 4 / 5 ∧ (4 / 5 : ℝ) ≠ 2 / 3 := by
  refine ⟨?_, ?_⟩ <;> norm_num [tSrc]

/-- 閉形式 tn_closed から、KeynesI 上の data a = 1/10、p = 1/2 と Boole の前提の下で
t_1 = 1/5、t_2 = 9/25、t_3 = 81/145。 -/
theorem tn_values_1 (t h : IProp) (x : ℕ → IProp) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand t h) = 1) (hp : ∀ r, PrI (x r) h = 1 / 2)
    (ha : PrI t h = 1 / 10) (htac : BooleTacit t h x) :
    p_ t h x 1 = 1 / 5 ∧ p_ t h x 2 = 9 / 25 ∧ p_ t h x 3 = 81 / 145 := by
  have ha0 : 0 < PrI t h := by rw [ha]; norm_num
  have ha1 : PrI t h < 1 := by rw [ha]; norm_num
  have hneg := negind_of_tacit t h x _ hc hx hp ha1 htac
  have e := tn_closed t h x _ hc hx ha0 ha1 hneg
  rw [ha] at e
  refine ⟨?_, ?_, ?_⟩ <;> rw [e] <;> norm_num

/-- 同じく a = 1/2、p = 3/4 で t_1 = 2/3、t_2 = 4/5、t_3 = 8/9。 -/
theorem tn_values_2 (t h : IProp) (x : ℕ → IProp) (hc : Cons h)
    (hx : ∀ r, PrI (x r) (iand t h) = 1) (hp : ∀ r, PrI (x r) h = 3 / 4)
    (ha : PrI t h = 1 / 2) (htac : BooleTacit t h x) :
    p_ t h x 1 = 2 / 3 ∧ p_ t h x 2 = 4 / 5 ∧ p_ t h x 3 = 8 / 9 := by
  have ha0 : 0 < PrI t h := by rw [ha]; norm_num
  have ha1 : PrI t h < 1 := by rw [ha]; norm_num
  have hneg := negind_of_tacit t h x _ hc hx hp ha1 htac
  have e := tn_closed t h x _ hc hx ha0 ha1 hneg
  rw [ha] at e
  refine ⟨?_, ?_, ?_⟩ <;> rw [e] <;> norm_num

end TP17x20

/-! ## § 9 (続) phase7h (Prop の枠) の対応する定理 (言明の形を並べるだけ) -/

#check @Keynes.q_value
#check @Keynes.chain_neg
#check @Keynes.th_17_58_closed
#check @Keynes.th_17_58_3_src

/-! ## § 10 依存の検査 (外れればコンパイルが落ちる) -/

open Lean in
/-- 依存公理が KeynesI の公理と Lean の標準公理だけか。 -/
def TP17x20.onlyKeynesIAxioms (n : Name) : CoreM Bool := do
  let axs ← collectAxioms n
  return axs.all (fun a => (`KeynesI).isPrefixOf a ||
    a == ``propext || a == ``Classical.choice || a == ``Quot.sound)

open Lean in
/-- TP17x20 の定数だけを型と値の中でたどり、target に届くか。 -/
partial def TP17x20.reachGo (env : Environment) (target : Name) :
    List Name → NameSet → Bool
  | [], _ => false
  | n :: rest, seen =>
    if n == target then true
    else if seen.contains n then TP17x20.reachGo env target rest seen
    else
      let next : List Name :=
        if (`TP17x20).isPrefixOf n then
          match env.find? n with
          | some ci =>
            let v : List Name := match ci with
              | .thmInfo d => d.value.getUsedConstants.toList
              | .defnInfo d => d.value.getUsedConstants.toList
              | _ => []
            ci.type.getUsedConstants.toList ++ v
          | none => []
        else []
      TP17x20.reachGo env target (next ++ rest) (seen.insert n)

open Lean in
def TP17x20.reaches (root target : Name) : CoreM Bool := do
  return TP17x20.reachGo (← getEnv) target [root] {}

open Lean Elab Command in
run_cmd liftCoreM do
  -- すべての定理の依存公理は KeynesI と標準公理だけ (Boole.*・Keynes.* が出ない)
  for n in [``TP17x20.tn_eq_pn_form, ``TP17x20.tn_prod_y, ``TP17x20.pn_prod_y,
      ``TP17x20.X_decomp, ``TP17x20.tn_mul_X, ``TP17x20.pn_eq, ``TP17x20.pn_formula,
      ``TP17x20.q_value_i, ``TP17x20.negind_of_tacit, ``TP17x20.Y_eq_pow, ``TP17x20.X_closed,
      ``TP17x20.tn_closed, ``TP17x20.tn_printed_corrected, ``TP17x20.tn_printed_corrected',
      ``TP17x20.pn_tendsto_ch20, ``TP17x20.tn_tendsto_ch20, ``TP17x20.tn_eventually_ch20,
      ``TP17x20.ch20_cond_of_58, ``TP17x20.tn_tendsto_58, ``TP17x20.proviso_same,
      ``TP17x20.tn_mul_X_of_a_zero, ``TP17x20.tn_zero_of_a_zero, ``TP17x20.pn_mono,
      ``TP17x20.pn_eq_succ_iff, ``TP17x20.tn_mono, ``TP17x20.F_pos, ``TP17x20.F_le_one,
      ``TP17x20.F_antitone, ``TP17x20.F_strictAnti, ``TP17x20.F_eq_one_iff, ``TP17x20.pn_eq_F,
      ``TP17x20.tn_eq_F, ``TP17x20.tn_eq_F_58, ``TP17x20.tn_le_one_eq_iff,
      ``TP17x20.num_q_1, ``TP17x20.num_t_1, ``TP17x20.num_corr_1,
      ``TP17x20.num_printed_58_3_differs_1, ``TP17x20.num_q_2, ``TP17x20.num_t_2,
      ``TP17x20.num_corr_2, ``TP17x20.num_printed_58_3_differs_2, ``TP17x20.tn_values_1,
      ``TP17x20.tn_values_2] do
    unless ← TP17x20.onlyKeynesIAxioms n do
      throwError "{n} が KeynesI 以外の公理に依存している"
    -- 修復前の形で矛盾の原因になった def_VIII_i (双条件) を通らない
    if (← collectAxioms n).contains ``KeynesI.def_VIII_i then
      throwError "{n} が def_VIII_i に依存している"
  -- 項目 1 は (58) に固有の前提 (BooleTacit・NegInd) に届かず、第20章の pn_eq に届く
  for n in [``TP17x20.tn_eq_pn_form, ``TP17x20.tn_prod_y, ``TP17x20.tn_mul_X,
      ``TP17x20.tn_tendsto_ch20, ``TP17x20.tn_mono, ``TP17x20.tn_eq_F] do
    for tgt in [``TP17x20.BooleTacit, ``TP17x20.NegInd] do
      if ← TP17x20.reaches n tgt then
        throwError "{n} が (58) に固有の前提 {tgt} に届いている"
  unless ← TP17x20.reaches ``TP17x20.tn_eq_pn_form ``TP17x20.pn_eq do
    throwError "tn_eq_pn_form が pn_eq を経由していない"
  -- 対照: (58) の閉形式は (58) に固有の前提に届く
  for n in [``TP17x20.tn_closed, ``TP17x20.tn_printed_corrected, ``TP17x20.tn_tendsto_58] do
    unless ← TP17x20.reaches n ``TP17x20.NegInd do
      throwError "{n} が NegInd に届いていない"
  unless ← TP17x20.reaches ``TP17x20.tn_printed_corrected ``TP17x20.BooleTacit do
    throwError "tn_printed_corrected が BooleTacit に届いていない"
  -- Prop の枠 (phase7h) の定理は KeynesI に依存しない (別の枠であることの確認)
  for n in [``Keynes.th_17_58_closed, ``Keynes.th_17_58_3_src] do
    if ← TP17x20.onlyKeynesIAxioms n then
      throwError "{n} が KeynesI の公理だけに依存している (枠の取り違え)"

/-! # § 11 監査クエリ (判定数には数えない) -/

-- 項目 1
#print axioms TP17x20.tn_eq_pn_form
#print axioms TP17x20.tn_prod_y
#print axioms TP17x20.pn_prod_y
#print axioms TP17x20.X_decomp
#print axioms TP17x20.tn_mul_X
#print axioms TP17x20.pn_formula
#print axioms TP17x20.pn_eq
-- 項目 2
#print axioms TP17x20.q_value_i
#print axioms TP17x20.negind_of_tacit
#print axioms TP17x20.Y_eq_pow
#print axioms TP17x20.X_closed
#print axioms TP17x20.tn_closed
#print axioms TP17x20.tn_printed_corrected
#print axioms TP17x20.tn_printed_corrected'
-- 項目 3
#print axioms TP17x20.pn_tendsto_ch20
#print axioms TP17x20.tn_tendsto_ch20
#print axioms TP17x20.tn_eventually_ch20
#print axioms TP17x20.ch20_cond_of_58
#print axioms TP17x20.tn_tendsto_58
-- 項目 4
#print axioms TP17x20.proviso_same
#print axioms TP17x20.tn_mul_X_of_a_zero
#print axioms TP17x20.tn_zero_of_a_zero
-- 項目 5
#print axioms TP17x20.pn_mono
#print axioms TP17x20.pn_eq_succ_iff
#print axioms TP17x20.tn_mono
-- 項目 6
#print axioms TP17x20.F_pos
#print axioms TP17x20.F_le_one
#print axioms TP17x20.F_antitone
#print axioms TP17x20.F_strictAnti
#print axioms TP17x20.F_eq_one_iff
#print axioms TP17x20.pn_eq_F
#print axioms TP17x20.tn_eq_F
#print axioms TP17x20.tn_eq_F_58
#print axioms TP17x20.tn_le_one_eq_iff
-- 項目 7
#print axioms TP17x20.num_q_1
#print axioms TP17x20.num_t_1
#print axioms TP17x20.num_corr_1
#print axioms TP17x20.num_printed_58_3_differs_1
#print axioms TP17x20.num_q_2
#print axioms TP17x20.num_t_2
#print axioms TP17x20.num_corr_2
#print axioms TP17x20.num_printed_58_3_differs_2
#print axioms TP17x20.tn_values_1
#print axioms TP17x20.tn_values_2
