/-
# others/tp29/local_de_moivre_laplace.lean — 局所 de Moivre–Laplace 定理を Mathlib から証明する (B93)

**比較用。台帳 docs/全数台帳 に対応する行は無く、判定数にも数えない。Keynes の式の検証そのものではなく、
報告者が足した定理である。**

## 何を示すか
phase14b (第 XXIX 章 §2、folio 338) は、印刷の文「Provided that m is large, we can simplify the expression
m!/((mp − h)!(mq + h)!) p^n q^{m−n} by means of Stirling's Theorem, and obtain as its approximate value
1/√(2πmpq) · e^{−h²/2mpq}」(台帳 ch29-012) の一般の h の場合を、外部公理 `ax_stirling_approx` に置いている:
  p ∈ (0, 1) を固定すると、|h| ≤ C√m (h = mp − n) の範囲で一様に bterm m p n / gauss m p h → 1。
本ファイルは、これと**同じ文**の定理 `local_de_moivre_laplace` を、外部公理を使わずに Mathlib から証明する。
文が同じであることは、末尾の run_cmd で、定理の型と `KeynesXXIXb.ax_stirling_approx` の型が構文上
(定義の展開なしに) 一致することを直接比べて確かめる (phase14b を import するので、型のハッシュ値でつなぐ
やり方は要らない)。依存公理が Lean の標準の 3 つ (propext・Classical.choice・Quot.sound) だけであることも
同じ run_cmd で検査する。phase14b と台帳は変えていない。

## 証明の道筋 (Keynes の頁には無い。頁は「by means of Stirling's Theorem」と書くだけである)
  n = mp(1 + x)、m − n = mq(1 + y)、x = −h/(mp)、y = h/(mq) と書く。n ≥ 1、m − n ≥ 1 のとき、比は次の三つの
  因子の積にちょうど等しい (`ratio_eq`):
    (A) s(m)·√π / (s(n)·s(m − n))            … s は Mathlib の `Stirling.stirlingSeq` (s(j) = j!/(√(2j)(j/e)^j))
    (B) 1/√((1 + x)(1 + y))
    (E) exp(−mp·φ(x) − mq·φ(y))              … φ(x) = (1 + x) log(1 + x) − x − x²/2
  |h| ≤ C√m の範囲で m → ∞ とすると x → 0、y → 0、n → ∞、m − n → ∞ で、
    (A) → 1 は Stirling の公式 `Stirling.tendsto_stirlingSeq_sqrt_pi` (s(j) → √π)、
    (B) → 1 は平方根の連続性、
    (E) → 1 は対数の展開の誤差 |φ(x)| ≤ 4|x|³ (|x| ≤ 1/2; `abs_phi_le`。Mathlib の
        `Real.abs_log_sub_add_sum_range_le` から) と m|x|³ ≤ (|C|/p)³/√m。
  一様性は、範囲 {(m, n) | n ≤ m、|h| ≤ C√m} の上で m → ∞ とするフィルター `Lf` に沿う極限として扱う
  (`tendsto_ratio`)。ε と M の形 (`local_de_moivre_laplace`) はそこから読み出す。

## 前提と範囲の条件について
  `nec_p_lt_one`・`nec_p_pos`: 前提 p < 1、0 < p は落とせない (p = 1 または p = 0 では mpq = 0 で、Lean の
  約定 1/0 = 0 により gauss = 0、比は 0。C ≥ 0 のとき ε = 1/2 で文が偽)。
  `nec_range`: 範囲の条件 |h| ≤ C√m を落として n ≤ m の全体にした文は偽 (p = 1/2、n = m で比は
  √(πm/2)·(e^{1/2}/2)^m → 0; `ratio_half_top`)。頁 (folio 338) は h の範囲を書いていない。

## 示していないこと
  誤差の速さ (比 − 1 が 1/√m の程度であること) は定理にしていない。|h| ≤ C√m より広い範囲 (たとえば
  h が m^{2/3} より小さい範囲) での一様性は扱っていない。`nec_range` は p = 1/2 の場合だけ。
  積分形 `ax_normal_approx` は扱っていない。

## 実行方法
  bash tools/check_all.sh others/tp29/local_de_moivre_laplace.lean
-/
import Mathlib
import phases.keynes_part_v_phase14b_bernoulli_analytic

namespace TP29

open Real Filter Topology Finset
open KeynesXXIXb

/-! ## §1 対数の展開の誤差 -/

/-- log(1 + x) = x − x²/2 + (誤差)、|誤差| ≤ 2|x|³ (|x| ≤ 1/2)。
Mathlib の `Real.abs_log_sub_add_sum_range_le` (2 項まで) から。 -/
theorem abs_log_one_add_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |log (1 + x) - (x - x ^ 2 / 2)| ≤ 2 * |x| ^ 3 := by
  have h1 : |(-x)| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le h1 2
  have hs : (∑ i ∈ range 2, (-x) ^ (i + 1) / ((i : ℝ) + 1)) + log (1 - -x)
      = log (1 + x) - (x - x ^ 2 / 2) := by
    simp [Finset.sum_range_succ]
    ring
  rw [hs, abs_neg] at h
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have h3 : |x| ^ (2 + 1) / (1 - |x|) ≤ 2 * |x| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have h4 : 0 ≤ |x| ^ 3 := by positivity
    have h5 : |x| ^ (2 + 1) = |x| ^ 3 := by norm_num
    have h6 : 0 ≤ |x| ^ 3 * (1 / 2 - |x|) := mul_nonneg h4 (by linarith)
    rw [h5]
    linarith
  exact h.trans h3

/-- φ(x) = (1 + x) log(1 + x) − x − x²/2。n = mp(1 + x) と書いたときの n log(n/(mp)) の、
2 次までの項を引いた残り (を mp で割ったもの)。 -/
noncomputable def phi (x : ℝ) : ℝ := (1 + x) * log (1 + x) - x - x ^ 2 / 2

/-- |φ(x)| ≤ 4|x|³ (|x| ≤ 1/2)。 -/
theorem abs_phi_le {x : ℝ} (hx : |x| ≤ 1 / 2) : |phi x| ≤ 4 * |x| ^ 3 := by
  have hE := abs_log_one_add_sub_le hx
  have hphi : phi x = (1 + x) * (log (1 + x) - (x - x ^ 2 / 2)) + -(x ^ 3 / 2) := by
    unfold phi; ring
  have h1 : |1 + x| ≤ 3 / 2 := by
    have := abs_le.mp hx
    rw [abs_le]; constructor <;> linarith
  have h3 : |-(x ^ 3 / 2)| = |x| ^ 3 / 2 := by
    rw [abs_neg, abs_div, abs_pow]; norm_num
  have h4 : |(1 + x) * (log (1 + x) - (x - x ^ 2 / 2))| ≤ 3 / 2 * (2 * |x| ^ 3) := by
    rw [abs_mul]
    exact mul_le_mul h1 hE (abs_nonneg _) (by norm_num)
  have h5 : 0 ≤ |x| ^ 3 := by positivity
  calc |phi x| = |(1 + x) * (log (1 + x) - (x - x ^ 2 / 2)) + -(x ^ 3 / 2)| := by rw [hphi]
    _ ≤ |(1 + x) * (log (1 + x) - (x - x ^ 2 / 2))| + |-(x ^ 3 / 2)| := abs_add_le _ _
    _ ≤ 3 / 2 * (2 * |x| ^ 3) + |x| ^ 3 / 2 := by rw [h3]; linarith
    _ ≤ 4 * |x| ^ 3 := by linarith

/-! ## §2 比を三つの因子の積に書く (等式) -/

/-- x := −h/(mp)。n = mp(1 + x)。 -/
noncomputable def xdev (m : ℕ) (p : ℝ) (n : ℕ) : ℝ := -(hdev m p n) / (m * p)

/-- y := h/(mq)。m − n = mq(1 + y)。 -/
noncomputable def ydev (m : ℕ) (p : ℝ) (n : ℕ) : ℝ := hdev m p n / (m * q p)

/-- j ≥ 1 のとき j! = s(j)·√(2j)·(j/e)^j (s は `Stirling.stirlingSeq`; 定義の書き直し)。 -/
theorem factorial_eq_stirlingSeq {n : ℕ} (hn : n ≠ 0) :
    (n.factorial : ℝ) = Stirling.stirlingSeq n * (√(2 * n) * (n / exp 1) ^ n) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hpos : 0 < √(2 * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n := by positivity
  rw [Stirling.stirlingSeq, div_mul_cancel₀ _ hpos.ne']

/-- a > 0 のとき (a⁻¹)^n = exp(−(n·log a))。 -/
theorem inv_pow_eq_exp {a : ℝ} (ha : 0 < a) (n : ℕ) : (a⁻¹) ^ n = exp (-((n : ℝ) * log a)) := by
  rw [← Real.exp_log (inv_pos.mpr ha), ← Real.exp_nat_mul, Real.log_inv]
  congr 1; ring

/-- 組み立ての算術 (文字だけ)。 -/
theorem assemble_aux {sm sn sk rm rn rk Pm Pn Pk pn qk G et En Ek B spi : ℝ}
    (hsn : sn ≠ 0) (hsk : sk ≠ 0) (hrn : rn ≠ 0) (hrk : rk ≠ 0) (hPn : Pn ≠ 0) (hPk : Pk ≠ 0)
    (hG : G ≠ 0) (het : et ≠ 0)
    (hpow : Pm * pn * qk = Pn * Pk * (En * Ek)) (hsq : rm * G = spi * (rn * rk) * B) :
    sm * (rm * Pm) / (sn * (rn * Pn) * (sk * (rk * Pk))) * pn * qk / (1 / G * et)
      = sm * spi / (sn * sk) * B * (En * Ek * et⁻¹) := by
  have h1 : sm * (rm * Pm) / (sn * (rn * Pn) * (sk * (rk * Pk))) * pn * qk / (1 / G * et)
      = sm * ((rm * G) * (Pm * pn * qk)) / (sn * sk * (rn * rk) * (Pn * Pk) * et) := by
    field_simp
  rw [h1, hsq, hpow]
  field_simp

/-- 比の等式: 1 ≤ n < m、0 < p < 1 のとき、bterm/gauss は三つの因子 (A)(B)(E) の積に等しい。 -/
theorem ratio_eq (m n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hn0 : 0 < n) (hnm : n < m) :
    bterm m p n / gauss m p (hdev m p n) =
      (Stirling.stirlingSeq m * √π / (Stirling.stirlingSeq n * Stirling.stirlingSeq (m - n))) *
      (1 / √((1 + xdev m p n) * (1 + ydev m p n))) *
      exp (-(m * p * phi (xdev m p n)) - m * q p * phi (ydev m p n)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  have hk0 : 0 < k := by omega
  have hsub : n + k - n = k := by omega
  have hN : (0 : ℝ) < n := by exact_mod_cast hn0
  have hK : (0 : ℝ) < k := by exact_mod_cast hk0
  have hM : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by push_cast; linarith
  have hq : 0 < q p := by unfold q; linarith
  have hq' : (0 : ℝ) < 1 - p := by linarith
  have hMe : ((n + k : ℕ) : ℝ) = n + k := by push_cast; ring
  -- 1 + x = n/(mp)、1 + y = (m − n)/(mq)
  have hx1 : 1 + xdev (n + k) p n = n / (((n + k : ℕ) : ℝ) * p) := by
    unfold xdev hdev; field_simp; ring
  have hy1 : 1 + ydev (n + k) p n = k / (((n + k : ℕ) : ℝ) * q p) := by
    unfold ydev hdev q; rw [hMe]; field_simp; ring
  have hx1pos : 0 < 1 + xdev (n + k) p n := by rw [hx1]; positivity
  have hy1pos : 0 < 1 + ydev (n + k) p n := by rw [hy1]; positivity
  -- Stirling の列で階乗を書く
  have fm := factorial_eq_stirlingSeq (n := n + k) (by omega)
  have fn := factorial_eq_stirlingSeq (n := n) (by omega)
  have fk := factorial_eq_stirlingSeq (n := k) (by omega)
  have hsn : Stirling.stirlingSeq n ≠ 0 :=
    (lt_of_lt_of_le (by positivity) (Stirling.sqrt_pi_le_stirlingSeq (n := n) (by omega))).ne'
  have hsk : Stirling.stirlingSeq k ≠ 0 :=
    (lt_of_lt_of_le (by positivity) (Stirling.sqrt_pi_le_stirlingSeq (n := k) (by omega))).ne'
  -- 冪の部分
  have hpow : (((n + k : ℕ) : ℝ) / exp 1) ^ (n + k) * p ^ n * q p ^ k
      = ((n : ℝ) / exp 1) ^ n * ((k : ℝ) / exp 1) ^ k *
        (((1 + xdev (n + k) p n)⁻¹) ^ n * ((1 + ydev (n + k) p n)⁻¹) ^ k) := by
    have e1 : ((1 + xdev (n + k) p n)⁻¹) ^ n * ((n : ℝ) / exp 1) ^ n
        = (((n + k : ℕ) : ℝ) / exp 1) ^ n * p ^ n := by
      rw [← mul_pow, ← mul_pow, hx1]; congr 1; field_simp
    have e2 : ((1 + ydev (n + k) p n)⁻¹) ^ k * ((k : ℝ) / exp 1) ^ k
        = (((n + k : ℕ) : ℝ) / exp 1) ^ k * q p ^ k := by
      rw [← mul_pow, ← mul_pow, hy1]; congr 1; field_simp
    rw [pow_add]
    linear_combination (-(((1 + ydev (n + k) p n)⁻¹) ^ k * ((k : ℝ) / exp 1) ^ k)) * e1
      - ((((n + k : ℕ) : ℝ) / exp 1) ^ n * p ^ n) * e2
  -- 平方根の部分
  have hsq : √(2 * ((n + k : ℕ) : ℝ)) * √(2 * π * mpq (n + k) p)
      = √π * (√(2 * (n : ℝ)) * √(2 * (k : ℝ))) *
        (1 / √((1 + xdev (n + k) p n) * (1 + ydev (n + k) p n))) := by
    have hmpq : 0 < mpq (n + k) p := by unfold mpq; positivity
    rw [← sq_eq_sq₀ (by positivity) (by positivity)]
    simp only [mul_pow, div_pow, one_pow]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      hx1, hy1]
    unfold mpq
    field_simp
  -- 指数の部分
  have hexp : exp (-(((n + k : ℕ) : ℝ) * p * phi (xdev (n + k) p n))
        - ((n + k : ℕ) : ℝ) * q p * phi (ydev (n + k) p n))
      = ((1 + xdev (n + k) p n)⁻¹) ^ n * ((1 + ydev (n + k) p n)⁻¹) ^ k *
        (exp (-(hdev (n + k) p n ^ 2) / (2 * mpq (n + k) p)))⁻¹ := by
    rw [inv_pow_eq_exp hx1pos, inv_pow_eq_exp hy1pos, ← Real.exp_neg, ← Real.exp_add,
      ← Real.exp_add]
    congr 1
    unfold phi
    have hNx : (n : ℝ) = ((n + k : ℕ) : ℝ) * p * (1 + xdev (n + k) p n) := by
      rw [hx1]; field_simp
    have hKy : (k : ℝ) = ((n + k : ℕ) : ℝ) * q p * (1 + ydev (n + k) p n) := by
      rw [hy1]; field_simp
    generalize log (1 + xdev (n + k) p n) = lx
    generalize log (1 + ydev (n + k) p n) = ly
    rw [hNx, hKy]
    unfold xdev ydev hdev mpq q
    rw [hMe]
    field_simp
    ring
  -- 組み立て
  unfold bterm gauss
  rw [Nat.cast_choose ℝ (Nat.le_add_right n k), hsub, fm, fn, fk, hexp]
  exact assemble_aux hsn hsk (by positivity) (by positivity) (by positivity) (by positivity)
    (by unfold mpq; positivity) (exp_pos _).ne' hpow hsq

/-! ## §3 範囲 |h| ≤ C√m の上の極限 -/

/-- |d| ≤ C√M、M > 0、c > 0 ならば |d/(M c)| ≤ (|C|/c)·(√M)⁻¹。 -/
theorem abs_dev_le {M d c C : ℝ} (hM : 0 < M) (hc : 0 < c) (hd : |d| ≤ C * √M) :
    |d / (M * c)| ≤ |C| / c * (√M)⁻¹ := by
  have hr : 0 < √M := Real.sqrt_pos.mpr hM
  have hrr : M = √M * √M := (Real.mul_self_sqrt hM.le).symm
  have h2 : C * √M ≤ |C| * √M := mul_le_mul_of_nonneg_right (le_abs_self C) hr.le
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < M * c), div_le_iff₀ (by positivity)]
  refine (hd.trans h2).trans (le_of_eq ?_)
  generalize √M = r at *
  rw [hrr]; field_simp

/-- 上と |d/(M c)| ≤ 1/2 から、|M c φ(d/(M c))| ≤ (4|C|³/c²)·(√M)⁻¹。 -/
theorem abs_mul_phi_dev_le {M d c C : ℝ} (hM : 0 < M) (hc : 0 < c) (hd : |d| ≤ C * √M)
    (hx : |d / (M * c)| ≤ 1 / 2) :
    |M * c * phi (d / (M * c))| ≤ 4 * |C| ^ 3 / c ^ 2 * (√M)⁻¹ := by
  have hr : 0 < √M := Real.sqrt_pos.mpr hM
  have hrr : M = √M * √M := (Real.mul_self_sqrt hM.le).symm
  have hb := abs_dev_le hM hc hd
  have hphi := abs_phi_le hx
  have h3 : |d / (M * c)| ^ 3 ≤ (|C| / c * (√M)⁻¹) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hb 3
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < M * c)]
  have h4 : M * c * |phi (d / (M * c))| ≤ M * c * (4 * (|C| / c * (√M)⁻¹) ^ 3) :=
    mul_le_mul_of_nonneg_left (hphi.trans (by linarith)) (by positivity)
  refine h4.trans (le_of_eq ?_)
  generalize √M = r at *
  rw [hrr]; field_simp

section Generic

variable {α : Type*} {l : Filter α} {mf : α → ℕ} {d : α → ℝ} {c C : ℝ}

/-- m → ∞、|d| ≤ C√m ならば d/(m c) → 0。 -/
theorem tendsto_dev (hc : 0 < c) (hm : Tendsto mf l atTop)
    (hd : ∀ᶠ z in l, |d z| ≤ C * √(mf z : ℝ)) :
    Tendsto (fun z => d z / ((mf z : ℝ) * c)) l (𝓝 0) := by
  have hs : Tendsto (fun z => (√(mf z : ℝ))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))
  have hb : Tendsto (fun z => |C| / c * (√(mf z : ℝ))⁻¹) l (𝓝 0) := by
    simpa using hs.const_mul (|C| / c)
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hd, hm.eventually_gt_atTop 0] with z hz hmz
  rw [Real.norm_eq_abs]
  exact abs_dev_le (by exact_mod_cast hmz) hc hz

/-- m → ∞、|d| ≤ C√m ならば m c φ(d/(m c)) → 0。 -/
theorem tendsto_mul_phi_dev (hc : 0 < c) (hm : Tendsto mf l atTop)
    (hd : ∀ᶠ z in l, |d z| ≤ C * √(mf z : ℝ)) :
    Tendsto (fun z => (mf z : ℝ) * c * phi (d z / ((mf z : ℝ) * c))) l (𝓝 0) := by
  have hs : Tendsto (fun z => (√(mf z : ℝ))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))
  have hb : Tendsto (fun z => 4 * |C| ^ 3 / c ^ 2 * (√(mf z : ℝ))⁻¹) l (𝓝 0) := by
    simpa using hs.const_mul (4 * |C| ^ 3 / c ^ 2)
  have hx := Metric.tendsto_nhds.mp (tendsto_dev hc hm hd) (1 / 2) (by norm_num)
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hd, hm.eventually_gt_atTop 0, hx] with z hz hmz hxz
  rw [Real.norm_eq_abs]
  rw [Real.dist_eq, sub_zero] at hxz
  exact abs_mul_phi_dev_le (by exact_mod_cast hmz) hc hz hxz.le

/-- m → ∞、x → 0、n = m c (1 + x) ならば n → ∞。 -/
theorem tendsto_nat_of_dev {nf : α → ℕ} {x : α → ℝ} (hc : 0 < c) (hm : Tendsto mf l atTop)
    (hx : Tendsto x l (𝓝 0)) (hn : ∀ᶠ z in l, (nf z : ℝ) = (mf z : ℝ) * c * (1 + x z)) :
    Tendsto nf l atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  have h1 : Tendsto (fun z => (mf z : ℝ) * c) l atTop :=
    (tendsto_natCast_atTop_atTop.comp hm).atTop_mul_const hc
  have h2 : Tendsto (fun z => 1 + x z) l (𝓝 1) := by simpa using hx.const_add 1
  exact (h1.atTop_mul_pos one_pos h2).congr' (hn.mono fun z hz => hz.symm)

end Generic

/-- 範囲 {(m, n) | n ≤ m、|h| ≤ C√m} の上で m → ∞ とするフィルター。 -/
def Lf (p C : ℝ) : Filter (ℕ × ℕ) :=
  comap Prod.fst atTop ⊓ 𝓟 {z | z.2 ≤ z.1 ∧ |hdev z.1 p z.2| ≤ C * √(z.1 : ℝ)}

theorem tendsto_fst (p C : ℝ) : Tendsto (fun z : ℕ × ℕ => z.1) (Lf p C) atTop :=
  tendsto_comap.mono_left inf_le_left

theorem eventually_mem (p C : ℝ) :
    ∀ᶠ z in Lf p C, z.2 ≤ z.1 ∧ |hdev z.1 p z.2| ≤ C * √(z.1 : ℝ) :=
  mem_inf_of_right (mem_principal_self _)

/-- 局所 de Moivre–Laplace 定理 (極限の形): 0 < p < 1 のとき、範囲 |h| ≤ C√m の上で m → ∞ とすると
bterm m p n / gauss m p h → 1。 -/
theorem tendsto_ratio {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (C : ℝ) :
    Tendsto (fun z : ℕ × ℕ => bterm z.1 p z.2 / gauss z.1 p (hdev z.1 p z.2)) (Lf p C) (𝓝 1) := by
  have hq : 0 < q p := by unfold q; linarith
  have hm := tendsto_fst p C
  have hmem := eventually_mem p C
  have hmpos : ∀ᶠ z in Lf p C, 0 < z.1 := hm.eventually_gt_atTop 0
  have hdx : ∀ᶠ z in Lf p C, |(-(hdev z.1 p z.2))| ≤ C * √(z.1 : ℝ) :=
    hmem.mono fun z hz => by rw [abs_neg]; exact hz.2
  have hdy : ∀ᶠ z in Lf p C, |hdev z.1 p z.2| ≤ C * √(z.1 : ℝ) := hmem.mono fun z hz => hz.2
  -- x → 0、y → 0
  have hx : Tendsto (fun z : ℕ × ℕ => xdev z.1 p z.2) (Lf p C) (𝓝 0) := tendsto_dev hp0 hm hdx
  have hy : Tendsto (fun z : ℕ × ℕ => ydev z.1 p z.2) (Lf p C) (𝓝 0) := tendsto_dev hq hm hdy
  -- n → ∞、m − n → ∞
  have hn : Tendsto (fun z : ℕ × ℕ => z.2) (Lf p C) atTop := by
    refine tendsto_nat_of_dev hp0 hm hx (hmpos.mono fun z hz => ?_)
    have hM : (0 : ℝ) < z.1 := by exact_mod_cast hz
    unfold xdev hdev; field_simp; ring
  have hk : Tendsto (fun z : ℕ × ℕ => z.1 - z.2) (Lf p C) atTop := by
    refine tendsto_nat_of_dev hq hm hy ?_
    filter_upwards [hmpos, hmem] with z hz hz2
    have hM : (0 : ℝ) < z.1 := by exact_mod_cast hz
    have hq' : (1 : ℝ) - p ≠ 0 := by linarith
    rw [Nat.cast_sub hz2.1]
    unfold ydev hdev q; field_simp; ring
  -- (A) Stirling
  have hA : Tendsto (fun z : ℕ × ℕ => Stirling.stirlingSeq z.1 * √π /
      (Stirling.stirlingSeq z.2 * Stirling.stirlingSeq (z.1 - z.2))) (Lf p C) (𝓝 1) := by
    have hS := Stirling.tendsto_stirlingSeq_sqrt_pi
    have hpi : √π ≠ 0 := by positivity
    have h := ((hS.comp hm).mul_const (√π)).div ((hS.comp hn).mul (hS.comp hk))
      (mul_ne_zero hpi hpi)
    rwa [div_self (mul_ne_zero hpi hpi)] at h
  -- (B) 平方根
  have hB : Tendsto (fun z : ℕ × ℕ => 1 / √((1 + xdev z.1 p z.2) * (1 + ydev z.1 p z.2)))
      (Lf p C) (𝓝 1) := by
    have h1 : Tendsto (fun z : ℕ × ℕ => (1 + xdev z.1 p z.2) * (1 + ydev z.1 p z.2)) (Lf p C)
        (𝓝 ((1 + 0) * (1 + 0))) := (hx.const_add 1).mul (hy.const_add 1)
    have h3 : Tendsto (fun z : ℕ × ℕ => 1 / √((1 + xdev z.1 p z.2) * (1 + ydev z.1 p z.2)))
        (Lf p C) (𝓝 (1 / √((1 + 0) * (1 + 0)))) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div h1.sqrt (by norm_num)
    simpa using h3
  -- (E) 対数の展開の誤差
  have hE : Tendsto (fun z : ℕ × ℕ => exp (-((z.1 : ℝ) * p * phi (xdev z.1 p z.2))
      - (z.1 : ℝ) * q p * phi (ydev z.1 p z.2))) (Lf p C) (𝓝 1) := by
    have h1 : Tendsto (fun z : ℕ × ℕ => (z.1 : ℝ) * p * phi (xdev z.1 p z.2)) (Lf p C) (𝓝 0) :=
      tendsto_mul_phi_dev hp0 hm hdx
    have h2 : Tendsto (fun z : ℕ × ℕ => (z.1 : ℝ) * q p * phi (ydev z.1 p z.2)) (Lf p C) (𝓝 0) :=
      tendsto_mul_phi_dev hq hm hdy
    have h := (Real.continuous_exp.tendsto _).comp (h1.neg.sub h2)
    simpa using h
  have hprod := (hA.mul hB).mul hE
  rw [one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0, hk.eventually_gt_atTop 0] with z hz1 hz2
  exact (ratio_eq z.1 z.2 hp0 hp1 hz1 (by omega)).symm

/-! ## §4 ax_stirling_approx と同じ文 -/

/-- 局所 de Moivre–Laplace 定理。phase14b の外部公理 `KeynesXXIXb.ax_stirling_approx` と同じ文
(型の一致は末尾の run_cmd)。p ∈ (0, 1) を固定すると、|h| ≤ C√m の範囲で一様に
bterm m p n / gauss m p h → 1 (h = mp − n)。 -/
theorem local_de_moivre_laplace (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (C ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ n : ℕ, n ≤ m → |hdev m p n| ≤ C * √m →
      |bterm m p n / gauss m p (hdev m p n) - 1| ≤ ε := by
  have h := Metric.tendsto_nhds.mp (tendsto_ratio hp0 hp1 C) ε hε
  rw [Lf, eventually_inf_principal, eventually_comap, eventually_atTop] at h
  obtain ⟨M, hM⟩ := h
  refine ⟨M, fun m hm n hn hh => ?_⟩
  have h2 := hM m hm (m, n) rfl ⟨hn, hh⟩
  rw [Real.dist_eq] at h2
  exact h2.le

/-- ch29-012 の文 (phase14b の `th_29_012` と同じ文) を、外部公理なしで。 -/
theorem th_29_012_proved (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (C ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ n : ℕ, n ≤ m → |hdev m p n| ≤ C * √m →
      |bterm m p n / gauss m p (hdev m p n) - 1| ≤ ε :=
  local_de_moivre_laplace p hp0 hp1 C ε hε

/-! ## §5 前提 p < 1、0 < p は落とせない -/

/-- p = 1 では mpq = 0、gauss = 0 (Lean の約定 1/0 = 0) で比は 0。C ≥ 0 のとき ε = 1/2 で文は偽。 -/
theorem nec_p_lt_one (C : ℝ) (hC : 0 ≤ C) :
    ¬ ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ n : ℕ, n ≤ m → |hdev m 1 n| ≤ C * √m →
      |bterm m 1 n / gauss m 1 (hdev m 1 n) - 1| ≤ 1 / 2 := by
  rintro ⟨M, hM⟩
  have hh : hdev M 1 M = 0 := by unfold hdev; ring
  have h := hM M le_rfl M le_rfl (by rw [hh, abs_zero]; positivity)
  have hg : gauss M 1 (hdev M 1 M) = 0 := by unfold gauss mpq q; simp
  rw [hg, div_zero] at h
  norm_num at h

/-- p = 0 でも同じ (n = 0 で h = 0、mpq = 0)。 -/
theorem nec_p_pos (C : ℝ) (hC : 0 ≤ C) :
    ¬ ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ n : ℕ, n ≤ m → |hdev m 0 n| ≤ C * √m →
      |bterm m 0 n / gauss m 0 (hdev m 0 n) - 1| ≤ 1 / 2 := by
  rintro ⟨M, hM⟩
  have hh : hdev M 0 0 = 0 := by unfold hdev; simp
  have h := hM M le_rfl 0 (Nat.zero_le M) (by rw [hh, abs_zero]; positivity)
  have hg : gauss M 0 (hdev M 0 0) = 0 := by unfold gauss mpq q; simp
  rw [hg, div_zero] at h
  norm_num at h

/-! ## §6 範囲の条件 |h| ≤ C√m を落とした文は偽 -/

/-- p = 1/2、n = m (h = −m/2) での比の値: √(πm/2)·(e^{1/2}/2)^m。 -/
theorem ratio_half_top (m : ℕ) (hm : 0 < m) :
    bterm m (1 / 2) m / gauss m (1 / 2) (hdev m (1 / 2) m)
      = √(π * m / 2) * (exp (1 / 2) / 2) ^ m := by
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have hb : bterm m (1 / 2) m = (1 / 2) ^ m := by unfold bterm; simp
  have hh : hdev m (1 / 2) m = -((m : ℝ) / 2) := by unfold hdev; ring
  have hv : mpq m (1 / 2) = (m : ℝ) / 4 := by unfold mpq q; ring
  have e1 : 2 * π * ((m : ℝ) / 4) = π * m / 2 := by ring
  have e2 : -((-((m : ℝ) / 2)) ^ 2) / (2 * ((m : ℝ) / 4)) = -((m : ℝ) / 2) := by
    field_simp; ring
  have e3 : (m : ℝ) * (1 / 2) = (m : ℝ) / 2 := by ring
  have hs : √(π * m / 2) ≠ 0 := by positivity
  have he : exp ((m : ℝ) / 2) ≠ 0 := (exp_pos _).ne'
  rw [hb, hh]
  unfold gauss
  rw [hv, e1, e2, div_pow (exp (1 / 2)), ← Real.exp_nat_mul, e3, Real.exp_neg, one_div, inv_pow]
  field_simp

/-- 範囲の条件を落として n ≤ m の全体にした文は偽 (p = 1/2、n = m で比 → 0)。 -/
theorem nec_range :
    ¬ ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ n : ℕ, n ≤ m →
      |bterm m (1 / 2) n / gauss m (1 / 2) (hdev m (1 / 2) n) - 1| ≤ 1 / 2 := by
  rintro ⟨M, hM⟩
  have hc0 : 0 < exp (1 / 2) / 2 := by positivity
  have hc1 : exp (1 / 2) / 2 < 1 := by
    have h1 : exp (1 / 2) ^ 2 < 2 ^ 2 := by
      rw [sq, ← Real.exp_add]
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    have h2 : exp (1 / 2) < 2 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) h1
    linarith
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
    (show |exp (1 / 2) / 2| < 1 by rw [abs_of_pos hc0]; exact hc1)
  obtain ⟨m, hm1, hm2⟩ := ((ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).and
    (eventually_ge_atTop (max M 1))).exists
  have hmM : M ≤ m := le_trans (le_max_left _ _) hm2
  have hm0 : 0 < m := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hm2)
  have hMr : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have h := hM m hmM m le_rfl
  rw [ratio_half_top m hm0] at h
  have hsq : √(π * m / 2) ≤ 2 * m := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have := Real.pi_le_four
    nlinarith
  have hpow : 0 ≤ (exp (1 / 2) / 2) ^ m := by positivity
  have hle : √(π * m / 2) * (exp (1 / 2) / 2) ^ m ≤ 2 * m * (exp (1 / 2) / 2) ^ m :=
    mul_le_mul_of_nonneg_right hsq hpow
  rw [pow_one] at hm1
  have h3 := (abs_le.mp h).1
  linarith

end TP29

/-! # 文の一致と依存公理の検査 -/

open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  let some a := env.find? ``TP29.local_de_moivre_laplace | throwError "not found"
  let some b := env.find? ``KeynesXXIXb.ax_stirling_approx | throwError "not found"
  let some c := env.find? ``KeynesXXIXb.th_29_012 | throwError "not found"
  let some d := env.find? ``TP29.th_29_012_proved | throwError "not found"
  -- 型が構文上 (定義の展開なしに) 外部公理 ax_stirling_approx の型と一致する
  unless a.type == b.type do
    throwError "local_de_moivre_laplace の文が ax_stirling_approx の型と構文上一致しない"
  unless d.type == c.type do
    throwError "th_29_012_proved の文が th_29_012 の型と構文上一致しない"
  -- ax_stirling_approx は公理として宣言されている (定理ではない)
  unless b matches .axiomInfo _ do
    throwError "ax_stirling_approx が公理でない"
  -- 依存公理は Lean の標準の 3 つだけ
  for nm in [``TP29.local_de_moivre_laplace, ``TP29.th_29_012_proved, ``TP29.tendsto_ratio,
      ``TP29.ratio_eq, ``TP29.nec_p_lt_one, ``TP29.nec_p_pos, ``TP29.nec_range] do
    let axs ← Lean.collectAxioms nm
    for ax in axs do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{nm} が標準の 3 つ以外の公理 {ax} に依存している"
  -- phase14b の th_29_012 のほうは外部公理に依存している (比べる相手の確認)
  let axs ← Lean.collectAxioms ``KeynesXXIXb.th_29_012
  unless axs.contains ``KeynesXXIXb.ax_stirling_approx do
    throwError "th_29_012 が ax_stirling_approx に依存していない"

/-! # 監査クエリ (判定数には数えない) -/

#print axioms TP29.abs_log_one_add_sub_le
#print axioms TP29.abs_phi_le
#print axioms TP29.ratio_eq
#print axioms TP29.tendsto_ratio
#print axioms TP29.local_de_moivre_laplace
#print axioms TP29.th_29_012_proved
#print axioms TP29.nec_p_lt_one
#print axioms TP29.nec_p_pos
#print axioms TP29.ratio_half_top
#print axioms TP29.nec_range
#print axioms KeynesXXIXb.th_29_012
