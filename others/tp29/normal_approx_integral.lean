/-
# others/tp29 — 第 XXIX 章の外部公理 ax_normal_approx (積分形の de Moivre–Laplace 定理) を Mathlib から証明する (B94)
#
# Keynes の式の検証そのものではなく、報告者が足した定理。台帳 docs/全数台帳 に対応する行は無く、判定数にも数えない。
# phase14b (第 XXIX 章 §2、folio 339) が外部公理として置いている
#   ax_normal_approx : p ∈ (0, 1)、γ > 0 のとき |n − mp| < √(2mpq) γ の確率は m → ∞ で Θ(γ) に近づく
# と同じ文の定理 normal_approx_integral を、Mathlib の中心極限定理
#   ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum
# から証明する。phase14b・phase15b・phase16c・台帳は変えていない (公理を定理に置き換えるかどうかは別の依頼)。
#
# ## 原典 (folio 339、§2)
#   「The probability that the divergence h … will be less than some given quantity a is, therefore,
#    1/√(2πmpq) ∫_{−a}^{+a} e^{−z²/2mpq} dz. If we put z/√(2mpq) = t, this is equal to
#    2/√π ∫_0^{a/√(2mpq)} e^{−t²} dt. Thus, if we write a = √(2mpq) γ, the probability that the number of
#    occurrences will lie between mp + √(2mpq) γ and mp − √(2mpq) γ is measured by 2/√π ∫_0^γ e^{−t²} dt.」
#
# ## 証明の段
#   § 1  1 回の試行の値を (生起の回数 − p)/√(pq) に取った法則 trialLaw p (生起のとき q/√(pq)、確率 p;
#        不生起のとき −p/√(pq)、確率 q)。平均 0、二乗の平均 1、特性関数。
#   § 2  独立な試行の列: 無限積 seqLaw p := Measure.infinitePi (fun _ => trialLaw p)、k 番目の値 ω ↦ ω k。
#        独立 (ProbabilityTheory.iIndepFun_infinitePi)、同じ法則 (Measure.infinitePi_map_eval)。
#   § 3  m 回の和の法則は、値 (n − mp)/√(pq) に重み bterm m p n を置いた countLaw m p に等しい。
#        両方の特性関数が (p + q)^m の展開 (add_pow) で一致し、MeasureTheory.Measure.ext_of_charFun で法則が一致する。
#   § 4  (√m)⁻¹ · 和 が開区間 (−√2 γ, √2 γ) に入る確率は probWithin m p (√(2mpq) γ) (m ≥ 1)。
#   § 5  標準の正規の法則 gaussianReal 0 1 がその開区間に与える確率は Θ γ (phase14b の th_29_024_v を v = 1 で使う)。
#   § 6  中心極限定理 (法則の収束) と、端の 2 点が極限の法則で確率 0 であること
#        (ProbabilityTheory.noAtoms_gaussianReal) から、区間の確率の収束
#        (MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto')。
#
# ## 文の一致と依存公理
#   phase14b を import し、末尾の run_cmd で normal_approx_integral の型と KeynesXXIXb.ax_normal_approx の型が
#   構文上 (定義の展開なしに) 一致すること、依存公理が Lean 標準の 3 本だけであること
#   (ax_normal_approx・ax_stirling_approx に依らないこと) を検査する。
#   phase15b・phase16c の再掲との一致は付属の normal_approx_restatements.lean。
#
# ## 前提を外した文 (§ 7)
#   p < 1 を外すと偽になる例は phase14b の nec_ax_normal_approx_p1 (p = 1)。本ファイルでは、0 < p を外すと偽になる例
#   (p = 0; nec_normal_approx_p0)、γ = 0 では文が成り立つこと (normal_approx_gamma_zero)、γ < 0 では偽になること
#   (nec_normal_approx_gamma_neg) を足した。
#
# ## 実行方法
#   bash tools/check_all.sh others/tp29/normal_approx_integral.lean
-/
import Mathlib
import phases.keynes_part_v_phase14b_bernoulli_analytic

namespace TP29.NormalApprox

open Real Finset Filter Topology MeasureTheory
open KeynesXXIXb

/-! ## § 1 1 回の試行 -/

/-- √(pq)。 -/
noncomputable def sd (p : ℝ) : ℝ := √(p * q p)

theorem q_pos {p : ℝ} (hp1 : p < 1) : 0 < q p := by unfold q; linarith

theorem sd_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < sd p :=
  Real.sqrt_pos.mpr (mul_pos hp0 (q_pos hp1))

theorem sd_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : sd p ^ 2 = p * q p :=
  Real.sq_sqrt (mul_pos hp0 (q_pos hp1)).le

/-- 1 回の試行の値を (生起の回数 − p)/√(pq) に取った法則: 生起 (確率 p) で q/√(pq)、不生起 (確率 q) で −p/√(pq)。 -/
noncomputable def trialLaw (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac (q p / sd p) + ENNReal.ofReal (q p) • Measure.dirac (-p / sd p)

theorem trialLaw_prob {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : IsProbabilityMeasure (trialLaw p) := by
  constructor
  unfold trialLaw
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp0.le (q_pos hp1).le, th_29_002, ENNReal.ofReal_one]

/-- trialLaw による積分は 2 点の値の重みつきの和。 -/
theorem integral_trialLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : ℝ → E) :
    ∫ x, f x ∂(trialLaw p) = p • f (q p / sd p) + q p • f (-p / sd p) := by
  unfold trialLaw
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (q_pos hp1).le]
  · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-- 平均は 0。 -/
theorem trialLaw_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : ∫ x, x ∂(trialLaw p) = 0 := by
  rw [integral_trialLaw hp0 hp1 (fun x => x)]
  have hs := (sd_pos hp0 hp1).ne'
  simp only [smul_eq_mul]
  field_simp
  ring

/-- 二乗の平均は 1。 -/
theorem trialLaw_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : ∫ x, x ^ 2 ∂(trialLaw p) = 1 := by
  rw [integral_trialLaw hp0 hp1 (fun x => x ^ 2)]
  have hp := hp0.ne'
  have hq := (q_pos hp1).ne'
  have e1 : p * (q p ^ 2 / (p * q p)) = q p := by field_simp
  have e2 : q p * (p ^ 2 / (p * q p)) = p := by field_simp
  simp only [smul_eq_mul, div_pow, neg_pow_two, sd_sq hp0 hp1]
  rw [e1, e2]
  linarith [th_29_002 p]

/-- 特性関数。 -/
theorem charFun_trialLaw {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ) :
    charFun (trialLaw p) t
      = (p : ℂ) * Complex.exp (t * ((q p / sd p : ℝ) : ℂ) * Complex.I)
        + (q p : ℂ) * Complex.exp (t * ((-p / sd p : ℝ) : ℂ) * Complex.I) := by
  rw [charFun_apply_real,
    integral_trialLaw hp0 hp1 (fun x : ℝ => Complex.exp (t * (x : ℂ) * Complex.I))]
  exact congrArg₂ (· + ·) Complex.real_smul Complex.real_smul

/-! ## § 2 独立な試行の列 -/

/-- 独立な試行の列の法則 (無限積)。 -/
noncomputable def seqLaw (p : ℝ) : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => trialLaw p)

theorem seqLaw_prob {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : IsProbabilityMeasure (seqLaw p) := by
  haveI := trialLaw_prob hp0 hp1
  unfold seqLaw
  infer_instance

/-- k 番目の値の法則は trialLaw。 -/
theorem seqLaw_map_eval {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    (seqLaw p).map (fun ω => ω k) = trialLaw p := by
  haveI := trialLaw_prob hp0 hp1
  exact Measure.infinitePi_map_eval (fun _ : ℕ => trialLaw p) k

/-- 試行は独立。 -/
theorem seq_indep {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ProbabilityTheory.iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) => ω k) (seqLaw p) := by
  haveI := trialLaw_prob hp0 hp1
  exact ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => trialLaw p)
    (X := fun _ x => x) (fun _ => measurable_id)

/-- 試行は同じ法則に従う。 -/
theorem seq_ident {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    ProbabilityTheory.IdentDistrib (fun ω : ℕ → ℝ => ω k) (fun ω => ω 0) (seqLaw p) (seqLaw p) :=
  ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
    rw [seqLaw_map_eval hp0 hp1, seqLaw_map_eval hp0 hp1]⟩

theorem seq_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : ∫ ω, ω 0 ∂(seqLaw p) = 0 := by
  have h := integral_map (μ := seqLaw p) (φ := fun ω : ℕ → ℝ => ω 0)
    (measurable_pi_apply 0).aemeasurable (f := fun x : ℝ => x) (by fun_prop)
  rw [← h, seqLaw_map_eval hp0 hp1, trialLaw_mean hp0 hp1]

theorem seq_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : ∫ ω, (ω 0) ^ 2 ∂(seqLaw p) = 1 := by
  have h := integral_map (μ := seqLaw p) (φ := fun ω : ℕ → ℝ => ω 0)
    (measurable_pi_apply 0).aemeasurable (f := fun x : ℝ => x ^ 2) (by fun_prop)
  rw [← h, seqLaw_map_eval hp0 hp1, trialLaw_sq hp0 hp1]

/-! ## § 3 m 回の和の法則 -/

/-- 値 (n − mp)/√(pq) に重み bterm m p n を置いた法則 (n = 0, …, m)。 -/
noncomputable def countLaw (m : ℕ) (p : ℝ) : Measure ℝ :=
  ∑ n ∈ range (m + 1), ENNReal.ofReal (bterm m p n) • Measure.dirac (((n : ℝ) - m * p) / sd p)

theorem countLaw_finite (m : ℕ) (p : ℝ) : IsFiniteMeasure (countLaw m p) := by
  constructor
  unfold countLaw
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  refine ENNReal.sum_lt_top.2 (fun n _ => ?_)
  simp

theorem charFun_countLaw {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (t : ℝ) :
    charFun (countLaw m p) t
      = ∑ n ∈ range (m + 1), (bterm m p n : ℂ)
          * Complex.exp (t * ((((n : ℝ) - m * p) / sd p : ℝ) : ℂ) * Complex.I) := by
  rw [charFun_apply_real]
  unfold countLaw
  rw [integral_finset_sum_measure
    (fun n _ => (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (bterm_nonneg m hp0.le hp1.le n)]
  exact Complex.real_smul

/-- (p + q)^m の展開: 1 回の試行の特性関数の m 乗は countLaw の特性関数。 -/
theorem charFun_pow_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (t : ℝ) :
    charFun (trialLaw p) t ^ m = charFun (countLaw m p) t := by
  rw [charFun_trialLaw hp0 hp1, charFun_countLaw hp0 hp1, add_pow]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn' : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hs : ((sd p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sd_pos hp0 hp1).ne'
  rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hexp : Complex.exp ((n : ℂ) * (t * ((q p / sd p : ℝ) : ℂ) * Complex.I))
        * Complex.exp (((m - n : ℕ) : ℂ) * (t * ((-p / sd p : ℝ) : ℂ) * Complex.I))
      = Complex.exp (t * ((((n : ℝ) - m * p) / sd p : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    unfold q
    push_cast [Nat.cast_sub hn']
    field_simp
    ring
  rw [← hexp]
  unfold bterm
  push_cast
  ring

/-- m 回の和の特性関数は 1 回の試行の特性関数の m 乗 (独立性)。 -/
theorem charFun_sum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (t : ℝ) :
    charFun ((seqLaw p).map (fun ω => ∑ k ∈ range m, ω k)) t = charFun (trialLaw p) t ^ m := by
  haveI := seqLaw_prob hp0 hp1
  rw [((seq_indep hp0 hp1).restrict _).charFun_map_fun_finset_sum_eq_prod
    (X := fun (k : ℕ) (ω : ℕ → ℝ) => ω k) (fun k _ => (measurable_pi_apply k).aemeasurable)]
  simp only [Finset.prod_apply, seqLaw_map_eval hp0 hp1, Finset.prod_const, Finset.card_range]

/-- 独立な試行 m 回の和の法則は countLaw m p (二項の一般項の重み)。 -/
theorem map_sum_eq_countLaw {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    (seqLaw p).map (fun ω => ∑ k ∈ range m, ω k) = countLaw m p := by
  haveI := seqLaw_prob hp0 hp1
  haveI := countLaw_finite m p
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_sum hp0 hp1, charFun_pow_eq hp0 hp1]

/-! ## § 4 区間の確率と probWithin -/

theorem probWithin_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (a : ℝ) :
    0 ≤ probWithin m p a :=
  Finset.sum_nonneg (fun n _ => bterm_nonneg m hp0.le hp1.le n)

/-- √(2mpq) = √2 · (√m · √(pq))。 -/
theorem sqrt_two_mpq {p : ℝ} (m : ℕ) : √(2 * mpq m p) = √2 * (√(m : ℝ) * sd p) := by
  unfold mpq sd
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc, Real.sqrt_mul (Nat.cast_nonneg m)]

/-- (√m)⁻¹ · (n − mp)/√(pq) が (−√2 γ, √2 γ) に入る ⇔ |n − mp| < √(2mpq) γ (m ≥ 1)。 -/
theorem mem_Ioo_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (hm : 1 ≤ m) (γ d : ℝ) :
    (√(m : ℝ))⁻¹ * (d / sd p) ∈ Set.Ioo (-(√2 * γ)) (√2 * γ) ↔ |d| < √(2 * mpq m p) * γ := by
  have hm' : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hpos : 0 < √(m : ℝ) * sd p := mul_pos hm' (sd_pos hp0 hp1)
  have e : (√(m : ℝ))⁻¹ * (d / sd p) = d / (√(m : ℝ) * sd p) := by
    have := hm'.ne'
    have := (sd_pos hp0 hp1).ne'
    field_simp
  rw [Set.mem_Ioo, e, lt_div_iff₀ hpos, div_lt_iff₀ hpos, abs_lt, sqrt_two_mpq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- (√m)⁻¹ · (m 回の和) が開区間 (−√2 γ, √2 γ) に入る確率は probWithin m p (√(2mpq) γ)。 -/
theorem scaled_sum_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (hm : 1 ≤ m) (γ : ℝ) :
    ((seqLaw p).map (fun ω => (√(m : ℝ))⁻¹ * ∑ k ∈ range m, ω k)) (Set.Ioo (-(√2 * γ)) (√2 * γ))
      = ENNReal.ofReal (probWithin m p (√(2 * mpq m p) * γ)) := by
  have hmeas : Measurable (fun x : ℝ => (√(m : ℝ))⁻¹ * x) := by fun_prop
  have hmap : (seqLaw p).map (fun ω => (√(m : ℝ))⁻¹ * ∑ k ∈ range m, ω k)
      = (countLaw m p).map (fun x : ℝ => (√(m : ℝ))⁻¹ * x) := by
    rw [← map_sum_eq_countLaw hp0 hp1, Measure.map_map hmeas (by fun_prop)]
    rfl
  rw [hmap, Measure.map_apply hmeas measurableSet_Ioo]
  unfold countLaw probWithin
  rw [Measure.coe_finset_sum, Finset.sum_apply, Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Measure.smul_apply, Measure.dirac_apply' _ (hmeas measurableSet_Ioo), smul_eq_mul]
    have hiff := mem_Ioo_iff hp0 hp1 m hm γ ((n : ℝ) - m * p)
    by_cases h : |(n : ℝ) - m * p| < √(2 * mpq m p) * γ
    · rw [if_pos h, Set.indicator_of_mem (Set.mem_preimage.mpr (hiff.mpr h))]
      simp
    · rw [if_neg h, Set.indicator_of_notMem (fun hmem => h (hiff.mp (Set.mem_preimage.mp hmem)))]
      simp
  · intro n _
    split_ifs
    · exact bterm_nonneg m hp0.le hp1.le n
    · exact le_rfl

/-! ## § 5 標準の正規の法則の区間の確率と Θ -/

theorem Θ_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ Θ γ := by
  unfold Θ
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hγ (fun u _ => (exp_pos _).le))

/-- 標準の正規の法則が開区間 (−√2 γ, √2 γ) に与える確率は Θ γ。 -/
theorem gaussian_Ioo (γ : ℝ) (hγ : 0 < γ) :
    ProbabilityTheory.gaussianReal 0 1 (Set.Ioo (-(√2 * γ)) (√2 * γ)) = ENNReal.ofReal (Θ γ) := by
  rw [ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero]
  congr 1
  have hc : -(√2 * γ) ≤ √2 * γ := by
    have : 0 < √2 * γ := by positivity
    linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc]
  have h := th_29_024_v 1 (√2 * γ) one_pos
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [show √2 * γ / √(2 * 1) = γ by rw [mul_one]; field_simp] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  simp [ProbabilityTheory.gaussianPDFReal]

/-! ## § 6 ax_normal_approx と同じ文 -/

/-- 積分形の de Moivre–Laplace 定理 (phase14b の外部公理 ax_normal_approx と同じ文): p ∈ (0, 1)、γ > 0 なら
|n − mp| < √(2mpq) γ の確率は m → ∞ で Θ(γ) に近づく。Mathlib の中心極限定理から。 -/
theorem normal_approx_integral (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun m : ℕ => probWithin m p (√(2 * mpq m p) * γ)) atTop (𝓝 (Θ γ)) := by
  haveI := seqLaw_prob hp0 hp1
  -- 中心極限定理: (√m)⁻¹ · (m 回の和) の法則は標準の正規の法則に近づく
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum
    (P := seqLaw p) (P' := ProbabilityTheory.gaussianReal 0 1)
    (X := fun (k : ℕ) (ω : ℕ → ℝ) => ω k) (Y := id) ProbabilityTheory.HasLaw.id
    (seq_mean hp0 hp1) (seq_sq hp0 hp1) (seq_indep hp0 hp1) (seq_ident hp0 hp1)
  -- 区間の端の 2 点は極限の法則で確率 0
  have hlt : -(√2 * γ) < √2 * γ := by
    have : 0 < √2 * γ := by positivity
    linarith
  have hnull : ProbabilityTheory.gaussianReal 0 1 (frontier (Set.Ioo (-(√2 * γ)) (√2 * γ))) = 0 := by
    haveI := ProbabilityTheory.noAtoms_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [frontier_Ioo hlt]
    exact (Set.toFinite _).measure_zero _
  have key := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hclt.tendsto
    (E := Set.Ioo (-(√2 * γ)) (√2 * γ)) (by simpa using hnull)
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at key
  rw [gaussian_Ioo γ hγ] at key
  have key2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp key
  rw [ENNReal.toReal_ofReal (Θ_nonneg hγ.le)] at key2
  refine key2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Function.comp_apply, scaled_sum_Ioo hp0 hp1 m hm γ,
    ENNReal.toReal_ofReal (probWithin_nonneg hp0 hp1 m _)]

/-! ## § 7 前提を外した文 -/

/-- γ ≤ 0 のとき、|n − mp| < √(2mpq) γ をみたす n は無く、確率はどの m でも 0。 -/
theorem probWithin_of_gamma_nonpos (m : ℕ) (p γ : ℝ) (hγ : γ ≤ 0) :
    probWithin m p (√(2 * mpq m p) * γ) = 0 := by
  unfold probWithin
  rw [Finset.filter_false_of_mem]
  · simp
  · intro n _
    exact not_lt.mpr ((mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hγ).trans (abs_nonneg _))

/-- γ = 0 では、文は p の範囲によらず成り立つ (両辺とも 0)。 -/
theorem normal_approx_gamma_zero (p : ℝ) :
    Tendsto (fun m : ℕ => probWithin m p (√(2 * mpq m p) * 0)) atTop (𝓝 (Θ 0)) := by
  have h0 : Θ 0 = 0 := by simp [Θ]
  simp only [probWithin_of_gamma_nonpos _ p 0 le_rfl, h0]
  exact tendsto_const_nhds

/-- γ < 0 では文は偽: 左辺はどの m でも 0、Θ(γ) < 0。 -/
theorem nec_normal_approx_gamma_neg (p γ : ℝ) (hγ : γ < 0) :
    ¬ Tendsto (fun m : ℕ => probWithin m p (√(2 * mpq m p) * γ)) atTop (𝓝 (Θ γ)) := by
  intro h
  simp only [probWithin_of_gamma_nonpos _ p γ hγ.le] at h
  have h0 : Θ 0 = 0 := by simp [Θ]
  have := tendsto_nhds_unique tendsto_const_nhds h
  have hlt := Θ_strictMono hγ
  linarith

/-- 前提 0 < p は外せない: p = 0 なら mpq = 0 で、|n| < 0 となる n は無いので左辺はどの m でも 0、
一方 Θ(γ) > 0 (γ > 0)。 -/
theorem nec_normal_approx_p0 (γ : ℝ) (hγ : 0 < γ) :
    (∀ m : ℕ, probWithin m 0 (√(2 * mpq m 0) * γ) = 0) ∧
    ¬ Tendsto (fun m : ℕ => probWithin m 0 (√(2 * mpq m 0) * γ)) atTop (𝓝 (Θ γ)) := by
  have h0 : ∀ m : ℕ, probWithin m 0 (√(2 * mpq m 0) * γ) = 0 := by
    intro m
    have hv : mpq m 0 = 0 := by unfold mpq; ring
    unfold probWithin
    simp only [hv, mul_zero, Real.sqrt_zero, zero_mul]
    rw [Finset.filter_false_of_mem]
    · simp
    · intro n _; exact not_lt.mpr (abs_nonneg _)
  refine ⟨h0, fun h => ?_⟩
  simp only [h0] at h
  have := tendsto_nhds_unique tendsto_const_nhds h
  have h00 : Θ 0 = 0 := by simp [Θ]
  have hlt := Θ_strictMono hγ
  linarith

end TP29.NormalApprox

/-! ## 文の一致と依存公理の検査 -/

open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  let some ax := env.find? ``KeynesXXIXb.ax_normal_approx
    | throwError "KeynesXXIXb.ax_normal_approx が見つからない"
  let some th := env.find? ``TP29.NormalApprox.normal_approx_integral
    | throwError "TP29.NormalApprox.normal_approx_integral が見つからない"
  -- 公理であること、定理であること
  unless ax matches .axiomInfo _ do throwError "ax_normal_approx が公理でない"
  unless th matches .thmInfo _ do throwError "normal_approx_integral が定理でない"
  -- 型が構文上一致すること (定義の展開なし)
  unless ax.type == th.type do
    throwError "normal_approx_integral の型が ax_normal_approx の型と一致しない"
  -- 依存公理は Lean 標準の 3 本だけ
  for n in [``TP29.NormalApprox.normal_approx_integral, ``TP29.NormalApprox.map_sum_eq_countLaw,
      ``TP29.NormalApprox.scaled_sum_Ioo, ``TP29.NormalApprox.gaussian_Ioo,
      ``TP29.NormalApprox.normal_approx_gamma_zero, ``TP29.NormalApprox.nec_normal_approx_gamma_neg,
      ``TP29.NormalApprox.nec_normal_approx_p0] do
    let axs ← collectAxioms n
    unless axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound) do
      throwError "{n} が Lean 標準以外の公理に依存している: {axs}"
    if axs.contains ``KeynesXXIXb.ax_normal_approx
        || axs.contains ``KeynesXXIXb.ax_stirling_approx then
      throwError "{n} が phase14b の外部公理に依存している"

/-! ## 監査クエリ (判定数には数えない) -/

#print axioms TP29.NormalApprox.trialLaw_prob
#print axioms TP29.NormalApprox.trialLaw_mean
#print axioms TP29.NormalApprox.trialLaw_sq
#print axioms TP29.NormalApprox.charFun_trialLaw
#print axioms TP29.NormalApprox.seq_indep
#print axioms TP29.NormalApprox.seq_ident
#print axioms TP29.NormalApprox.charFun_pow_eq
#print axioms TP29.NormalApprox.charFun_sum
#print axioms TP29.NormalApprox.map_sum_eq_countLaw
#print axioms TP29.NormalApprox.scaled_sum_Ioo
#print axioms TP29.NormalApprox.gaussian_Ioo
#print axioms TP29.NormalApprox.normal_approx_integral
#print axioms TP29.NormalApprox.normal_approx_gamma_zero
#print axioms TP29.NormalApprox.nec_normal_approx_gamma_neg
#print axioms TP29.NormalApprox.nec_normal_approx_p0
