/-
# others/tp29 — normal_approx_integral.lean の付属 (B94)
#
# 外部公理 ax_normal_approx は phase14b (名前空間 KeynesXXIXb) のほかに、phase15b (KeynesXXXb) と
# phase16c (KeynesXXIXd) に再掲されている。再掲は、定義 q・bterm・mpq・Θ・probWithin をそれぞれの名前空間に
# 写した上で述べてあるので、型は phase14b の公理の型と構文上は一致しない (定数の名前が違う)。
# ここでは三つの phase を同時に import し (名前空間が違うので同時に import できる)、
#   1. 写した定義が phase14b の定義と等しいこと (どれも rfl)、
#   2. 再掲と同じ文の定理 normal_approx_15b・normal_approx_16c (normal_approx_integral そのもので閉じる)、
#   3. その二つの定理の型が、再掲された公理の型と構文上 (定義の展開なしに) 一致すること (run_cmd)、
#   4. 依存公理が Lean 標準の 3 本だけであること (run_cmd)
# を確かめる。phase15b・phase16c・台帳は変えていない。
#
# ## 実行方法
#   bash tools/check_all.sh others/tp29/normal_approx_integral.lean others/tp29/normal_approx_restatements.lean
-/
import Mathlib
import phases.keynes_part_v_phase14b_bernoulli_analytic
import phases.keynes_part_v_phase15b_laplace
import phases.keynes_part_v_phase16c_tchebycheff
import others.tp29.normal_approx_integral

namespace TP29.NormalApprox.Restate

open Real Finset Filter Topology

/-! ## phase15b (KeynesXXXb) の写し -/

theorem q_15b : KeynesXXXb.q = KeynesXXIXb.q := rfl
theorem bterm_15b : KeynesXXXb.bterm = KeynesXXIXb.bterm := rfl
theorem mpq_15b : KeynesXXXb.mpq = KeynesXXIXb.mpq := rfl
theorem Θ_15b : KeynesXXXb.Θ = KeynesXXIXb.Θ := rfl
theorem probWithin_15b : KeynesXXXb.probWithin = KeynesXXIXb.probWithin := rfl

/-- phase15b に再掲された外部公理 ax_normal_approx と同じ文。 -/
theorem normal_approx_15b (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun m : ℕ => KeynesXXXb.probWithin m p (√(2 * KeynesXXXb.mpq m p) * γ)) atTop
      (𝓝 (KeynesXXXb.Θ γ)) := by
  rw [probWithin_15b, mpq_15b, Θ_15b]
  exact TP29.NormalApprox.normal_approx_integral p hp0 hp1 γ hγ

/-! ## phase16c (KeynesXXIXd) の写し -/

theorem q_16c : KeynesXXIXd.q = KeynesXXIXb.q := rfl
theorem bterm_16c : KeynesXXIXd.bterm = KeynesXXIXb.bterm := rfl
theorem mpq_16c : KeynesXXIXd.mpq = KeynesXXIXb.mpq := rfl
theorem Θ_16c : KeynesXXIXd.Θ = KeynesXXIXb.Θ := rfl
theorem probWithin_16c : KeynesXXIXd.probWithin = KeynesXXIXb.probWithin := rfl

/-- phase16c に再掲された外部公理 ax_normal_approx と同じ文。 -/
theorem normal_approx_16c (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun m : ℕ => KeynesXXIXd.probWithin m p (√(2 * KeynesXXIXd.mpq m p) * γ)) atTop
      (𝓝 (KeynesXXIXd.Θ γ)) := by
  rw [probWithin_16c, mpq_16c, Θ_16c]
  exact TP29.NormalApprox.normal_approx_integral p hp0 hp1 γ hγ

end TP29.NormalApprox.Restate

/-! ## 文の一致と依存公理の検査 -/

open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  for (axName, thName) in
      [(``KeynesXXXb.ax_normal_approx, ``TP29.NormalApprox.Restate.normal_approx_15b),
       (``KeynesXXIXd.ax_normal_approx, ``TP29.NormalApprox.Restate.normal_approx_16c)] do
    let some ax := env.find? axName | throwError "{axName} が見つからない"
    let some th := env.find? thName | throwError "{thName} が見つからない"
    unless ax matches .axiomInfo _ do throwError "{axName} が公理でない"
    unless th matches .thmInfo _ do throwError "{thName} が定理でない"
    -- 型が構文上一致すること (定義の展開なし)
    unless ax.type == th.type do throwError "{thName} の型が {axName} の型と一致しない"
    -- 依存公理は Lean 標準の 3 本だけ
    let axs ← collectAxioms thName
    unless axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound) do
      throwError "{thName} が Lean 標準以外の公理に依存している: {axs}"
  -- phase14b の公理の型は、再掲の公理の型と構文上は一致しない (定数の名前が違う) ことの確認
  let some a14 := env.find? ``KeynesXXIXb.ax_normal_approx | throwError "phase14b の公理が見つからない"
  let some a15 := env.find? ``KeynesXXXb.ax_normal_approx | throwError "phase15b の公理が見つからない"
  if a14.type == a15.type then
    throwError "phase14b と phase15b の公理の型が構文上一致した (想定と違う)"

/-! ## 監査クエリ (判定数には数えない) -/

#print axioms TP29.NormalApprox.Restate.probWithin_15b
#print axioms TP29.NormalApprox.Restate.normal_approx_15b
#print axioms TP29.NormalApprox.Restate.probWithin_16c
#print axioms TP29.NormalApprox.Restate.normal_approx_16c
