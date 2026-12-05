/-
# others/tp15x17/statement_check_16a_from55.lean — interval_from_ch15_55 の言明と th_17_56_1_i の照合

**比較用 (interval_from_ch15_55.lean の付属、B68)。台帳の行は無く、判定数にも数えない。**
phase10e と phase16a は同じ名前 `KeynesI.IProp` … をそれぞれ公理として宣言するので、
一つのファイルで同時に import できない。そこで interval_from_ch15_55.lean (phase10e を import)
の定理 TP15x17.From55.interval_56_1_from_55 と**同じ文**の言明を、ここでは phase16a の上で書き、
それが th_17_56_1_i そのもので閉じることを確かめる (B57 の statement_check_16a.lean と同じ
やり方)。二つの phase の公理の宣言は注釈を除いて同一 (phase10e は ax_vii_i を 1 本余分に
持つが、interval_56_1_from_55 は使わない)。
-/

import phases.keynes_part_ii_phase16a_boole_challenge

namespace TP15x17.From55.Check16a

open KeynesI

/-- interval_from_ch15_55.lean の interval_56_1_from_55 と同じ文の言明 (前提・結論とも)。証明は
phase16a の th_17_56_1_i そのもの: 型が文と一致しなければ elaboration が落ちる。 -/
theorem interval_56_1_from_55 (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    max (c₁ * p₁) (c₂ * p₂) ≤ u
      ∧ u ≤ min (c₁ * p₁ + c₂ * p₂) (min (1 - c₁ * (1 - p₁)) (1 - c₂ * (1 - p₂))) :=
  th_17_56_1_i a₁ a₂ e h c₁ c₂ p₁ p₂ u hc hc₁ hc₂ hp₁ hp₂ hu hexh

end TP15x17.From55.Check16a

open Lean Elab Command in
run_cmd liftCoreM do
  -- 型が構文上 (定義の展開なしに) th_17_56_1_i の型と一致する
  let env ← getEnv
  let some a := env.find? ``TP15x17.From55.Check16a.interval_56_1_from_55
    | throwError "not found"
  let some b := env.find? ``KeynesI.th_17_56_1_i | throwError "not found"
  unless a.type == b.type do
    throwError "interval_56_1_from_55 の文が th_17_56_1_i の型と構文上一致しない"

/-! # 監査クエリ (判定数には数えない) -/

#print axioms KeynesI.th_17_56_1_i
#print axioms TP15x17.From55.Check16a.interval_56_1_from_55
