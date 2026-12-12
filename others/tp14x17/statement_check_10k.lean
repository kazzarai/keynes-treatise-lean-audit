/-
# others/tp14x17/statement_check_10k.lean — inverse_probability の (38)・(38.1) の文と phase10k の照合

**比較用 (inverse_probability.lean の付属)。台帳の行は無く、判定数にも数えない。**
phase10k と phase16a は同じ名前 `KeynesI.IProp` … をそれぞれ公理として宣言するので、一つのファイルで
同時に import できない。inverse_probability.lean (phase16a の側) は、第 14 章 (38) (folio 148、台帳
ch14-102) と (38.1) (folio 148–149、台帳 ch14-106〜112) を phase16a の公理の上で述べ直している
(`TP14x17.ratio_38`・`TP14x17.bayes_38_1`)。ここでは**同じ文**の言明を phase10k の上で書き、それが
台帳の定理 th_14_r102・th_14_r112 そのもので閉じること、型が構文上一致することを確かめる。
二つのファイルの文が同じであることは、型の構造のハッシュ値 (`Expr.hash`; 束縛変数の名前によらない) を
両方のファイルで同じ定数と突き合わせて確かめる。
-/

import phases.keynes_part_ii_phase10k

namespace TP14x17.Check10k

open KeynesI

/-- inverse_probability.lean の ratio_38 と同じ文。証明は phase10k の th_14_r102 そのもの。 -/
theorem ratio_38 (a₁ a₂ b h : IProp) (hcb : Cons (iand b h)) (hc1 : Cons (iand a₁ h))
    (hc2 : Cons (iand a₂ h)) :
    PrI a₁ (iand b h) / PrI a₂ (iand b h)
      = (PrI b (iand a₁ h) / PrI b (iand a₂ h)) * (PrI a₁ h / PrI a₂ h) :=
  th_14_r102 a₁ a₂ b h hcb hc1 hc2

/-- inverse_probability.lean の bayes_38_1 と同じ文。証明は phase10k の th_14_r112 そのもの。 -/
theorem bayes_38_1 (a₁ a₂ b h : IProp) (p₁ p₂ q₁ q₂ : ℝ)
    (hp₁ : PrI a₁ h = p₁) (hp₂ : PrI a₂ h = p₂)
    (hq₁ : PrI b (iand a₁ h) = q₁) (hq₂ : PrI b (iand a₂ h) = q₂)
    (hsum : PrI a₁ (iand b h) + PrI a₂ (iand b h) = 1) (hcb : Cons (iand b h)) :
    PrI a₁ (iand b h) = p₁ * q₁ / (p₁ * q₁ + p₂ * q₂) ∧
      PrI a₂ (iand b h) = p₂ * q₂ / (p₁ * q₁ + p₂ * q₂) :=
  th_14_r112 a₁ a₂ b h p₁ p₂ q₁ q₂ hp₁ hp₂ hq₁ hq₂ hsum hcb

end TP14x17.Check10k

open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  -- 型が構文上 (定義の展開なしに) 一致し、ハッシュ値が inverse_probability.lean の定数と一致する
  for (m, n, hsh) in [(``TP14x17.Check10k.ratio_38, ``KeynesI.th_14_r102, (2817229586 : UInt64)),
      (``TP14x17.Check10k.bayes_38_1, ``KeynesI.th_14_r112, 258343337)] do
    let some a := env.find? m | throwError "not found"
    let some b := env.find? n | throwError "not found"
    unless a.type == b.type do
      throwError "{m} の文が {n} の型と構文上一致しない"
    unless b.type.hash == hsh do
      throwError "{n} の型のハッシュ値 {b.type.hash} が inverse_probability.lean の定数 {hsh} と違う"

/-! # 監査クエリ (判定数には数えない) -/

#print axioms KeynesI.th_14_r102
#print axioms KeynesI.th_14_r112
#print axioms TP14x17.Check10k.ratio_38
#print axioms TP14x17.Check10k.bayes_38_1
