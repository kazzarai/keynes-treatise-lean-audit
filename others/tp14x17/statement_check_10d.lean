/-
# others/tp14x17/statement_check_10d.lean — phase16a の (56) の行と phase10d の照合

**比較用 (inverse_probability.lean の付属)。台帳の行は無く、判定数にも数えない。**
phase10d と phase16a は同じ名前 `KeynesI.IProp` … をそれぞれ公理として宣言するので、一つのファイルで
同時に import できない。inverse_probability.lean (phase16a の側) は、第 17 章 (56) の二つの行を
phase16a の定理で引いている: ch17-018「a₁/eh = c₁p₁/u and a₂/eh = c₂p₂/u」(th_17_56_l018_i) と
ch17-004「u = c₁p₁ + c₂p₂」(th_17_56_l004_i)。台帳はこの二行を phase10d の th_17_56_l018・
th_17_56_l004 にも対応させている。ここでは**同じ文**の言明を phase10d の上で書き、それが phase10d の
定理そのもので閉じること、型が構文上一致することを確かめる。phase16a の定理と文が同じであることは、
型の構造のハッシュ値 (`Expr.hash`; 束縛変数の名前によらない) を両方のファイルで同じ定数と突き合わせて
確かめる。
-/

import phases.keynes_part_ii_phase10d

namespace TP14x17.Check10d

open KeynesI

/-- phase16a の th_17_56_l018_i (inverse_probability.lean の inverse_l018) と同じ文。証明は
phase10d の th_17_56_l018 そのもの。 -/
theorem inverse_l018 (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hu0 : u ≠ 0) :
    PrI a₁ (iand e h) = c₁ * p₁ / u ∧ PrI a₂ (iand e h) = c₂ * p₂ / u :=
  th_17_56_l018 a₁ a₂ e h c₁ c₂ p₁ p₂ u hc₁ hc₂ hp₁ hp₂ hu hu0

/-- phase16a の th_17_56_l004_i と同じ文。証明は phase10d の th_17_56_l004 そのもの。 -/
theorem excl_l004 (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0)
    (hexcl : PrI (iand a₁ a₂) h = 0) :
    u = c₁ * p₁ + c₂ * p₂ :=
  th_17_56_l004 a₁ a₂ e h c₁ c₂ p₁ p₂ u hc hc₁ hc₂ hp₁ hp₂ hu hexh hexcl

end TP14x17.Check10d

open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  -- 型が構文上 (定義の展開なしに) 一致し、ハッシュ値が inverse_probability.lean の定数と一致する
  for (m, n, hsh) in [(``TP14x17.Check10d.inverse_l018, ``KeynesI.th_17_56_l018, (664078538 : UInt64)),
      (``TP14x17.Check10d.excl_l004, ``KeynesI.th_17_56_l004, 3307360810)] do
    let some a := env.find? m | throwError "not found"
    let some b := env.find? n | throwError "not found"
    unless a.type == b.type do
      throwError "{m} の文が {n} の型と構文上一致しない"
    unless b.type.hash == hsh do
      throwError "{n} の型のハッシュ値 {b.type.hash} が inverse_probability.lean の定数 {hsh} と違う"

/-! # 監査クエリ (判定数には数えない) -/

#print axioms KeynesI.th_17_56_l018
#print axioms KeynesI.th_17_56_l004
#print axioms TP14x17.Check10d.inverse_l018
#print axioms TP14x17.Check10d.excl_l004
