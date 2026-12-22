/-
# others/tp15x17/statement_check_16a_from57_2.lean — limits_57_2_from_55 の n = 2 の言明と th_17_56_1_i の照合

**比較用 (limits_57_2_from_55.lean の付属、B85)。台帳の行は無く、判定数にも数えない。**
phase10l と phase16a は同じ名前 `KeynesI.IProp` … をそれぞれ公理として宣言するので、一つの
ファイルで同時に import できない。そこで limits_57_2_from_55.lean (phase10l を import) の定理
TP15x17.Lim57.From55.interval_56_1_from_57_2 ((57.2) の定理に n = 2 を入れたもの) と**同じ文**の
言明を、ここでは phase16a の上で書き、それが th_17_56_1_i そのもので閉じること、型が構文上
(定義の展開なしに) 一致することを確かめる (B57 の statement_check_16a.lean、B68 の
statement_check_16a_from55.lean と同じやり方)。

あわせて、型の構造のハッシュ値 (`Expr.hash`; 束縛変数の名前によらない) を
limits_57_2_from_55.lean の末尾の run_cmd と同じ定数 3584983811 と突き合わせる (B77 の
やり方)。**型のハッシュ値でつなぐやり方は、構文上の一致そのものの検査ではない** (二つの側の型を
直接比べてはいない。片側の文だけが変われば落ちる、という検査である)。

なお phase16a の側では、同じ特殊化を構造の上で直接示してある: limits_57_2_sharp.lean の
stmt56_1_from_57_2 (lim57_2_of_data に n := 2 を入れると phase16a の `Stmt56_1` が出る)。
-/

import phases.keynes_part_ii_phase16a_boole_challenge

namespace TP15x17.Lim57.Check16a

open KeynesI

/-- limits_57_2_from_55.lean の interval_56_1_from_57_2 と同じ文の言明 (前提・結論とも)。証明は
phase16a の th_17_56_1_i そのもの: 型が文と一致しなければ elaboration が落ちる。 -/
theorem interval_56_1_from_57_2 (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    max (c₁ * p₁) (c₂ * p₂) ≤ u
      ∧ u ≤ min (c₁ * p₁ + c₂ * p₂) (min (1 - c₁ * (1 - p₁)) (1 - c₂ * (1 - p₂))) :=
  th_17_56_1_i a₁ a₂ e h c₁ c₂ p₁ p₂ u hc hc₁ hc₂ hp₁ hp₂ hu hexh

end TP15x17.Lim57.Check16a

open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  let some a := env.find? ``TP15x17.Lim57.Check16a.interval_56_1_from_57_2
    | throwError "not found"
  let some b := env.find? ``KeynesI.th_17_56_1_i | throwError "not found"
  -- 型が構文上 (定義の展開なしに) th_17_56_1_i の型と一致する
  unless a.type == b.type do
    throwError "interval_56_1_from_57_2 の文が th_17_56_1_i の型と構文上一致しない"
  -- th_17_56_1_i の型のハッシュ値が limits_57_2_from_55.lean の定数と一致する
  unless b.type.hash == (3584983811 : UInt64) do
    throwError "th_17_56_1_i の型のハッシュ値 {b.type.hash} が limits_57_2_from_55.lean の定数と違う"

/-! # 監査クエリ (判定数には数えない) -/

#print axioms KeynesI.th_17_56_1_i
#print axioms TP15x17.Lim57.Check16a.interval_56_1_from_57_2
