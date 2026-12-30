/-
# others/tp15x17/statement_check_10j_listed.lean — derive_from_listed_items_10l の写し (2)・(3)・(9) と phase10j の照合 (B96)

**比較用 (derive_from_listed_items_10l.lean の付属)。台帳の行は無く、判定数にも数えない。**
phase10j と phase10l は同じ名前 `KeynesI.IProp` … をそれぞれ公理として宣言するので、一つのファイルで
同時に import できない。derive_from_listed_items_10l.lean (phase10l の側) は、phase10l に宣言が無い
項目 (2)・(3)・(9) の言明を写して仮定に置いている (`TP15x17.Listed.St_2`・`St_3`・`St_9`)。ここでは
同じ文の言明を phase10j の上で書き、それが台帳の定理 th_13_r021・th_13_r022・th_13_r057 の型と構文上
(定義の展開なしに) 一致することを確かめる。二つのファイルの文が同じであることは、型の構造の
ハッシュ値 (`Expr.hash`; 束縛変数の名前によらない) を両方のファイルで同じ定数と突き合わせて確かめる
(構文上の一致そのものの検査ではない)。
-/

import phases.keynes_part_ii_phase10j

namespace TP15x17.Listed.Check10j

open KeynesI

/-- derive_from_listed_items_10l.lean の `St_2` と同じ文。証明は phase10j の th_13_r021 そのもの。 -/
theorem st_2 : ∀ (a h : IProp), PrI a h < 1 ∨ PrI a h = 1 := th_13_r021

/-- `St_3` と同じ文。証明は phase10j の th_13_r022 そのもの。 -/
theorem st_3 : ∀ (a h : IProp), PrI a h > 0 ∨ PrI a h = 0 := th_13_r022

/-- `St_9` と同じ文。証明は phase10j の th_13_r057 そのもの。 -/
theorem st_9 : ∀ (a b h : IProp), Cons h → PrI a h = 1 → Cons (iand b h) →
    PrI a (iand b h) = 1 := th_13_r057

end TP15x17.Listed.Check10j

open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  -- 型が構文上一致し、ハッシュ値が derive_from_listed_items_10l.lean の定数と一致する
  for (m, n, hsh) in [(``TP15x17.Listed.Check10j.st_2, ``KeynesI.th_13_r021, (3293845538 : UInt64)),
      (``TP15x17.Listed.Check10j.st_3, ``KeynesI.th_13_r022, 3148093735),
      (``TP15x17.Listed.Check10j.st_9, ``KeynesI.th_13_r057, 185583572)] do
    let some a := env.find? m | throwError "not found"
    let some b := env.find? n | throwError "not found"
    unless a.type == b.type do
      throwError "{m} の文が {n} の型と構文上一致しない"
    unless b.type.hash == hsh do
      throwError "{n} の型のハッシュ値 {b.type.hash} が derive_from_listed_items_10l.lean の定数 {hsh} と違う"

/-! # 監査クエリ (判定数には数えない) -/

#print axioms KeynesI.th_13_r021
#print axioms KeynesI.th_13_r022
#print axioms KeynesI.th_13_r057
