/-
# others/tp15x17/statement_check_10k_listed.lean — derive_from_listed_items_10l の写し (24.1)・(24.2)・(32) と phase10k の照合 (B96)

**比較用 (derive_from_listed_items_10l.lean の付属)。台帳の行は無く、判定数にも数えない。**
phase10k と phase10l は同じ名前 `KeynesI.IProp` … をそれぞれ公理として宣言するので、一つのファイルで
同時に import できない。derive_from_listed_items_10l.lean (phase10l の側) は、phase10l に宣言が無い
項目 (24.1)・(24.2)・(32) の言明を写して仮定に置いている (`TP15x17.Listed.St_24_1`・`St_24_2`・
`St_32`)。ここでは同じ文の言明を phase10k の上で書き、それが台帳の定理 th_14_r010・th_14_r011・
th_14_r081 の型と構文上 (定義の展開なしに) 一致することを確かめる。二つのファイルの文が同じである
ことは、型の構造のハッシュ値 (`Expr.hash`; 束縛変数の名前によらない) を両方のファイルで同じ定数と
突き合わせて確かめる (構文上の一致そのものの検査ではない)。
-/

import phases.keynes_part_ii_phase10k

namespace TP15x17.Listed.Check10k

open KeynesI

/-- derive_from_listed_items_10l.lean の `St_24_1` と同じ文。証明は phase10k の th_14_r010 そのもの。 -/
theorem st_24_1 : ∀ (a b h : IProp), Cons h → PrI (iand a b) h = 0 →
    PrI (ior a b) h = PrI a h + PrI b h := th_14_r010

/-- `St_24_2` と同じ文。証明は phase10k の th_14_r011 そのもの。 -/
theorem st_24_2 : ∀ (a b h : IProp), Cons h →
    PrI (iand a b) h + PrI (iand (inot a) b) h = PrI b h := th_14_r011

/-- `St_32` と同じ文。証明は phase10k の th_14_r081 そのもの。 -/
theorem st_32 : ∀ (a h₁ h : IProp), Cons (iand h₁ h) →
    PrI a (iand h₁ h) > PrI a h → PrI h₁ (iand a h) > PrI h₁ h := th_14_r081

end TP15x17.Listed.Check10k

open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  -- 型が構文上一致し、ハッシュ値が derive_from_listed_items_10l.lean の定数と一致する
  for (m, n, hsh) in [(``TP15x17.Listed.Check10k.st_24_1, ``KeynesI.th_14_r010, (2530197356 : UInt64)),
      (``TP15x17.Listed.Check10k.st_24_2, ``KeynesI.th_14_r011, 710152737),
      (``TP15x17.Listed.Check10k.st_32, ``KeynesI.th_14_r081, 2998387705)] do
    let some a := env.find? m | throwError "not found"
    let some b := env.find? n | throwError "not found"
    unless a.type == b.type do
      throwError "{m} の文が {n} の型と構文上一致しない"
    unless b.type.hash == hsh do
      throwError "{n} の型のハッシュ値 {b.type.hash} が derive_from_listed_items_10l.lean の定数 {hsh} と違う"

/-! # 監査クエリ (判定数には数えない) -/

#print axioms KeynesI.th_14_r010
#print axioms KeynesI.th_14_r011
#print axioms KeynesI.th_14_r081
