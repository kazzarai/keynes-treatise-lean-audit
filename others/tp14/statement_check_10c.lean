/-
# others/tp14/statement_check_10c.lean — derive_from_listed_items_10k の (44)・(24.4) 第 1 行の写しと phase10c の照合

**比較用 (derive_from_listed_items_10k.lean の付属、B95)。台帳の行は無く、判定数にも数えない。**
phase10c と phase10k は同じ名前 `KeynesI.IProp` … をそれぞれ公理として宣言するので、一つのファイルで
同時に import できない。derive_from_listed_items_10k.lean (phase10k の側) は、第 14 章 (44) (folio 151、
台帳 ch14-152〜154) と (24.4) 第 1 行 (folio 145、台帳 ch14-015) の言明と、(44) に出る定義 `coef1` を
写している (`TP14.Derive.Stmt44a`・`Stmt44b`・`Stmt44c`・`Stmt24_4_line1`、`KeynesI.coef1`)。ここでは
phase10c の定理 th_14_r152・th_14_r153・th_14_r154・th_14_r015 の型と、定義 coef1 の値の、構造の
ハッシュ値 (`Expr.hash`; 束縛変数の名前によらない) を、derive_from_listed_items_10k.lean の末尾の
run_cmd と同じ定数と突き合わせる。**型のハッシュ値でつなぐやり方で、構文上の一致そのものの検査では
ない** (二つの側の型を直接比べてはいない。片側の文だけが変われば落ちる)。
-/

import phases.keynes_part_ii_phase10c

open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  for (n, hsh) in [(``KeynesI.th_14_r152, (1683039966 : UInt64)),
      (``KeynesI.th_14_r153, 2209064195), (``KeynesI.th_14_r154, 1907673120),
      (``KeynesI.th_14_r015, 2404091767)] do
    let some c := env.find? n | throwError "{n} が無い"
    unless c.type.hash == hsh do
      throwError "{n} の型のハッシュ値 {c.type.hash} が derive_from_listed_items_10k.lean の定数 {hsh} と違う"
  let some c := env.find? ``KeynesI.coef1 | throwError "coef1 が無い"
  let some v := c.value? | throwError "coef1 に値が無い"
  unless v.hash == (4226100773 : UInt64) do
    throwError "coef1 の値のハッシュ値 {v.hash} が derive_from_listed_items_10k.lean の定数と違う"

/-! # 監査クエリ (判定数には数えない) -/

#print axioms KeynesI.th_14_r152
#print axioms KeynesI.th_14_r153
#print axioms KeynesI.th_14_r154
#print axioms KeynesI.th_14_r015
