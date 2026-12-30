/-
# others/tp14/statement_check_10j.lean — derive_from_listed_items_10k の (8)・(19) の写しと phase10j の照合

**比較用 (derive_from_listed_items_10k.lean の付属、B95)。台帳の行は無く、判定数にも数えない。**
phase10j と phase10k は同じ名前 `KeynesI.IProp` … をそれぞれ公理として宣言するので、一つのファイルで
同時に import できない。derive_from_listed_items_10k.lean (phase10k の側) は、第 13 章 (8) (folio 140、
台帳 ch13-049〜051) と (19) (folio 142、台帳 ch13-138) の言明を写して仮定に置いている
(`TP14.Derive.Stmt8a`・`Stmt8b`・`Stmt19`)。ここでは phase10j の定理 th_13_r050・th_13_r051・th_13_r138 の
型の構造のハッシュ値 (`Expr.hash`; 束縛変数の名前によらない) を、derive_from_listed_items_10k.lean の
末尾の run_cmd と同じ定数と突き合わせる。**型のハッシュ値でつなぐやり方で、構文上の一致そのものの
検査ではない** (二つの側の型を直接比べてはいない。片側の文だけが変われば落ちる)。
-/

import phases.keynes_part_ii_phase10j

open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  for (n, hsh) in [(``KeynesI.th_13_r050, (1990290077 : UInt64)),
      (``KeynesI.th_13_r051, 3043767899), (``KeynesI.th_13_r138, 2689996362)] do
    let some c := env.find? n | throwError "{n} が無い"
    unless c.type.hash == hsh do
      throwError "{n} の型のハッシュ値 {c.type.hash} が derive_from_listed_items_10k.lean の定数 {hsh} と違う"

/-! # 監査クエリ (判定数には数えない) -/

#print axioms KeynesI.th_13_r050
#print axioms KeynesI.th_13_r051
#print axioms KeynesI.th_13_r138
