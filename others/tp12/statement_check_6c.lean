/-
# others/tp12/statement_check_6c.lean — axiom_iii_comm_assoc の式の写しと phase6c の照合 (B84)

**比較用 (axiom_iii_comm_assoc.lean の付属)。台帳の行は無く、判定数にも数えない。**
axiom_iii_comm_assoc.lean は Mathlib だけを import し、phase6c の `Form`・`evalB`・`Taut` を
写して使っている。ここでは phase6c を import し、写しが phase6c のものと対応すること
(構成子ごとの行き来、真理値の計算の一致、恒真式であることの一致) を確かめ、一括の定理を
phase6c の `KeynesI.Taut` で述べ直す。phase6c の公理 (`KeynesI.ax_iii_taut` ほか) は
どの定理にも使わない (末尾の `#print axioms`)。
-/

import phases.keynes_part_ii_phase6c
import others.tp12.axiom_iii_comm_assoc

namespace TP12.CommAssoc.Check6c

open TP12.CommAssoc

/-- phase6c の式を写しの式へ。 -/
def ofK : KeynesI.Form → Form
  | .var n    => .var n
  | .tru      => .tru
  | .fls      => .fls
  | .conj f g => .conj (ofK f) (ofK g)
  | .disj f g => .disj (ofK f) (ofK g)
  | .neg f    => .neg (ofK f)
  | .iffF f g => .iffF (ofK f) (ofK g)

/-- 写しの式を phase6c の式へ。 -/
def toK : Form → KeynesI.Form
  | .var n    => .var n
  | .tru      => .tru
  | .fls      => .fls
  | .conj f g => .conj (toK f) (toK g)
  | .disj f g => .disj (toK f) (toK g)
  | .neg f    => .neg (toK f)
  | .iffF f g => .iffF (toK f) (toK g)

theorem toK_ofK (f : KeynesI.Form) : toK (ofK f) = f := by
  induction f with
  | var n => rfl
  | tru => rfl
  | fls => rfl
  | conj f g ihf ihg => simp only [ofK, toK, ihf, ihg]
  | disj f g ihf ihg => simp only [ofK, toK, ihf, ihg]
  | neg f ih => simp only [ofK, toK, ih]
  | iffF f g ihf ihg => simp only [ofK, toK, ihf, ihg]

theorem ofK_toK (f : Form) : ofK (toK f) = f := by
  induction f with
  | var n => rfl
  | tru => rfl
  | fls => rfl
  | conj f g ihf ihg => simp only [ofK, toK, ihf, ihg]
  | disj f g ihf ihg => simp only [ofK, toK, ihf, ihg]
  | neg f ih => simp only [ofK, toK, ih]
  | iffF f g ihf ihg => simp only [ofK, toK, ihf, ihg]

/-- 真理値の計算は一致する。 -/
theorem evalB_ofK (v : ℕ → Bool) (f : KeynesI.Form) : evalB v (ofK f) = KeynesI.evalB v f := by
  induction f with
  | var n => rfl
  | tru => rfl
  | fls => rfl
  | conj f g ihf ihg => simp only [ofK, evalB, KeynesI.evalB, ihf, ihg]
  | disj f g ihf ihg => simp only [ofK, evalB, KeynesI.evalB, ihf, ihg]
  | neg f ih => simp only [ofK, evalB, KeynesI.evalB, ih]
  | iffF f g ihf ihg => simp only [ofK, evalB, KeynesI.evalB, ihf, ihg]

/-- 恒真式であることは一致する (phase6c の式の側から)。 -/
theorem taut_ofK (f : KeynesI.Form) : Taut (ofK f) ↔ KeynesI.Taut f := by
  constructor
  · intro h v
    rw [← evalB_ofK]; exact h v
  · intro h v
    rw [evalB_ofK]; exact h v

/-- 恒真式であることは一致する (写しの式の側から)。 -/
theorem taut_toK (f : Form) : KeynesI.Taut (toK f) ↔ Taut f := by
  rw [← taut_ofK, ofK_toK]

/-- **一括の定理を phase6c の `Taut` で述べた形**: `ax_iii_taut` が受け取る条件
`KeynesI.Taut f` を満たす式は、印刷の 4 本 + 和の交換 + 和の結合を満たすどの構造でも
e + ē に等しい。 -/
theorem taut_top_6c {α : Type*} (S : Pr4CA α) (e : α) (env : ℕ → α) (f : KeynesI.Form)
    (ht : KeynesI.Taut f) :
    S.interp (S.add e (S.neg e)) env (ofK f) = S.add e (S.neg e) :=
  S.taut_top e env (ofK f) ((taut_ofK f).mpr ht)

/-- phase6c の `subst_taut` が受け取る条件 `KeynesI.Taut (iffF f g)` を満たす f、g の読みは、
印刷の 4 本 + 和の交換 + 和の結合を満たすどの構造でも等しい。 -/
theorem subst_6c {α : Type*} (S : Pr4CA α) (e : α) (env : ℕ → α) (f g : KeynesI.Form)
    (ht : KeynesI.Taut (KeynesI.Form.iffF f g)) :
    S.interp (S.add e (S.neg e)) env (ofK f) = S.interp (S.add e (S.neg e)) env (ofK g) :=
  S.holds_of_taut e env (.su (ofK f) (ofK g)) ((taut_ofK (KeynesI.Form.iffF f g)).mpr ht)

end TP12.CommAssoc.Check6c

/-! # 監査クエリ (判定数には数えない) -/

#print axioms TP12.CommAssoc.Check6c.taut_ofK
#print axioms TP12.CommAssoc.Check6c.taut_toK
#print axioms TP12.CommAssoc.Check6c.taut_top_6c
#print axioms TP12.CommAssoc.Check6c.subst_6c
