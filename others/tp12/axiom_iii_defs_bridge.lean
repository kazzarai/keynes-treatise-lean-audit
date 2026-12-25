/-
# others/tp12/axiom_iii_defs_bridge.lean — B83 と B84 の定義の対応 (B86)

Keynes の式の検証そのものではなく、報告者が足した定理 (台帳 docs/全数台帳 に対応する行は無い。
判定数にも数えない)。『確率論』第 12 章 §5 (folio 135) の公理 (iii.) の印刷の 4 本を、二つのファイルが
別々の構造で書いている:

    axiom_iii_printed_four.lean (B83、名前空間 `TP12`)
        `Ops`・`Printed4` (等式の形)、`PrintedRel` + `EquivCong4`・`EquivCong` (関係の形)
    axiom_iii_comm_assoc.lean (B84、名前空間 `TP12.CommAssoc`)
        `Pr4` (等式の形)、`Pr4CA` (和の交換・結合を足した形)、`Pr4Rel` (関係の形)

このファイルは二つを import し (名前空間が違うので、同時に import できる)、既存の定義を
書き換えずに、両者の対応を定理として置く。新しい `axiom` は置かない。

## 対応

* 等式の形 (§1): `Printed4 α` と `Pr4 α` は、積・和・否定をそのままに互いに作れ、往復すると元に戻る
  (`equivPr4`)。印刷の 4 本に当たる欄 `line1`〜`line4` と `iii_1`〜`iii_4` は、同じ演算についての
  同じ文である (`toPr4_lines`)。
* 関係の形 (§2): 仮定の置き方が違う。`Pr4Rel` は、E が同値関係で積・和・否定と両立すること
  ((E1)〜(E6) の六つ) を構造の欄に入れている。`PrintedRel` は印刷の 4 本だけを欄にもち、
  (E2)(E3)(E4)(E6) は別の組 `EquivCong4` (六つの組は `EquivCong`) である。
  - `Pr4Rel` からは、いつでも `PrintedRel` と `EquivCong`・`EquivCong4` が作れる
    (`ofPr4Rel`・`ofPr4Rel_equivCong`・`ofPr4Rel_equivCong4`)。
  - `PrintedRel` からは、`EquivCong4` があるときに `Pr4Rel` が作れる (`toPr4Rel`。(E1) と (E5) の
    欄は B83 の `EquivCong4.refl`・`EquivCong4.cong_add` で埋める)。往復すると元に戻る。
  - `EquivCong4` が無いと作れない: 同じ演算・同じ E をもつ `Pr4Rel` がある ⇔ `EquivCong4`
    (`exists_pr4Rel_iff`)。足りないのは (E2)(E3)(E4)(E6) で、B83 の構造 `termRel` (四つとも無い) と
    `relNoSymm`・`relNoTrans`・`relNoCongMul`・`relNoCongNeg` (一つずつ無い) が、印刷の 4 本を
    満たすが `Pr4Rel` にならない例である (`termRel_no_pr4Rel`・`rel_models_no_pr4Rel`)。
  - 同値類の上の構造は一致する: `(toPr4Rel R h).quot` と `R.quot` (を `toPr4` で写したもの) は
    同じ (`quot_agree`)。
* モデル: B84 のモデル R (`modelR`、台は `Bool`) は、B83 の `projRight` の形 (積 ab := b、
  和 a + b := b) を `Bool` の否定で取ったものである (`modelR_eq_projRight`)。B83 の `comm3`
  (台 3 点) と B84 の `modelC` (台 4 点) は別の表で、対応は付けていない。

## 対応を使った言い直し (§3)

* B83 の「印刷の 4 本だけからは交換・結合・分配・吸収が出ない」を B84 の構造 `Pr4` の言葉で:
  `printed_four_insufficient_Pr4` (関係の形 `Pr4Rel` では `printed_four_insufficient_Pr4Rel`。こちらが
  述べるのは積の交換・積の結合・分配 a(b + c) ≡ ab + ac の 3 つ)。
* B84 の「和の交換と結合を足すとブール代数」を B83 の構造 `Printed4` の言葉で:
  `printed4_boolean_of_add` (B83 §4 の仮定の形、積の交換・積の結合では `printed4_boolean_of_mul`。
  関係の形 `PrintedRel` + `EquivCong4` では、同値類の上で `printedRel_boolean_of_add`)。
* 演算だけについての言明は、どちらの構造の言葉で言っても同じ (`exists_printed4_iff_exists_pr4`)。

## 届いていない範囲

* B84 の式の読み (`Form`・`Pr4.interp`・`Use`) と B83 の項 (`Term`・`Term.eval`) の対応は付けて
  いない (`Form` の構成子は `var`・`tru`・`fls`・`conj`・`disj`・`neg`・`iffF` の七つで、`Term` の
  構成子 `var`・`mul`・`add`・`neg` に無い `tru`・`fls`・`iffF` がある。`Pr4.interp` は `tru` を
  読むための元 t を 1 つ取る)。
* `Pr4` は宇宙 u について一般、`Printed4` は `Type` の上だけなので、対応は `Type` の上で述べた。

## 実行方法
  bash tools/check_all.sh others/tp12/axiom_iii_defs_bridge.lean
-/

import others.tp12.axiom_iii_printed_four
import others.tp12.axiom_iii_comm_assoc

namespace TP12.Bridge

open TP12.CommAssoc

/-! ## §1 等式の形: `Printed4` と `Pr4` -/

/-- B83 の等式の構造から B84 の等式の構造を作る (積・和・否定はそのまま)。 -/
def toPr4 {α : Type} (P : Printed4 α) : Pr4 α where
  mul := P.mul
  add := P.add
  neg := P.neg
  iii_1 := P.line1
  iii_2 := P.line2
  iii_3 := P.line3
  iii_4 := P.line4

/-- B84 の等式の構造から B83 の等式の構造を作る (積・和・否定はそのまま)。 -/
def ofPr4 {α : Type} (S : Pr4 α) : Printed4 α where
  mul := S.mul
  add := S.add
  neg := S.neg
  line1 := S.iii_1
  line2 := S.iii_2
  line3 := S.iii_3
  line4 := S.iii_4

/-- 往復 (B83 → B84 → B83) で元に戻る。 -/
theorem ofPr4_toPr4 {α : Type} (P : Printed4 α) : ofPr4 (toPr4 P) = P := rfl

/-- 往復 (B84 → B83 → B84) で元に戻る。 -/
theorem toPr4_ofPr4 {α : Type} (S : Pr4 α) : toPr4 (ofPr4 S) = S := rfl

/-- **等式の形の対応**: `Printed4 α` と `Pr4 α` は互いに作れ、往復で元に戻る。 -/
def equivPr4 (α : Type) : Printed4 α ≃ Pr4 α where
  toFun := toPr4
  invFun := ofPr4
  left_inv := ofPr4_toPr4
  right_inv := toPr4_ofPr4

/-- 対応は積・和・否定を変えない。 -/
theorem toPr4_ops {α : Type} (P : Printed4 α) :
    (toPr4 P).mul = P.mul ∧ (toPr4 P).add = P.add ∧ (toPr4 P).neg = P.neg :=
  ⟨rfl, rfl, rfl⟩

/-- 対応は積・和・否定を変えない (逆向き)。 -/
theorem ofPr4_ops {α : Type} (S : Pr4 α) :
    (ofPr4 S).mul = S.mul ∧ (ofPr4 S).add = S.add ∧ (ofPr4 S).neg = S.neg :=
  ⟨rfl, rfl, rfl⟩

/-- **印刷の 4 本に当たる欄は互いに写る**: `Pr4` の欄 `iii_1`〜`iii_4` の文を `toPr4 P` について
書いたものは、`Printed4` の欄 `line1`〜`line4` の文を `P` について書いたものと同じ命題である。 -/
theorem toPr4_lines {α : Type} (P : Printed4 α) :
    ((∀ a b, (toPr4 P).neg ((toPr4 P).add a b) = (toPr4 P).mul ((toPr4 P).neg a) ((toPr4 P).neg b))
        = (∀ a b, P.neg (P.add a b) = P.mul (P.neg a) (P.neg b))) ∧
    ((∀ a, (toPr4 P).mul a a = a) = (∀ a, P.mul a a = a)) ∧
    ((∀ a, (toPr4 P).neg ((toPr4 P).neg a) = a) = (∀ a, P.neg (P.neg a) = a)) ∧
    ((∀ a b, (toPr4 P).add ((toPr4 P).mul a b) ((toPr4 P).mul ((toPr4 P).neg a) b) = b)
        = (∀ a b, P.add (P.mul a b) (P.mul (P.neg a) b) = b)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- 演算 (積・和・否定) だけについての言明 Q は、「`Printed4` の構造で Q を満たすものがある」と
「`Pr4` の構造で Q を満たすものがある」が同値。 -/
theorem exists_printed4_iff_exists_pr4
    (Q : (α : Type) → (α → α → α) → (α → α → α) → (α → α) → Prop) :
    (∃ (α : Type) (P : Printed4 α), Q α P.mul P.add P.neg) ↔
    (∃ (α : Type) (S : Pr4 α), Q α S.mul S.add S.neg) :=
  ⟨fun ⟨α, P, h⟩ => ⟨α, toPr4 P, h⟩, fun ⟨α, S, h⟩ => ⟨α, ofPr4 S, h⟩⟩

/-- 同じく、どの構造でも成り立つ言明について。 -/
theorem forall_printed4_iff_forall_pr4
    (Q : (α : Type) → (α → α → α) → (α → α → α) → (α → α) → Prop) :
    (∀ (α : Type) (P : Printed4 α), Q α P.mul P.add P.neg) ↔
    (∀ (α : Type) (S : Pr4 α), Q α S.mul S.add S.neg) :=
  ⟨fun H α S => H α (ofPr4 S), fun H α P => H α (toPr4 P)⟩

/-- B84 のモデル R は、B83 の `projRight` の形を `Bool` の否定で取ったものである。 -/
theorem modelR_eq_projRight :
    ofPr4 modelR = projRight (fun a : Bool => !a) (fun a => by cases a <;> rfl) := rfl

/-! ## §2 関係の形: `PrintedRel` + `EquivCong4` と `Pr4Rel` -/

/-- B84 の関係つきの構造から B83 の関係の構造を作る (演算と E はそのまま)。 -/
def ofPr4Rel {α : Type} (S : Pr4Rel α) : PrintedRel α where
  mul := S.mul
  add := S.add
  neg := S.neg
  E := S.E
  line1 := S.iii_1
  line2 := S.iii_2
  line3 := S.iii_3
  line4 := S.iii_4

/-- `Pr4Rel` の欄は (E1)〜(E6) の六つの組を与える。 -/
theorem ofPr4Rel_equivCong {α : Type} (S : Pr4Rel α) : EquivCong (ofPr4Rel S) where
  refl := S.E_refl
  symm := fun {a b} h => S.E_symm a b h
  trans := fun {a b c} h₁ h₂ => S.E_trans a b c h₁ h₂
  cong_mul := fun {a a' b b'} h₁ h₂ => S.E_mul a a' b b' h₁ h₂
  cong_add := fun {a a' b b'} h₁ h₂ => S.E_add a a' b b' h₁ h₂
  cong_neg := fun {a a'} h => S.E_neg a a' h

/-- `Pr4Rel` の欄は (E2)(E3)(E4)(E6) の四つの組を与える。 -/
theorem ofPr4Rel_equivCong4 {α : Type} (S : Pr4Rel α) : EquivCong4 (ofPr4Rel S) :=
  (ofPr4Rel_equivCong S).toFour

/-- B83 の関係の構造と四つの組 (E2)(E3)(E4)(E6) から、B84 の関係つきの構造を作る。
`Pr4Rel` の欄 `E_refl` ((E1)) と `E_add` ((E5)) は、B83 の `EquivCong4.refl`・`EquivCong4.cong_add`
(四つの組と印刷の第 1・3 行から出る) で埋める。 -/
def toPr4Rel {α : Type} (R : PrintedRel α) (h : EquivCong4 R) : Pr4Rel α where
  mul := R.mul
  add := R.add
  neg := R.neg
  E := R.E
  E_refl := h.refl
  E_symm := fun _ _ h₁ => h.symm h₁
  E_trans := fun _ _ _ h₁ h₂ => h.trans h₁ h₂
  E_mul := fun _ _ _ _ h₁ h₂ => h.cong_mul h₁ h₂
  E_add := fun _ _ _ _ h₁ h₂ => h.cong_add h₁ h₂
  E_neg := fun _ _ h₁ => h.cong_neg h₁
  iii_1 := R.line1
  iii_2 := R.line2
  iii_3 := R.line3
  iii_4 := R.line4

/-- 往復 (B83 → B84 → B83) で元に戻る。 -/
theorem ofPr4Rel_toPr4Rel {α : Type} (R : PrintedRel α) (h : EquivCong4 R) :
    ofPr4Rel (toPr4Rel R h) = R := rfl

/-- 往復 (B84 → B83 → B84) で元に戻る。 -/
theorem toPr4Rel_ofPr4Rel {α : Type} (S : Pr4Rel α) :
    toPr4Rel (ofPr4Rel S) (ofPr4Rel_equivCong4 S) = S := rfl

/-- **関係の形の対応**: `Pr4Rel α` は、「`PrintedRel α` と、その上の四つの組 `EquivCong4`」の対と
互いに作れ、往復で元に戻る。 -/
def equivPr4Rel (α : Type) : {R : PrintedRel α // EquivCong4 R} ≃ Pr4Rel α where
  toFun := fun R => toPr4Rel R.1 R.2
  invFun := fun S => ⟨ofPr4Rel S, ofPr4Rel_equivCong4 S⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- 印刷の 4 本に当たる欄は互いに写る (関係の形): `Pr4Rel` の欄 `iii_1`〜`iii_4` の文を
`toPr4Rel R h` について書いたものは、`PrintedRel` の欄 `line1`〜`line4` の文を `R` について
書いたものと同じ命題である。 -/
theorem toPr4Rel_lines {α : Type} (R : PrintedRel α) (h : EquivCong4 R) :
    ((∀ a b, (toPr4Rel R h).E ((toPr4Rel R h).neg ((toPr4Rel R h).add a b))
          ((toPr4Rel R h).mul ((toPr4Rel R h).neg a) ((toPr4Rel R h).neg b)))
        = (∀ a b, R.E (R.neg (R.add a b)) (R.mul (R.neg a) (R.neg b)))) ∧
    ((∀ a, (toPr4Rel R h).E ((toPr4Rel R h).mul a a) a) = (∀ a, R.E (R.mul a a) a)) ∧
    ((∀ a, (toPr4Rel R h).E ((toPr4Rel R h).neg ((toPr4Rel R h).neg a)) a)
        = (∀ a, R.E (R.neg (R.neg a)) a)) ∧
    ((∀ a b, (toPr4Rel R h).E
          ((toPr4Rel R h).add ((toPr4Rel R h).mul a b) ((toPr4Rel R h).mul ((toPr4Rel R h).neg a) b)) b)
        = (∀ a b, R.E (R.add (R.mul a b) (R.mul (R.neg a) b)) b)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **出ない向きに足りないもの**: 印刷の 4 本を満たす関係の構造 R について、同じ演算・同じ E を
もつ `Pr4Rel` がある ⇔ R が四つの組 (E2)(E3)(E4)(E6) を満たす。 -/
theorem exists_pr4Rel_iff {α : Type} (R : PrintedRel α) :
    (∃ S : Pr4Rel α, S.mul = R.mul ∧ S.add = R.add ∧ S.neg = R.neg ∧ S.E = R.E) ↔ EquivCong4 R := by
  constructor
  · rintro ⟨S, hm, -, hn, hE⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b h
      rw [← hE] at h ⊢
      exact S.E_symm a b h
    · intro a b c h₁ h₂
      rw [← hE] at h₁ h₂ ⊢
      exact S.E_trans a b c h₁ h₂
    · intro a a' b b' h₁ h₂
      rw [← hE, ← hm] at *
      exact S.E_mul a a' b b' h₁ h₂
    · intro a a' h
      rw [← hE, ← hn] at *
      exact S.E_neg a a' h
  · intro h
    exact ⟨toPr4Rel R h, rfl, rfl, rfl, rfl⟩

/-- 六つの組 `EquivCong` で言っても同じ。 -/
theorem exists_pr4Rel_iff_six {α : Type} (R : PrintedRel α) :
    (∃ S : Pr4Rel α, S.mul = R.mul ∧ S.add = R.add ∧ S.neg = R.neg ∧ S.E = R.E) ↔ EquivCong R :=
  (exists_pr4Rel_iff R).trans (equivCong_iff_four R).symm

/-- 反例 (四つとも無い場合): B83 の `termRel` は印刷の 4 本を関係 E について満たすが、同じ演算・
同じ E をもつ `Pr4Rel` は無い。 -/
theorem termRel_no_pr4Rel :
    ¬ ∃ S : Pr4Rel Term, S.mul = termRel.mul ∧ S.add = termRel.add ∧ S.neg = termRel.neg ∧
        S.E = termRel.E :=
  fun h => termRel_not_equivCong4 ((exists_pr4Rel_iff termRel).mp h)

/-- 反例 (一つずつ無い場合): B83 の `relNoSymm`・`relNoTrans`・`relNoCongMul`・`relNoCongNeg` は、
印刷の 4 本と (E2)(E3)(E4)(E6) のうち三つを満たすが、同じ演算・同じ E をもつ `Pr4Rel` は無い。 -/
theorem rel_models_no_pr4Rel :
    (¬ ∃ S : Pr4Rel (Fin 3), S.mul = relNoSymm.mul ∧ S.add = relNoSymm.add ∧
        S.neg = relNoSymm.neg ∧ S.E = relNoSymm.E) ∧
    (¬ ∃ S : Pr4Rel (Fin 2), S.mul = relNoTrans.mul ∧ S.add = relNoTrans.add ∧
        S.neg = relNoTrans.neg ∧ S.E = relNoTrans.E) ∧
    (¬ ∃ S : Pr4Rel (Fin 3), S.mul = relNoCongMul.mul ∧ S.add = relNoCongMul.add ∧
        S.neg = relNoCongMul.neg ∧ S.E = relNoCongMul.E) ∧
    (¬ ∃ S : Pr4Rel (Fin 3), S.mul = relNoCongNeg.mul ∧ S.add = relNoCongNeg.add ∧
        S.neg = relNoCongNeg.neg ∧ S.E = relNoCongNeg.E) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact relNoSymm_breaks.1 (fun _ _ => ((exists_pr4Rel_iff _).mp h).symm)
  · exact relNoTrans_breaks.1 (fun _ _ _ => ((exists_pr4Rel_iff _).mp h).trans)
  · exact relNoCongMul_breaks.1 (fun _ _ _ _ => ((exists_pr4Rel_iff _).mp h).cong_mul)
  · exact relNoCongNeg_breaks.1 (fun _ _ => ((exists_pr4Rel_iff _).mp h).cong_neg)

/-- **`Pr4Rel` の欄 `E_refl`・`E_add` は、残りの欄から出る** (B83 の (E1)(E5) の導出を B84 の構造の
言葉で): 演算と E が (E2)(E3)(E4)(E6) と印刷の 4 本を満たせば、(E1) と (E5) も成り立つ。 -/
theorem pr4Rel_refl_add_of_rest {α : Type} (mul add : α → α → α) (neg : α → α) (E : α → α → Prop)
    (hs : ∀ a b, E a b → E b a) (ht : ∀ a b c, E a b → E b c → E a c)
    (hm : ∀ a a' b b', E a a' → E b b' → E (mul a b) (mul a' b'))
    (hn : ∀ a a', E a a' → E (neg a) (neg a'))
    (h1 : ∀ a b, E (neg (add a b)) (mul (neg a) (neg b)))
    (h2 : ∀ a, E (mul a a) a) (h3 : ∀ a, E (neg (neg a)) a)
    (h4 : ∀ a b, E (add (mul a b) (mul (neg a) b)) b) :
    (∀ a, E a a) ∧ (∀ a a' b b', E a a' → E b b' → E (add a b) (add a' b')) :=
  let R : PrintedRel α := { mul := mul, add := add, neg := neg, E := E,
                            line1 := h1, line2 := h2, line3 := h3, line4 := h4 }
  ⟨R.refl_of hs ht, R.congAdd_of hs ht hm hn⟩

/-- 同値類の上の構造は一致する: B84 の `Pr4Rel.quot` を `toPr4Rel R h` に当てたものは、B83 の
`PrintedRel.quot` を `toPr4` で写したものと同じ。 -/
theorem quot_agree {α : Type} (R : PrintedRel α) (h : EquivCong4 R) :
    (toPr4Rel R h).quot = toPr4 (R.quot h.toEquivCong) := rfl

/-! ## §3 対応を使った言い直し -/

/-- **B83 の「印刷の 4 本だけからは交換・結合・分配・吸収が出ない」を B84 の構造 `Pr4` の言葉で。**
印刷の 4 本を等式として満たす `Pr4` の構造で、
(1) 積・和の結合と分配 a(b + c) = ab + ac を満たし、積・和の交換を破るもの (B83 の `projR`)、
(2) 積・和の交換を満たし、積・和の結合、四つの形の分配、吸収 a + ab = a・a(a + b) = a を破るもの
    (B83 の `comm3`)、
(3) 積・和の結合を満たし、分配 a(b + c) = ab + ac と吸収 a + ab = a を破るもの (B83 の `assoc4`)
がある。 -/
theorem printed_four_insufficient_Pr4 :
    (∃ (α : Type) (S : Pr4 α),
      (∀ a b c, S.mul (S.mul a b) c = S.mul a (S.mul b c)) ∧
      (∀ a b c, S.add (S.add a b) c = S.add a (S.add b c)) ∧
      (∀ a b c, S.mul a (S.add b c) = S.add (S.mul a b) (S.mul a c)) ∧
      (¬ ∀ a b, S.mul a b = S.mul b a) ∧ (¬ ∀ a b, S.add a b = S.add b a)) ∧
    (∃ (α : Type) (S : Pr4 α),
      (∀ a b, S.mul a b = S.mul b a) ∧ (∀ a b, S.add a b = S.add b a) ∧
      (¬ ∀ a b c, S.mul (S.mul a b) c = S.mul a (S.mul b c)) ∧
      (¬ ∀ a b c, S.add (S.add a b) c = S.add a (S.add b c)) ∧
      (¬ ∀ a b c, S.mul a (S.add b c) = S.add (S.mul a b) (S.mul a c)) ∧
      (¬ ∀ a b c, S.mul (S.add a b) c = S.add (S.mul a c) (S.mul b c)) ∧
      (¬ ∀ a b c, S.add a (S.mul b c) = S.mul (S.add a b) (S.add a c)) ∧
      (¬ ∀ a b c, S.add (S.mul a b) c = S.mul (S.add a c) (S.add b c)) ∧
      (¬ ∀ a b, S.add a (S.mul a b) = a) ∧ (¬ ∀ a b, S.mul a (S.add a b) = a)) ∧
    (∃ (α : Type) (S : Pr4 α),
      (∀ a b c, S.mul (S.mul a b) c = S.mul a (S.mul b c)) ∧
      (∀ a b c, S.add (S.add a b) c = S.add a (S.add b c)) ∧
      (¬ ∀ a b c, S.mul a (S.add b c) = S.add (S.mul a b) (S.mul a c)) ∧
      (¬ ∀ a b, S.add a (S.mul a b) = a)) :=
  ⟨⟨_, toPr4 projR, projR_keeps.1, projR_keeps.2.1, projR_keeps.2.2.1,
      projR_breaks.1, projR_breaks.2.1⟩,
   ⟨_, toPr4 comm3, comm3_keeps.1, comm3_keeps.2.1, comm3_breaks.1, comm3_breaks.2.1,
      comm3_breaks.2.2.1, comm3_breaks.2.2.2.1, comm3_breaks.2.2.2.2.1,
      comm3_breaks.2.2.2.2.2.1, comm3_breaks.2.2.2.2.2.2.1,
      comm3_breaks.2.2.2.2.2.2.2.2.2.2.1⟩,
   ⟨_, toPr4 assoc4, assoc4_keeps.1, assoc4_keeps.2.1, assoc4_breaks.2.2.1,
      assoc4_breaks.2.2.2.2.1⟩⟩

/-- 同じことを B84 の関係つきの構造 `Pr4Rel` の言葉で (B83 の `rel_not_mulComm`・`rel_not_mulAssoc`・
`rel_not_distribL`): E が同値関係で積・和・否定と両立し、印刷の 4 本を満たしても、
ab ≡ ba、(ab)c ≡ a(bc)、a(b + c) ≡ ab + ac のそれぞれが成り立たない構造がある。 -/
theorem printed_four_insufficient_Pr4Rel :
    (∃ (α : Type) (S : Pr4Rel α), ¬ ∀ a b, S.E (S.mul a b) (S.mul b a)) ∧
    (∃ (α : Type) (S : Pr4Rel α), ¬ ∀ a b c, S.E (S.mul (S.mul a b) c) (S.mul a (S.mul b c))) ∧
    (∃ (α : Type) (S : Pr4Rel α),
      ¬ ∀ a b c, S.E (S.mul a (S.add b c)) (S.add (S.mul a b) (S.mul a c))) := by
  obtain ⟨α₁, R₁, h₁, n₁⟩ := rel_not_mulComm
  obtain ⟨α₂, R₂, h₂, n₂⟩ := rel_not_mulAssoc
  obtain ⟨α₃, R₃, h₃, n₃⟩ := rel_not_distribL
  exact ⟨⟨α₁, toPr4Rel R₁ h₁.toFour, n₁⟩, ⟨α₂, toPr4Rel R₂ h₂.toFour, n₂⟩,
    ⟨α₃, toPr4Rel R₃ h₃.toFour, n₃⟩⟩

/-- B83 の等式の構造に和の交換・結合を足したものは、B84 の `Pr4CA` の構造である。 -/
def toPr4CA {α : Type} (P : Printed4 α) (hc : P.AddComm) (ha : P.AddAssoc) : Pr4CA α where
  toPr4 := toPr4 P
  add_comm := hc
  add_assoc := ha

/-- 逆向き: B84 の `Pr4CA` は、B83 の言葉で和の交換・結合、積の交換・結合を満たす。 -/
theorem ofPr4CA_comm_assoc {α : Type} (S : Pr4CA α) :
    (ofPr4 S.toPr4).AddComm ∧ (ofPr4 S.toPr4).AddAssoc ∧
    (ofPr4 S.toPr4).MulComm ∧ (ofPr4 S.toPr4).MulAssoc :=
  ⟨S.add_comm, S.add_assoc, S.mul_comm, S.mul_assoc⟩

/-- **B84 の「和の交換と結合を足すとブール代数」を B83 の構造 `Printed4` の言葉で。**
印刷の 4 本を等式として満たす構造 P が和の交換 `P.AddComm` と和の結合 `P.AddAssoc` を満たせば、
台の上に Mathlib の `BooleanAlgebra` があり、上限 = 和、下限 = 積、補元 = 否定、最大 = e + ē、
最小 = eē (e は台の元をひとつ)。 -/
theorem printed4_boolean_of_add {α : Type} (P : Printed4 α) (hc : P.AddComm) (ha : P.AddAssoc)
    (e : α) :
    ∃ B : BooleanAlgebra α, letI := B
      (∀ a b : α, a ⊔ b = P.add a b) ∧ (∀ a b : α, a ⊓ b = P.mul a b) ∧ (∀ a : α, aᶜ = P.neg a) ∧
      ((⊤ : α) = P.add e (P.neg e)) ∧ ((⊥ : α) = P.mul e (P.neg e)) :=
  ⟨(toPr4CA P hc ha).toBooleanAlgebra e, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl⟩

/-- 同じことを B83 §4 の仮定の形 (積の交換 `P.MulComm`・積の結合 `P.MulAssoc`) で。印刷の 4 本の
もとで積の交換と和の交換、積の結合と和の結合は同値 (B83 の `mulComm_iff_addComm`・
`mulAssoc_iff_addAssoc`)。 -/
theorem printed4_boolean_of_mul {α : Type} (P : Printed4 α) (hc : P.MulComm) (ha : P.MulAssoc)
    (e : α) :
    ∃ B : BooleanAlgebra α, letI := B
      (∀ a b : α, a ⊔ b = P.add a b) ∧ (∀ a b : α, a ⊓ b = P.mul a b) ∧ (∀ a : α, aᶜ = P.neg a) ∧
      ((⊤ : α) = P.add e (P.neg e)) ∧ ((⊥ : α) = P.mul e (P.neg e)) :=
  printed4_boolean_of_add P (P.mulComm_iff_addComm.mp hc) (P.mulAssoc_iff_addAssoc.mp ha) e

/-- 関係の形で: 印刷の 4 本を関係 E について満たす構造 R が (E2)(E3)(E4)(E6) と、和の交換
a + b ≡ b + a・和の結合 (a + b) + c ≡ a + (b + c) を満たせば、E の同値類の上に Mathlib の
`BooleanAlgebra` があり、上限・下限・補元は和・積・否定の同値類である。 -/
theorem printedRel_boolean_of_add {α : Type} (R : PrintedRel α) (h : EquivCong4 R)
    (hc : ∀ a b, R.E (R.add a b) (R.add b a))
    (ha : ∀ a b c, R.E (R.add (R.add a b) c) (R.add a (R.add b c))) (e : α) :
    ∃ B : BooleanAlgebra (Quotient (R.setoid h.toEquivCong)), letI := B
      (∀ a b : α, (⟦a⟧ ⊔ ⟦b⟧ : Quotient (R.setoid h.toEquivCong)) = ⟦R.add a b⟧) ∧
      (∀ a b : α, (⟦a⟧ ⊓ ⟦b⟧ : Quotient (R.setoid h.toEquivCong)) = ⟦R.mul a b⟧) ∧
      (∀ a : α, (⟦a⟧ : Quotient (R.setoid h.toEquivCong))ᶜ = ⟦R.neg a⟧) ∧
      ((⊤ : Quotient (R.setoid h.toEquivCong)) = ⟦R.add e (R.neg e)⟧) ∧
      ((⊥ : Quotient (R.setoid h.toEquivCong)) = ⟦R.mul e (R.neg e)⟧) := by
  have hc' : (R.quot h.toEquivCong).AddComm := by
    rintro ⟨a⟩ ⟨b⟩
    exact Quotient.sound (hc a b)
  have ha' : (R.quot h.toEquivCong).AddAssoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact Quotient.sound (ha a b c)
  exact ⟨(toPr4CA (R.quot h.toEquivCong) hc' ha').toBooleanAlgebra ⟦e⟧,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl⟩

/-- B84 の言明 `add_assoc_distrib_not_from_4_and_comm` (和の結合も分配も、印刷の 4 本と和の交換
からは出ない) は、B83 の `comm3` (台 3 点) を `toPr4` で写しても得られる (B84 の証人は台 4 点の
`modelC`)。 -/
theorem add_assoc_distrib_not_from_4_and_comm_by_comm3 :
    ∃ (α : Type) (S : Pr4 α), (∀ a b, S.add a b = S.add b a) ∧
      (¬ ∀ a b c, S.add (S.add a b) c = S.add a (S.add b c)) ∧
      (¬ ∀ a b c, S.mul a (S.add b c) = S.add (S.mul a b) (S.mul a c)) :=
  ⟨Fin 3, toPr4 comm3, comm3_keeps.2.1, comm3_breaks.2.1, comm3_breaks.2.2.1⟩

/-- B83 の言明 `comm_not_from_printed4` のうち、積・和の結合を満たし積・和の交換を破る部分は、
B84 の `modelR` を `ofPr4` で写しても得られる (四つの形の分配を満たす部分は、ここでは述べていない)。 -/
theorem comm_not_from_printed4_by_modelR :
    ∃ (α : Type) (P : Printed4 α), P.MulAssoc ∧ P.AddAssoc ∧ ¬ P.MulComm ∧ ¬ P.AddComm :=
  ⟨Bool, ofPr4 modelR, fun _ _ _ => rfl, modelR_add_assoc, modelR_not_mul_comm, modelR_not_add_comm⟩

end TP12.Bridge

/-! # 監査クエリ (判定数には数えない) -/

#print axioms TP12.Bridge.toPr4
#print axioms TP12.Bridge.ofPr4
#print axioms TP12.Bridge.ofPr4_toPr4
#print axioms TP12.Bridge.toPr4_ofPr4
#print axioms TP12.Bridge.equivPr4
#print axioms TP12.Bridge.toPr4_ops
#print axioms TP12.Bridge.ofPr4_ops
#print axioms TP12.Bridge.toPr4_lines
#print axioms TP12.Bridge.exists_printed4_iff_exists_pr4
#print axioms TP12.Bridge.forall_printed4_iff_forall_pr4
#print axioms TP12.Bridge.modelR_eq_projRight
#print axioms TP12.Bridge.ofPr4Rel
#print axioms TP12.Bridge.ofPr4Rel_equivCong
#print axioms TP12.Bridge.ofPr4Rel_equivCong4
#print axioms TP12.Bridge.toPr4Rel
#print axioms TP12.Bridge.ofPr4Rel_toPr4Rel
#print axioms TP12.Bridge.toPr4Rel_ofPr4Rel
#print axioms TP12.Bridge.equivPr4Rel
#print axioms TP12.Bridge.toPr4Rel_lines
#print axioms TP12.Bridge.exists_pr4Rel_iff
#print axioms TP12.Bridge.exists_pr4Rel_iff_six
#print axioms TP12.Bridge.termRel_no_pr4Rel
#print axioms TP12.Bridge.rel_models_no_pr4Rel
#print axioms TP12.Bridge.pr4Rel_refl_add_of_rest
#print axioms TP12.Bridge.quot_agree
#print axioms TP12.Bridge.printed_four_insufficient_Pr4
#print axioms TP12.Bridge.printed_four_insufficient_Pr4Rel
#print axioms TP12.Bridge.toPr4CA
#print axioms TP12.Bridge.ofPr4CA_comm_assoc
#print axioms TP12.Bridge.printed4_boolean_of_add
#print axioms TP12.Bridge.printed4_boolean_of_mul
#print axioms TP12.Bridge.printedRel_boolean_of_add
#print axioms TP12.Bridge.add_assoc_distrib_not_from_4_and_comm_by_comm3
#print axioms TP12.Bridge.comm_not_from_printed4_by_modelR
