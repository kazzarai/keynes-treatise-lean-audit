/-
# others/tp12/axiom_iii_comm_assoc.lean — 公理 (iii.) の印刷の 4 本に、和の交換と結合を足す (B84)

Keynes の式の検証そのものではなく、報告者が足した定理。『確率論』第 12 章 §5 (folio 135) の
公理 (iii.) は、印刷では 4 本の同値と 1 本の条件文である:

    (iii.)   (a (+ b の上に横線) ≡ āb̄)/h = 1      第 1 行 (台帳 ch12-018。読みは a + b の全体の否定)
             (aa ≡ a)/h = 1                         第 2 行 (ch12-019)
             (ā̄ ≡ a)/h = 1                          第 3 行 (ch12-020)
             (ab + āb ≡ b)/h = 1.                   第 4 行 (ch12-021)
             If a/h = 1, ah ≡ h.                    条件文 (ch12-022・023。このファイルでは扱わない)

検証の Lean (phase6c 以下) は公理 (iii.) を `ax_iii_taut` (恒真式すべて) で置いている。
このファイルは次を機械で確かめる。

1. 印刷の 4 本を、積・和・否定をもつ構造の等式として書く (`Pr4`)。同値 ≡ を等号で書くのは、
   「≡ は同値関係で、積・和・否定と両立する」という仮定を置くのと同じである (`Pr4Rel` と
   `Pr4Rel.quot`: その仮定を満たす関係つきの構造は、商の上で `Pr4` になる)。この仮定は
   印刷の 4 本には無い。前提 h は 1 つ固定して読む: 等式 x = y は、その h について
   (x ≡ y)/h = 1 が成り立つことを表す (folio 134、Def. VIII のあとの「equivalence is relative
   to a premiss h」。台帳 ch12-023 の Lean 欄に既記録)。
2. 印刷の 4 本に和の交換 a + b ≡ b + a と和の結合 (a + b) + c ≡ a + (b + c) を足した構造
   (`Pr4CA`) では、積の交換・結合、吸収、a + ā が最大・aā が最小、分配が出る。
3. その構造は Mathlib の `BooleanAlgebra` になる (`Pr4CA.toBooleanAlgebra`)。
   第 2 行 aa ≡ a は、第 1・3・4 行と和の交換・結合から出る (`iii_2_of_others`)。
4. 式 (phase6c の `Form` の写し) の恒真式は、`Pr4CA` のどの構造でも a + ā に等しい
   (`Pr4CA.taut_top`)。検証の Lean が `ax_iii_taut` とその系に渡した式のうち、拾い出しの道具で
   拾えた 63 種と、その道具が落としていた分 (足して 70 種・264 回) の仕分けは §7・§8。
   拾い方と、拾っていない経路は §8 の冒頭に書く。
5. 交換だけ・結合だけでは足りないこと、印刷の 4 本だけでは出ない式を、有限モデル 2 つで示す
   (`modelR`: 2 点、和は結合的で交換的でない。`modelC`: 4 点、和は交換的で結合的でない)。

Mathlib に、この形 (否定と和の 1 本の等式 + 交換 + 結合からブール代数) の定理は見当たらない
(2026-12-21 に Mathlib のソースを `Huntington`・`Robbins` で検索)。第 4 行を第 1 行・第 3 行で
和と否定だけに書き直すと n(n(a) + n(b)) + n(a + n(b)) = b になる (n は否定)。和の交換・結合と
この形の等式 1 本からブール代数が出るという結果は E. V. Huntington (1933) のものとされるが、
その原著と突き合わせてはいない (未照合)。このファイルの証明は自前のもので、原著の証明を
写したものではない。

import は Mathlib だけ。phase6c の `Form`・`evalB`・`Taut` との対応は付属の
statement_check_6c.lean が確かめる。新しい `axiom` は置かない。

## 実行方法
  bash tools/check_all.sh others/tp12/axiom_iii_comm_assoc.lean others/tp12/statement_check_6c.lean
-/

import Mathlib

namespace TP12.CommAssoc

universe u

/-! ## §1 構造: 印刷の 4 本、和の交換と結合 -/

/-- 公理 (iii.) の印刷の 4 本 (folio 135) を、積 `mul` (並置)・和 `add` (+)・否定 `neg` (横線)
をもつ構造の等式として書いたもの。同値 ≡ を等号で書く (両立の仮定; `Pr4Rel.quot`)。 -/
structure Pr4 (α : Type u) where
  mul : α → α → α
  add : α → α → α
  neg : α → α
  /-- 第 1 行: a + b の否定 ≡ āb̄ -/
  iii_1 : ∀ a b, neg (add a b) = mul (neg a) (neg b)
  /-- 第 2 行: aa ≡ a -/
  iii_2 : ∀ a, mul a a = a
  /-- 第 3 行: ā̄ ≡ a -/
  iii_3 : ∀ a, neg (neg a) = a
  /-- 第 4 行: ab + āb ≡ b -/
  iii_4 : ∀ a b, add (mul a b) (mul (neg a) b) = b

/-- 印刷の 4 本に、和の交換と和の結合を足した構造。足した 2 本は印刷に無い。 -/
structure Pr4CA (α : Type u) extends Pr4 α where
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)

/-- 両立の仮定を明示した形: 同値 `E` は同値関係で、積・和・否定と両立する。
印刷の 4 本は `E` で述べる。 -/
structure Pr4Rel (α : Type u) where
  mul : α → α → α
  add : α → α → α
  neg : α → α
  E : α → α → Prop
  E_refl : ∀ a, E a a
  E_symm : ∀ a b, E a b → E b a
  E_trans : ∀ a b c, E a b → E b c → E a c
  E_mul : ∀ a a' b b', E a a' → E b b' → E (mul a b) (mul a' b')
  E_add : ∀ a a' b b', E a a' → E b b' → E (add a b) (add a' b')
  E_neg : ∀ a a', E a a' → E (neg a) (neg a')
  iii_1 : ∀ a b, E (neg (add a b)) (mul (neg a) (neg b))
  iii_2 : ∀ a, E (mul a a) a
  iii_3 : ∀ a, E (neg (neg a)) a
  iii_4 : ∀ a b, E (add (mul a b) (mul (neg a) b)) b

namespace Pr4Rel

variable {α : Type u} (R : Pr4Rel α)

/-- `E` の与える Setoid。 -/
def setoid : Setoid α := ⟨R.E, ⟨R.E_refl, fun {a b} => R.E_symm a b, fun {a b c} => R.E_trans a b c⟩⟩

/-- 商の上の構造: 両立の仮定を満たす関係つきの構造は、商の上で等式の形 `Pr4` になる。 -/
def quot : Pr4 (Quotient R.setoid) where
  mul := Quotient.map₂ R.mul (fun a a' ha b b' hb => R.E_mul a a' b b' ha hb)
  add := Quotient.map₂ R.add (fun a a' ha b b' hb => R.E_add a a' b b' ha hb)
  neg := Quotient.map R.neg (fun a a' ha => R.E_neg a a' ha)
  iii_1 := by
    intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact Quotient.sound (R.iii_1 _ _)
  iii_2 := by
    intro a
    induction a using Quotient.inductionOn
    exact Quotient.sound (R.iii_2 _)
  iii_3 := by
    intro a
    induction a using Quotient.inductionOn
    exact Quotient.sound (R.iii_3 _)
  iii_4 := by
    intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact Quotient.sound (R.iii_4 _ _)

/-- 商の等式は、もとの構造の同値 `E` である。 -/
theorem quot_eq_iff (a b : α) :
    (Quotient.mk R.setoid a = Quotient.mk R.setoid b) ↔ R.E a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

end Pr4Rel

/-- 等式の形の構造は、`E` を等号に取った関係つきの構造である (逆向き)。 -/
def Pr4.toRel {α : Type u} (S : Pr4 α) : Pr4Rel α where
  mul := S.mul
  add := S.add
  neg := S.neg
  E := Eq
  E_refl := fun _ => rfl
  E_symm := fun _ _ h => h.symm
  E_trans := fun _ _ _ h1 h2 => h1.trans h2
  E_mul := fun _ _ _ _ h1 h2 => by rw [h1, h2]
  E_add := fun _ _ _ _ h1 h2 => by rw [h1, h2]
  E_neg := fun _ _ h => by rw [h]
  iii_1 := S.iii_1
  iii_2 := S.iii_2
  iii_3 := S.iii_3
  iii_4 := S.iii_4

/-! ## §2 印刷の 4 本だけから出るもの -/

namespace Pr4

variable {α : Type u} (S : Pr4 α)

/-- a + b ≡ (āb̄ の否定)。第 1 行と第 3 行。 -/
theorem add_eq (a b : α) : S.add a b = S.neg (S.mul (S.neg a) (S.neg b)) := by
  rw [← S.iii_1, S.iii_3]

/-- ab ≡ (ā + b̄ の否定)。第 1 行と第 3 行。 -/
theorem mul_eq (a b : α) : S.mul a b = S.neg (S.add (S.neg a) (S.neg b)) := by
  simp only [S.iii_1, S.iii_3]

/-- (ab の否定) ≡ ā + b̄。 -/
theorem neg_mul (a b : α) : S.neg (S.mul a b) = S.add (S.neg a) (S.neg b) := by
  simp only [S.add_eq, S.iii_3]

/-- a + a ≡ a。第 1〜3 行。 -/
theorem add_self (a : α) : S.add a a = a := by
  rw [S.add_eq, S.iii_2, S.iii_3]

/-- 第 4 行の、和と積を入れ替えた形: (ā + b)(a + b) ≡ b。 -/
theorem iii_4_dual (a b : α) : S.mul (S.add (S.neg a) b) (S.add a b) = b := by
  have e1 : S.add (S.neg a) b = S.neg (S.mul a (S.neg b)) := by
    simp only [S.add_eq, S.iii_3]
  have e2 : S.add a b = S.neg (S.mul (S.neg a) (S.neg b)) := S.add_eq a b
  rw [e1, e2, ← S.iii_1, S.iii_4, S.iii_3]

/-- 第 4 行で a を ā に替えた形: āb + ab ≡ b。 -/
theorem iii_4_neg (a b : α) : S.add (S.mul (S.neg a) b) (S.mul a b) = b := by
  have h := S.iii_4 (S.neg a) b
  rwa [S.iii_3] at h

end Pr4

/-! ## §3 交換と結合を足すと出るもの -/

namespace Pr4CA

variable {α : Type u} (S : Pr4CA α)

/-- 積の交換 ab ≡ ba。 -/
theorem mul_comm (a b : α) : S.mul a b = S.mul b a := by
  rw [S.mul_eq a b, S.mul_eq b a, S.add_comm]

/-- 積の結合 (ab)c ≡ a(bc)。 -/
theorem mul_assoc (a b c : α) : S.mul (S.mul a b) c = S.mul a (S.mul b c) := by
  rw [S.mul_eq (S.mul a b) c, S.neg_mul, S.mul_eq a (S.mul b c), S.neg_mul, S.add_assoc]

/-- 和の 4 項の並べ替え。 -/
theorem add_add_add_comm (w x y z : α) :
    S.add (S.add w x) (S.add y z) = S.add (S.add w y) (S.add x z) := by
  rw [S.add_assoc w x, ← S.add_assoc x y z, S.add_comm x y, S.add_assoc y x z, ← S.add_assoc w y]

/-- ab + ab̄ ≡ a (第 4 行と積の交換)。 -/
theorem iii_4_right (a b : α) : S.add (S.mul a b) (S.mul a (S.neg b)) = a := by
  have h := S.iii_4 b a
  rwa [S.mul_comm b a, S.mul_comm (S.neg b) a] at h

/-- a + ā は a によらない。 -/
theorem top_const (a b : α) : S.add a (S.neg a) = S.add b (S.neg b) := by
  have h1 := S.iii_4 a b
  have h2 := S.iii_4 a (S.neg b)
  have h3 := S.iii_4_right a b
  have h4 := S.iii_4_right (S.neg a) b
  calc S.add a (S.neg a)
      = S.add (S.add (S.mul a b) (S.mul a (S.neg b)))
          (S.add (S.mul (S.neg a) b) (S.mul (S.neg a) (S.neg b))) := by rw [h3, h4]
    _ = S.add (S.add (S.mul a b) (S.mul (S.neg a) b))
          (S.add (S.mul a (S.neg b)) (S.mul (S.neg a) (S.neg b))) := S.add_add_add_comm _ _ _ _
    _ = S.add b (S.neg b) := by rw [h1, h2]

/-- aā ≡ (a + ā の否定)。 -/
theorem mul_neg_self (a : α) : S.mul a (S.neg a) = S.neg (S.add a (S.neg a)) := by
  rw [S.iii_1, S.iii_3, S.mul_comm]

/-- aā は a によらない。 -/
theorem bot_const (a b : α) : S.mul a (S.neg a) = S.mul b (S.neg b) := by
  rw [S.mul_neg_self a, S.mul_neg_self b, S.top_const a b]

/-- a + bb̄ ≡ a。 -/
theorem add_bot (a b : α) : S.add a (S.mul b (S.neg b)) = a := by
  rw [S.bot_const b a]
  have h := S.iii_4_right a a
  rwa [S.iii_2] at h

/-- a(b + b̄) ≡ a。 -/
theorem mul_top (a b : α) : S.mul a (S.add b (S.neg b)) = a := by
  rw [S.top_const b a]
  have h := S.iii_4_dual a a
  rwa [S.add_self, S.mul_comm, S.add_comm] at h

/-- **a + ā が最大**: b + (a + ā) ≡ a + ā。 -/
theorem add_top (b a : α) : S.add b (S.add a (S.neg a)) = S.add a (S.neg a) := by
  rw [S.top_const a b, ← S.add_assoc, S.add_self]

/-- **aā が最小**: b(aā) ≡ aā。 -/
theorem mul_bot (b a : α) : S.mul b (S.mul a (S.neg a)) = S.mul a (S.neg a) := by
  rw [S.bot_const a b, ← S.mul_assoc, S.iii_2]

/-- **吸収** a + ab ≡ a。 -/
theorem absorb_add (a b : α) : S.add a (S.mul a b) = a := by
  have h := S.iii_4_right a b
  calc S.add a (S.mul a b)
      = S.add (S.add (S.mul a b) (S.mul a (S.neg b))) (S.mul a b) := by rw [h]
    _ = S.add (S.add (S.mul a b) (S.mul a b)) (S.mul a (S.neg b)) := by
        rw [S.add_assoc, S.add_comm (S.mul a (S.neg b)) (S.mul a b), ← S.add_assoc]
    _ = S.add (S.mul a b) (S.mul a (S.neg b)) := by rw [S.add_self]
    _ = a := h

/-- **吸収** a(a + b) ≡ a。 -/
theorem absorb_mul (a b : α) : S.mul a (S.add a b) = a := by
  have h := S.absorb_add (S.neg a) (S.neg b)
  rw [← S.iii_1] at h
  rw [S.mul_eq, h, S.iii_3]

/-- 和を上限、積を下限とする束。 -/
@[reducible] def toLattice : Lattice α :=
  letI : Max α := ⟨S.add⟩
  letI : Min α := ⟨S.mul⟩
  Lattice.mk' S.add_comm S.add_assoc S.mul_comm S.mul_assoc S.absorb_add S.absorb_mul

end Pr4CA

/-- 束の上の補題 (Mathlib だけ): 対合 `c` が De Morgan の形を満たし、a ⊓ c a が最小で、
(a ⊓ b) ⊔ (a ⊓ c b) = a ならば、分配の不等式が成り立つ。 -/
theorem inf_sup_le_of_split {β : Type u} [Lattice β] (c : β → β) (bot : β)
    (hbot : ∀ a, bot ≤ a)
    (hcc : ∀ a, c (c a) = a)
    (hdm : ∀ a b, c (a ⊔ b) = c a ⊓ c b)
    (hinf : ∀ a, a ⊓ c a = bot)
    (hsplit : ∀ a b, (a ⊓ b) ⊔ (a ⊓ c b) = a) :
    ∀ a b d : β, a ⊓ (b ⊔ d) ≤ (a ⊓ b) ⊔ (a ⊓ d) := by
  -- x ⊓ y が最小ならば x ≤ c y
  have key1 : ∀ x y : β, x ⊓ y = bot → x ≤ c y := by
    intro x y h
    have h2 := hsplit x y
    rw [h, sup_eq_right.mpr (hbot _)] at h2
    exact inf_eq_left.mp h2
  -- x ⊓ y ≤ z ならば x ≤ c y ⊔ z
  have key2 : ∀ x y z : β, x ⊓ y ≤ z → x ≤ c y ⊔ z := by
    intro x y z h
    have e : c (c y ⊔ z) = y ⊓ c z := by rw [hdm, hcc]
    have h0 : x ⊓ c (c y ⊔ z) = bot := by
      apply le_antisymm _ (hbot _)
      rw [e, ← inf_assoc, ← hinf z]
      exact inf_le_inf_right _ h
    have := key1 _ _ h0
    rwa [hcc] at this
  -- x ≤ c y ⊔ z ならば x ⊓ y ≤ z
  have key3 : ∀ x y z : β, x ≤ c y ⊔ z → x ⊓ y ≤ z := by
    intro x y z h
    have e : c (c y ⊔ z) = y ⊓ c z := by rw [hdm, hcc]
    have h0 : ((c y ⊔ z) ⊓ y) ⊓ c z = bot := by
      rw [inf_assoc, ← e, hinf]
    have h1 := key1 _ _ h0
    rw [hcc] at h1
    exact le_trans (inf_le_inf_right _ h) h1
  intro a b d
  rw [inf_comm a (b ⊔ d)]
  apply key3
  apply sup_le
  · apply key2
    rw [inf_comm]
    exact le_sup_left
  · apply key2
    rw [inf_comm]
    exact le_sup_right

namespace Pr4CA

variable {α : Type u} (S : Pr4CA α)

/-- 束の順序で書いた分配の不等式。 -/
theorem inf_sup_le (a b d : α) :
    letI := S.toLattice
    a ⊓ (b ⊔ d) ≤ (a ⊓ b) ⊔ (a ⊓ d) := by
  letI := S.toLattice
  refine inf_sup_le_of_split (β := α) S.neg (S.mul a (S.neg a)) ?_ S.iii_3 S.iii_1 ?_ ?_ a b d
  · intro x
    exact inf_eq_left.mp (show S.mul (S.mul a (S.neg a)) x = S.mul a (S.neg a) by
      rw [S.mul_comm]; exact S.mul_bot x a)
  · intro x
    exact S.bot_const x a
  · intro x y
    exact S.iii_4_right x y

/-- **分配** a(b + c) ≡ ab + ac。 -/
theorem distrib (a b c : α) : S.mul a (S.add b c) = S.add (S.mul a b) (S.mul a c) := by
  letI := S.toLattice
  exact le_antisymm (S.inf_sup_le a b c) le_inf_sup

/-- **分配** (和と積を入れ替えた形) a + bc ≡ (a + b)(a + c)。 -/
theorem distrib_dual (a b c : α) : S.add a (S.mul b c) = S.mul (S.add a b) (S.add a c) := by
  have h := S.distrib (S.neg a) (S.neg b) (S.neg c)
  have h2 := congrArg S.neg h
  rw [S.neg_mul, S.iii_3, S.iii_1, S.iii_3, S.iii_3, S.iii_1, S.neg_mul, S.neg_mul,
    S.iii_3, S.iii_3, S.iii_3] at h2
  exact h2

/-! ## §4 Mathlib の `BooleanAlgebra` -/

/-- 印刷の 4 本 + 和の交換 + 和の結合を満たす構造は、Mathlib の `BooleanAlgebra` になる
(上限 = 和、下限 = 積、補元 = 否定、最大 = e + ē、最小 = eē。`e` は担体の元をひとつ)。 -/
@[reducible] def toBooleanAlgebra (e : α) : BooleanAlgebra α :=
  letI := S.toLattice
  { DistribLattice.ofInfSupLe (fun a b c => S.inf_sup_le a b c) with
    compl := S.neg
    top := S.add e (S.neg e)
    bot := S.mul e (S.neg e)
    le_top := fun a => sup_eq_right.mp (S.add_top a e)
    bot_le := fun a => inf_eq_left.mp (show S.mul (S.mul e (S.neg e)) a = S.mul e (S.neg e) by
      rw [S.mul_comm]; exact S.mul_bot a e)
    inf_compl_le_bot := fun a => le_of_eq (S.bot_const a e)
    top_le_sup_compl := fun a => le_of_eq (S.top_const e a)
    sdiff := fun x y => S.mul x (S.neg y)
    himp := fun x y => S.add y (S.neg x)
    sdiff_eq := fun _ _ => rfl
    himp_eq := fun _ _ => rfl }

/-- `toBooleanAlgebra` の演算は、もとの構造の和・積・否定そのもの。 -/
theorem toBooleanAlgebra_ops (e a b : α) :
    letI := S.toBooleanAlgebra e
    (a ⊔ b = S.add a b) ∧ (a ⊓ b = S.mul a b) ∧ (aᶜ = S.neg a) ∧
      ((⊤ : α) = S.add e (S.neg e)) ∧ ((⊥ : α) = S.mul e (S.neg e)) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Pr4CA

/-! ### 第 2 行 aa ≡ a は、第 1・3・4 行と和の交換・結合から出る

上の証明は第 2 行を使っている (a + a ≡ a、a + bb̄ ≡ a)。第 2 行を仮定から外しても、
第 1・3・4 行と和の交換・結合から第 2 行が出る。したがって、積を第 1 行・第 3 行で和と否定に
書き直した 1 本の等式 (第 4 行) と和の交換・結合だけで、上の結果はすべて成り立つ。 -/

theorem iii_2_of_others {α : Type u} (mul add : α → α → α) (neg : α → α)
    (h1 : ∀ a b, neg (add a b) = mul (neg a) (neg b))
    (h3 : ∀ a, neg (neg a) = a)
    (h4 : ∀ a b, add (mul a b) (mul (neg a) b) = b)
    (hc : ∀ a b, add a b = add b a)
    (ha : ∀ a b c, add (add a b) c = add a (add b c)) (a : α) : mul a a = a := by
  have mul_eq : ∀ x y, mul x y = neg (add (neg x) (neg y)) := by
    intro x y; simp only [h1, h3]
  have mul_comm : ∀ x y, mul x y = mul y x := by
    intro x y; rw [mul_eq x y, mul_eq y x, hc]
  have h4r : ∀ x y, add (mul x y) (mul x (neg y)) = x := by
    intro x y
    have h := h4 y x
    rwa [mul_comm y x, mul_comm (neg y) x] at h
  have add4 : ∀ w x y z, add (add w x) (add y z) = add (add w y) (add x z) := by
    intro w x y z
    rw [ha w x, ← ha x y z, hc x y, ha y x z, ← ha w y]
  have top_const : ∀ x y, add x (neg x) = add y (neg y) := by
    intro x y
    calc add x (neg x)
        = add (add (mul x y) (mul x (neg y)))
            (add (mul (neg x) y) (mul (neg x) (neg y))) := by rw [h4r x y, h4r (neg x) y]
      _ = add (add (mul x y) (mul (neg x) y))
            (add (mul x (neg y)) (mul (neg x) (neg y))) := add4 _ _ _ _
      _ = add y (neg y) := by rw [h4 x y, h4 x (neg y)]
  -- T は a + ā、B はその否定
  obtain ⟨T, hT⟩ : ∃ T, T = add a (neg a) := ⟨_, rfl⟩
  have topT : ∀ x, add x (neg x) = T := fun x => by rw [hT]; exact top_const x a
  obtain ⟨B, hB⟩ : ∃ B, B = neg T := ⟨_, rfl⟩
  have nB : neg B = T := by rw [hB, h3]
  have s1 : add T B = T := by rw [hB]; exact topT T
  have mns : ∀ x, mul x (neg x) = B := by
    intro x
    rw [mul_eq, h3, hc, topT, hB]
  have s2 : ∀ x, add (mul x x) B = x := by
    intro x
    have h := h4r x x
    rwa [mns] at h
  have mBT : mul B T = B := by
    rw [mul_eq, nB, ← hB, s1, hB]
  have mBB : mul B B = neg (add T T) := by
    rw [mul_eq, nB]
  have s3 : add B (neg (add T T)) = B := by
    have h := h4r B T
    rw [mBT, ← hB, mBB] at h
    exact h
  have s4 : add (add T T) (neg (add T T)) = T := topT _
  have s5 : add T (neg (add T T)) = T := by
    calc add T (neg (add T T)) = add (add T B) (neg (add T T)) := by rw [s1]
      _ = add T (add B (neg (add T T))) := ha _ _ _
      _ = add T B := by rw [s3]
      _ = T := s1
  have TT : add T T = T := by
    calc add T T = add T (add T (neg (add T T))) := by rw [s5]
      _ = add (add T T) (neg (add T T)) := (ha _ _ _).symm
      _ = T := s4
  have BB : add B B = B := by
    have h := s3
    rw [TT, ← hB] at h
    exact h
  have aB : ∀ x, add x B = x := by
    intro x
    calc add x B = add (add (mul x x) B) B := by rw [s2]
      _ = add (mul x x) (add B B) := ha _ _ _
      _ = add (mul x x) B := by rw [BB]
      _ = x := s2 x
  calc mul a a = add (mul a a) B := (aB _).symm
    _ = a := s2 a

/-- 第 1・3・4 行と和の交換・結合を満たす演算は、`Pr4CA` の構造になる (第 2 行は出る)。 -/
def Pr4CA.ofThree {α : Type u} (mul add : α → α → α) (neg : α → α)
    (h1 : ∀ a b, neg (add a b) = mul (neg a) (neg b))
    (h3 : ∀ a, neg (neg a) = a)
    (h4 : ∀ a b, add (mul a b) (mul (neg a) b) = b)
    (hc : ∀ a b, add a b = add b a)
    (ha : ∀ a b c, add (add a b) c = add a (add b c)) : Pr4CA α where
  mul := mul
  add := add
  neg := neg
  iii_1 := h1
  iii_2 := iii_2_of_others mul add neg h1 h3 h4 hc ha
  iii_3 := h3
  iii_4 := h4
  add_comm := hc
  add_assoc := ha

/-! ## §5 式と恒真式 (phase6c の `Form`・`evalB`・`Taut` の写し) と、その読み -/

/-- 命題論理の式。phase6c の `KeynesI.Form` と同じ構成子 (対応は statement_check_6c.lean)。 -/
inductive Form : Type where
  | var  : ℕ → Form
  | tru  : Form
  | fls  : Form
  | conj : Form → Form → Form
  | disj : Form → Form → Form
  | neg  : Form → Form
  | iffF : Form → Form → Form

/-- 真理値の計算 (phase6c の `evalB` と同じ)。 -/
def evalB (v : ℕ → Bool) : Form → Bool
  | .var n    => v n
  | .tru      => true
  | .fls      => false
  | .conj f g => evalB v f && evalB v g
  | .disj f g => evalB v f || evalB v g
  | .neg f    => !(evalB v f)
  | .iffF f g => evalB v f == evalB v g

/-- 恒真式 (phase6c の `Taut` と同じ)。 -/
def Taut (f : Form) : Prop := ∀ v : ℕ → Bool, evalB v f = true

/-- 式の読み (報告者の読み)。`tru` は担体の元 `t` で読み、`fls` は `t` の否定、
`iffF f g` は fg + f̄ḡ で読む。

印刷との関係: 公理 (iii.) の 4 本 (folio 135) も Def. VIII (folio 134) も、≡ で作った命題を
/h の左に置いている ((aa ≡ a)/h = 1、(a ≡ b)/h = 1)。この置き方 (いちばん外側の ≡) は、
`Pr4.sides` が等式 f ≡ g として読む。印刷に無いのは、≡ の式をさらに積・否定・別の ≡ の中に
入れる使い方 (入れ子で使う ≡) と、確実な命題・不可能な命題を表す定数 (`tru`・`fls`) である。
fg + f̄ḡ の読みが要るのは入れ子で使う ≡ で、仕分けの表では第 1・2・20・31・34 種がそれにあたる。 -/
def Pr4.interp {α : Type u} (S : Pr4 α) (t : α) (env : ℕ → α) : Form → α
  | .var n    => env n
  | .tru      => t
  | .fls      => S.neg t
  | .conj f g => S.mul (S.interp t env f) (S.interp t env g)
  | .disj f g => S.add (S.interp t env f) (S.interp t env g)
  | .neg f    => S.neg (S.interp t env f)
  | .iffF f g => S.add (S.mul (S.interp t env f) (S.interp t env g))
      (S.mul (S.neg (S.interp t env f)) (S.neg (S.interp t env g)))

/-- ブール代数での式の読み。 -/
def interpBA {β : Type u} [BooleanAlgebra β] (env : ℕ → β) : Form → β
  | .var n    => env n
  | .tru      => ⊤
  | .fls      => ⊥
  | .conj f g => interpBA env f ⊓ interpBA env g
  | .disj f g => interpBA env f ⊔ interpBA env g
  | .neg f    => (interpBA env f)ᶜ
  | .iffF f g => (interpBA env f ⊓ interpBA env g) ⊔ ((interpBA env f)ᶜ ⊓ (interpBA env g)ᶜ)

/-- **恒真式はどのブール代数でも最大元に等しい**。最大元に等しくなければ、その元を含む
素イデアルがあり (Mathlib の `DistribLattice.prime_ideal_of_disjoint_filter_ideal`; Zorn の補題)、
素イデアルに入らないことを「真」とする割当でその式が偽になる。 -/
theorem taut_interpBA {β : Type u} [BooleanAlgebra β] (env : ℕ → β) (f : Form) (ht : Taut f) :
    interpBA env f = ⊤ := by
  classical
  by_contra hne
  have hdisj : Disjoint ((Order.PFilter.principal (⊤ : β) : Order.PFilter β) : Set β)
      ((Order.Ideal.principal (interpBA env f) : Order.Ideal β) : Set β) := by
    rw [Set.disjoint_left]
    intro a ha hb
    have ha' : (⊤ : β) ≤ a := Order.PFilter.mem_principal.mp ha
    have hb' : a ≤ interpBA env f := Order.Ideal.mem_principal.mp hb
    exact hne (top_le_iff.mp (le_trans ha' hb'))
  obtain ⟨J, hJ, hIJ, -⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hdisj
  have htop : (⊤ : β) ∉ J := hJ.toIsProper.top_notMem
  have hx : interpBA env f ∈ J := hIJ Order.Ideal.mem_principal_self
  have hinf : ∀ a b : β, a ⊓ b ∈ J ↔ a ∈ J ∨ b ∈ J := by
    intro a b
    constructor
    · exact hJ.mem_or_mem
    · rintro (h | h)
      · exact J.lower inf_le_left h
      · exact J.lower inf_le_right h
  have hsup : ∀ a b : β, a ⊔ b ∈ J ↔ a ∈ J ∧ b ∈ J := fun a b => Order.Ideal.sup_mem_iff
  have hcompl : ∀ a : β, aᶜ ∈ J ↔ a ∉ J := by
    intro a
    constructor
    · intro h1 h2
      apply htop
      rw [← sup_compl_eq_top (x := a)]
      exact (hsup _ _).mpr ⟨h2, h1⟩
    · exact hJ.compl_mem_of_notMem
  obtain ⟨v, hv⟩ : ∃ v : ℕ → Bool, ∀ n, v n = true ↔ env n ∉ J :=
    ⟨fun n => decide (env n ∉ J), fun n => by simp⟩
  have key : ∀ g : Form, interpBA env g ∈ J ↔ evalB v g = false := by
    intro g
    induction g with
    | var n => rw [← Bool.not_eq_true, show evalB v (Form.var n) = v n from rfl, hv, not_not]; rfl
    | tru => simp [interpBA, evalB, htop]
    | fls => simp [interpBA, evalB]
    | conj f g ihf ihg =>
      rw [show interpBA env (Form.conj f g) = interpBA env f ⊓ interpBA env g from rfl,
        show evalB v (Form.conj f g) = (evalB v f && evalB v g) from rfl, hinf, ihf, ihg]
      generalize evalB v f = p
      generalize evalB v g = q
      cases p <;> cases q <;> simp
    | disj f g ihf ihg =>
      rw [show interpBA env (Form.disj f g) = interpBA env f ⊔ interpBA env g from rfl,
        show evalB v (Form.disj f g) = (evalB v f || evalB v g) from rfl, hsup, ihf, ihg]
      generalize evalB v f = p
      generalize evalB v g = q
      cases p <;> cases q <;> simp
    | neg f ih =>
      rw [show interpBA env (Form.neg f) = (interpBA env f)ᶜ from rfl,
        show evalB v (Form.neg f) = !(evalB v f) from rfl, hcompl, ih]
      generalize evalB v f = p
      cases p <;> simp
    | iffF f g ihf ihg =>
      rw [show interpBA env (Form.iffF f g) = (interpBA env f ⊓ interpBA env g) ⊔
          ((interpBA env f)ᶜ ⊓ (interpBA env g)ᶜ) from rfl,
        show evalB v (Form.iffF f g) = (evalB v f == evalB v g) from rfl,
        hsup, hinf, hinf, hcompl, hcompl, ihf, ihg]
      generalize evalB v f = p
      generalize evalB v g = q
      cases p <;> cases q <;> simp
  have hfalse := (key f).mp hx
  rw [ht v] at hfalse
  exact Bool.noConfusion hfalse

namespace Pr4CA

variable {α : Type u} (S : Pr4CA α)

/-- `Pr4CA` の構造での式の読み (`tru` を e + ē で読む) は、`toBooleanAlgebra e` での読みと同じ。 -/
theorem interp_eq_interpBA (e : α) (env : ℕ → α) (f : Form) :
    S.interp (S.add e (S.neg e)) env f = @interpBA α (S.toBooleanAlgebra e) env f := by
  induction f with
  | var n => rfl
  | tru => rfl
  | fls => exact (S.mul_neg_self e).symm
  | conj f g ihf ihg => rw [Pr4.interp, ihf, ihg]; rfl
  | disj f g ihf ihg => rw [Pr4.interp, ihf, ihg]; rfl
  | neg f ih => rw [Pr4.interp, ih]; rfl
  | iffF f g ihf ihg => rw [Pr4.interp, ihf, ihg]; rfl

/-- **恒真式は、印刷の 4 本 + 和の交換 + 和の結合を満たすどの構造でも e + ē に等しい**
(`tru` を e + ē、`iffF f g` を fg + f̄ḡ と読む)。 -/
theorem taut_top (e : α) (env : ℕ → α) (f : Form) (ht : Taut f) :
    S.interp (S.add e (S.neg e)) env f = S.add e (S.neg e) := by
  rw [S.interp_eq_interpBA e env f]
  exact @taut_interpBA α (S.toBooleanAlgebra e) env f ht

/-- fg + f̄ḡ が e + ē に等しければ f ≡ g。 -/
theorem eq_of_iff_top (e x y : α)
    (h : S.add (S.mul x y) (S.mul (S.neg x) (S.neg y)) = S.add e (S.neg e)) : x = y := by
  letI := S.toBooleanAlgebra e
  have h' : (x ⊓ y) ⊔ (xᶜ ⊓ yᶜ) = (⊤ : α) := h
  have hx : x ≤ y := by
    have : x = x ⊓ y := by
      calc x = x ⊓ ((x ⊓ y) ⊔ (xᶜ ⊓ yᶜ)) := by rw [h', inf_top_eq]
        _ = x ⊓ y := by
          rw [inf_sup_left, ← inf_assoc, ← inf_assoc, inf_idem, inf_compl_eq_bot, bot_inf_eq,
            sup_bot_eq]
    rw [this]; exact inf_le_right
  have hy : y ≤ x := by
    have : y = y ⊓ x := by
      calc y = y ⊓ ((x ⊓ y) ⊔ (xᶜ ⊓ yᶜ)) := by rw [h', inf_top_eq]
        _ = y ⊓ x := by
          rw [inf_sup_left, inf_comm x y, ← inf_assoc, inf_idem, inf_comm xᶜ yᶜ, ← inf_assoc,
            inf_compl_eq_bot, bot_inf_eq, sup_bot_eq]
    rw [this]; exact inf_le_right
  exact le_antisymm hx hy

end Pr4CA

/-! ## §6 有限モデル 2 つ (印刷の 4 本を満たす。交換・結合の片方を欠く) -/

/-- モデル R (2 点): 積も和も右の項、否定は真偽の入れ替え。 -/
def modelR : Pr4 Bool where
  mul := fun _ b => b
  add := fun _ b => b
  neg := fun a => !a
  iii_1 := fun _ _ => rfl
  iii_2 := fun _ => rfl
  iii_3 := fun a => by cases a <;> rfl
  iii_4 := fun _ _ => rfl

/-- モデル C の担体 (4 点)。 -/
inductive Four : Type where
  | p0 | p1 | p2 | p3
  deriving DecidableEq

open Four in
/-- モデル C の積の表。 -/
def mulC : Four → Four → Four
  | p0, p0 => p0 | p0, p1 => p0 | p0, p2 => p0 | p0, p3 => p2
  | p1, p0 => p0 | p1, p1 => p1 | p1, p2 => p3 | p1, p3 => p1
  | p2, p0 => p0 | p2, p1 => p3 | p2, p2 => p2 | p2, p3 => p2
  | p3, p0 => p2 | p3, p1 => p1 | p3, p2 => p2 | p3, p3 => p3

open Four in
/-- モデル C の和の表。 -/
def addC : Four → Four → Four
  | p0, p0 => p0 | p0, p1 => p1 | p0, p2 => p0 | p0, p3 => p2
  | p1, p0 => p1 | p1, p1 => p1 | p1, p2 => p3 | p1, p3 => p1
  | p2, p0 => p0 | p2, p1 => p3 | p2, p2 => p2 | p2, p3 => p3
  | p3, p0 => p2 | p3, p1 => p1 | p3, p2 => p3 | p3, p3 => p3

open Four in
/-- モデル C の否定の表。 -/
def negC : Four → Four
  | p0 => p1 | p1 => p0 | p2 => p3 | p3 => p2

/-- モデル C (4 点): 和も積も交換的で、結合的でない。 -/
def modelC : Pr4 Four where
  mul := mulC
  add := addC
  neg := negC
  iii_1 := fun a b => by cases a <;> cases b <;> rfl
  iii_2 := fun a => by cases a <;> rfl
  iii_3 := fun a => by cases a <;> rfl
  iii_4 := fun a b => by cases a <;> cases b <;> rfl

/-- モデル R では和は結合的。 -/
theorem modelR_add_assoc (a b c : Bool) :
    modelR.add (modelR.add a b) c = modelR.add a (modelR.add b c) := rfl

/-- モデル R では和は交換的でない。 -/
theorem modelR_not_add_comm : ¬ ∀ a b : Bool, modelR.add a b = modelR.add b a := by
  intro h; exact Bool.noConfusion (h true false)

/-- モデル R では積は交換的でない。 -/
theorem modelR_not_mul_comm : ¬ ∀ a b : Bool, modelR.mul a b = modelR.mul b a := by
  intro h; exact Bool.noConfusion (h true false)

/-- モデル R では a + ā が a による。 -/
theorem modelR_not_top_const :
    ¬ ∀ a b : Bool, modelR.add a (modelR.neg a) = modelR.add b (modelR.neg b) := by
  intro h; exact Bool.noConfusion (h true false)

/-- モデル R では吸収 a + ab ≡ a が成り立たない。 -/
theorem modelR_not_absorb_add : ¬ ∀ a b : Bool, modelR.add a (modelR.mul a b) = a := by
  intro h; exact Bool.noConfusion (h true false)

/-- モデル R では吸収 a(a + b) ≡ a が成り立たない。 -/
theorem modelR_not_absorb_mul : ¬ ∀ a b : Bool, modelR.mul a (modelR.add a b) = a := by
  intro h; exact Bool.noConfusion (h true false)

/-- モデル R では分配の等式そのものは成り立つ (両辺とも右端の項)。 -/
theorem modelR_distrib (a b c : Bool) :
    modelR.mul a (modelR.add b c) = modelR.add (modelR.mul a b) (modelR.mul a c) := rfl

/-- モデル C では和は交換的。 -/
theorem modelC_add_comm (a b : Four) : modelC.add a b = modelC.add b a := by
  cases a <;> cases b <;> rfl

/-- モデル C では積は交換的。 -/
theorem modelC_mul_comm (a b : Four) : modelC.mul a b = modelC.mul b a := by
  cases a <;> cases b <;> rfl

/-- モデル C では和は結合的でない: (p0 + p0) + p3 = p2、p0 + (p0 + p3) = p0。 -/
theorem modelC_not_add_assoc :
    ¬ ∀ a b c : Four, modelC.add (modelC.add a b) c = modelC.add a (modelC.add b c) := by
  intro h; exact Four.noConfusion (h .p0 .p0 .p3)

/-- モデル C では積は結合的でない。 -/
theorem modelC_not_mul_assoc :
    ¬ ∀ a b c : Four, modelC.mul (modelC.mul a b) c = modelC.mul a (modelC.mul b c) := by
  intro h; exact Four.noConfusion (h .p0 .p0 .p3)

/-- モデル C では分配が成り立たない: p0(p1 + p2) = p2、p0p1 + p0p2 = p0。 -/
theorem modelC_not_distrib :
    ¬ ∀ a b c : Four,
      modelC.mul a (modelC.add b c) = modelC.add (modelC.mul a b) (modelC.mul a c) := by
  intro h; exact Four.noConfusion (h .p0 .p1 .p2)

/-- モデル C では吸収 a + ab ≡ a が成り立たない。 -/
theorem modelC_not_absorb_add : ¬ ∀ a b : Four, modelC.add a (modelC.mul a b) = a := by
  intro h; exact Four.noConfusion (h .p2 .p0)

/-- モデル C では a + ā が a による。 -/
theorem modelC_not_top_const :
    ¬ ∀ a b : Four, modelC.add a (modelC.neg a) = modelC.add b (modelC.neg b) := by
  intro h; exact Four.noConfusion (h .p0 .p2)

/-- **和の交換は、印刷の 4 本と和の結合からは出ない** (モデル R)。 -/
theorem add_comm_not_from_4_and_assoc :
    ∃ (α : Type) (S : Pr4 α), (∀ a b c, S.add (S.add a b) c = S.add a (S.add b c)) ∧
      ¬ ∀ a b, S.add a b = S.add b a :=
  ⟨Bool, modelR, modelR_add_assoc, modelR_not_add_comm⟩

/-- **和の結合も分配も、印刷の 4 本と和の交換からは出ない** (モデル C)。 -/
theorem add_assoc_distrib_not_from_4_and_comm :
    ∃ (α : Type) (S : Pr4 α), (∀ a b, S.add a b = S.add b a) ∧
      (¬ ∀ a b c, S.add (S.add a b) c = S.add a (S.add b c)) ∧
      (¬ ∀ a b c, S.mul a (S.add b c) = S.add (S.mul a b) (S.mul a c)) :=
  ⟨Four, modelC, modelC_add_comm, modelC_not_add_assoc, modelC_not_distrib⟩

/-! ## §7 検証が `ax_iii_taut` とその系に渡した式の読みと、一括の定理 -/

/-- 検証の Lean が公理 (iii.) を使う 4 つの形。引数は渡した式。
`ax f` は `ax_iii_taut f` (f/h = 1)、`ta f` は `taut_neg_zero f` (f/h = 0)、
`su f g` は `subst_taut f g` (f/h = g/h)、`le f g` は `le_of_taut f g` (f/h ≤ g/h)。 -/
inductive Use : Type where
  | ax (f : Form)
  | ta (f : Form)
  | su (f g : Form)
  | le (f g : Form)

/-- その使い方が `Taut` の証明を求める式 (phase6c・phase10b の定理文のとおり)。 -/
def Use.taut : Use → Form
  | .ax f => f
  | .ta f => .neg f
  | .su f g => .iffF f g
  | .le f g => .neg (.conj f (.neg g))

/-- 使い方の読みの両辺 (報告者の読み)。`ax (iffF f g)` と `su f g` は同値 f ≡ g、
そのほかの `ax f` は f ≡ t、`ta f` は f ≡ t̄、`le f g` は fḡ ≡ t̄ (`t` は `tru` を読む元)。 -/
def Pr4.sides {α : Type u} (S : Pr4 α) (t : α) (env : ℕ → α) : Use → α × α
  | .ax (.iffF f g) => (S.interp t env f, S.interp t env g)
  | .ax f => (S.interp t env f, t)
  | .ta f => (S.interp t env f, S.neg t)
  | .su f g => (S.interp t env f, S.interp t env g)
  | .le f g => (S.mul (S.interp t env f) (S.neg (S.interp t env g)), S.neg t)

/-- 使い方の読みが構造 `S` で成り立つ。 -/
def Pr4.Holds {α : Type u} (S : Pr4 α) (t : α) (env : ℕ → α) (x : Use) : Prop :=
  (S.sides t env x).1 = (S.sides t env x).2

instance {α : Type u} [DecidableEq α] (S : Pr4 α) (t : α) (env : ℕ → α) (x : Use) :
    Decidable (S.Holds t env x) := by
  unfold Pr4.Holds
  infer_instance

/-- **(ロ) の一括の形**: 渡した式が恒真式ならば、その使い方の読みは、印刷の 4 本 + 和の交換 +
和の結合を満たすどの構造でも成り立つ (`tru` を e + ē で読む)。式は任意でよいので、式が
定まらない使い方 (図式) もこの定理で覆う。 -/
theorem Pr4CA.holds_of_taut {α : Type u} (S : Pr4CA α) (e : α) (env : ℕ → α) (x : Use)
    (ht : Taut x.taut) : S.Holds (S.add e (S.neg e)) env x := by
  have h := S.taut_top e env x.taut ht
  cases x with
  | ax f =>
    cases f with
    | iffF f g => exact S.eq_of_iff_top e _ _ h
    | var n => exact h
    | tru => exact h
    | fls => exact h
    | conj f g => exact h
    | disj f g => exact h
    | neg f => exact h
  | ta f =>
    have h2 : S.neg (S.neg (S.interp (S.add e (S.neg e)) env f)) = S.neg (S.add e (S.neg e)) :=
      congrArg S.neg h
    exact (S.iii_3 _).symm.trans h2
  | su f g => exact S.eq_of_iff_top e _ _ h
  | le f g =>
    have h2 : S.neg (S.neg (S.mul (S.interp (S.add e (S.neg e)) env f)
        (S.neg (S.interp (S.add e (S.neg e)) env g)))) = S.neg (S.add e (S.neg e)) :=
      congrArg S.neg h
    exact (S.iii_3 _).symm.trans h2

/-! ### 恒真式であることの計算による検査 -/

/-- 式に現れる変数の番号の上界 (最大の番号 + 1)。 -/
def Form.bound : Form → ℕ
  | .var n    => n + 1
  | .tru      => 0
  | .fls      => 0
  | .conj f g => max f.bound g.bound
  | .disj f g => max f.bound g.bound
  | .neg f    => f.bound
  | .iffF f g => max f.bound g.bound

theorem evalB_congr (f : Form) (v w : ℕ → Bool) (h : ∀ i, i < f.bound → v i = w i) :
    evalB v f = evalB w f := by
  induction f with
  | var n => exact h n (Nat.lt_succ_self n)
  | tru => rfl
  | fls => rfl
  | conj f g ihf ihg =>
    have e1 := ihf (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _)))
    have e2 := ihg (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _)))
    simp only [evalB, e1, e2]
  | disj f g ihf ihg =>
    have e1 := ihf (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _)))
    have e2 := ihg (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _)))
    simp only [evalB, e1, e2]
  | neg f ih =>
    have e1 := ih h
    simp only [evalB, e1]
  | iffF f g ihf ihg =>
    have e1 := ihf (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _)))
    have e2 := ihg (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _)))
    simp only [evalB, e1, e2]

/-- 番号 n 未満の変数への真偽の割当のすべて (n 以上は偽)。 -/
def assigns : ℕ → List (ℕ → Bool)
  | 0 => [fun _ => false]
  | n + 1 => (assigns n).flatMap (fun v => [v, fun i => (i == n) || v i])

theorem assigns_spec (n : ℕ) (v : ℕ → Bool) :
    ∃ w ∈ assigns n, (∀ i, i < n → w i = v i) ∧ (∀ i, n ≤ i → w i = false) := by
  induction n with
  | zero =>
    exact ⟨fun _ => false, by simp [assigns], fun i hi => absurd hi (Nat.not_lt_zero i),
      fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨w, hw, h1, h2⟩ := ih
    cases hvn : v n with
    | false =>
      refine ⟨w, ?_, ?_, ?_⟩
      · simp only [assigns, List.mem_flatMap]
        exact ⟨w, hw, by simp⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact h1 i h
        · rw [h, hvn]; exact h2 n le_rfl
      · intro i hi
        exact h2 i (Nat.le_of_succ_le hi)
    | true =>
      refine ⟨fun i => (i == n) || w i, ?_, ?_, ?_⟩
      · simp only [assigns, List.mem_flatMap]
        exact ⟨w, hw, by simp⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · have hne : (i == n) = false := by
            rw [beq_eq_false_iff_ne]; exact Nat.ne_of_lt h
          simp only [hne, Bool.false_or]
          exact h1 i h
        · subst h
          simp [hvn]
      · intro i hi
        have hne : (i == n) = false := by
          rw [beq_eq_false_iff_ne]; omega
        simp only [hne, Bool.false_or]
        exact h2 i (Nat.le_of_succ_le hi)

/-- 恒真式であることの計算による検査。 -/
def tautCheck (f : Form) : Bool := (assigns f.bound).all (fun w => evalB w f)

theorem taut_of_tautCheck (f : Form) (h : tautCheck f = true) : Taut f := by
  intro v
  obtain ⟨w, hw, h1, -⟩ := assigns_spec f.bound v
  rw [evalB_congr f v w (fun i hi => (h1 i hi).symm)]
  exact (List.all_eq_true.mp h) w hw

/-- 環境を有限の列から作る (列の外は `d`)。 -/
def envOf {α : Type u} (l : List α) (d : α) : ℕ → α := fun n => l.getD n d

/-! ## §8 調べた式 70 種の仕分け

拾い方 (repo の外の作業材料の道具 `scan.py`、2026-12-05): `phases/`・`others/` の `.lean` から
注釈を除き、`ax_iii_taut`・`taut_neg_zero`・`subst_taut`・`le_of_taut` の 4 つの名前の現れを拾う
(直前が「.」の現れは拾わない。直前が英数字・「_」の現れと、直後が英数字・「_」・「'」の現れ、
つまり 4 つの名前を一部に含む別の名前 (`model_ax_iii_taut`、`subst_taut_s`、`ax_iii_taut_cons`
など) も拾わない (道具の 33 行目)。名前の直後の下つきの数字は名前の続きと見ないので、
phase6c_necessity の `taut_neg_zero₀`・`subst_taut₀` も現れに数える。ただし、その現れでは
道具は引数を 1 つも読まない (下の「引数の読み方」))。拾った現れを、道具は
次の順に分ける (道具の 36 行目・42 行目)。

* 宣言と見る: 直前が `theorem`・`axiom`・`lemma` の現れと、`#check`・`#print` のそばの現れ
  (直前の 12 字に `#check`、または直前の 30 字に `#print`)。v1.45 の 73 箇所はどれも直前が
  `axiom`・`theorem`。
* 式として拾う: 残りのうち、直後の引数が括弧で始まり、**かつ** `.var`・`Form.`・`.tru` の
  どれかを含むもの。`ax_iii_taut`・`taut_neg_zero` では引数を 1 つ読む。`subst_taut`・`le_of_taut`
  では引数を 2 つ読み、2 つの引数がどちらもこの条件を満たすときに限る。
  道具は読んだ引数を整形する (道具の 23 行目の `norm`、当てるのは 45 行目): 空白・改行の並びを
  空白 1 つにし、`Form.` を「.」に替え、そのあと「..」を「.」に縮める (下の 225 か所・63 種を
  数えた範囲では、この最後の段で変わる引数は無い)。拾ったものは、名前 (道具は頭の 2 字で
  見分ける。4 つとも違う) と整形した引数の文字列が同じものどうしでまとめる (道具の 51〜54 行目。
  名前を外して引数だけでまとめても 63 種で変わらない)。
* 残りは式として拾わない。

引数の読み方 (道具の 7〜22 行目): 名前の終わりから空白・改行を飛ばし、次の字が「(」なら対応する
「)」までを、英字・「_」・「.」なら名前 1 つ分を、引数として読む。それ以外の字 (`:`、下つきの `₀`、
かな・漢字など) なら引数を読まない。そこで止まるので、引数を 2 つ読む名前では 2 つ目も読まない。
phase6c_necessity:187・197 (`taut_neg_zero₀ hS …`)・223 (`subst_taut₀ hS (Form.conj …) …`) の
3 箇所では、名前の直後が下つきの `₀` なので、道具は引数を 1 つも読んでいない。
(この段落と上の「別の名前は拾わない」「引数を整形し、名前と引数でまとめる」は、
docs/AXIOM_III_SORTING_63.md §3 の文を 2026-12-23 に道具の行と 1 文ずつ照らして足した。B86。)

この拾い方での数が 225 か所・63 種 (第 1〜63 種。v1.45 で数え直して同じ)。前の版は条件を
「引数が括弧で始まる」とだけ書いていた。違いが出るのは 1 箇所: phase9c:320 は、2 つ目の引数
`(conjVars k)` に `Form.` などが無いので、道具が落とした (2 つの引数はどちらも括弧で始まる)。

この拾い方が式として拾わなかった現れ 63 箇所を、v1.45 で原文と照らして数え直した内訳:

* `ax_iii_taut Form.tru` (特定の式) 24 → 第 64 種として足す
* `taut_neg_zero Form.fls` (特定の式) 2 → 第 65 種として足す
* 第 1 引数が `hS` で、その次に特定の式が来る使用 5 → 第 1 種に 2、第 2 種に 2、第 8 種に 1 を足す
* 構造体の欄の宣言 10 と、それを埋める定義 12 (使用ではない) 22
* エラー文・ログ文の文字列 (使用ではない) 5
* 名前・`_`・補助の定義で渡す使用 5 → 渡る先を追って第 66〜70 種として足す (図式 2、式の族 3)

このほか、直前が「.」の現れが 33 箇所ある (道具は現れとしても拾わない): `#print axioms` 22、
`#check` 1、名前の引用 7、欄を通した使用 `hS.ax_iii_taut …` 3。使用の 3 回は
第 64 種・第 3 種・第 4 種に 1 回ずつ足す。

足したあとの数は 70 種・264 回。うち特定の式 60 種 (208 回) がこの節の `u01`…`u65`、
式が 1 つに定まらない使用 10 種 (56 回) は図式 7 (第 3・4・17・20・46・66・67 種) と
式の族 3 (第 68・69・70 種)。4 つの名前の外にある経路 (構造体の欄 `iii_taut`・`ax_iii_taut_cons`、
`subst_taut_s`、phase6c_skeleton の `ax_iii_pedantic`) は数えていない。
番号と回数は docs/AXIOM_III_SORTING_63.md の表のもの。 -/

/-- 第 1 種 (25 回: 道具の拾い方で 23、第 1 引数が `hS` の使用 2)。 -/
def u01 : Use := .ta (.conj (.conj (.var 1) (.neg (.var 0))) (.iffF (.var 0) (.var 1)))

/-- 第 2 種 (25 回: 道具の拾い方で 23、第 1 引数が `hS` の使用 2)。 -/
def u02 : Use := .ta (.conj (.conj (.var 0) (.neg (.var 1))) (.iffF (.var 0) (.var 1)))

/-- 第 5 種 (11 回)。 -/
def u05 : Use := .su (.conj (.disj (.var 0) (.var 1)) (.neg (.var 1))) (.conj (.var 0) (.neg (.var 1)))

/-- 第 6 種 (11 回)。 -/
def u06 : Use := .su (.conj (.disj (.var 0) (.var 1)) (.var 1)) (.var 1)

/-- 第 7 種 (10 回)。 -/
def u07 : Use := .su (.conj (.var 0) (.var 1)) (.conj (.var 1) (.var 0))

/-- 第 8 種 (9 回: 道具の拾い方で 8、第 1 引数が `hS` の使用 1)。 -/
def u08 : Use := .su (.conj (.var 0) (.var 0)) (.var 0)

/-- 第 9 種 (6 回)。 -/
def u09 : Use := .su (.conj (.var 0) (.disj (.var 1) (.var 2))) (.disj (.conj (.var 0) (.var 1)) (.conj (.var 0) (.var 2)))

/-- 第 10 種 (5 回)。 -/
def u10 : Use := .su (.conj (.conj (.var 0) (.var 1)) (.var 2)) (.conj (.var 0) (.conj (.var 1) (.var 2)))

/-- 第 11 種 (5 回)。 -/
def u11 : Use := .su (.conj (.var 0) .tru) (.var 0)

/-- 第 12 種 (4 回)。 -/
def u12 : Use := .ax (.iffF (.var 0) (.var 0))

/-- 第 13 種 (4 回)。 -/
def u13 : Use := .su (.neg (.conj (.neg (.var 0)) (.var 1))) (.disj (.var 0) (.neg (.var 1)))

/-- 第 14 種 (4 回)。 -/
def u14 : Use := .ax (.conj .tru .tru)

/-- 第 15 種 (3 回)。 -/
def u15 : Use := .su (.conj (.var 0) (.neg (.disj (.var 1) (.var 2)))) (.conj (.var 0) (.conj (.neg (.var 1)) (.neg (.var 2))))

/-- 第 16 種 (3 回)。 -/
def u16 : Use := .su (.conj (.conj (.var 0) (.var 1)) (.conj (.var 0) (.var 2))) (.conj (.var 0) (.conj (.var 1) (.var 2)))

/-- 第 18 種 (3 回)。 -/
def u18 : Use := .su (.conj (.neg (.var 0)) (.disj (.var 1) (.var 2))) (.disj (.conj (.neg (.var 0)) (.var 1)) (.conj (.neg (.var 0)) (.var 2)))

/-- 第 19 種 (2 回)。 -/
def u19 : Use := .su (.conj (.conj (.var 0) (.var 2)) (.var 1)) (.conj (.var 0) (.conj (.var 1) (.var 2)))

/-- 第 21 種 (2 回)。 -/
def u21 : Use := .le (.conj (.conj (.var 1) (.var 2)) (.neg (.var 0))) (.conj (.neg (.var 0)) (.var 1))

/-- 第 22 種 (2 回)。 -/
def u22 : Use := .le (.conj (.conj (.var 1) (.var 2)) (.var 0)) (.conj (.var 0) (.var 2))

/-- 第 23 種 (2 回)。 -/
def u23 : Use := .su (.conj (.disj (.var 0) (.var 1)) (.var 2)) (.disj (.conj (.var 0) (.var 2)) (.conj (.var 1) (.var 2)))

/-- 第 24 種 (2 回)。 -/
def u24 : Use := .su (.conj (.conj (.var 0) (.var 0)) (.var 1)) (.conj (.var 0) (.var 1))

/-- 第 25 種 (2 回)。 -/
def u25 : Use := .su (.conj (.conj (.var 0) (.var 1)) (.neg (.var 2))) (.conj (.conj (.var 0) (.neg (.var 2))) (.var 1))

/-- 第 26 種 (2 回)。 -/
def u26 : Use := .su (.conj (.conj (.var 0) (.var 1)) (.var 2)) (.conj (.conj (.var 0) (.var 2)) (.var 1))

/-- 第 27 種 (2 回)。 -/
def u27 : Use := .ta (.conj (.neg .tru) (.neg .tru))

/-- 第 28 種 (2 回)。 -/
def u28 : Use := .su (.conj (.disj (.conj (.var 0) (.var 1)) (.conj (.neg (.var 0)) (.var 2))) (.conj (.var 0) (.var 1))) (.conj (.var 0) (.var 1))

/-- 第 29 種 (2 回)。 -/
def u29 : Use := .su (.conj (.disj (.conj (.var 0) (.var 1)) (.conj (.neg (.var 0)) (.var 2))) (.neg (.conj (.var 0) (.var 1)))) (.conj (.neg (.var 0)) (.var 2))

/-- 第 30 種 (1 回)。 -/
def u30 : Use := .su (.conj (.conj (.var 0) (.var 1)) (.var 2)) (.conj (.var 0) (.conj (.var 2) (.var 1)))

/-- 第 31 種 (1 回)。 -/
def u31 : Use := .su (.neg (.iffF (.conj (.var 0) (.var 1)) (.var 1))) (.conj (.var 1) (.neg (.var 0)))

/-- 第 32 種 (1 回)。 -/
def u32 : Use := .su (.var 0) (.conj (.var 0) (.var 0))

/-- 第 33 種 (1 回)。 -/
def u33 : Use := .ax (.iffF (.conj (.var 0) (.neg (.var 0))) (.neg (.disj (.var 0) (.neg (.var 0)))))

/-- 第 34 種 (1 回)。 -/
def u34 : Use := .le (.neg (.iffF (.conj (.var 0) (.var 1)) (.var 1))) (.neg (.var 0))

/-- 第 35 種 (1 回)。 -/
def u35 : Use := .le (.conj (.var 1) (.disj (.var 0) (.neg (.var 1)))) (.var 0)

/-- 第 36 種 (1 回)。 -/
def u36 : Use := .su (.conj (.disj (.var 0) (.var 1)) (.conj (.neg (.var 0)) (.var 1))) (.conj (.neg (.var 0)) (.var 1))

/-- 第 37 種 (1 回)。 -/
def u37 : Use := .su (.conj (.disj (.var 0) (.var 1)) (.neg (.conj (.neg (.var 0)) (.var 1)))) (.conj (.disj (.var 0) (.var 1)) (.disj (.var 0) (.neg (.var 1))))

/-- 第 38 種 (1 回)。 -/
def u38 : Use := .su (.conj (.disj (.var 0) (.var 1)) (.disj (.var 0) (.neg (.var 1)))) (.var 0)

/-- 第 39 種 (1 回)。 -/
def u39 : Use := .su (.conj (.conj (.neg (.var 0)) (.var 1)) (.disj (.var 1) (.var 2))) (.conj (.neg (.var 0)) (.var 1))

/-- 第 40 種 (1 回)。 -/
def u40 : Use := .su (.conj (.conj (.neg (.var 0)) (.var 2)) (.disj (.var 1) (.var 2))) (.conj (.neg (.var 0)) (.var 2))

/-- 第 41 種 (1 回)。 -/
def u41 : Use := .ax (.iffF (.disj (.conj (.var 0) (.var 1)) (.conj (.neg (.var 0)) (.var 1))) (.var 1))

/-- 第 42 種 (1 回)。 -/
def u42 : Use := .ta (.conj (.var 0) (.conj (.neg (.var 0)) (.var 1)))

/-- 第 43 種 (1 回)。 -/
def u43 : Use := .su (.conj (.var 0) (.conj (.var 1) (.var 2))) (.conj (.conj (.var 0) (.var 2)) (.var 1))

/-- 第 44 種 (1 回)。 -/
def u44 : Use := .su (.conj (.conj (.var 0) (.neg (.neg (.var 1)))) (.var 2)) (.conj (.conj (.var 0) (.var 1)) (.var 2))

/-- 第 45 種 (1 回)。 -/
def u45 : Use := .ax (.conj (.conj .tru .tru) .tru)

/-- 第 47 種 (1 回)。 -/
def u47 : Use := .su (.conj (.conj (.var 0) (.var 1)) (.var 2)) (.conj (.conj (.var 2) (.var 1)) (.var 0))

/-- 第 48 種 (1 回)。 -/
def u48 : Use := .su (.conj (.conj (.var 0) (.var 1)) (.conj (.var 2) (.var 3))) (.conj (.conj (.var 0) (.var 2)) (.conj (.var 1) (.var 3)))

/-- 第 49 種 (1 回)。 -/
def u49 : Use := .ta (.conj (.neg (.var 0)) (.var 0))

/-- 第 50 種 (1 回)。 -/
def u50 : Use := .ta (.conj (.conj (.conj (.var 0) (.disj (.var 1) (.var 2))) (.neg (.conj (.var 0) (.var 1)))) (.conj (.var 1) (.disj (.var 0) (.var 3))))

/-- 第 51 種 (1 回)。 -/
def u51 : Use := .ta (.conj (.var 0) (.neg (.var 0)))

/-- 第 52 種 (1 回)。 -/
def u52 : Use := .su (.neg (.disj (.var 0) (.neg (.var 0)))) (.conj (.var 0) (.neg (.var 0)))

/-- 第 53 種 (1 回)。 -/
def u53 : Use := .su (.conj (.conj (.var 0) (.var 2)) (.conj (.var 1) (.var 2))) (.conj (.var 0) (.conj (.var 1) (.var 2)))

/-- 第 54 種 (1 回)。 -/
def u54 : Use := .su (.conj (.var 0) (.conj (.conj (.var 1) (.var 2)) (.conj (.conj (.var 3) (.conj (.var 4) (.var 5))) (.var 6)))) (.conj (.conj (.var 1) (.var 2)) (.conj (.var 0) (.conj (.var 6) (.conj (.var 3) (.conj (.var 4) (.var 5))))))

/-- 第 55 種 (1 回)。 -/
def u55 : Use := .su (.conj (.var 0) (.conj (.conj (.var 1) (.var 2)) (.conj (.conj (.var 3) (.conj (.var 4) (.var 5))) (.var 6)))) (.conj (.var 0) (.conj (.conj (.var 2) (.var 1)) (.conj (.conj (.var 5) (.conj (.var 4) (.var 3))) (.var 6))))

/-- 第 56 種 (1 回)。 -/
def u56 : Use := .su (.conj (.var 0) (.conj (.var 1) (.var 2))) (.conj (.var 2) (.conj (.var 1) (.var 0)))

/-- 第 57 種 (1 回)。 -/
def u57 : Use := .su (.disj (.var 0) (.var 1)) (.neg (.conj (.neg (.var 0)) (.neg (.var 1))))

/-- 第 58 種 (1 回)。 -/
def u58 : Use := .su (.conj .tru (.neg (.var 0))) (.neg (.var 0))

/-- 第 59 種 (1 回)。 -/
def u59 : Use := .su (.conj .tru (.var 0)) (.var 0)

/-- 第 60 種 (1 回)。 -/
def u60 : Use := .su (.conj (.var 0) (.conj (.var 1) (.var 2))) (.conj (.conj (.var 0) (.var 1)) (.var 2))

/-- 第 61 種 (1 回)。 -/
def u61 : Use := .su (.conj (.var 1) (.var 2)) (.conj (.var 2) (.var 1))

/-- 第 62 種 (1 回)。 -/
def u62 : Use := .su (.conj (.disj (.var 0) (.var 1)) (.var 0)) (.var 0)

/-- 第 63 種 (1 回)。 -/
def u63 : Use := .su (.conj (.conj (.var 0) (.var 1)) (.var 1)) (.conj (.var 0) (.var 1))

/-- 第 64 種 (25 回: `ax_iii_taut Form.tru` 24、`hS.ax_iii_taut Form.tru` 1)。引数が括弧で
始まらないので、道具の一覧 (第 1〜63 種) の外にあった。 -/
def u64 : Use := .ax .tru

/-- 第 65 種 (2 回: `taut_neg_zero Form.fls`)。同じく道具の一覧の外にあった。 -/
def u65 : Use := .ta .fls

/-- 特定の式 60 種の一覧 (番号は仕分けの表 docs/AXIOM_III_SORTING_63.md の番号)。 -/
def uses : List (ℕ × Use) :=
  [(1, u01), (2, u02), (5, u05), (6, u06), (7, u07), (8, u08), (9, u09), (10, u10),
   (11, u11), (12, u12), (13, u13), (14, u14), (15, u15), (16, u16), (18, u18), (19, u19),
   (21, u21), (22, u22), (23, u23), (24, u24), (25, u25), (26, u26), (27, u27), (28, u28),
   (29, u29), (30, u30), (31, u31), (32, u32), (33, u33), (34, u34), (35, u35), (36, u36),
   (37, u37), (38, u38), (39, u39), (40, u40), (41, u41), (42, u42), (43, u43), (44, u44),
   (45, u45), (47, u47), (48, u48), (49, u49), (50, u50), (51, u51), (52, u52), (53, u53),
   (54, u54), (55, u55), (56, u56), (57, u57), (58, u58), (59, u59), (60, u60), (61, u61),
   (62, u62), (63, u63), (64, u64), (65, u65)]

/-! ### 60 種はどれも恒真式で、交換と結合を足せば一括で出る -/

theorem uses_tautCheck : uses.all (fun p => tautCheck p.2.taut) = true := by decide +kernel

/-- 特定の式 60 種の使い方が求める式は、どれも恒真式。 -/
theorem uses_taut : ∀ p ∈ uses, Taut p.2.taut := fun p hp =>
  taut_of_tautCheck _ (List.all_eq_true.mp uses_tautCheck p hp)

/-- **(ロ) 一括**: 特定の式 60 種の使い方の読みは、印刷の 4 本 + 和の交換 + 和の結合を満たす
どの構造でも成り立つ。したがって、調べた 70 種のうちの特定の式に (ハ)「それでも出ない」に入るものは無い。 -/
theorem uses_from_CA {α : Type u} (S : Pr4CA α) (e : α) (env : ℕ → α) :
    ∀ p ∈ uses, S.Holds (S.add e (S.neg e)) env p.2 := fun p hp =>
  S.holds_of_taut e env p.2 (uses_taut p hp)

theorem uses_length : uses.length = 60 := rfl

/-! ### (イ) 印刷の 4 本だけから出る: 4 本を使って出る 12 種と、4 本を使わずに出る 3 種

どの構造 `S : Pr4 α` でも、`tru` を読む元 `t` が何であっても成り立つ。2 つに分けて示す
(足して 1 つの数にしない)。

* 印刷の 4 本を使って出る 12 種 (30 回): 第 8・13・14・15・24・27・32・37・41・44・45・57 種。
* 4 本を使わずに出る 3 種 (31 回。読みの約束だけ): 第 64・65 種 (計 27 回) は `tru` を `t`、
  `fls` を `t` の否定と読む約束と、同値の反射性だけ。第 12 種 (4 回) は同値の反射性だけ。 -/

section From4

variable {α : Type u} (S : Pr4 α) (t : α) (env : ℕ → α)

/-- 第 8 種 aa ≡ a: 第 2 行そのもの。 -/
theorem from4_08 : S.Holds t env u08 := S.iii_2 (env 0)

/-- 第 12 種 a ≡ a: 同値の反射性 (両立の仮定)。 -/
theorem from4_12 : S.Holds t env u12 := rfl

/-- 第 13 種 (āb の否定) ≡ a + b̄: 第 1 行と第 3 行。 -/
theorem from4_13 : S.Holds t env u13 := by
  show S.neg (S.mul (S.neg (env 0)) (env 1)) = S.add (env 0) (S.neg (env 1))
  rw [S.add_eq, S.iii_3]

/-- 第 14 種 `tru`·`tru` が確実: 第 2 行。 -/
theorem from4_14 : S.Holds t env u14 := S.iii_2 t

/-- 第 15 種 a·(b + c の否定) ≡ a(b̄c̄): 第 1 行。 -/
theorem from4_15 : S.Holds t env u15 := by
  show S.mul (env 0) (S.neg (S.add (env 1) (env 2))) =
    S.mul (env 0) (S.mul (S.neg (env 1)) (S.neg (env 2)))
  rw [S.iii_1]

/-- 第 24 種 (aa)b ≡ ab: 第 2 行。 -/
theorem from4_24 : S.Holds t env u24 := by
  show S.mul (S.mul (env 0) (env 0)) (env 1) = S.mul (env 0) (env 1)
  rw [S.iii_2]

/-- 第 27 種 (`tru` の否定)·(`tru` の否定) が不可能: 第 2 行。 -/
theorem from4_27 : S.Holds t env u27 := S.iii_2 (S.neg t)

/-- 第 32 種 a ≡ aa: 第 2 行 (向きを逆に)。 -/
theorem from4_32 : S.Holds t env u32 := (S.iii_2 (env 0)).symm

/-- 第 37 種 (a + b)·(āb の否定) ≡ (a + b)(a + b̄): 第 1 行と第 3 行。 -/
theorem from4_37 : S.Holds t env u37 := by
  show S.mul (S.add (env 0) (env 1)) (S.neg (S.mul (S.neg (env 0)) (env 1))) =
    S.mul (S.add (env 0) (env 1)) (S.add (env 0) (S.neg (env 1)))
  rw [S.add_eq (env 0) (S.neg (env 1)), S.iii_3]

/-- 第 41 種 ab + āb ≡ b: 第 4 行そのもの。 -/
theorem from4_41 : S.Holds t env u41 := S.iii_4 (env 0) (env 1)

/-- 第 44 種 (a·b̄̄)c ≡ (ab)c: 第 3 行。 -/
theorem from4_44 : S.Holds t env u44 := by
  show S.mul (S.mul (env 0) (S.neg (S.neg (env 1)))) (env 2) =
    S.mul (S.mul (env 0) (env 1)) (env 2)
  rw [S.iii_3]

/-- 第 45 種 (`tru`·`tru`)·`tru` が確実: 第 2 行を 2 回。 -/
theorem from4_45 : S.Holds t env u45 := by
  show S.mul (S.mul t t) t = t
  rw [S.iii_2, S.iii_2]

/-- 第 57 種 a + b ≡ (āb̄ の否定): 第 1 行と第 3 行。 -/
theorem from4_57 : S.Holds t env u57 := S.add_eq (env 0) (env 1)

/-- 第 64 種 `tru` が確実: 読みは t ≡ t。印刷の 4 本のどれも使わない (`tru` を `t` と読む約束と、
同値の反射性)。印刷の 4 本に、確実な命題を表す定数は無い。 -/
theorem from4_64 : S.Holds t env u64 := rfl

/-- 第 65 種 `fls` が不可能: 読みは t̄ ≡ t̄。印刷の 4 本のどれも使わない (`fls` を `t` の否定と
読む約束と、同値の反射性)。 -/
theorem from4_65 : S.Holds t env u65 := rfl

end From4

/-! ### 和の交換だけ足せば出る 5 種 (和の結合は使わない) -/

section FromComm

variable {α : Type u} (S : Pr4 α) (hc : ∀ a b, S.add a b = S.add b a) (t : α) (env : ℕ → α)
include hc

/-- 和が交換的なら積も交換的 (第 1 行と第 3 行)。 -/
theorem Pr4.mul_comm_of_add_comm (a b : α) : S.mul a b = S.mul b a := by
  rw [S.mul_eq a b, S.mul_eq b a, hc]

/-- 第 7 種 ab ≡ ba。 -/
theorem comm_07 : S.Holds t env u07 := S.mul_comm_of_add_comm hc (env 0) (env 1)

/-- 第 61 種 bc ≡ cb。 -/
theorem comm_61 : S.Holds t env u61 := S.mul_comm_of_add_comm hc (env 1) (env 2)

/-- 第 52 種 (a + ā の否定) ≡ aā。 -/
theorem comm_52 : S.Holds t env u52 := by
  show S.neg (S.add (env 0) (S.neg (env 0))) = S.mul (env 0) (S.neg (env 0))
  rw [S.iii_1, S.iii_3, S.mul_comm_of_add_comm hc (S.neg (env 0)) (env 0)]

/-- 第 33 種 aā ≡ (a + ā の否定)。 -/
theorem comm_33 : S.Holds t env u33 := by
  show S.mul (env 0) (S.neg (env 0)) = S.neg (S.add (env 0) (S.neg (env 0)))
  rw [S.iii_1, S.iii_3, S.mul_comm_of_add_comm hc (S.neg (env 0)) (env 0)]

/-- 第 38 種 (a + b)(a + b̄) ≡ a。 -/
theorem comm_38 : S.Holds t env u38 := by
  show S.mul (S.add (env 0) (env 1)) (S.add (env 0) (S.neg (env 1))) = env 0
  have h := S.iii_4_dual (env 1) (env 0)
  rw [hc (S.neg (env 1)) (env 0), hc (env 1) (env 0),
    S.mul_comm_of_add_comm hc (S.add (env 0) (S.neg (env 1))) (S.add (env 0) (env 1))] at h
  exact h

end FromComm

/-! ### 印刷の 4 本だけでは出ない 45 種 (モデル R・モデル C)

各定理は「`tru` を読む元 `t` をモデルのどの元に取っても、読みが成り立たない環境がある」
という形。したがって `tru` の読み方を替えても出ない。`not_from4_R_NN` はモデル R (和は結合的で
交換的でない) で第 NN 種が破れること、`not_from4_C_NN` はモデル C (和は交換的で結合的でない)
で破れること。モデル R で破れるのは 27 種、モデル C で破れるのは 40 種、どちらかで破れるのは
45 種。モデル C で破れない 5 種 (第 7・33・38・52・61 種) は和の交換だけで出る (上の節)。 -/

theorem not_from4_R_01 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u01 := by
  intro t
  cases t
  · exact ⟨envOf [false, true] false, by decide⟩
  · exact ⟨envOf [false, false] false, by decide⟩

theorem not_from4_C_01 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u01 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0] .p0, by decide⟩

theorem not_from4_R_02 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u02 := by
  intro t
  cases t
  · exact ⟨envOf [false, true] false, by decide⟩
  · exact ⟨envOf [false, false] false, by decide⟩

theorem not_from4_C_02 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u02 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0] .p0, by decide⟩

theorem not_from4_C_05 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u05 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p3] .p0, by decide⟩

theorem not_from4_C_06 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u06 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p2] .p0, by decide⟩

theorem not_from4_R_07 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u07 := by
  intro t
  cases t
  · exact ⟨envOf [false, true] false, by decide⟩
  · exact ⟨envOf [false, true] false, by decide⟩

theorem not_from4_C_09 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u09 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p1, .p2] .p0, by decide⟩

theorem not_from4_C_10 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u10 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩

theorem not_from4_R_11 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u11 := by
  intro t
  cases t
  · exact ⟨envOf [true] false, by decide⟩
  · exact ⟨envOf [false] false, by decide⟩

theorem not_from4_C_11 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u11 := by
  intro t
  cases t
  · exact ⟨envOf [.p1] .p0, by decide⟩
  · exact ⟨envOf [.p2] .p0, by decide⟩
  · exact ⟨envOf [.p1] .p0, by decide⟩
  · exact ⟨envOf [.p0] .p0, by decide⟩

theorem not_from4_C_16 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u16 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p1, .p2] .p0, by decide⟩

theorem not_from4_C_18 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u18 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p2] .p0, by decide⟩

theorem not_from4_R_19 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u19 := by
  intro t
  cases t
  · exact ⟨envOf [false, false, true] false, by decide⟩
  · exact ⟨envOf [false, false, true] false, by decide⟩

theorem not_from4_C_19 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u19 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p1, .p2] .p0, by decide⟩

theorem not_from4_R_21 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u21 := by
  intro t
  cases t
  · exact ⟨envOf [false, true, false] false, by decide⟩
  · exact ⟨envOf [false, false, false] false, by decide⟩

theorem not_from4_C_21 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u21 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p0] .p0, by decide⟩

theorem not_from4_R_22 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u22 := by
  intro t
  cases t
  · exact ⟨envOf [false, false, true] false, by decide⟩
  · exact ⟨envOf [false, false, false] false, by decide⟩

theorem not_from4_C_22 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u22 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p0] .p0, by decide⟩

theorem not_from4_C_23 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u23 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p1, .p2] .p0, by decide⟩

theorem not_from4_R_25 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u25 := by
  intro t
  cases t
  · exact ⟨envOf [false, false, false] false, by decide⟩
  · exact ⟨envOf [false, false, false] false, by decide⟩

theorem not_from4_C_25 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u25 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p2] .p0, by decide⟩

theorem not_from4_R_26 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u26 := by
  intro t
  cases t
  · exact ⟨envOf [false, false, true] false, by decide⟩
  · exact ⟨envOf [false, false, true] false, by decide⟩

theorem not_from4_C_26 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u26 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩

theorem not_from4_C_28 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u28 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p3, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p3, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p3, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p3, .p0] .p0, by decide⟩

theorem not_from4_R_29 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u29 := by
  intro t
  cases t
  · exact ⟨envOf [false, false, false] false, by decide⟩
  · exact ⟨envOf [false, false, false] false, by decide⟩

theorem not_from4_C_29 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u29 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p3, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p3, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p3, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p3, .p0] .p0, by decide⟩

theorem not_from4_R_30 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u30 := by
  intro t
  cases t
  · exact ⟨envOf [false, false, true] false, by decide⟩
  · exact ⟨envOf [false, false, true] false, by decide⟩

theorem not_from4_C_30 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u30 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩

theorem not_from4_R_31 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u31 := by
  intro t
  cases t
  · exact ⟨envOf [false, false] false, by decide⟩
  · exact ⟨envOf [false, false] false, by decide⟩

theorem not_from4_C_31 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u31 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p2] .p0, by decide⟩

theorem not_from4_R_33 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u33 := by
  intro t
  cases t
  · exact ⟨envOf [false] false, by decide⟩
  · exact ⟨envOf [false] false, by decide⟩

theorem not_from4_R_34 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u34 := by
  intro t
  cases t
  · exact ⟨envOf [false, false] false, by decide⟩
  · exact ⟨envOf [true, false] false, by decide⟩

theorem not_from4_C_34 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u34 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0] .p0, by decide⟩

theorem not_from4_R_35 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u35 := by
  intro t
  cases t
  · exact ⟨envOf [true, false] false, by decide⟩
  · exact ⟨envOf [false, false] false, by decide⟩

theorem not_from4_C_35 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u35 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0] .p0, by decide⟩

theorem not_from4_C_36 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u36 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p2] .p0, by decide⟩

theorem not_from4_R_38 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u38 := by
  intro t
  cases t
  · exact ⟨envOf [false, false] false, by decide⟩
  · exact ⟨envOf [false, false] false, by decide⟩

theorem not_from4_R_39 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u39 := by
  intro t
  cases t
  · exact ⟨envOf [false, false, true] false, by decide⟩
  · exact ⟨envOf [false, false, true] false, by decide⟩

theorem not_from4_C_39 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u39 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p2, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p2, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p2, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p2, .p0] .p0, by decide⟩

theorem not_from4_C_40 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u40 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p2] .p0, by decide⟩

theorem not_from4_R_42 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u42 := by
  intro t
  cases t
  · exact ⟨envOf [false, false] false, by decide⟩
  · exact ⟨envOf [false, true] false, by decide⟩

theorem not_from4_C_42 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u42 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0] .p0, by decide⟩

theorem not_from4_R_43 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u43 := by
  intro t
  cases t
  · exact ⟨envOf [false, false, true] false, by decide⟩
  · exact ⟨envOf [false, false, true] false, by decide⟩

theorem not_from4_C_43 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u43 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p1, .p2] .p0, by decide⟩

theorem not_from4_R_47 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u47 := by
  intro t
  cases t
  · exact ⟨envOf [false, false, true] false, by decide⟩
  · exact ⟨envOf [false, false, true] false, by decide⟩

theorem not_from4_C_47 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u47 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩

theorem not_from4_C_48 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u48 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0, .p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p1, .p2] .p0, by decide⟩

theorem not_from4_R_49 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u49 := by
  intro t
  cases t
  · exact ⟨envOf [false] false, by decide⟩
  · exact ⟨envOf [true] false, by decide⟩

theorem not_from4_C_49 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u49 := by
  intro t
  cases t
  · exact ⟨envOf [.p0] .p0, by decide⟩
  · exact ⟨envOf [.p2] .p0, by decide⟩
  · exact ⟨envOf [.p0] .p0, by decide⟩
  · exact ⟨envOf [.p0] .p0, by decide⟩

theorem not_from4_R_50 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u50 := by
  intro t
  cases t
  · exact ⟨envOf [false, false, false, false] false, by decide⟩
  · exact ⟨envOf [false, false, false, true] false, by decide⟩

theorem not_from4_C_50 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u50 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0, .p0, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p1, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p0, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p0, .p0] .p0, by decide⟩

theorem not_from4_R_51 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u51 := by
  intro t
  cases t
  · exact ⟨envOf [true] false, by decide⟩
  · exact ⟨envOf [false] false, by decide⟩

theorem not_from4_C_51 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u51 := by
  intro t
  cases t
  · exact ⟨envOf [.p0] .p0, by decide⟩
  · exact ⟨envOf [.p2] .p0, by decide⟩
  · exact ⟨envOf [.p0] .p0, by decide⟩
  · exact ⟨envOf [.p0] .p0, by decide⟩

theorem not_from4_R_52 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u52 := by
  intro t
  cases t
  · exact ⟨envOf [false] false, by decide⟩
  · exact ⟨envOf [false] false, by decide⟩

theorem not_from4_C_53 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u53 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩

theorem not_from4_R_54 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u54 := by
  intro t
  cases t
  · exact ⟨envOf [false, false, false, false, false, false, true] false, by decide⟩
  · exact ⟨envOf [false, false, false, false, false, false, true] false, by decide⟩

theorem not_from4_C_54 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u54 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0, .p3, .p0, .p1, .p2, .p1] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3, .p0, .p1, .p2, .p1] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3, .p0, .p1, .p2, .p1] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3, .p0, .p1, .p2, .p1] .p0, by decide⟩

theorem not_from4_C_55 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u55 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0, .p3, .p0, .p3, .p1, .p1] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3, .p0, .p3, .p1, .p1] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3, .p0, .p3, .p1, .p1] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3, .p0, .p3, .p1, .p1] .p0, by decide⟩

theorem not_from4_R_56 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u56 := by
  intro t
  cases t
  · exact ⟨envOf [false, false, true] false, by decide⟩
  · exact ⟨envOf [false, false, true] false, by decide⟩

theorem not_from4_C_56 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u56 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩

theorem not_from4_C_58 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u58 := by
  intro t
  cases t
  · exact ⟨envOf [.p0] .p0, by decide⟩
  · exact ⟨envOf [.p2] .p0, by decide⟩
  · exact ⟨envOf [.p0] .p0, by decide⟩
  · exact ⟨envOf [.p1] .p0, by decide⟩

theorem not_from4_C_59 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u59 := by
  intro t
  cases t
  · exact ⟨envOf [.p1] .p0, by decide⟩
  · exact ⟨envOf [.p2] .p0, by decide⟩
  · exact ⟨envOf [.p1] .p0, by decide⟩
  · exact ⟨envOf [.p0] .p0, by decide⟩

theorem not_from4_C_60 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u60 := by
  intro t
  cases t
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩
  · exact ⟨envOf [.p0, .p0, .p3] .p0, by decide⟩

theorem not_from4_R_61 : ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env u61 := by
  intro t
  cases t
  · exact ⟨envOf [false, false, true] false, by decide⟩
  · exact ⟨envOf [false, false, true] false, by decide⟩

theorem not_from4_C_62 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u62 := by
  intro t
  cases t
  · exact ⟨envOf [.p2, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p2, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p2, .p0] .p0, by decide⟩
  · exact ⟨envOf [.p2, .p0] .p0, by decide⟩

theorem not_from4_C_63 : ∀ t : Four, ∃ env : ℕ → Four, ¬ modelC.Holds t env u63 := by
  intro t
  cases t
  · exact ⟨envOf [.p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p1, .p2] .p0, by decide⟩
  · exact ⟨envOf [.p1, .p2] .p0, by decide⟩

/-! ### 式が定まらない受け渡し (図式): 道具の拾い方で拾えた 5 種

第 3 種 `ax (neg f)`・第 4 種 `ax (iffF f g)`・第 17 種 `ta (conj f (neg g))`・
第 46 種 `ta (conj (neg f) g)`・第 20 種 `le (iffF (var 0) (var 1)) (iffF (slotA f) (slotB f))` は、
f・g が任意の式で、`Taut` の証明を引数で受け取って渡すだけの箇所である (`taut_neg_zero`・
`subst_taut`・`le_of_taut` の定義の中と、phase10b・10i の `cert_ctx`)。交換と結合を足せば
`Pr4CA.holds_of_taut` がそのまま覆う。印刷の 4 本だけでは、次の代入例がモデル R で破れる。 -/

/-- 第 3 種の代入例 f := aā (`ax (neg (aā))`; ¬(aā) は恒真式)。 -/
theorem schema03_not_from4 :
    Taut (Form.neg (.conj (.var 0) (.neg (.var 0)))) ∧
    ∀ t : Bool, ∃ env : ℕ → Bool,
      ¬ modelR.Holds t env (.ax (.neg (.conj (.var 0) (.neg (.var 0))))) := by
  refine ⟨taut_of_tautCheck _ (by decide +kernel), ?_⟩
  intro t
  cases t
  · exact ⟨envOf [true] false, by decide⟩
  · exact ⟨envOf [false] false, by decide⟩

/-- 第 4 種の代入例 f := ab、g := ba。 -/
theorem schema04_not_from4 :
    Taut (Form.iffF (.conj (.var 0) (.var 1)) (.conj (.var 1) (.var 0))) ∧
    ∀ t : Bool, ∃ env : ℕ → Bool,
      ¬ modelR.Holds t env (.ax (.iffF (.conj (.var 0) (.var 1)) (.conj (.var 1) (.var 0)))) := by
  refine ⟨taut_of_tautCheck _ (by decide +kernel), ?_⟩
  intro t
  cases t <;> exact ⟨envOf [false, true] false, by decide⟩

/-- 第 17 種の代入例 f := a、g := a (`ta (aā)`)。 -/
theorem schema17_not_from4 :
    Taut (Use.ta (.conj (.var 0) (.neg (.var 0)))).taut ∧
    ∀ t : Bool, ∃ env : ℕ → Bool,
      ¬ modelR.Holds t env (.ta (.conj (.var 0) (.neg (.var 0)))) := by
  refine ⟨taut_of_tautCheck _ (by decide +kernel), ?_⟩
  intro t
  cases t
  · exact ⟨envOf [true] false, by decide⟩
  · exact ⟨envOf [false] false, by decide⟩

/-- 第 46 種の代入例 f := a、g := a (`ta (āa)`)。 -/
theorem schema46_not_from4 :
    Taut (Use.ta (.conj (.neg (.var 0)) (.var 0))).taut ∧
    ∀ t : Bool, ∃ env : ℕ → Bool,
      ¬ modelR.Holds t env (.ta (.conj (.neg (.var 0)) (.var 0))) := by
  refine ⟨taut_of_tautCheck _ (by decide +kernel), ?_⟩
  intro t
  cases t
  · exact ⟨envOf [false] false, by decide⟩
  · exact ⟨envOf [true] false, by decide⟩

/-- 第 20 種の代入例 f := var 0 (phase10b の定義で `slotA (var 0) = var 0`、
`slotB (var 0) = var 1`): `le (iffF a b) (iffF a b)`。 -/
theorem schema20_not_from4 :
    Taut (Use.le (.iffF (.var 0) (.var 1)) (.iffF (.var 0) (.var 1))).taut ∧
    ∀ t : Bool, ∃ env : ℕ → Bool,
      ¬ modelR.Holds t env (.le (.iffF (.var 0) (.var 1)) (.iffF (.var 0) (.var 1))) := by
  refine ⟨taut_of_tautCheck _ (by decide +kernel), ?_⟩
  intro t
  cases t
  · exact ⟨envOf [false, false] false, by decide⟩
  · exact ⟨envOf [false, true] false, by decide⟩

/-! ### 名前・`_`・補助の定義で渡す使用 5 か所 (第 66〜70 種): 図式 2、式の族 3

道具の拾い方では式として拾えなかった使用のうち、渡る先の式をソースで追ったもの。

* 第 66 種 `ax_iii_taut f` (f は任意): phase10d の `keynesSys` が欄 `ax_iii_taut` を公理で埋める行。
* 第 67 種 `taut_neg_zero _`: phase10f の `group_cond_ii_form`。`_` に入る式は、直前の `ht` の型から
  ḡ·(f·(f̄ + g)) (f・g は任意)。
* 第 68 種 `subst_taut _ _`: phase10k の `conj_disjL_distrib`。式は `taut_conj_disj (vars1 n)` の型から
  a(q₁ + … + qₙ) ≡ aq₁ + … + aqₙ (n は任意)。
* 第 69 種 `subst_taut _ _`: phase10k の `conjL_map_conj`。式は `taut_conj_conjL (vars1 (n + 1))` の型から
  (aq₁)(aq₂)… ≡ a(q₁q₂…) (q は n + 1 個)。
* 第 70 種 `subst_taut (conj (conjVars k) (var m)) (conjVars k)`: phase9c の `conjFin_component_certain`
  (m < k)。

`formConj`・`formDisj`・`vars1` は phase10k、`conjVars` は phase9c の定義を手で写したもので、写しと
もとの定義の一致は Lean の中では確かめていない (phase10k・phase9c はこのファイルと一緒に
import できない)。どれも、式が恒真式であることをここで証明し直してあるので、交換と結合を足せば
`Pr4CA.holds_of_taut` が覆う。印刷の 4 本だけでは、代入例がモデル R かモデル C で破れる。 -/

/-- 第 66 種の代入例 f := a + ā (`ax (a + ā)`)。 -/
theorem schema66_not_from4 :
    Taut (Form.disj (.var 0) (.neg (.var 0))) ∧
    ∀ t : Bool, ∃ env : ℕ → Bool,
      ¬ modelR.Holds t env (.ax (.disj (.var 0) (.neg (.var 0)))) := by
  refine ⟨taut_of_tautCheck _ (by decide +kernel), ?_⟩
  intro t
  cases t
  · exact ⟨envOf [false] false, by decide⟩
  · exact ⟨envOf [true] false, by decide⟩

/-- 第 67 種の図式: `ta (ḡ·(f·(f̄ + g)))` (f・g は任意の式)。 -/
def sch67 (f g : Form) : Use := .ta (.conj (.neg g) (.conj f (.disj (.neg f) g)))

/-- 第 67 種が求める式は、f・g が何であっても恒真式 (phase10f の `ht` と同じ証明)。 -/
theorem sch67_taut (f g : Form) : Taut (sch67 f g).taut := by
  intro v
  show (!(!(evalB v g) && (evalB v f && (!(evalB v f) || evalB v g)))) = true
  cases evalB v f <;> cases evalB v g <;> rfl

/-- 第 67 種は、交換と結合を足せば f・g が何であっても出る。 -/
theorem sch67_from_CA {α : Type u} (S : Pr4CA α) (e : α) (env : ℕ → α) (f g : Form) :
    S.Holds (S.add e (S.neg e)) env (sch67 f g) :=
  S.holds_of_taut e env _ (sch67_taut f g)

/-- 第 67 種の代入例 f := a、g := b は、印刷の 4 本を満たすモデル R で破れる。 -/
theorem schema67_not_from4 :
    ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env (sch67 (.var 0) (.var 1)) := by
  intro t
  cases t
  · exact ⟨envOf [false, false] false, by decide⟩
  · exact ⟨envOf [false, true] false, by decide⟩

/-- Form のリストの連言 (phase10k の `formConj` の写し)。 -/
def formConj : List Form → Form
  | [] => .tru
  | [f] => f
  | f :: g :: l => .conj f (formConj (g :: l))

/-- Form のリストの選言 (phase10k の `formDisj` の写し)。 -/
def formDisj : List Form → Form
  | [] => .fls
  | [f] => f
  | f :: g :: l => .disj f (formDisj (g :: l))

/-- 変数 1, …, n の列 (phase10k の `vars1` の写し)。 -/
def vars1 (n : ℕ) : List Form := (List.range n).map (fun i => Form.var (i + 1))

/-- 変数 var 0 … var (k − 1) の連言 (phase9c の `conjVars` の写し)。 -/
def conjVars : ℕ → Form
  | 0 => Form.tru
  | k + 1 => Form.conj (conjVars k) (Form.var k)

theorem evalB_formDisj (v : ℕ → Bool) :
    ∀ fs : List Form, evalB v (formDisj fs) = fs.any (evalB v)
  | [] => rfl
  | [f] => by simp [formDisj]
  | f :: g :: l => by
      rw [show formDisj (f :: g :: l) = Form.disj f (formDisj (g :: l)) from rfl]
      simp only [evalB, evalB_formDisj v (g :: l), List.any_cons]

/-- 第 68 種の式の族: a(q₁ + … + qₙ) ≡ aq₁ + … + aqₙ (a は `var 0`、qᵢ は `var i`)。 -/
def fam68 (n : ℕ) : Use :=
  .su (.conj (.var 0) (formDisj (vars1 n))) (formDisj ((vars1 n).map (Form.conj (.var 0))))

/-- 第 68 種が求める式は、どの n でも恒真式 (phase10k の `taut_conj_disj` と同じ証明)。 -/
theorem fam68_taut (n : ℕ) : Taut (fam68 n).taut := by
  intro v
  have key : ∀ gs : List Form,
      (v 0 && gs.any (evalB v)) = gs.any (fun f => v 0 && evalB v f) := by
    intro gs
    induction gs with
    | nil => simp
    | cons g gs ih =>
        simp only [List.any_cons]
        cases v 0 <;> simp_all
  show evalB v (Form.iffF (Form.conj (Form.var 0) (formDisj (vars1 n)))
    (formDisj ((vars1 n).map (Form.conj (Form.var 0))))) = true
  simp only [evalB, evalB_formDisj, List.any_map, Function.comp_def, beq_iff_eq]
  exact key (vars1 n)

/-- 第 68 種は、交換と結合を足せばどの n でも出る。 -/
theorem fam68_from_CA {α : Type u} (S : Pr4CA α) (e : α) (env : ℕ → α) (n : ℕ) :
    S.Holds (S.add e (S.neg e)) env (fam68 n) :=
  S.holds_of_taut e env _ (fam68_taut n)

/-- 第 68 種の n = 2 は第 9 種 (分配) と同じ式。印刷の 4 本だけではモデル C で破れる
(`not_from4_C_09`)。 -/
theorem fam68_two : fam68 2 = u09 := rfl

/-- 第 69 種の式の族: (aq₁)(aq₂)… ≡ a(q₁q₂…) (q は n + 1 個)。 -/
def fam69 (n : ℕ) : Use :=
  .su (formConj ((vars1 (n + 1)).map (Form.conj (.var 0))))
    (.conj (.var 0) (formConj (vars1 (n + 1))))

/-- リストが空でなければ (af₁)(af₂)… ≡ a(f₁f₂…) は恒真式 (phase10k の `taut_conj_conjL` と
同じ証明)。 -/
theorem taut_conj_conjL :
    ∀ fs : List Form, fs ≠ [] →
      Taut (Form.iffF (formConj (fs.map (Form.conj (Form.var 0))))
        (Form.conj (Form.var 0) (formConj fs)))
  | [], hne => absurd rfl hne
  | [f], _ => by
      intro v
      simp [formConj, evalB]
  | f :: g :: l, _ => by
      intro v
      have ih := taut_conj_conjL (g :: l) (by simp) v
      simp only [evalB, beq_iff_eq] at ih
      rw [show formConj (List.map (Form.conj (Form.var 0)) (f :: g :: l))
          = Form.conj (Form.conj (Form.var 0) f)
              (formConj (List.map (Form.conj (Form.var 0)) (g :: l))) from rfl,
        show formConj (f :: g :: l) = Form.conj f (formConj (g :: l)) from rfl]
      simp only [evalB, beq_iff_eq]
      rw [ih]
      cases v 0 <;> simp

/-- 第 69 種が求める式は、どの n でも恒真式。 -/
theorem fam69_taut (n : ℕ) : Taut (fam69 n).taut :=
  taut_conj_conjL (vars1 (n + 1)) (by simp [vars1])

/-- 第 69 種は、交換と結合を足せばどの n でも出る。 -/
theorem fam69_from_CA {α : Type u} (S : Pr4CA α) (e : α) (env : ℕ → α) (n : ℕ) :
    S.Holds (S.add e (S.neg e)) env (fam69 n) :=
  S.holds_of_taut e env _ (fam69_taut n)

/-- 第 69 種の q が 2 個の場合は第 16 種と同じ式。印刷の 4 本だけではモデル C で破れる
(`not_from4_C_16`)。 -/
theorem fam69_one : fam69 1 = u16 := rfl

/-- 第 70 種の式の族: (a₀a₁…a_{k−1})·a_m ≡ a₀a₁…a_{k−1} (m < k)。 -/
def fam70 (k m : ℕ) : Use := .su (.conj (conjVars k) (.var m)) (conjVars k)

theorem evalB_conjVars (v : ℕ → Bool) :
    ∀ k, (evalB v (conjVars k) = true ↔ ∀ i, i < k → v i = true)
  | 0 => by simp [conjVars, evalB]
  | k + 1 => by
      simp only [conjVars, evalB, Bool.and_eq_true, evalB_conjVars v k]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact h1 i hi
        · exact h2
      · intro h
        exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩

/-- 第 70 種が求める式は、m < k ならば恒真式 (phase9c の `taut_conj_component` と同じ証明)。 -/
theorem fam70_taut (k m : ℕ) (hm : m < k) : Taut (fam70 k m).taut := by
  intro v
  show evalB v (Form.iffF (Form.conj (conjVars k) (Form.var m)) (conjVars k)) = true
  simp only [evalB]
  cases hc : evalB v (conjVars k)
  · simp
  · have := (evalB_conjVars v k).mp hc m hm
    simp [this]

/-- 第 70 種は、交換と結合を足せばどの m < k でも出る。 -/
theorem fam70_from_CA {α : Type u} (S : Pr4CA α) (e : α) (env : ℕ → α) (k m : ℕ) (hm : m < k) :
    S.Holds (S.add e (S.neg e)) env (fam70 k m) :=
  S.holds_of_taut e env _ (fam70_taut k m hm)

/-- 第 70 種の代入例 k = 2、m = 0 ((`tru`·a)·b)·a ≡ (`tru`·a)·b は、印刷の 4 本を満たす
モデル R で破れる。 -/
theorem schema70_not_from4 :
    ∀ t : Bool, ∃ env : ℕ → Bool, ¬ modelR.Holds t env (fam70 2 0) := by
  intro t
  cases t <;> exact ⟨envOf [false, true] false, by decide⟩

end TP12.CommAssoc

/-! # 監査クエリ (判定数には数えない) -/

#print axioms TP12.CommAssoc.Pr4.iii_4_dual
#print axioms TP12.CommAssoc.Pr4CA.mul_comm
#print axioms TP12.CommAssoc.Pr4CA.mul_assoc
#print axioms TP12.CommAssoc.Pr4CA.top_const
#print axioms TP12.CommAssoc.Pr4CA.bot_const
#print axioms TP12.CommAssoc.Pr4CA.add_top
#print axioms TP12.CommAssoc.Pr4CA.mul_bot
#print axioms TP12.CommAssoc.Pr4CA.absorb_add
#print axioms TP12.CommAssoc.Pr4CA.absorb_mul
#print axioms TP12.CommAssoc.Pr4CA.distrib
#print axioms TP12.CommAssoc.Pr4CA.distrib_dual
#print axioms TP12.CommAssoc.Pr4CA.toBooleanAlgebra
#print axioms TP12.CommAssoc.Pr4CA.toBooleanAlgebra_ops
#print axioms TP12.CommAssoc.iii_2_of_others
#print axioms TP12.CommAssoc.Pr4CA.ofThree
#print axioms TP12.CommAssoc.Pr4Rel.quot
#print axioms TP12.CommAssoc.taut_interpBA
#print axioms TP12.CommAssoc.Pr4CA.taut_top
#print axioms TP12.CommAssoc.Pr4CA.holds_of_taut
#print axioms TP12.CommAssoc.add_comm_not_from_4_and_assoc
#print axioms TP12.CommAssoc.add_assoc_distrib_not_from_4_and_comm
#print axioms TP12.CommAssoc.uses_taut
#print axioms TP12.CommAssoc.uses_from_CA
#print axioms TP12.CommAssoc.from4_08
#print axioms TP12.CommAssoc.from4_12
#print axioms TP12.CommAssoc.from4_13
#print axioms TP12.CommAssoc.from4_14
#print axioms TP12.CommAssoc.from4_15
#print axioms TP12.CommAssoc.from4_24
#print axioms TP12.CommAssoc.from4_27
#print axioms TP12.CommAssoc.from4_32
#print axioms TP12.CommAssoc.from4_37
#print axioms TP12.CommAssoc.from4_41
#print axioms TP12.CommAssoc.from4_44
#print axioms TP12.CommAssoc.from4_45
#print axioms TP12.CommAssoc.from4_57
#print axioms TP12.CommAssoc.from4_64
#print axioms TP12.CommAssoc.from4_65
#print axioms TP12.CommAssoc.schema66_not_from4
#print axioms TP12.CommAssoc.sch67_from_CA
#print axioms TP12.CommAssoc.schema67_not_from4
#print axioms TP12.CommAssoc.fam68_from_CA
#print axioms TP12.CommAssoc.fam68_two
#print axioms TP12.CommAssoc.fam69_from_CA
#print axioms TP12.CommAssoc.fam69_one
#print axioms TP12.CommAssoc.fam70_from_CA
#print axioms TP12.CommAssoc.schema70_not_from4
#print axioms TP12.CommAssoc.comm_07
#print axioms TP12.CommAssoc.comm_33
#print axioms TP12.CommAssoc.comm_38
#print axioms TP12.CommAssoc.comm_52
#print axioms TP12.CommAssoc.comm_61
#print axioms TP12.CommAssoc.schema03_not_from4
#print axioms TP12.CommAssoc.schema04_not_from4
#print axioms TP12.CommAssoc.schema17_not_from4
#print axioms TP12.CommAssoc.schema20_not_from4
#print axioms TP12.CommAssoc.schema46_not_from4
#print axioms TP12.CommAssoc.not_from4_R_01
#print axioms TP12.CommAssoc.not_from4_C_01
#print axioms TP12.CommAssoc.not_from4_R_02
#print axioms TP12.CommAssoc.not_from4_C_02
#print axioms TP12.CommAssoc.not_from4_C_05
#print axioms TP12.CommAssoc.not_from4_C_06
#print axioms TP12.CommAssoc.not_from4_R_07
#print axioms TP12.CommAssoc.not_from4_C_09
#print axioms TP12.CommAssoc.not_from4_C_10
#print axioms TP12.CommAssoc.not_from4_R_11
#print axioms TP12.CommAssoc.not_from4_C_11
#print axioms TP12.CommAssoc.not_from4_C_16
#print axioms TP12.CommAssoc.not_from4_C_18
#print axioms TP12.CommAssoc.not_from4_R_19
#print axioms TP12.CommAssoc.not_from4_C_19
#print axioms TP12.CommAssoc.not_from4_R_21
#print axioms TP12.CommAssoc.not_from4_C_21
#print axioms TP12.CommAssoc.not_from4_R_22
#print axioms TP12.CommAssoc.not_from4_C_22
#print axioms TP12.CommAssoc.not_from4_C_23
#print axioms TP12.CommAssoc.not_from4_R_25
#print axioms TP12.CommAssoc.not_from4_C_25
#print axioms TP12.CommAssoc.not_from4_R_26
#print axioms TP12.CommAssoc.not_from4_C_26
#print axioms TP12.CommAssoc.not_from4_C_28
#print axioms TP12.CommAssoc.not_from4_R_29
#print axioms TP12.CommAssoc.not_from4_C_29
#print axioms TP12.CommAssoc.not_from4_R_30
#print axioms TP12.CommAssoc.not_from4_C_30
#print axioms TP12.CommAssoc.not_from4_R_31
#print axioms TP12.CommAssoc.not_from4_C_31
#print axioms TP12.CommAssoc.not_from4_R_33
#print axioms TP12.CommAssoc.not_from4_R_34
#print axioms TP12.CommAssoc.not_from4_C_34
#print axioms TP12.CommAssoc.not_from4_R_35
#print axioms TP12.CommAssoc.not_from4_C_35
#print axioms TP12.CommAssoc.not_from4_C_36
#print axioms TP12.CommAssoc.not_from4_R_38
#print axioms TP12.CommAssoc.not_from4_R_39
#print axioms TP12.CommAssoc.not_from4_C_39
#print axioms TP12.CommAssoc.not_from4_C_40
#print axioms TP12.CommAssoc.not_from4_R_42
#print axioms TP12.CommAssoc.not_from4_C_42
#print axioms TP12.CommAssoc.not_from4_R_43
#print axioms TP12.CommAssoc.not_from4_C_43
#print axioms TP12.CommAssoc.not_from4_R_47
#print axioms TP12.CommAssoc.not_from4_C_47
#print axioms TP12.CommAssoc.not_from4_C_48
#print axioms TP12.CommAssoc.not_from4_R_49
#print axioms TP12.CommAssoc.not_from4_C_49
#print axioms TP12.CommAssoc.not_from4_R_50
#print axioms TP12.CommAssoc.not_from4_C_50
#print axioms TP12.CommAssoc.not_from4_R_51
#print axioms TP12.CommAssoc.not_from4_C_51
#print axioms TP12.CommAssoc.not_from4_R_52
#print axioms TP12.CommAssoc.not_from4_C_53
#print axioms TP12.CommAssoc.not_from4_R_54
#print axioms TP12.CommAssoc.not_from4_C_54
#print axioms TP12.CommAssoc.not_from4_C_55
#print axioms TP12.CommAssoc.not_from4_R_56
#print axioms TP12.CommAssoc.not_from4_C_56
#print axioms TP12.CommAssoc.not_from4_C_58
#print axioms TP12.CommAssoc.not_from4_C_59
#print axioms TP12.CommAssoc.not_from4_C_60
#print axioms TP12.CommAssoc.not_from4_R_61
#print axioms TP12.CommAssoc.not_from4_C_62
#print axioms TP12.CommAssoc.not_from4_C_63
