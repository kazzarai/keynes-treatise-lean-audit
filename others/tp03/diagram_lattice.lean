/- ============================================================
   others/tp03/diagram_lattice.lean — B71
   第 3 章の図 (folio 39) の 9 点は束をなすか。第 3 章の性質の一覧から束であることは出るか。

   **Keynes の式の検証ではなく、報告者が足す定理である** (台帳 docs/全数台帳 に対応する行は無い。
   判定数にも数えない)。

   出典アンカー (1921 年 Macmillan 初版の頁画像 folio_038–040.png と hires の切り抜きで照合):
   - folio 38 §19 (i.)–(iv.): 順序系列の性質の一覧。(i.) 不可能性と確実性の間、(ii.) "not in
     general compact"、(iii.) "The same degree of probability can lie on more than one path"、
     (iv.) ABC・BCD から ABCD。
   - folio 39 §20: 図と図の説明 ("V is less than the numerical probability A, and is also less
     than W, X, and Y. X and Y are both greater than W, and greater than V, but are not
     comparable with one another, or with A. V and Z are both less than W, X, and Y, but are not
     comparable with one another; U is not quantitatively comparable with any of the
     probabilities V, W, X, Y, Z.")、"It is possible, therefore, for paths to intersect and
     cross."
   - folio 39–40 §21 (i.)–(v.)。

   頁で確かめたこと:
   - folio 38–40 の §19–21 に、二つの確率の最小の上界・最大の下界 (二つのどちらよりも大きい
     確率のうち最小のもの、に当たる言い方) の記述は無い。束 (lattice) の語も無い。
   - folio 39 の図の線 (hires で確認): 道は O–U–I、O–Z–W、O–V–W、W–X–I、W–Y–I、V–A、O–A–I。
     Z を通る弧と V を通る弧は W で交わり、W から先は X を通って I へ行く線と Y を通って I へ行く
     線に分かれる。A と W、A と Z、U と A を同じ向きに結ぶ道は無い (A から W へは V まで戻る
     必要がある。A と Z、U と A を結ぶ道は O か I を通るものだけ)。本文はこの 3 対の大小を
     書いていない。phase12a の D9 が「比べられない」と置いているのと合う。

   読み (定理ではない): 図では V と Z がともに X と Y より小さく、V–X、V–Y、Z–X、Z–Y の四つの道が
   一点 W を通る。§ 5 の補間の条件は、この形 (二つの点がともに別の二つの点より小さいとき、間に
   一点がある) を一般に求めるものである。Keynes の本文にこの条件は無い。

   内容:
   § 0 2 点の上限・下限の言い換え (lub_pair_iff・glb_pair_iff)。
   § 1 問い 1: D9 (phase12a の図の 9 点) のどの 2 点にも最小の上界と最大の下界がある
       (d9_has_lub・d9_has_glb)。上限・下限の表 sup9・inf9、六つの対の値 (d9_pairs)、
       Lattice D9 のインスタンス。分配束でない (d9_not_distrib・d9_not_distrib_order)、
       モジュラー束でもない (d9_not_modular・d9_not_modular_order)。
   § 2 問い 2 のモデル: D9 から W を除いた 8 点 D8 (順序・数値経路・加法・乗法は D9 のものを
       そのまま制限)。diagramNoW は Core と IncompArg を満たす (diagramNoW_full)。V と Z に最小の
       上界が無く、X と Y に最大の下界が無い (d8_no_lub・d8_no_glb)。上限が無い対は V と Z だけ、
       下限が無い対は X と Y だけ (d8_lub_fails_iff・d8_glb_fails_iff)。
   § 3 第 3 章 §19 (i.)(iv.)・§21 (i.)–(iii.) に当たる性質と、§21 (iv.) の非狭義形 (A ≤ B) と
       修正形 (A ≠ B を足した形) は Core を満たすどの構造でも成り立ち (core_ch3)、§19 (iii.) は
       Full から出る (full_19_iii)。§21 (iv.) の印刷どおりの形 B > A は台帳 ch03-022 で ✎
       (phase12a の th_3_21_iv_printed_refuted)。diagramNoW への当てはめ。
   § 4 まとめ: 束であることは Full から独立 (lattice_independent_of_full・
       lattice_not_from_full・lattice_not_refuted_by_full)。
   § 5 何を足せば束になるか: 補間の条件 Interp (a, b ≤ c, d ならば a, b ≤ e ≤ c, d となる e が
       ある)。最大の点があり < が整礎なら Interp から上限が出る (lub_of_interp)、最小の点があり
       > が整礎なら下限が出る (glb_of_interp)。逆に上限 (または下限) がいつもあれば Interp が
       成り立つ。有限の構造で Core を満たすものでは、Interp ⇔ 束 (core_interp_iff_lattice)。
       D9 は Interp を満たし (d9_interp)、D8 は満たさない (d8_not_interp)。
       有限性 (整礎性) は落とせない: 無限に下る列をもつ構造 descending は Full と Interp を
       満たすが、a と b に最小の上界が無い (descending_full_interp_no_lub)。
       **Interp と有限性 (整礎性) は Keynes の本文に無い条件で、定理の仮定に明示してある。**
   § 6 依存公理の検査 (run_cmd) と #print axioms。

   届いていない範囲:
   - § 5 の定理が Core から使うのは (iii.) の ÔA・ÂI (最小の点 O、最大の点 I) だけである。
     数値経路・加法・乗法の欄は束であるかどうかに関わらない。
   - 数値経路を ℚ ∩ [0,1] 全体にとった構造は作っていない (D8 の数値経路は {0, 1/2, 1} の像、
     descending の数値経路は {0, 1} の像)。
   - phase12a の公理 (Deg の上) を満たす型 Deg そのものが束かどうかは、公理から決まらない
     (§ 4 がその内容)。
   ============================================================ -/

import phases.keynes_part_i_phase12a_order

namespace TP03

open KeynesOrderIII

/-! ## § 0 2 点の上限・下限の言い換え -/

/-- s が {x, y} の最小の上界 ⇔ s は x, y の上界で、x, y のどの上界 c についても s ≤ c。 -/
theorem lub_pair_iff {D : Type} [Preorder D] (x y s : D) :
    IsLUB {x, y} s ↔ (x ≤ s ∧ y ≤ s) ∧ ∀ c, x ≤ c → y ≤ c → s ≤ c := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨h₁ (by simp), h₁ (by simp)⟩,
      fun c hx hy => h₂ (by rintro z (rfl | rfl) <;> assumption)⟩
  · rintro ⟨⟨hx, hy⟩, h⟩
    refine ⟨?_, fun c hc => h c (hc (by simp)) (hc (by simp))⟩
    rintro z (rfl | rfl) <;> assumption

/-- i が {x, y} の最大の下界 ⇔ i は x, y の下界で、x, y のどの下界 c についても c ≤ i。 -/
theorem glb_pair_iff {D : Type} [Preorder D] (x y i : D) :
    IsGLB {x, y} i ↔ (i ≤ x ∧ i ≤ y) ∧ ∀ c, c ≤ x → c ≤ y → c ≤ i := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨h₁ (by simp), h₁ (by simp)⟩,
      fun c hx hy => h₂ (by rintro z (rfl | rfl) <;> assumption)⟩
  · rintro ⟨⟨hx, hy⟩, h⟩
    refine ⟨?_, fun c hc => h c (hc (by simp)) (hc (by simp))⟩
    rintro z (rfl | rfl) <;> assumption

/-! ## § 1 問い 1: 図の 9 点は束である -/

open D9 in
/-- D9 の上限の表: 比べられる 2 点は大きいほう、V と Z は W、ほかの比べられない対は I。 -/
def sup9 (x y : D9) : D9 :=
  if le9 x y then y else if le9 y x then x else
    match x, y with
    | V, Z => W
    | Z, V => W
    | _, _ => I

open D9 in
/-- D9 の下限の表: 比べられる 2 点は小さいほう、X と Y は W、A と W・X・Y は V、
    ほかの比べられない対は O。 -/
def inf9 (x y : D9) : D9 :=
  if le9 x y then x else if le9 y x then y else
    match x, y with
    | X, Y => W
    | Y, X => W
    | A, W => V
    | W, A => V
    | A, X => V
    | X, A => V
    | A, Y => V
    | Y, A => V
    | _, _ => O

/-- 表 sup9 の値は最小の上界である。 -/
theorem sup9_isLUB (x y : D9) : IsLUB {x, y} (sup9 x y) := by
  rw [lub_pair_iff]
  revert x y
  decide

/-- 表 inf9 の値は最大の下界である。 -/
theorem inf9_isGLB (x y : D9) : IsGLB {x, y} (inf9 x y) := by
  rw [glb_pair_iff]
  revert x y
  decide

/-- **問い 1 (上限)**: D9 のどの 2 点にも最小の上界がある。 -/
theorem d9_has_lub : ∀ x y : D9, ∃ s, IsLUB {x, y} s := fun x y => ⟨_, sup9_isLUB x y⟩

/-- **問い 1 (下限)**: D9 のどの 2 点にも最大の下界がある。 -/
theorem d9_has_glb : ∀ x y : D9, ∃ i, IsGLB {x, y} i := fun x y => ⟨_, inf9_isGLB x y⟩

/-- 最小の上界は一つに決まる: s が {x, y} の最小の上界なら s = sup9 x y。 -/
theorem d9_lub_unique (x y s : D9) (h : IsLUB {x, y} s) : s = sup9 x y :=
  h.unique (sup9_isLUB x y)

/-- 最大の下界は一つに決まる: i が {x, y} の最大の下界なら i = inf9 x y。 -/
theorem d9_glb_unique (x y i : D9) (h : IsGLB {x, y} i) : i = inf9 x y :=
  h.unique (inf9_isGLB x y)

open D9 in
/-- 六つの対の上限・下限: (V, Z) は W と O、(X, Y) は I と W、(A, X) は I と V、
    (A, W) は I と V、(U, V) は I と O、(U, A) は I と O。 -/
theorem d9_pairs :
    IsLUB {V, Z} W ∧ IsGLB {V, Z} O ∧
    IsLUB {X, Y} I ∧ IsGLB {X, Y} W ∧
    IsLUB {A, X} I ∧ IsGLB {A, X} V ∧
    IsLUB {A, W} I ∧ IsGLB {A, W} V ∧
    IsLUB {U, V} I ∧ IsGLB {U, V} O ∧
    IsLUB {U, A} I ∧ IsGLB {U, A} O := by
  simp only [lub_pair_iff, glb_pair_iff]
  split_ands <;> decide

open D9 in
/-- U とほかの中間の点 (A, V, W, X, Y, Z) との上限は I、下限は O。 -/
theorem d9_U_pairs :
    ∀ x : D9, x ≠ O → x ≠ I → x ≠ U → IsLUB {U, x} I ∧ IsGLB {U, x} O := by
  simp only [lub_pair_iff, glb_pair_iff]
  decide

/-- D9 の束の構造 (順序は phase12a のもの、上限・下限は表 sup9・inf9)。 -/
instance instLatticeD9 : Lattice D9 where
  __ := (inferInstance : PartialOrder D9)
  sup := sup9
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf := inf9
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

/-- 束の ⊔・⊓ は表 sup9・inf9 と一致する。 -/
theorem d9_sup_inf_eq (x y : D9) : x ⊔ y = sup9 x y ∧ x ⊓ y = inf9 x y := ⟨rfl, rfl⟩

open D9 in
/-- 六つの対の値 (⊔・⊓ の形)。 -/
theorem d9_pairs_values :
    V ⊔ Z = W ∧ V ⊓ Z = O ∧ X ⊔ Y = I ∧ X ⊓ Y = W ∧ A ⊔ X = I ∧ A ⊓ X = V ∧
    A ⊔ W = I ∧ A ⊓ W = V ∧ U ⊔ V = I ∧ U ⊓ V = O ∧ U ⊔ A = I ∧ U ⊓ A = O := by
  decide

open D9 in
/-- **分配束ではない** (束の演算の形): U, A, Z で (U ⊔ A) ⊓ Z = Z、(U ⊓ Z) ⊔ (A ⊓ Z) = O。 -/
theorem d9_not_distrib :
    (U ⊔ A) ⊓ Z = Z ∧ (U ⊓ Z) ⊔ (A ⊓ Z) = O ∧
    ¬ ∀ x y z : D9, (x ⊔ y) ⊓ z = (x ⊓ z) ⊔ (y ⊓ z) := by
  decide

open D9 in
/-- **分配束ではない** (順序だけの形; インスタンスに依らない): {U, A} の上限は I、{I, Z} の下限は Z、
    {U, Z}・{A, Z} の下限は O、{O, O} の上限は O で、Z ≠ O。上限・下限は一つに決まるので
    (d9_lub_unique・d9_glb_unique)、この順序の上のどの束の構造でも分配律は成り立たない。 -/
theorem d9_not_distrib_order :
    IsLUB {U, A} I ∧ IsGLB {I, Z} Z ∧ IsGLB {U, Z} O ∧ IsGLB {A, Z} O ∧ IsLUB {O, O} O ∧
    Z ≠ O := by
  simp only [lub_pair_iff, glb_pair_iff]
  decide

open D9 in
/-- U, A, Z は互いに比べられず、どの 2 つの上限も I、下限も O
    (5 点 O, U, A, Z, I は分配律を破る形をなす)。 -/
theorem d9_UAZ :
    Incomp U A ∧ Incomp U Z ∧ Incomp A Z ∧
    U ⊔ A = I ∧ U ⊔ Z = I ∧ A ⊔ Z = I ∧ U ⊓ A = O ∧ U ⊓ Z = O ∧ A ⊓ Z = O := by
  unfold Incomp
  decide

open D9 in
/-- **モジュラー束でもない** (束の演算の形): V ≤ A だが (V ⊔ U) ⊓ A = A、V ⊔ (U ⊓ A) = V。 -/
theorem d9_not_modular_values :
    V ≤ A ∧ (V ⊔ U) ⊓ A = A ∧ V ⊔ (U ⊓ A) = V ∧
    ¬ ∀ x y z : D9, x ≤ z → (x ⊔ y) ⊓ z = x ⊔ (y ⊓ z) := by
  decide

open D9 in
/-- **モジュラー束でもない** (Mathlib の IsModularLattice の形)。 -/
theorem d9_not_modular : ¬ IsModularLattice D9 := fun h =>
  absurd (h.sup_inf_le_assoc_of_le (x := V) U (z := A) (by decide)) (by decide)

open D9 in
/-- **モジュラー束でもない** (順序だけの形): V ≤ A、{V, U} の上限は I、{I, A} の下限は A、
    {U, A} の下限は O、{V, O} の上限は V で、A ≠ V (5 点 O, V, A, U, I)。 -/
theorem d9_not_modular_order :
    V ≤ A ∧ IsLUB {V, U} I ∧ IsGLB {I, A} A ∧ IsGLB {U, A} O ∧ IsLUB {V, O} V ∧ A ≠ V := by
  simp only [lub_pair_iff, glb_pair_iff]
  decide

/-! ## § 2 問い 2 のモデル: 図から W を除いた 8 点 -/

/-- folio 39 の図の点から W を除いた 8 点。 -/
inductive D8 | O | A | I | U | V | X | Y | Z
  deriving DecidableEq, Fintype, Repr

namespace D8

/-- D8 の点を D9 の同じ名前の点に送る。 -/
def toD9 : D8 → D9
  | O => D9.O
  | A => D9.A
  | I => D9.I
  | U => D9.U
  | V => D9.V
  | X => D9.X
  | Y => D9.Y
  | Z => D9.Z

theorem toD9_injective : Function.Injective toD9 := by
  unfold Function.Injective
  decide

/-- D8 の順序: D9 の順序をそのまま制限したもの。 -/
instance : PartialOrder D8 := PartialOrder.lift toD9 toD9_injective

instance decLe : DecidableRel (α := D8) (· ≤ ·) :=
  fun x y => inferInstanceAs (Decidable (toD9 x ≤ toD9 y))

instance decLt : DecidableRel (α := D8) (· < ·) :=
  fun x y => inferInstanceAs (Decidable (toD9 x < toD9 y))

/-- 数値経路: 0 ↦ O, 1/2 ↦ A, 1 ↦ I (D9 の num9 と同じ)。 -/
def num8 (q : ℚ) : D8 := if q = 0 then O else if q = 1 / 2 then A else if q = 1 then I else O

/-- 加法: O + y = y, x + O = x, A + A = I、ほかは未定義 (D9 の add9 と同じ)。 -/
def add8 : D8 → D8 → Option D8
  | O, y => some y
  | x, O => some x
  | A, A => some I
  | _, _ => none

/-- 乗法: O·y = O, x·O = O, I·y = y, x·I = x、ほかは未定義 (D9 の mul9 と同じ)。 -/
def mul8 : D8 → D8 → Option D8
  | O, _ => some O
  | _, O => some O
  | I, y => some y
  | x, I => some x
  | _, _ => none

end D8

open D8 in
/-- folio 39 の図から W を除いたモデル (命題集合も 8 点、a/h = a)。 -/
def diagramNoW : OrderSeries D8 D8 :=
  ⟨O, I, fun a _ => a, {0, 1 / 2, 1}, num8, add8, mul8⟩

/-- diagramNoW は diagram の W 以外の部分である: 点は W 以外の 8 点にちょうど当たり、順序・
    数値経路・加法・乗法は D9 のものと一致する。 -/
theorem diagramNoW_sub_diagram :
    (∀ z : D9, (∃ x : D8, D8.toD9 x = z) ↔ z ≠ D9.W) ∧
    (∀ x y : D8, D8.toD9 x ≤ D8.toD9 y ↔ x ≤ y) ∧
    D8.toD9 diagramNoW.O = diagram.O ∧ D8.toD9 diagramNoW.I = diagram.I ∧
    diagramNoW.numD = diagram.numD ∧
    (∀ q : ℚ, D8.toD9 (diagramNoW.num q) = diagram.num q) ∧
    (∀ x y : D8, (diagramNoW.add x y).map D8.toD9 = diagram.add (D8.toD9 x) (D8.toD9 y)) ∧
    (∀ x y : D8, (diagramNoW.mul x y).map D8.toD9 = diagram.mul (D8.toD9 x) (D8.toD9 y)) := by
  refine ⟨by decide, fun _ _ => Iff.rfl, rfl, rfl, rfl, ?_, by decide, by decide⟩
  intro q
  simp only [diagramNoW, diagram, D8.num8, D9.num9]
  split_ifs <;> rfl

theorem diagramNoW_core : diagramNoW.Core where
  OA x := ⟨le_rfl, by cases x <;> decide⟩
  AI x := ⟨by cases x <;> decide, by cases x <;> decide⟩
  num_O := by simp [diagramNoW, D8.num8]
  num_I := by norm_num [diagramNoW, D8.num8]
  numD_ends := by simp [diagramNoW]
  numD_range := by
    intro p hp
    simp only [diagramNoW, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  num_order := by
    intro p hp q hq
    simp only [diagramNoW, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq ⊢
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      norm_num [D8.num8] <;> decide
  add_num := by
    intro p hp q hq hpq
    simp only [diagramNoW, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq hpq ⊢
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first
      | (norm_num [D8.num8]; rfl)
      | (norm_num at hpq)
  mul_num := by
    intro p hp q hq hpq
    simp only [diagramNoW, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq hpq ⊢
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first
      | (norm_num [D8.num8]; rfl)
      | (norm_num at hpq)
  ivb_mul_lt := by decide
  ivb_add_gt := by decide
  ivb_mul_eq := by decide
  ivb_add_eq := by decide
  ivc_mul := by decide +kernel
  ivc_add := by decide +kernel

/-- 比べられない確率関係の対: a = V, b = Z (前提は任意)。 -/
theorem diagramNoW_incompArg : diagramNoW.IncompArg :=
  ⟨D8.V, D8.V, D8.Z, D8.V, by unfold Incomp; decide⟩

/-- diagramNoW は全公理 (Core と IncompArg) を満たす。 -/
theorem diagramNoW_full : diagramNoW.Full := ⟨diagramNoW_core, diagramNoW_incompArg⟩

open D8 in
/-- folio 39 の文の大小関係のうち W に触れないものは D8 でも成り立ち、比べられない対も同じ。 -/
theorem diagramNoW_folio39 :
    V < A ∧ V < X ∧ V < Y ∧ Z < X ∧ Z < Y ∧ O < A ∧ A < I ∧
    Incomp X Y ∧ Incomp X A ∧ Incomp Y A ∧ Incomp V Z ∧
    Incomp U V ∧ Incomp U X ∧ Incomp U Y ∧ Incomp U Z ∧ Incomp U A := by
  unfold Incomp
  decide

open D8 in
/-- **束でない (上限)**: D8 では V と Z に最小の上界が無い (上界は X, Y, I で、X と Y は
    比べられない)。 -/
theorem d8_no_lub : ¬ ∃ s : D8, IsLUB {V, Z} s := by
  simp only [lub_pair_iff]
  decide

open D8 in
/-- **束でない (下限)**: D8 では X と Y に最大の下界が無い (下界は V, Z, O)。 -/
theorem d8_no_glb : ¬ ∃ i : D8, IsGLB {X, Y} i := by
  simp only [glb_pair_iff]
  decide

open D8 in
/-- V と Z の上界は X, Y, I だけ。 -/
theorem d8_upper_VZ : ∀ c : D8, (V ≤ c ∧ Z ≤ c) ↔ (c = X ∨ c = Y ∨ c = I) := by decide

open D8 in
/-- D8 で最小の上界が無い対は V と Z だけ。 -/
theorem d8_lub_fails_iff :
    ∀ x y : D8, (¬ ∃ s, IsLUB {x, y} s) ↔ (x = V ∧ y = Z) ∨ (x = Z ∧ y = V) := by
  simp only [lub_pair_iff]
  decide

open D8 in
/-- D8 で最大の下界が無い対は X と Y だけ。 -/
theorem d8_glb_fails_iff :
    ∀ x y : D8, (¬ ∃ i, IsGLB {x, y} i) ↔ (x = X ∧ y = Y) ∨ (x = Y ∧ y = X) := by
  simp only [glb_pair_iff]
  decide

/-! ## § 3 第 3 章の性質は Core (Full) を満たすどの構造でも成り立つ -/

/-- Core を満たすどの構造でも、§19 (i.)・§21 (ii.) (どの確率も O と I の間)、§19 (iv.)
    (ABC・BCD から ABCD)、§21 (i.)、§21 (iii.) (ÔA・ÂI)、§21 (iv.) の非狭義形と修正形
    (phase12a の th_3_19_i・th_3_19_iv・th_3_21_i・th_3_21_ii・th_3_21_iii_OA・
    th_3_21_iii_AI・th_3_21_iv_le・th_3_21_iv_corr と同じ文) が成り立つ。
    Core から使うのは OA・AI だけで、§19 (iv.)・§21 (i.)(iv.) は半順序だけから出る。 -/
theorem core_ch3 {Γ D : Type} [PartialOrder D] (M : OrderSeries Γ D) (hC : M.Core) :
    (∀ x : D, Btw M.O x M.I) ∧
    (∀ A B C E : D, Btw A B C → Btw B C E → Series4 A B C E ∧ Btw A B E) ∧
    (∀ A B C : D, Btw A B C → A ≤ B ∧ B ≤ C) ∧
    (∀ A : D, Btw M.O M.O A ∧ Btw M.O A M.I) ∧
    (∀ A B : D, Btw M.O A B → A ≤ B) ∧
    (∀ A B : D, Btw M.O A B → A ≠ B → B > A) :=
  ⟨hC.AI, fun _ _ _ _ h₁ h₂ => ⟨⟨h₁.1, h₁.2, h₂.2⟩, ⟨h₁.1, le_trans h₁.2 h₂.2⟩⟩,
    fun _ _ _ h => h, fun A => ⟨hC.OA A, hC.AI A⟩, fun _ _ h => h.2,
    fun _ _ h hne => lt_of_le_of_ne h.2 hne⟩

/-- Full を満たすどの構造でも §19 (iii.) が成り立つ: B が A と C の間にあり、A′ と C′ の間にも
    あって、A と A′ のどちらも他方と確実性の間に無い場合がある (B = C = C′ = I にとる)。 -/
theorem full_19_iii {Γ D : Type} [PartialOrder D] (M : OrderSeries Γ D) (hF : M.Full) :
    ∃ A B C A' C' : D, Btw A B C ∧ Btw A' B C' ∧ ¬ Btw A A' M.I ∧ ¬ Btw A' A M.I := by
  obtain ⟨hC, a, h, b, k, h₁, h₂⟩ := hF
  exact ⟨M.Pr a h, M.I, M.I, M.Pr b k, M.I, ⟨(hC.AI _).2, le_rfl⟩, ⟨(hC.AI _).2, le_rfl⟩,
    fun hb => h₁ hb.1, fun hb => h₂ hb.1⟩

/-- diagramNoW は §19 (i.)(iv.)・§21 (i.)–(iii.) に当たる性質と、§21 (iv.) の非狭義形と修正形を
    満たす (Core から)。§21 (iv.) の印刷どおりの形は台帳 ch03-022 で ✎。 -/
theorem diagramNoW_ch3 :
    (∀ x : D8, Btw diagramNoW.O x diagramNoW.I) ∧
    (∀ p q r s : D8, Btw p q r → Btw q r s → Series4 p q r s ∧ Btw p q s) ∧
    (∀ p q r : D8, Btw p q r → p ≤ q ∧ q ≤ r) ∧
    (∀ p : D8, Btw diagramNoW.O diagramNoW.O p ∧ Btw diagramNoW.O p diagramNoW.I) ∧
    (∀ p q : D8, Btw diagramNoW.O p q → p ≤ q) ∧
    (∀ p q : D8, Btw diagramNoW.O p q → p ≠ q → q > p) :=
  core_ch3 diagramNoW diagramNoW_core

/-- diagramNoW は §19 (iii.) を満たす (Full から)。 -/
theorem diagramNoW_19_iii :
    ∃ p q r p' r' : D8, Btw p q r ∧ Btw p' q r' ∧
      ¬ Btw p p' diagramNoW.I ∧ ¬ Btw p' p diagramNoW.I :=
  full_19_iii diagramNoW diagramNoW_full

open D8 in
/-- §19 (iii.) の端を含まない例: X は V と I の間にあり、Z と I の間にもあるが、V と Z は
    比べられない (X は二つの道 O–V–X–I と O–Z–X–I の上にある)。 -/
theorem diagramNoW_19_iii_strict :
    SBtw V X I ∧ SBtw Z X I ∧ Incomp V Z := by
  unfold KeynesOrderIII.SBtw Incomp
  decide

open D8 in
/-- §19 (ii.) (系列は一般に稠密でない): 数値経路の上の A と I の間に、端を除いて確率が無い。 -/
theorem diagramNoW_19_ii : A < I ∧ ¬ ∃ z : D8, SBtw A z I := by
  unfold KeynesOrderIII.SBtw
  decide

/-! ## § 4 まとめ: 束であることは Full から独立 -/

/-- **まとめ**: Full を満たす束のモデルがあり (diagram、D9)、Full を満たす束でないモデルもある
    (diagramNoW、D8)。 -/
theorem lattice_independent_of_full :
    (diagram.Full ∧ (∀ x y : D9, ∃ s, IsLUB {x, y} s) ∧ (∀ x y : D9, ∃ i, IsGLB {x, y} i)) ∧
    (diagramNoW.Full ∧ (∃ x y : D8, ¬ ∃ s, IsLUB {x, y} s) ∧
      (∃ x y : D8, ¬ ∃ i, IsGLB {x, y} i)) :=
  ⟨⟨diagram_full, d9_has_lub, d9_has_glb⟩,
    ⟨diagramNoW_full, ⟨D8.V, D8.Z, d8_no_lub⟩, ⟨D8.X, D8.Y, d8_no_glb⟩⟩⟩

/-- 束であること (上限の存在) は Full から出ない。 -/
theorem lattice_not_from_full :
    ¬ ∀ (Γ D : Type) [PartialOrder D] (M : OrderSeries Γ D), M.Full →
      ∀ x y : D, ∃ s, IsLUB {x, y} s :=
  fun h => d8_no_lub (h D8 D8 diagramNoW diagramNoW_full D8.V D8.Z)

/-- 束であること (下限の存在) も Full から出ない。 -/
theorem lattice_glb_not_from_full :
    ¬ ∀ (Γ D : Type) [PartialOrder D] (M : OrderSeries Γ D), M.Full →
      ∀ x y : D, ∃ i, IsGLB {x, y} i :=
  fun h => d8_no_glb (h D8 D8 diagramNoW diagramNoW_full D8.X D8.Y)

/-- 束でないことも Full から出ない (Full は束であることを否定しない)。 -/
theorem lattice_not_refuted_by_full :
    ¬ ∀ (Γ D : Type) [PartialOrder D] (M : OrderSeries Γ D), M.Full →
      ¬ ((∀ x y : D, ∃ s, IsLUB {x, y} s) ∧ (∀ x y : D, ∃ i, IsGLB {x, y} i)) :=
  fun h => h D9 D9 diagram diagram_full ⟨d9_has_lub, d9_has_glb⟩

/-! ## § 5 何を足せば束になるか: 補間の条件 (Keynes の本文に無い条件) -/

/-- 補間の条件 (順序集合論の interpolation property; **Keynes の本文には無い**): a と b が
    ともに c と d 以下ならば、a, b 以上で c, d 以下の点 e がある。 -/
def Interp (D : Type) [LE D] : Prop :=
  ∀ a b c d : D, a ≤ c → a ≤ d → b ≤ c → b ≤ d → ∃ e, a ≤ e ∧ b ≤ e ∧ e ≤ c ∧ e ≤ d

/-- 最大の点があり、< が整礎 (無限に下る列が無い) で、Interp が成り立てば、どの 2 点にも最小の
    上界がある。 -/
theorem lub_of_interp {D : Type} [PartialOrder D] [WellFoundedLT D] (top : D)
    (htop : ∀ x : D, x ≤ top) (hI : Interp D) : ∀ x y : D, ∃ s, IsLUB {x, y} s := by
  intro x y
  obtain ⟨m, ⟨hxm, hym⟩, hmin⟩ :=
    wellFounded_lt.has_min {c : D | x ≤ c ∧ y ≤ c} ⟨top, htop x, htop y⟩
  refine ⟨m, (lub_pair_iff x y m).2 ⟨⟨hxm, hym⟩, fun c hxc hyc => ?_⟩⟩
  obtain ⟨e, hxe, hye, hem, hec⟩ := hI x y m c hxm hxc hym hyc
  have hem' : e = m := by
    by_contra hne
    exact hmin e ⟨hxe, hye⟩ (lt_of_le_of_ne hem hne)
  exact hem' ▸ hec

/-- 最小の点があり、> が整礎 (無限に上る列が無い) で、Interp が成り立てば、どの 2 点にも最大の
    下界がある。 -/
theorem glb_of_interp {D : Type} [PartialOrder D] [WellFoundedGT D] (bot : D)
    (hbot : ∀ x : D, bot ≤ x) (hI : Interp D) : ∀ x y : D, ∃ i, IsGLB {x, y} i := by
  intro x y
  obtain ⟨m, ⟨hmx, hmy⟩, hmax⟩ :=
    wellFounded_gt.has_min {c : D | c ≤ x ∧ c ≤ y} ⟨bot, hbot x, hbot y⟩
  refine ⟨m, (glb_pair_iff x y m).2 ⟨⟨hmx, hmy⟩, fun c hcx hcy => ?_⟩⟩
  obtain ⟨e, hce, hme, hex, hey⟩ := hI c m x y hcx hcy hmx hmy
  have hem' : e = m := by
    by_contra hne
    exact hmax e ⟨hex, hey⟩ (lt_of_le_of_ne hme (Ne.symm hne))
  exact hem' ▸ hce

/-- 逆向き: どの 2 点にも最小の上界があれば Interp が成り立つ。 -/
theorem interp_of_lub {D : Type} [Preorder D] (h : ∀ x y : D, ∃ s, IsLUB {x, y} s) :
    Interp D := by
  intro a b c d hac had hbc hbd
  obtain ⟨s, hs⟩ := h a b
  obtain ⟨⟨has, hbs⟩, hmin⟩ := (lub_pair_iff a b s).1 hs
  exact ⟨s, has, hbs, hmin c hac hbc, hmin d had hbd⟩

/-- 逆向き: どの 2 点にも最大の下界があれば Interp が成り立つ。 -/
theorem interp_of_glb {D : Type} [Preorder D] (h : ∀ x y : D, ∃ i, IsGLB {x, y} i) :
    Interp D := by
  intro a b c d hac had hbc hbd
  obtain ⟨i, hi⟩ := h c d
  obtain ⟨⟨hic, hid⟩, hmax⟩ := (glb_pair_iff c d i).1 hi
  exact ⟨i, hmax a hac had, hmax b hbc hbd, hic, hid⟩

/-- **何を足せば束になるか (整礎の形)**: Core を満たす構造で、< と > が整礎で、Interp が
    成り立てば、どの 2 点にも最小の上界と最大の下界がある。
    足した条件 (Keynes の本文に無い): 整礎性と Interp。Core から使うのは ÔA・ÂI だけ。 -/
theorem core_interp_lattice {Γ D : Type} [PartialOrder D] [WellFoundedLT D] [WellFoundedGT D]
    (M : OrderSeries Γ D) (hC : M.Core) (hI : Interp D) :
    (∀ x y : D, ∃ s, IsLUB {x, y} s) ∧ (∀ x y : D, ∃ i, IsGLB {x, y} i) :=
  ⟨lub_of_interp M.I (fun x => (hC.AI x).2) hI, glb_of_interp M.O (fun x => (hC.OA x).2) hI⟩

/-- **何を足せば束になるか (有限の形)**: 有限の構造で Core を満たすものでは、
    Interp ⇔ どの 2 点にも最小の上界と最大の下界がある。
    足した条件 (Keynes の本文に無い): 有限性と Interp。 -/
theorem core_interp_iff_lattice {Γ D : Type} [PartialOrder D] [Finite D]
    (M : OrderSeries Γ D) (hC : M.Core) :
    Interp D ↔ (∀ x y : D, ∃ s, IsLUB {x, y} s) ∧ (∀ x y : D, ∃ i, IsGLB {x, y} i) :=
  ⟨core_interp_lattice M hC, fun h => interp_of_lub h.1⟩

/-- D9 は Interp を満たす。 -/
theorem d9_interp : Interp D9 := interp_of_lub d9_has_lub

open D9 in
/-- D9 で V, Z 以上かつ X, Y 以下の点は W だけ (図で四つの道が通る一点)。 -/
theorem d9_between_VZ_XY : ∀ e : D9, (V ≤ e ∧ Z ≤ e ∧ e ≤ X ∧ e ≤ Y) ↔ e = W := by decide

open D8 in
/-- D8 は Interp を満たさない: V, Z ≤ X, Y だが、間の点が無い。 -/
theorem d8_not_interp : ¬ Interp D8 := fun h => by
  have h' := h V Z X Y (by decide) (by decide) (by decide) (by decide)
  revert h'
  decide

/-! ### 有限性 (整礎性) は落とせない: 無限に下る列をもつ構造 -/

/-- O, I と、比べられない a, b と、a, b より上で無限に下る列 c 0 > c 1 > c 2 > … 。 -/
inductive DN | O | I | a | b | c (n : ℕ)

namespace DN

/-- DN の順序: O が最小、I が最大、a, b ≤ c n、c m ≤ c n ⇔ n ≤ m。 -/
def leN : DN → DN → Prop
  | O, _ => True
  | _, I => True
  | a, a => True
  | b, b => True
  | a, c _ => True
  | b, c _ => True
  | c m, c n => n ≤ m
  | _, _ => False

instance : PartialOrder DN where
  le := leN
  le_refl x := by cases x <;> simp [leN]
  le_trans x y z := by
    cases x <;> cases y <;> cases z <;> simp [leN]
    all_goals (intros; omega)
  le_antisymm x y := by
    cases x <;> cases y <;> simp [leN]
    all_goals (intros; omega)

theorem le_def (x y : DN) : x ≤ y ↔ leN x y := Iff.rfl

theorem lt_def (x y : DN) : x < y ↔ leN x y ∧ ¬ leN y x := Iff.rfl

/-- 数値経路: 1 ↦ I、ほかは O (数値的確率の値は 0 と 1 だけ)。 -/
def numN (q : ℚ) : DN := if q = 1 then I else O

/-- 加法: O + y = y, x + O = x、ほかは未定義。 -/
def addN : DN → DN → Option DN
  | O, y => some y
  | x, O => some x
  | _, _ => none

/-- 乗法: O·y = O, x·O = O, I·y = y, x·I = x、ほかは未定義。 -/
def mulN : DN → DN → Option DN
  | O, _ => some O
  | _, O => some O
  | I, y => some y
  | x, I => some x
  | _, _ => none

end DN

open DN in
/-- 無限に下る列をもつ構造 (命題集合も DN、a/h = a)。 -/
def descending : OrderSeries DN DN :=
  ⟨O, I, fun x _ => x, {0, 1}, numN, addN, mulN⟩

theorem descending_core : descending.Core where
  OA x := ⟨le_rfl, by cases x <;> simp [descending, DN.le_def, DN.leN]⟩
  AI x := ⟨by cases x <;> simp [descending, DN.le_def, DN.leN],
    by cases x <;> simp [descending, DN.le_def, DN.leN]⟩
  num_O := by simp [descending, DN.numN]
  num_I := by simp [descending, DN.numN]
  numD_ends := by simp [descending]
  numD_range := by
    intro p hp
    simp only [descending, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> norm_num
  num_order := by
    intro p hp q hq
    simp only [descending, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq ⊢
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      norm_num [DN.numN, DN.le_def, DN.leN]
  add_num := by
    intro p hp q hq hpq
    simp only [descending, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq hpq ⊢
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      first
      | (norm_num [DN.numN, DN.addN]; done)
      | (norm_num at hpq)
  mul_num := by
    intro p hp q hq hpq
    simp only [descending, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq hpq ⊢
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      norm_num [DN.numN, DN.mulN]
  ivb_mul_lt := by
    intro P Q S h hQ hP
    cases P <;> cases Q <;> simp [descending, DN.mulN] at h <;> subst h <;>
      simp_all [descending, DN.lt_def, DN.leN]
  ivb_add_gt := by
    intro P Q S h hQ
    cases P <;> cases Q <;> simp [descending, DN.addN] at h <;> subst h <;>
      simp_all [descending, DN.lt_def, DN.leN]
  ivb_mul_eq := by
    intro P Q S h hQP
    cases P <;> cases Q <;> simp [descending, DN.mulN] at h <;> subst h <;>
      simp_all [descending]
  ivb_add_eq := by
    intro P Q S h hQ
    cases P <;> cases Q <;> simp [descending, DN.addN] at h <;> subst h <;>
      simp_all [descending]
  ivc_mul := by
    intro P Q R S T h₁ h₂ hP
    cases P <;> cases Q <;> simp [descending, DN.mulN] at h₁ hP <;> subst h₁ <;>
      cases R <;> simp [descending, DN.mulN] at h₂ <;> subst h₂ <;>
      refine ⟨?_, ?_, ?_⟩ <;> simp [DN.lt_def, DN.leN]
  ivc_add := by
    intro P Q R S T h₁ h₂
    cases P <;> cases Q <;> simp [descending, DN.addN] at h₁ <;> subst h₁ <;>
      cases R <;> simp [descending, DN.addN] at h₂ <;> subst h₂ <;>
      refine ⟨?_, ?_, ?_⟩ <;> simp [DN.lt_def, DN.leN]

/-- descending は全公理 (Core と IncompArg) を満たす (比べられない対は a と b)。 -/
theorem descending_full : descending.Full :=
  ⟨descending_core, DN.a, DN.a, DN.b, DN.a, by simp [descending, Incomp, DN.le_def, DN.leN]⟩

open DN in
/-- DN の 2 点は、比べられるか、a と b の対であるかのどちらか。 -/
theorem dn_total_or (x y : DN) : x ≤ y ∨ y ≤ x ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  cases x <;> cases y <;> simp [DN.le_def, DN.leN]
  omega

open DN in
/-- a と b の上界は I と c n だけで、どの二つも比べられる。 -/
theorem dn_upper_total (z w : DN) (hz : a ≤ z ∧ b ≤ z) (hw : a ≤ w ∧ b ≤ w) :
    z ≤ w ∨ w ≤ z := by
  cases z <;> cases w <;> simp_all [DN.le_def, DN.leN]
  omega

/-- descending は Interp を満たす。 -/
theorem dn_interp : Interp DN := by
  intro p q r s hpr hps hqr hqs
  rcases dn_total_or p q with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨q, h, le_rfl, hqr, hqs⟩
  · exact ⟨p, le_rfl, h, hpr, hps⟩
  · rcases dn_upper_total r s ⟨hpr, hqr⟩ ⟨hps, hqs⟩ with h | h
    · exact ⟨r, hpr, hqr, le_rfl, h⟩
    · exact ⟨s, hps, hqs, h, le_rfl⟩
  · rcases dn_upper_total r s ⟨hqr, hpr⟩ ⟨hqs, hps⟩ with h | h
    · exact ⟨r, hpr, hqr, le_rfl, h⟩
    · exact ⟨s, hps, hqs, h, le_rfl⟩

open DN in
/-- descending では a と b に最小の上界が無い (上界 c n の下に上界 c (n+1) がある)。 -/
theorem dn_no_lub : ¬ ∃ s : DN, IsLUB {a, b} s := by
  rintro ⟨s, hs⟩
  obtain ⟨⟨has, hbs⟩, hmin⟩ := (lub_pair_iff a b s).1 hs
  cases s with
  | O => simp [DN.le_def, DN.leN] at has
  | I =>
    have := hmin (c 0) (by simp [DN.le_def, DN.leN]) (by simp [DN.le_def, DN.leN])
    simp [DN.le_def, DN.leN] at this
  | a => simp [DN.le_def, DN.leN] at hbs
  | b => simp [DN.le_def, DN.leN] at has
  | c n =>
    have := hmin (c (n + 1)) (by simp [DN.le_def, DN.leN]) (by simp [DN.le_def, DN.leN])
    simp [DN.le_def, DN.leN] at this

/-- **有限性 (整礎性) は落とせない**: Full と Interp を満たし、束でない構造がある
    (無限に下る列をもつ)。core_interp_lattice の整礎性の仮定、core_interp_iff_lattice の有限性の
    仮定は、Core・Full と Interp だけからは出ない。 -/
theorem descending_full_interp_no_lub :
    descending.Full ∧ Interp DN ∧ ¬ ∀ x y : DN, ∃ s, IsLUB {x, y} s :=
  ⟨descending_full, dn_interp, fun h => dn_no_lub (h DN.a DN.b)⟩

/-- Interp を落としても出ない: 有限で Full を満たし Interp を満たさない構造 (diagramNoW) は
    束でない。 -/
theorem diagramNoW_full_not_interp :
    diagramNoW.Full ∧ ¬ Interp D8 ∧ ¬ ∀ x y : D8, ∃ s, IsLUB {x, y} s :=
  ⟨diagramNoW_full, d8_not_interp, fun h => d8_no_lub (h D8.V D8.Z)⟩

end TP03

/-! ## § 6 依存公理の検査 (外れればコンパイルが落ちる) -/

open Lean Elab Command in
run_cmd liftCoreM do
  -- このファイルの定理は Lean 標準の 3 本だけに依る (phase12a が宣言した公理に依らない)
  for n in [``TP03.lub_pair_iff, ``TP03.glb_pair_iff,
      ``TP03.sup9_isLUB, ``TP03.inf9_isGLB, ``TP03.d9_has_lub, ``TP03.d9_has_glb,
      ``TP03.d9_lub_unique, ``TP03.d9_glb_unique, ``TP03.d9_pairs, ``TP03.d9_U_pairs,
      ``TP03.d9_sup_inf_eq, ``TP03.d9_pairs_values, ``TP03.d9_not_distrib,
      ``TP03.d9_not_distrib_order, ``TP03.d9_UAZ, ``TP03.d9_not_modular_values,
      ``TP03.d9_not_modular, ``TP03.d9_not_modular_order,
      ``TP03.diagramNoW_sub_diagram, ``TP03.diagramNoW_core, ``TP03.diagramNoW_incompArg,
      ``TP03.diagramNoW_full, ``TP03.diagramNoW_folio39, ``TP03.d8_no_lub, ``TP03.d8_no_glb,
      ``TP03.d8_upper_VZ, ``TP03.d8_lub_fails_iff, ``TP03.d8_glb_fails_iff,
      ``TP03.core_ch3, ``TP03.full_19_iii, ``TP03.diagramNoW_ch3, ``TP03.diagramNoW_19_iii,
      ``TP03.diagramNoW_19_iii_strict, ``TP03.diagramNoW_19_ii,
      ``TP03.lattice_independent_of_full, ``TP03.lattice_not_from_full,
      ``TP03.lattice_glb_not_from_full, ``TP03.lattice_not_refuted_by_full,
      ``TP03.lub_of_interp, ``TP03.glb_of_interp, ``TP03.interp_of_lub, ``TP03.interp_of_glb,
      ``TP03.core_interp_lattice, ``TP03.core_interp_iff_lattice, ``TP03.d9_interp,
      ``TP03.d9_between_VZ_XY, ``TP03.d8_not_interp, ``TP03.descending_core,
      ``TP03.descending_full, ``TP03.dn_total_or, ``TP03.dn_upper_total, ``TP03.dn_interp,
      ``TP03.dn_no_lub, ``TP03.descending_full_interp_no_lub,
      ``TP03.diagramNoW_full_not_interp] do
    let axs ← collectAxioms n
    unless axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound) do
      throwError "{n} が Lean 標準以外の公理に依存している: {axs}"

/-! # 監査クエリ (判定数には数えない) -/

-- § 1 問い 1
#print axioms TP03.d9_has_lub
#print axioms TP03.d9_has_glb
#print axioms TP03.d9_pairs
#print axioms TP03.d9_pairs_values
#print axioms TP03.d9_not_distrib
#print axioms TP03.d9_not_distrib_order
#print axioms TP03.d9_not_modular
#print axioms TP03.d9_not_modular_order
-- § 2 問い 2 のモデル
#print axioms TP03.diagramNoW_sub_diagram
#print axioms TP03.diagramNoW_core
#print axioms TP03.diagramNoW_full
#print axioms TP03.d8_no_lub
#print axioms TP03.d8_no_glb
#print axioms TP03.d8_lub_fails_iff
#print axioms TP03.d8_glb_fails_iff
-- § 3
#print axioms TP03.core_ch3
#print axioms TP03.full_19_iii
#print axioms TP03.diagramNoW_ch3
#print axioms TP03.diagramNoW_19_iii
-- § 4 まとめ
#print axioms TP03.lattice_independent_of_full
#print axioms TP03.lattice_not_from_full
#print axioms TP03.lattice_glb_not_from_full
#print axioms TP03.lattice_not_refuted_by_full
-- § 5
#print axioms TP03.lub_of_interp
#print axioms TP03.glb_of_interp
#print axioms TP03.core_interp_lattice
#print axioms TP03.core_interp_iff_lattice
#print axioms TP03.d9_interp
#print axioms TP03.d8_not_interp
#print axioms TP03.descending_core
#print axioms TP03.descending_full_interp_no_lub
#print axioms TP03.diagramNoW_full_not_interp
