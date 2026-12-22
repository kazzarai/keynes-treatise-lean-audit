/- ============================================================
   others/tp12/axiom_iii_printed_four.lean — B83
   公理 (iii.) (1921 年版 p.135) の印刷の 4 本だけから、命題の積・和の交換・結合・分配は出るか。

   **Keynes の式の検証ではなく、報告者が足す定理である** (台帳 docs/全数台帳 に対応する行は無い。
   判定数にも数えない)。import は Mathlib だけで、phases/ の公理は使わない。

   出典アンカー (1921 年 Macmillan 初版の頁画像 folio_134.png・folio_135.png で照合):
   - folio 135 §5 公理 (iii.)。表示 4 行と行内 1 文 (台帳 ch12-018〜ch12-023):
       (a + b の否定 ≡ āb̄)/h = 1      第 1 行。横線は「+ b」の上だけにある。読みは a + b の
                                       全体の否定 (台帳 ch12-018 の備考)
       (aa ≡ a)/h = 1                  第 2 行
       (ā の否定 ≡ a)/h = 1            第 3 行
       (ab + āb ≡ b)/h = 1.            第 4 行
       If a/h = 1, ah ≡ h.             行内の条件文
   - folio 135 §5 の公理 (i.) の前の文 (頁から引く。解釈は加えない):
     "We shall assume that there is included in every premiss with which we are concerned the
     formal implications which allow us to assert the following axioms :"
   - folio 134 §3: "a disjunctive combination of propositions is represented by the sign of
     addition, and a conjunctive combination by simple juxtaposition"、"'a or b or c' is written
     'a + b + c,' and 'a and b and c' is written 'abc.'"、"The contradictory of a is written ā."
   - folio 134 定義 VIII: "If b/ah = 1 and a/bh = 1, (a≡b)/h = 1."、"equivalence is relative to a
     premiss h."

   頁で確かめたこと:
   - 公理 (iii.) の表示は上の 4 行で、命題の積・和の交換 (ab ≡ ba、a + b ≡ b + a)、結合、分配の
     式は folio 135 の公理 (iii.) に無い。
   - folio 134 §3 は 3 つの命題の和・積を括弧なしで a + b + c、abc と書く (結合の式は無い)。
   - folio 135 の公理 (i.) の前に、上に引いた 1 文がある。
   - 行内の条件文の後件は、頁では「ah≡h.」で、「/h = 1」は付いていない (台帳 ch12-023 の転記欄も
     「ah≡h.」)。

   代数の形への写し方 (§ 1)。h を固定し、(x ≡ y)/h = 1 を命題の上の関係 E x y と読む。印刷の 4 本は
   E についての 4 つの言明になる (`PrintedRel`)。これを等式に写すには、次の (E2)(E3)(E4)(E6) を
   置けば足りる。(E1)(E5) はそこから出る。
   **どれも公理 (iii.) の 4 行には印刷が無い。** Keynes がそう考えたかどうかは、ここでは扱わない。
     (E1) `EquivCong.refl`      E a a
     (E2) `EquivCong.symm`      E a b ならば E b a
     (E3) `EquivCong.trans`     E a b、E b c ならば E a c
     (E4) `EquivCong.cong_mul`  E a a′、E b b′ ならば E (ab) (a′b′)        (積との両立)
     (E5) `EquivCong.cong_add`  E a a′、E b b′ ならば E (a + b) (a′ + b′)  (和との両立)
     (E6) `EquivCong.cong_neg`  E a a′ ならば E (ā) (a′ の否定)            (否定との両立)
   六つの仕分け (出る／落とすと破れる／調べていない):
     (E1) 出る。(E2)(E3) と第 3 行から (`PrintedRel.refl_of`)。
     (E5) 出る。(E2)(E3)(E4)(E6) と第 1 行・第 3 行から (`PrintedRel.congAdd_of`)。
     (E2) 落とすと破れる。印刷の 4 本と (E3)(E4)(E6) を満たし、(E2)・(E1)・(E5) を破る構造
          `relNoSymm` (台 3 点。`symm_not_from_rest`)。
     (E3) 落とすと破れる。印刷の 4 本と (E2)(E4)(E6) を満たし、(E3)・(E1)・(E5) を破る構造
          `relNoTrans` (台 2 点。`trans_not_from_rest`)。
     (E4) 落とすと破れる。印刷の 4 本と (E2)(E3)(E6) を満たし、(E4)・(E5)・(a + b)(ā + b) ≡ b を
          破る構造 `relNoCongMul` (台 3 点。`congMul_not_from_rest`)。
     (E6) 落とすと破れる。印刷の 4 本と (E2)(E3)(E4) を満たし、(E6)・(E5)・a + b ≡ (āb̄ の否定) を
          破る構造 `relNoCongNeg` (台 3 点。`congNeg_not_from_rest`)。
     調べていないものは、この六つのなかには無い。
   (E2)(E3)(E4)(E6) の 4 つの組が `EquivCong4`、六つの組が `EquivCong` で、印刷の 4 本を満たす
   関係の構造の上で同じものを与える (`equivCong_iff_four`)。「落とすと破れる」が示しているのは、
   その 1 つが残りの 3 つと印刷の 4 本から出ないこと、落とした場合に (E1) や (E5) などが成り立たない
   構造があることまでである。4 つより弱い別の仮定の組で足りるかどうかは調べていない。
   このほか、構造の欄の形に入っている読みが 3 つある (これも 4 行には印刷が無い):
     (R1) 4 行の文字 a、b は、積・和・否定で作ったどの命題にも当てはめる (欄の ∀ a b)。
     (R2) 積・和・否定は、台のどの元にも値がある (欄 mul・add・neg が全域の関数)。
     (R3) 第 1 行の横線は a + b の全体の否定と読む (台帳 ch12-018 の備考)。
   (E2)(E3)(E4)(E6) のもとで E の同値類の上に演算が定まり、印刷の 4 本が等式になる
   (`PrintedRel.quot`。引数は六つの組で、4 つの組からは `EquivCong4.toEquivCong` で渡す)。
   逆に、4 本を等式として満たす構造 `Printed4` は E := 等号 として (E1)〜(E6) を満たす
   (`Printed4.toRel`)。項 s、t について、「(E2)(E3)(E4)(E6) を満たすどの `PrintedRel` でも E s t」と
   「どの `Printed4` でも s = t」は同値である (`rel_valid_iff_four`。六つの組での形は
   `rel_valid_iff`)。
   四つをどれも置かない場合の例: 項そのものを台とし、E を「印刷の 4 本のどれかの実例である」と
   した構造 `termRel` は 4 本を満たすが、(E1)〜(E6) のどれも満たさず、a + a ≡ a も成り立たない
   (§ 1 の `termRel_*`)。定義 VIII (folio 134) や公理 (ii.) (folio 135) などほかの定義・公理から
   (E2)(E3)(E4)(E6) が出るかは、ここでは調べていない。

   条件文「If a/h = 1, ah ≡ h」を代数の形で扱わない理由。この文の前件 a/h = 1 は命題 a と前提 h の
   あいだの確率関係についての言明で、h を固定した ≡ の等式ではない。後件 ah ≡ h では、固定したはずの
   前提 h が ≡ の両辺に命題として現れ、「/h = 1」が付いていない (folio 135 の頁では「ah≡h.」。
   台帳 ch12-023 の転記欄も「ah≡h.」)。
   これを写すには、台に h に当たる元と「a/h = 1」に当たる述語を足した別の構造が要り、等式だけの
   構造 `Printed4` の外に出る。

   内容:
   § 1 写し方: `Ops`・`Term`・`PrintedRel`・`EquivCong`、(E1)(E5) の導出 `PrintedRel.refl_of`・
       `congAdd_of`、4 つの組 `EquivCong4` と `equivCong_iff_four`、`Printed4`、同値類の上の構造
       `PrintedRel.quot`、`rel_valid_iff`・`rel_valid_iff_four`、項の構造 `termRel`。
   § 2 印刷の 4 本だけから等式として出るもの (`Printed4` の定理)。
   § 3 等式の名前 (交換・結合・分配・吸収ほか) と、4 本のもとでの互いの同値。
   § 4 積の交換と積の結合 (どちらも 4 行に印刷が無い) を仮定に足すと出るもの: 吸収、aā が a に
       よらないこと、四つの形の分配 (`Printed4.all_of_comm_assoc`)。
   § 5 有限モデル: `projR` (台 2 点)、`comm3` (台 3 点)、`assoc4` (台 4 点)。破れる等式と満たす
       等式。まとめ `comm_not_from_printed4`・`assoc_not_from_printed4`・
       `distrib_not_from_printed4_comm`・`distrib_not_from_printed4_assoc`・
       `absorption_not_from_printed4`・`contra_not_from_printed4`、関係 E の言い方 `rel_not_*`。
       関係の構造 `relNoSymm`・`relNoTrans`・`relNoCongMul`・`relNoCongNeg` ((E2)(E3)(E4)(E6) を
       一つずつ落とす。まとめ `symm_not_from_rest`・`trans_not_from_rest`・`congMul_not_from_rest`・
       `congNeg_not_from_rest`)。第 2 行を落とした構造 `noLine2` (`line2_not_from_lines134`)。
   § 6 #print axioms。

   § 4 の仮定 (積の交換・積の結合) と第 2 行について、落とすと破れることを示す構造:
   - 積の結合を落とす: `comm3` は印刷の 4 本と積の交換を満たし、吸収・分配を破る。
   - 積の交換を落とす: `assoc4` は印刷の 4 本と積の結合を満たし、吸収 a + ab = a、
     分配 a(b + c) = ab + ac、「aā が a によらないこと」を破る。
   - 第 2 行 aa = a を落とす: `noLine2` は第 1・3・4 行を満たし、aa = a と a + a = a を破る。

   モデルの探索は others/tp12/search_models.py (Python)。**探索は検査ではない。** 表はこのファイルに
   書き写し、`decide` で検査している。

   探して見つからなかったもの (search_models.py。台の大きさごとに、否定の表を共役で 1 つずつ取り、
   積の表を全部調べた。打ち切りは無い。「出る」とも「出ない」とも決めていない):
   - 印刷の 4 本 + 積の交換 + 分配 a(b + c) = ab + ac を満たし、積の結合を破る構造:
     台の大きさ 6 まで無い (`find mul_assoc 6 --keep mul_comm,distrib_l`)。
   - 印刷の 4 本 + 積の結合を満たし、分配 (a + b)c = ac + bc を破る構造:
     台の大きさ 5 まで無い (`find distrib_r 5 --keep mul_assoc`)。
   - 印刷の 4 本 + 積の結合 +「aā が a によらない」を満たし、積の交換を破る構造:
     台の大きさ 5 まで無い (`find mul_comm 5 --keep contra_const,mul_assoc`)。
   - 印刷の第 1・3・4 行 + 積の交換 + 積の結合を満たし、第 2 行 aa = a を破る構造:
     台の大きさ 4 まで無い (`find mul_idem 4 --no-line2 --keep mul_comm,mul_assoc`)。
   印刷の 4 本 + 積の交換 + 積の結合を満たし分配を破る構造も台の大きさ 5 まで無かったが、こちらは
   § 4 で「出る」ことを証明した (`Printed4.distribL_of_comm_assoc`)。

   関係の構造の探索 (`rel`。E・否定・積・和の表を全部調べる) は台の大きさ 3 まで。(E2)(E3)(E4)(E6) の
   どれについても、落とした構造が台 3 までに見つかった (上の仕分け)。

   届いていない範囲:
   - (E2)(E3)(E4)(E6) を二つ以上同時に落とした場合、4 つより弱い別の仮定の組は調べていない。
   - 印刷の第 1・3・4 行のそれぞれが、残りの 3 本から出るかどうかは調べていない (第 2 行は
     第 1・3・4 行から出ない: `line2_not_from_lines134`)。
   - § 4 は等式を並べたところまでで、Mathlib の `BooleanAlgebra` の構造は作っていない。
     phase6c の `ax_iii_taut` (恒真式すべて) との比べも、ここではしていない。
   - 行内の条件文は扱っていない (上の理由)。
   ============================================================ -/

import Mathlib

namespace TP12

/-! # § 1 代数の形への写し方 -/

/-- 台 α の上の積 (並置)・和 (+)・否定 (横線)。folio 134 §3 の三つの書き方に当たる。 -/
structure Ops (α : Type) where
  /-- 積 ab (folio 134 §3: conjunctive combination, simple juxtaposition) -/
  mul : α → α → α
  /-- 和 a + b (folio 134 §3: disjunctive combination, the sign of addition) -/
  add : α → α → α
  /-- 否定 ā (folio 134 §3: the contradictory of a) -/
  neg : α → α

/-- 積・和・否定で作る項。 -/
inductive Term : Type where
  | var : ℕ → Term
  | mul : Term → Term → Term
  | add : Term → Term → Term
  | neg : Term → Term

/-- 項の値 (変数への割り当て v のもとで)。 -/
def Term.eval {α : Type} (o : Ops α) (v : ℕ → α) : Term → α
  | .var n   => v n
  | .mul s t => o.mul (s.eval o v) (t.eval o v)
  | .add s t => o.add (s.eval o v) (t.eval o v)
  | .neg s   => o.neg (s.eval o v)

/-- 印刷の 4 本を、h を固定した関係 E (E x y は (x ≡ y)/h = 1 の読み) の言明として満たす構造。
E が同値関係であること・演算と両立することは入れていない (それは `EquivCong`)。 -/
structure PrintedRel (α : Type) extends Ops α where
  /-- E x y: (x ≡ y)/h = 1 (h は固定) -/
  E : α → α → Prop
  /-- 第 1 行 (a + b の否定 ≡ āb̄)/h = 1 -/
  line1 : ∀ a b, E (neg (add a b)) (mul (neg a) (neg b))
  /-- 第 2 行 (aa ≡ a)/h = 1 -/
  line2 : ∀ a, E (mul a a) a
  /-- 第 3 行 (ā の否定 ≡ a)/h = 1 -/
  line3 : ∀ a, E (neg (neg a)) a
  /-- 第 4 行 (ab + āb ≡ b)/h = 1 -/
  line4 : ∀ a b, E (add (mul a b) (mul (neg a) b)) b

/-- **(E1)〜(E6) の 6 つの組**: E は同値関係で、積・和・否定と両立する (合同である)。
公理 (iii.) の 4 行にこれらの式は無い。このうち (E1) と (E5) は、(E2)(E3)(E4)(E6) と印刷の行から
出る (`PrintedRel.refl_of`・`PrintedRel.congAdd_of`)。置く仮定は 4 つの組 `EquivCong4` で足りる
(`equivCong_iff_four`)。 -/
structure EquivCong {α : Type} (R : PrintedRel α) : Prop where
  /-- (E1) 印刷に無い。(E2)(E3) と第 3 行から出る -/
  refl : ∀ a, R.E a a
  /-- (E2) 印刷に無い -/
  symm : ∀ {a b}, R.E a b → R.E b a
  /-- (E3) 印刷に無い -/
  trans : ∀ {a b c}, R.E a b → R.E b c → R.E a c
  /-- (E4) 積との両立。印刷に無い -/
  cong_mul : ∀ {a a' b b'}, R.E a a' → R.E b b' → R.E (R.mul a b) (R.mul a' b')
  /-- (E5) 和との両立。印刷に無い。(E2)(E3)(E4)(E6) と第 1 行・第 3 行から出る -/
  cong_add : ∀ {a a' b b'}, R.E a a' → R.E b b' → R.E (R.add a b) (R.add a' b')
  /-- (E6) 否定との両立。印刷に無い -/
  cong_neg : ∀ {a a'}, R.E a a' → R.E (R.neg a) (R.neg a')

namespace PrintedRel

variable {α : Type} (R : PrintedRel α)

/-- (E1) を一つの言明として書いたもの (有限の構造で `decide` に掛けるため、束縛は明示)。 -/
abbrev ERefl : Prop := ∀ a, R.E a a
/-- (E2) -/
abbrev ESymm : Prop := ∀ a b, R.E a b → R.E b a
/-- (E3) -/
abbrev ETrans : Prop := ∀ a b c, R.E a b → R.E b c → R.E a c
/-- (E4) 積との両立 -/
abbrev ECongMul : Prop := ∀ a a' b b', R.E a a' → R.E b b' → R.E (R.mul a b) (R.mul a' b')
/-- (E5) 和との両立 -/
abbrev ECongAdd : Prop := ∀ a a' b b', R.E a a' → R.E b b' → R.E (R.add a b) (R.add a' b')
/-- (E6) 否定との両立 -/
abbrev ECongNeg : Prop := ∀ a a', R.E a a' → R.E (R.neg a) (R.neg a')
/-- a + b ≡ (āb̄ の否定)。等式の側の `Printed4.add_eq` に当たる言明 -/
abbrev EAddEq : Prop := ∀ a b, R.E (R.add a b) (R.neg (R.mul (R.neg a) (R.neg b)))
/-- (a + b)(ā + b) ≡ b。等式の側の `Printed4.line4_dual` に当たる言明 -/
abbrev ELine4Dual : Prop := ∀ a b, R.E (R.mul (R.add a b) (R.add (R.neg a) b)) b

/-- **(E1) は (E2)(E3) と第 3 行から出る**: a ≡ (ā の否定) ((E2) と第 3 行)、(ā の否定) ≡ a (第 3 行)、
(E3) でつなぐ。 -/
theorem refl_of (hs : R.ESymm) (ht : R.ETrans) : R.ERefl :=
  fun a => ht _ _ _ (hs _ _ (R.line3 a)) (R.line3 a)

/-- **(E5) は (E2)(E3)(E4)(E6) と第 1 行・第 3 行から出る**:
(E6)(E4) で āb̄ ≡ a′ の否定・b′ の否定の積。第 1 行と (E2)(E3) で (a + b の否定) ≡ (a′ + b′ の否定)。
(E6) で両辺の否定。第 3 行と (E2)(E3) で a + b ≡ a′ + b′。 -/
theorem congAdd_of (hs : R.ESymm) (ht : R.ETrans) (hm : R.ECongMul) (hn : R.ECongNeg) :
    R.ECongAdd := by
  intro a a' b b' ha hb
  -- (E6)(E4): āb̄ ≡ (a′ の否定)(b′ の否定)
  have h1 : R.E (R.mul (R.neg a) (R.neg b)) (R.mul (R.neg a') (R.neg b')) :=
    hm _ _ _ _ (hn _ _ ha) (hn _ _ hb)
  -- 第 1 行と (E2)(E3): (a + b の否定) ≡ (a′ + b′ の否定)
  have h2 : R.E (R.neg (R.add a b)) (R.neg (R.add a' b')) :=
    ht _ _ _ (ht _ _ _ (R.line1 a b) h1) (hs _ _ (R.line1 a' b'))
  -- (E6): 両辺の否定
  have h3 : R.E (R.neg (R.neg (R.add a b))) (R.neg (R.neg (R.add a' b'))) := hn _ _ h2
  -- 第 3 行と (E2)(E3)
  exact ht _ _ _ (hs _ _ (R.line3 _)) (ht _ _ _ h3 (R.line3 _))

end PrintedRel

/-- **置く仮定は (E2)(E3)(E4)(E6) の 4 つの組で足りる**: (E1)(E5) を欄から外した組。
公理 (iii.) の 4 行にこれらの式は無い。 -/
structure EquivCong4 {α : Type} (R : PrintedRel α) : Prop where
  /-- (E2) 印刷に無い -/
  symm : ∀ {a b}, R.E a b → R.E b a
  /-- (E3) 印刷に無い -/
  trans : ∀ {a b c}, R.E a b → R.E b c → R.E a c
  /-- (E4) 積との両立。印刷に無い -/
  cong_mul : ∀ {a a' b b'}, R.E a a' → R.E b b' → R.E (R.mul a b) (R.mul a' b')
  /-- (E6) 否定との両立。印刷に無い -/
  cong_neg : ∀ {a a'}, R.E a a' → R.E (R.neg a) (R.neg a')

/-- 4 つの組は、束縛を明示した 4 つの言明の連言と同じ。 -/
theorem equivCong4_iff {α : Type} (R : PrintedRel α) :
    EquivCong4 R ↔ R.ESymm ∧ R.ETrans ∧ R.ECongMul ∧ R.ECongNeg :=
  ⟨fun h => ⟨fun _ _ => h.symm, fun _ _ _ => h.trans, fun _ _ _ _ => h.cong_mul,
      fun _ _ => h.cong_neg⟩,
    fun h => ⟨fun {a b} => h.1 a b, fun {a b c} => h.2.1 a b c,
      fun {a a' b b'} => h.2.2.1 a a' b b', fun {a a'} => h.2.2.2 a a'⟩⟩

/-- 4 つの組から (E1)。 -/
theorem EquivCong4.refl {α : Type} {R : PrintedRel α} (h : EquivCong4 R) (a : α) : R.E a a :=
  R.refl_of (fun _ _ => h.symm) (fun _ _ _ => h.trans) a

/-- 4 つの組から (E5)。 -/
theorem EquivCong4.cong_add {α : Type} {R : PrintedRel α} (h : EquivCong4 R) {a a' b b' : α}
    (ha : R.E a a') (hb : R.E b b') : R.E (R.add a b) (R.add a' b') :=
  R.congAdd_of (fun _ _ => h.symm) (fun _ _ _ => h.trans) (fun _ _ _ _ => h.cong_mul)
    (fun _ _ => h.cong_neg) a a' b b' ha hb

/-- 4 つの組は 6 つの組を与える。 -/
theorem EquivCong4.toEquivCong {α : Type} {R : PrintedRel α} (h : EquivCong4 R) : EquivCong R where
  refl := h.refl
  symm := h.symm
  trans := h.trans
  cong_mul := h.cong_mul
  cong_add := h.cong_add
  cong_neg := h.cong_neg

/-- 6 つの組は 4 つの組を含む。 -/
theorem EquivCong.toFour {α : Type} {R : PrintedRel α} (h : EquivCong R) : EquivCong4 R where
  symm := h.symm
  trans := h.trans
  cong_mul := h.cong_mul
  cong_neg := h.cong_neg

/-- **6 つの組 (E1)〜(E6) と 4 つの組 (E2)(E3)(E4)(E6) は、印刷の 4 本を満たす関係の構造の上で
同じものを与える。** -/
theorem equivCong_iff_four {α : Type} (R : PrintedRel α) : EquivCong R ↔ EquivCong4 R :=
  ⟨EquivCong.toFour, EquivCong4.toEquivCong⟩

/-- 印刷の 4 本を等式として満たす構造 (E の同値類の上の演算、という読み)。 -/
structure Printed4 (α : Type) extends Ops α where
  /-- 第 1 行: a + b の否定 = āb̄ -/
  line1 : ∀ a b, neg (add a b) = mul (neg a) (neg b)
  /-- 第 2 行: aa = a -/
  line2 : ∀ a, mul a a = a
  /-- 第 3 行: ā の否定 = a -/
  line3 : ∀ a, neg (neg a) = a
  /-- 第 4 行: ab + āb = b -/
  line4 : ∀ a b, add (mul a b) (mul (neg a) b) = b

/-- 等式の構造は、E := 等号 として関係の構造になる。 -/
def Printed4.toRel {α : Type} (P : Printed4 α) : PrintedRel α where
  toOps := P.toOps
  E := fun a b => a = b
  line1 := P.line1
  line2 := P.line2
  line3 := P.line3
  line4 := P.line4

/-- 等号は (E1)〜(E6) を満たす。 -/
theorem Printed4.toRel_equivCong {α : Type} (P : Printed4 α) : EquivCong P.toRel where
  refl := fun _ => rfl
  symm := fun h => Eq.symm h
  trans := fun h₁ h₂ => Eq.trans h₁ h₂
  cong_mul := fun h₁ h₂ => by
    change P.mul _ _ = P.mul _ _
    rw [show _ = _ from h₁, show _ = _ from h₂]
  cong_add := fun h₁ h₂ => by
    change P.add _ _ = P.add _ _
    rw [show _ = _ from h₁, show _ = _ from h₂]
  cong_neg := fun h₁ => by
    change P.neg _ = P.neg _
    rw [show _ = _ from h₁]

/-- (E1)〜(E3) のもとで E が定める同値関係。 -/
def PrintedRel.setoid {α : Type} (R : PrintedRel α) (h : EquivCong R) : Setoid α :=
  ⟨R.E, ⟨h.refl, h.symm, h.trans⟩⟩

/-- **(E1)〜(E6) のもとで、E の同値類の上に演算が定まり、印刷の 4 本が等式になる。** -/
def PrintedRel.quot {α : Type} (R : PrintedRel α) (h : EquivCong R) :
    Printed4 (Quotient (R.setoid h)) where
  mul := Quotient.map₂ R.mul (fun _ _ ha _ _ hb => h.cong_mul ha hb)
  add := Quotient.map₂ R.add (fun _ _ ha _ _ hb => h.cong_add ha hb)
  neg := Quotient.map R.neg (fun _ _ ha => h.cong_neg ha)
  line1 := by
    rintro ⟨a⟩ ⟨b⟩
    exact Quotient.sound (R.line1 a b)
  line2 := by
    rintro ⟨a⟩
    exact Quotient.sound (R.line2 a)
  line3 := by
    rintro ⟨a⟩
    exact Quotient.sound (R.line3 a)
  line4 := by
    rintro ⟨a⟩ ⟨b⟩
    exact Quotient.sound (R.line4 a b)

/-- 同値類を取る写像は項の値と入れ替えられる。 -/
theorem PrintedRel.eval_quot {α : Type} (R : PrintedRel α) (h : EquivCong R) (v : ℕ → α)
    (t : Term) :
    t.eval (R.quot h).toOps (fun n => Quotient.mk (R.setoid h) (v n))
      = Quotient.mk (R.setoid h) (t.eval R.toOps v) := by
  induction t with
  | var n => rfl
  | mul s t ihs iht =>
      change (R.quot h).mul _ _ = _
      rw [ihs, iht]; rfl
  | add s t ihs iht =>
      change (R.quot h).add _ _ = _
      rw [ihs, iht]; rfl
  | neg s ihs =>
      change (R.quot h).neg _ = _
      rw [ihs]; rfl

/-- **写し方の要**: 項 s、t について、「(E1)〜(E6) を満たすどの関係の構造でも E s t」と
「印刷の 4 本を等式として満たすどの構造でも s = t」は同値。 -/
theorem rel_valid_iff (s t : Term) :
    (∀ (α : Type) (R : PrintedRel α), EquivCong R →
        ∀ v : ℕ → α, R.E (s.eval R.toOps v) (t.eval R.toOps v)) ↔
    (∀ (α : Type) (P : Printed4 α) (v : ℕ → α), s.eval P.toOps v = t.eval P.toOps v) := by
  constructor
  · intro H α P v
    exact H α P.toRel P.toRel_equivCong v
  · intro H α R h v
    have key := H _ (R.quot h) (fun n => Quotient.mk (R.setoid h) (v n))
    rw [R.eval_quot h v s, R.eval_quot h v t] at key
    exact Quotient.exact key

/-- `rel_valid_iff` を 4 つの組 (E2)(E3)(E4)(E6) で言い直したもの。 -/
theorem rel_valid_iff_four (s t : Term) :
    (∀ (α : Type) (R : PrintedRel α), EquivCong4 R →
        ∀ v : ℕ → α, R.E (s.eval R.toOps v) (t.eval R.toOps v)) ↔
    (∀ (α : Type) (P : Printed4 α) (v : ℕ → α), s.eval P.toOps v = t.eval P.toOps v) := by
  rw [← rel_valid_iff]
  exact ⟨fun H α R h => H α R h.toFour, fun H α R h => H α R h.toEquivCong⟩

/-! ## 項の構造: (E2)(E3)(E4)(E6) をどれも置かない場合 -/

/-- 項 x、y の組が、印刷の 4 本のどれかの実例であること。 -/
inductive Inst : Term → Term → Prop
  | l1 (a b : Term) : Inst (.neg (.add a b)) (.mul (.neg a) (.neg b))
  | l2 (a : Term) : Inst (.mul a a) a
  | l3 (a : Term) : Inst (.neg (.neg a)) a
  | l4 (a b : Term) : Inst (.add (.mul a b) (.mul (.neg a) b)) b

/-- 項そのものを台とし、E を「4 本のどれかの実例」とした関係の構造。4 本を満たす。 -/
def termRel : PrintedRel Term where
  mul := Term.mul
  add := Term.add
  neg := Term.neg
  E := Inst
  line1 := Inst.l1
  line2 := Inst.l2
  line3 := Inst.l3
  line4 := Inst.l4

/-- (E1) を満たさない。 -/
theorem termRel_not_refl : ¬ termRel.E (.var 0) (.var 0) := by
  intro h; cases h

/-- (E2) を満たさない: aa ≡ a の実例の逆向き。 -/
theorem termRel_not_symm :
    termRel.E (.mul (.var 0) (.var 0)) (.var 0) ∧
    ¬ termRel.E (.var 0) (.mul (.var 0) (.var 0)) :=
  ⟨Inst.l2 _, by intro h; cases h⟩

/-- (E3) を満たさない: 第 3 行の実例と第 2 行の実例をつなげない。 -/
theorem termRel_not_trans :
    termRel.E (.neg (.neg (.mul (.var 0) (.var 0)))) (.mul (.var 0) (.var 0)) ∧
    termRel.E (.mul (.var 0) (.var 0)) (.var 0) ∧
    ¬ termRel.E (.neg (.neg (.mul (.var 0) (.var 0)))) (.var 0) :=
  ⟨Inst.l3 _, Inst.l2 _, by intro h; cases h⟩

/-- (E4) を満たさない。 -/
theorem termRel_not_cong_mul :
    termRel.E (.mul (.var 0) (.var 0)) (.var 0) ∧
    ¬ termRel.E (termRel.mul (.mul (.var 0) (.var 0)) (.var 1)) (termRel.mul (.var 0) (.var 1)) :=
  ⟨Inst.l2 _, by intro h; cases h⟩

/-- (E5) を満たさない。 -/
theorem termRel_not_cong_add :
    termRel.E (.mul (.var 0) (.var 0)) (.var 0) ∧
    ¬ termRel.E (termRel.add (.mul (.var 0) (.var 0)) (.var 1)) (termRel.add (.var 0) (.var 1)) :=
  ⟨Inst.l2 _, by intro h; cases h⟩

/-- (E6) を満たさない。 -/
theorem termRel_not_cong_neg :
    termRel.E (.mul (.var 0) (.var 0)) (.var 0) ∧
    ¬ termRel.E (termRel.neg (.mul (.var 0) (.var 0))) (termRel.neg (.var 0)) :=
  ⟨Inst.l2 _, by intro h; cases h⟩

/-- `termRel` は (E1)〜(E6) の組を満たさない。 -/
theorem termRel_not_equivCong : ¬ EquivCong termRel :=
  fun h => termRel_not_refl (h.refl _)

/-- `termRel` は 4 つの組 (E2)(E3)(E4)(E6) も満たさない。 -/
theorem termRel_not_equivCong4 : ¬ EquivCong4 termRel :=
  fun h => termRel_not_equivCong h.toEquivCong

/-- a + a ≡ a は 4 本のどの実例でもない ((E2)(E3)(E4)(E6) のもとでは出る: `Printed4.add_self`)。 -/
theorem termRel_not_add_self : ¬ termRel.E (.add (.var 0) (.var 0)) (.var 0) := by
  intro h; cases h

namespace Printed4

variable {α : Type} (P : Printed4 α)

local infixl:70 " ⬝ " => P.mul
local infixl:65 " ⊹ " => P.add
local prefix:max "∼" => P.neg

/-! # § 2 印刷の 4 本だけから等式として出るもの -/

/-- 和は積と否定で書ける: a + b = (āb̄ の否定)。第 1 行と第 3 行から。 -/
theorem add_eq (a b : α) : a ⊹ b = ∼(∼a ⬝ ∼b) := by
  rw [← P.line1, P.line3]

/-- 積についての De Morgan: ab の否定 = ā + b̄。 -/
theorem neg_mul (a b : α) : ∼(a ⬝ b) = ∼a ⊹ ∼b := by
  simp only [P.add_eq, P.line3]

/-- 積は和と否定で書ける: ab = (ā + b̄ の否定)。和についての De Morgan の逆向き。 -/
theorem mul_eq (a b : α) : a ⬝ b = ∼(∼a ⊹ ∼b) := by
  simp only [P.line1, P.line3]

/-- 和の冪等 a + a = a。印刷には積の冪等 (第 2 行) だけがある。 -/
theorem add_self (a : α) : a ⊹ a = a := by
  rw [P.add_eq, P.line2, P.line3]

/-- 第 4 行で a に ā を入れた形: āb + ab = b。 -/
theorem line4_neg (a b : α) : (∼a ⬝ b) ⊹ (a ⬝ b) = b := by
  have h := P.line4 (∼a) b
  rwa [P.line3] at h

/-- 第 4 行の積と和を入れ替えた形: (a + b)(ā + b) = b。 -/
theorem line4_dual (a b : α) : (a ⊹ b) ⬝ (∼a ⊹ b) = b := by
  have h := congrArg P.neg (P.line4_neg a (∼b))
  simpa only [P.line1, P.neg_mul, P.line3] using h

/-- **積と和を入れ替えた構造も、印刷の 4 本を満たす。** -/
def dual : Printed4 α where
  mul := P.add
  add := P.mul
  neg := P.neg
  line1 := P.neg_mul
  line2 := P.add_self
  line3 := P.line3
  line4 := P.line4_dual

theorem dual_dual : P.dual.dual = P := rfl

/-- (ā + b)(a + b) = b。 -/
theorem line4_dual_neg (a b : α) : (∼a ⊹ b) ⬝ (a ⊹ b) = b :=
  P.dual.line4_neg a b

/-- a + āa = a (第 4 行で b に a を入れ、第 2 行を使う)。 -/
theorem add_neg_mul_self (a : α) : a ⊹ (∼a ⬝ a) = a := by
  have h := P.line4 a a
  rwa [P.line2] at h

/-- āa + a = a。 -/
theorem neg_mul_add_self (a : α) : (∼a ⬝ a) ⊹ a = a := by
  have h := P.line4_neg a a
  rwa [P.line2] at h

/-- a(ā + a) = a。 -/
theorem mul_neg_add_self (a : α) : a ⬝ (∼a ⊹ a) = a :=
  P.dual.add_neg_mul_self a

/-- (ā + a)a = a。 -/
theorem neg_add_mul_self (a : α) : (∼a ⊹ a) ⬝ a = a :=
  P.dual.neg_mul_add_self a

/-- 否定は単射。 -/
theorem neg_injective : Function.Injective P.neg := by
  intro a b h
  have h2 := congrArg P.neg h
  rwa [P.line3, P.line3] at h2

/-- 否定は全射。 -/
theorem neg_surjective : Function.Surjective P.neg :=
  fun a => ⟨∼a, P.line3 a⟩

/-- ē = e となる元 e があれば、e はどの b にも左から掛けて b を返す。 -/
theorem fixed_mul (e : α) (he : ∼e = e) (b : α) : e ⬝ b = b := by
  have h := P.line4 e b
  rwa [he, P.add_self] at h

/-- ē = e となる元 e があれば、e + b = b。 -/
theorem fixed_add (e : α) (he : ∼e = e) (b : α) : e ⊹ b = b :=
  P.dual.fixed_mul e he b

/-! # § 3 等式の名前と、4 本のもとでの互いの同値 -/

/-- 積の交換 ab = ba -/
abbrev MulComm : Prop := ∀ a b, a ⬝ b = b ⬝ a
/-- 和の交換 a + b = b + a -/
abbrev AddComm : Prop := ∀ a b, a ⊹ b = b ⊹ a
/-- 積の結合 (ab)c = a(bc) -/
abbrev MulAssoc : Prop := ∀ a b c, (a ⬝ b) ⬝ c = a ⬝ (b ⬝ c)
/-- 和の結合 (a + b) + c = a + (b + c) -/
abbrev AddAssoc : Prop := ∀ a b c, (a ⊹ b) ⊹ c = a ⊹ (b ⊹ c)
/-- 分配 a(b + c) = ab + ac -/
abbrev DistribL : Prop := ∀ a b c, a ⬝ (b ⊹ c) = (a ⬝ b) ⊹ (a ⬝ c)
/-- 分配 (a + b)c = ac + bc -/
abbrev DistribR : Prop := ∀ a b c, (a ⊹ b) ⬝ c = (a ⬝ c) ⊹ (b ⬝ c)
/-- 分配 (積と和を入れ替えた形) a + bc = (a + b)(a + c) -/
abbrev DistribDL : Prop := ∀ a b c, a ⊹ (b ⬝ c) = (a ⊹ b) ⬝ (a ⊹ c)
/-- 分配 (積と和を入れ替えた形) ab + c = (a + c)(b + c) -/
abbrev DistribDR : Prop := ∀ a b c, (a ⬝ b) ⊹ c = (a ⊹ c) ⬝ (b ⊹ c)
/-- 吸収 a + ab = a -/
abbrev AbsAdd_a_ab : Prop := ∀ a b, a ⊹ (a ⬝ b) = a
/-- 吸収 a + ba = a -/
abbrev AbsAdd_a_ba : Prop := ∀ a b, a ⊹ (b ⬝ a) = a
/-- 吸収 ab + a = a -/
abbrev AbsAdd_ab_a : Prop := ∀ a b, (a ⬝ b) ⊹ a = a
/-- 吸収 ba + a = a -/
abbrev AbsAdd_ba_a : Prop := ∀ a b, (b ⬝ a) ⊹ a = a
/-- 吸収 a(a + b) = a -/
abbrev AbsMul_a_ab : Prop := ∀ a b, a ⬝ (a ⊹ b) = a
/-- 吸収 a(b + a) = a -/
abbrev AbsMul_a_ba : Prop := ∀ a b, a ⬝ (b ⊹ a) = a
/-- 吸収 (a + b)a = a -/
abbrev AbsMul_ab_a : Prop := ∀ a b, (a ⊹ b) ⬝ a = a
/-- 吸収 (b + a)a = a -/
abbrev AbsMul_ba_a : Prop := ∀ a b, (b ⊹ a) ⬝ a = a
/-- aā が a によらない: aā = bb̄ -/
abbrev ContraConst : Prop := ∀ a b, a ⬝ ∼a = b ⬝ ∼b
/-- a + ā が a によらない: a + ā = b + b̄ -/
abbrev ExMidConst : Prop := ∀ a b, a ⊹ ∼a = b ⊹ ∼b
/-- aā = āa -/
abbrev ContraComm : Prop := ∀ a, a ⬝ ∼a = ∼a ⬝ a
/-- 第 4 行の積の因子を入れ替えた形 ba + bā = b -/
abbrev Line4Swap : Prop := ∀ a b, (b ⬝ a) ⊹ (b ⬝ ∼a) = b

theorem addComm_of_mulComm (h : P.MulComm) : P.AddComm := by
  intro a b
  rw [P.add_eq, P.add_eq, h]

/-- 4 本のもとで、積の交換と和の交換は同値。 -/
theorem mulComm_iff_addComm : P.MulComm ↔ P.AddComm :=
  ⟨P.addComm_of_mulComm, P.dual.addComm_of_mulComm⟩

theorem addAssoc_of_mulAssoc (h : P.MulAssoc) : P.AddAssoc := by
  intro a b c
  rw [P.add_eq (a ⊹ b) c, P.add_eq a (b ⊹ c), P.line1, P.line1, h]

/-- 4 本のもとで、積の結合と和の結合は同値。 -/
theorem mulAssoc_iff_addAssoc : P.MulAssoc ↔ P.AddAssoc :=
  ⟨P.addAssoc_of_mulAssoc, P.dual.addAssoc_of_mulAssoc⟩

theorem distribDL_of_distribL (h : P.DistribL) : P.DistribDL := by
  intro a b c
  have h2 := congrArg P.neg (h (∼a) (∼b) (∼c))
  simpa only [P.line1, P.neg_mul, P.line3] using h2

/-- 4 本のもとで、分配 a(b + c) = ab + ac と a + bc = (a + b)(a + c) は同値。 -/
theorem distribL_iff_distribDL : P.DistribL ↔ P.DistribDL :=
  ⟨P.distribDL_of_distribL, P.dual.distribDL_of_distribL⟩

theorem distribDR_of_distribR (h : P.DistribR) : P.DistribDR := by
  intro a b c
  have h2 := congrArg P.neg (h (∼a) (∼b) (∼c))
  simpa only [P.line1, P.neg_mul, P.line3] using h2

/-- 4 本のもとで、分配 (a + b)c = ac + bc と ab + c = (a + c)(b + c) は同値。 -/
theorem distribR_iff_distribDR : P.DistribR ↔ P.DistribDR :=
  ⟨P.distribDR_of_distribR, P.dual.distribDR_of_distribR⟩

theorem exMidConst_of_contraConst (h : P.ContraConst) : P.ExMidConst := by
  intro a b
  have h2 := congrArg P.neg (h (∼a) (∼b))
  simpa only [P.neg_mul, P.line3] using h2

/-- 4 本のもとで、「aā が a によらない」と「a + ā が a によらない」は同値。 -/
theorem contraConst_iff_exMidConst : P.ContraConst ↔ P.ExMidConst :=
  ⟨P.exMidConst_of_contraConst, P.dual.exMidConst_of_contraConst⟩

/-! # § 4 積の交換と積の結合を足すと出るもの

印刷の 4 本に、積の交換と積の結合 (どちらも公理 (iii.) の 4 行に印刷が無い) を仮定として足すと、
吸収・「aā が a によらないこと」・分配が出る。§ 5 のモデル `comm3` (交換は満たし結合を破る) と
`assoc4` (結合は満たし交換を破る) が示すとおり、片方だけでは分配 a(b + c) = ab + ac は出ない。 -/

section CommAssoc

/-- 積の交換のもとで、第 4 行は ba + bā = b の形になる。 -/
theorem line4Swap_of_mulComm (hc : P.MulComm) : P.Line4Swap := by
  intro a b
  have h := P.line4 a b
  rwa [hc a b, hc (∼a) b] at h

/-- 交換と結合のもとで a(bc) = b(ac)。 -/
theorem mul_left_comm_of (hc : P.MulComm) (ha : P.MulAssoc) (a b c : α) :
    a ⬝ (b ⬝ c) = b ⬝ (a ⬝ c) := by
  rw [← ha, hc a b, ha]

/-- 結合のもとで a(ab) = ab。 -/
theorem mul_self_left_of (ha : P.MulAssoc) (a b : α) : a ⬝ (a ⬝ b) = a ⬝ b := by
  rw [← ha, P.line2]

/-- 交換と結合のもとで (xa)(xb) = x(ab)。 -/
theorem mul_mul_self_of (hc : P.MulComm) (ha : P.MulAssoc) (x a b : α) :
    (x ⬝ a) ⬝ (x ⬝ b) = x ⬝ (a ⬝ b) := by
  rw [ha, P.mul_left_comm_of hc ha a x b, P.mul_self_left_of ha]

/-- **吸収 a + ab = a** (印刷の 4 本 + 積の交換 + 積の結合)。 -/
theorem absAdd_of_comm_assoc (hc : P.MulComm) (ha : P.MulAssoc) : P.AbsAdd_a_ab := by
  intro a b
  have hac := P.addComm_of_mulComm hc
  have haa := P.addAssoc_of_mulAssoc ha
  have hs := P.line4Swap_of_mulComm hc b a
  calc a ⊹ (a ⬝ b) = ((a ⬝ b) ⊹ (a ⬝ ∼b)) ⊹ (a ⬝ b) := by rw [hs]
    _ = (a ⬝ b) ⊹ (a ⬝ ∼b) := by
        rw [hac ((a ⬝ b) ⊹ (a ⬝ ∼b)) (a ⬝ b), ← haa, P.add_self]
    _ = a := hs

/-- **吸収 a(a + b) = a** (印刷の 4 本 + 積の交換 + 積の結合)。 -/
theorem absMul_of_comm_assoc (hc : P.MulComm) (ha : P.MulAssoc) : P.AbsMul_a_ab :=
  P.dual.absAdd_of_comm_assoc (P.addComm_of_mulComm hc) (P.addAssoc_of_mulAssoc ha)

/-- **aā は a によらない** (印刷の 4 本 + 積の交換 + 積の結合)。 -/
theorem contraConst_of_comm_assoc (hc : P.MulComm) (ha : P.MulAssoc) : P.ContraConst := by
  intro a b
  have hac := P.addComm_of_mulComm hc
  have hd : ∀ x y : α, (y ⊹ x) ⬝ (y ⊹ ∼x) = y := P.dual.line4Swap_of_mulComm hac
  have e1 : a = (a ⊹ b) ⬝ (a ⊹ ∼b) := (hd b a).symm
  have e2 : ∼a = (∼a ⊹ b) ⬝ (∼a ⊹ ∼b) := (hd b (∼a)).symm
  have e3 : b = (a ⊹ b) ⬝ (∼a ⊹ b) := by
    have h := hd a b
    rw [hac b a, hac b (∼a)] at h
    exact h.symm
  have e4 : ∼b = (a ⊹ ∼b) ⬝ (∼a ⊹ ∼b) := by
    have h := hd a (∼b)
    rw [hac (∼b) a, hac (∼b) (∼a)] at h
    exact h.symm
  calc a ⬝ ∼a = ((a ⊹ b) ⬝ (a ⊹ ∼b)) ⬝ ((∼a ⊹ b) ⬝ (∼a ⊹ ∼b)) :=
        congrArg₂ P.mul e1 e2
    _ = ((a ⊹ b) ⬝ (∼a ⊹ b)) ⬝ ((a ⊹ ∼b) ⬝ (∼a ⊹ ∼b)) := by
        rw [ha (a ⊹ b), ha (a ⊹ b),
          P.mul_left_comm_of hc ha (a ⊹ ∼b) (∼a ⊹ b)]
    _ = b ⬝ ∼b := (congrArg₂ P.mul e3 e4).symm

/-- 交換と結合のもとで x(yȳ) = yȳ。 -/
theorem mul_contra_of (hc : P.MulComm) (ha : P.MulAssoc) (x y : α) :
    x ⬝ (y ⬝ ∼y) = y ⬝ ∼y := by
  have cc := P.contraConst_of_comm_assoc hc ha
  calc x ⬝ (y ⬝ ∼y) = x ⬝ (x ⬝ ∼x) := by rw [cc y x]
    _ = x ⬝ ∼x := P.mul_self_left_of ha x (∼x)
    _ = y ⬝ ∼y := cc x y

/-- 交換と結合のもとで yȳ + x = x。 -/
theorem contra_add_of (hc : P.MulComm) (ha : P.MulAssoc) (x y : α) :
    (y ⬝ ∼y) ⊹ x = x := by
  rw [P.contraConst_of_comm_assoc hc ha y x, P.addComm_of_mulComm hc]
  exact P.absAdd_of_comm_assoc hc ha x (∼x)

/-- 交換と結合のもとで x(x̄ + ȳ) = xȳ。 -/
theorem mul_neg_add_neg_of (hc : P.MulComm) (ha : P.MulAssoc) (x y : α) :
    x ⬝ (∼x ⊹ ∼y) = x ⬝ ∼y := by
  have hac := P.addComm_of_mulComm hc
  have h1 : (x ⬝ (∼x ⊹ ∼y)) ⬝ y = (x ⬝ y) ⬝ ∼(x ⬝ y) := by
    rw [P.neg_mul, ha, hc (∼x ⊹ ∼y) y, ← ha]
  have h2 : (x ⬝ (∼x ⊹ ∼y)) ⬝ ∼y = x ⬝ ∼y := by
    rw [ha, hc (∼x ⊹ ∼y) (∼y), hac (∼x) (∼y), P.absMul_of_comm_assoc hc ha]
  calc x ⬝ (∼x ⊹ ∼y)
      = ((x ⬝ (∼x ⊹ ∼y)) ⬝ y) ⊹ ((x ⬝ (∼x ⊹ ∼y)) ⬝ ∼y) :=
        (P.line4Swap_of_mulComm hc y (x ⬝ (∼x ⊹ ∼y))).symm
    _ = ((x ⬝ y) ⬝ ∼(x ⬝ y)) ⊹ (x ⬝ ∼y) := by rw [h1, h2]
    _ = x ⬝ ∼y := P.contra_add_of hc ha _ _

/-- **分配 a(b + c) = ab + ac** (印刷の 4 本 + 積の交換 + 積の結合)。 -/
theorem distribL_of_comm_assoc (hc : P.MulComm) (ha : P.MulAssoc) : P.DistribL := by
  intro x y z
  have hac := P.addComm_of_mulComm hc
  have haa := P.addAssoc_of_mulAssoc ha
  have absA := P.absAdd_of_comm_assoc hc ha
  have absM := P.absMul_of_comm_assoc hc ha
  -- u := x(y + z)、v := xy + xz
  -- 段 A: u·v̄ = (y + z)·(y + z の否定)
  have hA : (x ⬝ (y ⊹ z)) ⬝ ∼((x ⬝ y) ⊹ (x ⬝ z)) = (y ⊹ z) ⬝ ∼(y ⊹ z) := by
    calc (x ⬝ (y ⊹ z)) ⬝ ∼((x ⬝ y) ⊹ (x ⬝ z))
        = (x ⬝ (y ⊹ z)) ⬝ ((∼x ⊹ ∼y) ⬝ (∼x ⊹ ∼z)) := by
          rw [P.line1, P.neg_mul, P.neg_mul]
      _ = (y ⊹ z) ⬝ ((x ⬝ (∼x ⊹ ∼y)) ⬝ (x ⬝ (∼x ⊹ ∼z))) := by
          rw [P.mul_mul_self_of hc ha x (∼x ⊹ ∼y) (∼x ⊹ ∼z), ha x (y ⊹ z),
            P.mul_left_comm_of hc ha x (y ⊹ z)]
      _ = (y ⊹ z) ⬝ ((x ⬝ ∼y) ⬝ (x ⬝ ∼z)) := by
          rw [P.mul_neg_add_neg_of hc ha x y, P.mul_neg_add_neg_of hc ha x z]
      _ = (y ⊹ z) ⬝ (x ⬝ ∼(y ⊹ z)) := by
          rw [P.mul_mul_self_of hc ha x (∼y) (∼z), ← P.line1]
      _ = x ⬝ ((y ⊹ z) ⬝ ∼(y ⊹ z)) := P.mul_left_comm_of hc ha _ _ _
      _ = (y ⊹ z) ⬝ ∼(y ⊹ z) := P.mul_contra_of hc ha _ _
  -- 段 B: u = u·v
  have hB : x ⬝ (y ⊹ z) = (x ⬝ (y ⊹ z)) ⬝ ((x ⬝ y) ⊹ (x ⬝ z)) := by
    have h := P.line4Swap_of_mulComm hc ((x ⬝ y) ⊹ (x ⬝ z)) (x ⬝ (y ⊹ z))
    rw [hA, hac, P.contra_add_of hc ha] at h
    exact h.symm
  -- 段 C: v·u = v
  have c1 : (x ⬝ y) ⬝ (x ⬝ (y ⊹ z)) = x ⬝ y := by
    rw [P.mul_mul_self_of hc ha, absM]
  have c2 : (x ⬝ z) ⬝ (x ⬝ (y ⊹ z)) = x ⬝ z := by
    rw [P.mul_mul_self_of hc ha, hac y z, absM]
  have c3 : ∀ a b : α, a ⬝ b = a → a ⊹ b = b := by
    intro a b h
    calc a ⊹ b = (a ⬝ b) ⊹ b := by rw [h]
      _ = b ⊹ (b ⬝ a) := by rw [hac, hc]
      _ = b := absA b a
  have c4 : ((x ⬝ y) ⊹ (x ⬝ z)) ⊹ (x ⬝ (y ⊹ z)) = x ⬝ (y ⊹ z) := by
    rw [haa, c3 _ _ c2, c3 _ _ c1]
  have hC : ((x ⬝ y) ⊹ (x ⬝ z)) ⬝ (x ⬝ (y ⊹ z)) = (x ⬝ y) ⊹ (x ⬝ z) := by
    have h := absM ((x ⬝ y) ⊹ (x ⬝ z)) (x ⬝ (y ⊹ z))
    rwa [c4] at h
  calc x ⬝ (y ⊹ z) = (x ⬝ (y ⊹ z)) ⬝ ((x ⬝ y) ⊹ (x ⬝ z)) := hB
    _ = ((x ⬝ y) ⊹ (x ⬝ z)) ⬝ (x ⬝ (y ⊹ z)) := hc _ _
    _ = (x ⬝ y) ⊹ (x ⬝ z) := hC

/-- 分配 (a + b)c = ac + bc (印刷の 4 本 + 積の交換 + 積の結合)。 -/
theorem distribR_of_comm_assoc (hc : P.MulComm) (ha : P.MulAssoc) : P.DistribR := by
  intro a b c
  rw [hc (a ⊹ b) c, hc a c, hc b c]
  exact P.distribL_of_comm_assoc hc ha c a b

/-- **まとめ**: 印刷の 4 本に積の交換と積の結合を足すと、和の交換・和の結合・吸収・
「aā、a + ā が a によらないこと」・四つの形の分配が出る。 -/
theorem all_of_comm_assoc (hc : P.MulComm) (ha : P.MulAssoc) :
    P.AddComm ∧ P.AddAssoc ∧ P.AbsAdd_a_ab ∧ P.AbsMul_a_ab ∧ P.ContraConst ∧ P.ExMidConst ∧
    P.DistribL ∧ P.DistribR ∧ P.DistribDL ∧ P.DistribDR :=
  ⟨P.addComm_of_mulComm hc, P.addAssoc_of_mulAssoc ha,
    P.absAdd_of_comm_assoc hc ha, P.absMul_of_comm_assoc hc ha,
    P.contraConst_of_comm_assoc hc ha,
    P.exMidConst_of_contraConst (P.contraConst_of_comm_assoc hc ha),
    P.distribL_of_comm_assoc hc ha, P.distribR_of_comm_assoc hc ha,
    P.distribDL_of_distribL (P.distribL_of_comm_assoc hc ha),
    P.distribDR_of_distribR (P.distribR_of_comm_assoc hc ha)⟩

end CommAssoc

end Printed4

/-! # § 5 有限モデル

表は others/tp12/search_models.py が見つけたもの (`show projR`・`show comm3`・`show assoc4` で
同じ表が出る)。ここでは表を書き写し、印刷の 4 本を満たすことと、どの等式を破りどの等式を満たすかを
`decide` で検査する。 -/

/-- 表から 2 項の演算を作る (行 = 左の因子、列 = 右の因子)。 -/
def ofTable {n : ℕ} [NeZero n] (t : List (List (Fin n))) (a b : Fin n) : Fin n :=
  (t.getD a.val []).getD b.val 0

/-- 表から 1 項の演算を作る。 -/
def ofRow {n : ℕ} [NeZero n] (t : List (Fin n)) (a : Fin n) : Fin n :=
  t.getD a.val 0

/-- **台 2 点のモデル**: 積 ab := b、和 a + b := b、否定は 0 と 1 の入れ替え。 -/
def projR : Printed4 (Fin 2) where
  mul := ofTable [[0, 1], [0, 1]]
  add := ofTable [[0, 1], [0, 1]]
  neg := ofRow [1, 0]
  line1 := by decide
  line2 := by decide
  line3 := by decide
  line4 := by decide

/-- `projR` の形はどの台でも作れる: 台 α と、2 回施すと元に戻る写像 f があれば、
積 ab := b、和 a + b := b、否定 := f は印刷の 4 本を満たす。 -/
def projRight {α : Type} (f : α → α) (hf : ∀ a, f (f a) = a) : Printed4 α where
  mul := fun _ b => b
  add := fun _ b => b
  neg := f
  line1 := fun _ _ => rfl
  line2 := fun _ => rfl
  line3 := hf
  line4 := fun _ _ => rfl

/-- 台に異なる 2 点があれば、`projRight` は積の交換を破る。 -/
theorem projRight_not_mulComm {α : Type} (f : α → α) (hf : ∀ a, f (f a) = a)
    (x y : α) (hxy : x ≠ y) : ¬ (projRight f hf).MulComm :=
  fun h => hxy (h y x)

/-- `projR` が破る等式: 積の交換、和の交換、吸収 a + ab = a・a(a + b) = a、aā・a + ā が a に
よらないこと、aā = āa、ba + bā = b。 -/
theorem projR_breaks :
    ¬ projR.MulComm ∧ ¬ projR.AddComm ∧ ¬ projR.AbsAdd_a_ab ∧ ¬ projR.AbsMul_a_ab ∧
    ¬ projR.ContraConst ∧ ¬ projR.ExMidConst ∧ ¬ projR.ContraComm ∧ ¬ projR.Line4Swap := by
  decide

/-- `projR` が満たす等式: 積・和の結合、四つの形の分配、吸収の残り六つの形。 -/
theorem projR_keeps :
    projR.MulAssoc ∧ projR.AddAssoc ∧ projR.DistribL ∧ projR.DistribR ∧ projR.DistribDL ∧
    projR.DistribDR ∧ projR.AbsAdd_a_ba ∧ projR.AbsAdd_ab_a ∧ projR.AbsAdd_ba_a ∧
    projR.AbsMul_a_ba ∧ projR.AbsMul_ab_a ∧ projR.AbsMul_ba_a := by
  decide

/-- **台 3 点のモデル** (積・和が交換を満たす): 否定は 0 と 1 を入れ替え、2 を動かさない。
積と和は同じ表で、0·1 = 2、2 はどの元に掛けてもその元を返す。 -/
def comm3 : Printed4 (Fin 3) where
  mul := ofTable [[0, 2, 0], [2, 1, 1], [0, 1, 2]]
  add := ofTable [[0, 2, 0], [2, 1, 1], [0, 1, 2]]
  neg := ofRow [1, 0, 2]
  line1 := by decide
  line2 := by decide
  line3 := by decide
  line4 := by decide

/-- `comm3` が破る等式: 積・和の結合、四つの形の分配、八つの形の吸収。 -/
theorem comm3_breaks :
    ¬ comm3.MulAssoc ∧ ¬ comm3.AddAssoc ∧ ¬ comm3.DistribL ∧ ¬ comm3.DistribR ∧
    ¬ comm3.DistribDL ∧ ¬ comm3.DistribDR ∧
    ¬ comm3.AbsAdd_a_ab ∧ ¬ comm3.AbsAdd_a_ba ∧ ¬ comm3.AbsAdd_ab_a ∧ ¬ comm3.AbsAdd_ba_a ∧
    ¬ comm3.AbsMul_a_ab ∧ ¬ comm3.AbsMul_a_ba ∧ ¬ comm3.AbsMul_ab_a ∧ ¬ comm3.AbsMul_ba_a := by
  decide

/-- `comm3` が満たす等式: 積・和の交換、aā・a + ā が a によらないこと、aā = āa、ba + bā = b。 -/
theorem comm3_keeps :
    comm3.MulComm ∧ comm3.AddComm ∧ comm3.ContraConst ∧ comm3.ExMidConst ∧ comm3.ContraComm ∧
    comm3.Line4Swap := by
  decide

/-- **台 4 点のモデル** (積・和が結合を満たす): 否定は 0 と 1、2 と 3 の入れ替え。 -/
def assoc4 : Printed4 (Fin 4) where
  mul := ofTable [[0, 0, 0, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 3, 3, 3]]
  add := ofTable [[0, 1, 2, 3], [1, 1, 2, 1], [2, 1, 2, 2], [0, 1, 2, 3]]
  neg := ofRow [1, 0, 3, 2]
  line1 := by decide
  line2 := by decide
  line3 := by decide
  line4 := by decide

/-- `assoc4` が破る等式: 積・和の交換、分配 a(b + c) = ab + ac と a + bc = (a + b)(a + c)、
吸収 a + ab = a・a(a + b) = a、aā・a + ā が a によらないこと、ba + bā = b。 -/
theorem assoc4_breaks :
    ¬ assoc4.MulComm ∧ ¬ assoc4.AddComm ∧ ¬ assoc4.DistribL ∧ ¬ assoc4.DistribDL ∧
    ¬ assoc4.AbsAdd_a_ab ∧ ¬ assoc4.AbsMul_a_ab ∧ ¬ assoc4.ContraConst ∧ ¬ assoc4.ExMidConst ∧
    ¬ assoc4.Line4Swap := by
  decide

/-- `assoc4` が満たす等式: 積・和の結合、分配 (a + b)c = ac + bc と ab + c = (a + c)(b + c)、
吸収の残り六つの形、aā = āa。 -/
theorem assoc4_keeps :
    assoc4.MulAssoc ∧ assoc4.AddAssoc ∧ assoc4.DistribR ∧ assoc4.DistribDR ∧
    assoc4.AbsAdd_a_ba ∧ assoc4.AbsAdd_ab_a ∧ assoc4.AbsAdd_ba_a ∧
    assoc4.AbsMul_a_ba ∧ assoc4.AbsMul_ab_a ∧ assoc4.AbsMul_ba_a ∧ assoc4.ContraComm := by
  decide

/-! ## まとめ: 印刷の 4 本を満たし、それぞれの等式を破る構造がある -/

/-- **積・和の交換**は、印刷の 4 本に積・和の結合と四つの形の分配を足しても出ない (`projR`)。 -/
theorem comm_not_from_printed4 :
    ∃ (α : Type) (P : Printed4 α),
      P.MulAssoc ∧ P.AddAssoc ∧ P.DistribL ∧ P.DistribR ∧ P.DistribDL ∧ P.DistribDR ∧
      ¬ P.MulComm ∧ ¬ P.AddComm :=
  ⟨_, projR, projR_keeps.1, projR_keeps.2.1, projR_keeps.2.2.1, projR_keeps.2.2.2.1,
    projR_keeps.2.2.2.2.1, projR_keeps.2.2.2.2.2.1, projR_breaks.1, projR_breaks.2.1⟩

/-- **積・和の結合**は、印刷の 4 本に積・和の交換を足しても出ない (`comm3`)。 -/
theorem assoc_not_from_printed4 :
    ∃ (α : Type) (P : Printed4 α),
      P.MulComm ∧ P.AddComm ∧ ¬ P.MulAssoc ∧ ¬ P.AddAssoc :=
  ⟨_, comm3, comm3_keeps.1, comm3_keeps.2.1, comm3_breaks.1, comm3_breaks.2.1⟩

/-- **分配** (四つの形のどれも) は、印刷の 4 本に積・和の交換を足しても出ない (`comm3`)。 -/
theorem distrib_not_from_printed4_comm :
    ∃ (α : Type) (P : Printed4 α),
      P.MulComm ∧ P.AddComm ∧
      ¬ P.DistribL ∧ ¬ P.DistribR ∧ ¬ P.DistribDL ∧ ¬ P.DistribDR :=
  ⟨_, comm3, comm3_keeps.1, comm3_keeps.2.1, comm3_breaks.2.2.1, comm3_breaks.2.2.2.1,
    comm3_breaks.2.2.2.2.1, comm3_breaks.2.2.2.2.2.1⟩

/-- **分配** a(b + c) = ab + ac は、印刷の 4 本に積・和の結合を足しても出ない (`assoc4`)。 -/
theorem distrib_not_from_printed4_assoc :
    ∃ (α : Type) (P : Printed4 α),
      P.MulAssoc ∧ P.AddAssoc ∧ ¬ P.DistribL ∧ ¬ P.DistribDL :=
  ⟨_, assoc4, assoc4_keeps.1, assoc4_keeps.2.1, assoc4_breaks.2.2.1, assoc4_breaks.2.2.2.1⟩

/-- **吸収** (八つの形のどれも) は、印刷の 4 本に積の交換を足しても出ない (`comm3`)。
定理文に置いたのは積の交換 `P.MulComm` だけである (和の交換は `mulComm_iff_addComm` で
積の交換と同値)。 -/
theorem absorption_not_from_printed4 :
    ∃ (α : Type) (P : Printed4 α),
      P.MulComm ∧
      ¬ P.AbsAdd_a_ab ∧ ¬ P.AbsAdd_a_ba ∧ ¬ P.AbsAdd_ab_a ∧ ¬ P.AbsAdd_ba_a ∧
      ¬ P.AbsMul_a_ab ∧ ¬ P.AbsMul_a_ba ∧ ¬ P.AbsMul_ab_a ∧ ¬ P.AbsMul_ba_a :=
  ⟨_, comm3, comm3_keeps.1, comm3_breaks.2.2.2.2.2.2⟩

/-- **aā が a によらないこと・aā = āa** は、印刷の 4 本に結合と分配を足しても出ない (`projR`)。 -/
theorem contra_not_from_printed4 :
    ∃ (α : Type) (P : Printed4 α),
      P.MulAssoc ∧ P.DistribL ∧ ¬ P.ContraConst ∧ ¬ P.ExMidConst ∧ ¬ P.ContraComm :=
  ⟨_, projR, projR_keeps.1, projR_keeps.2.2.1, projR_breaks.2.2.2.2.1,
    projR_breaks.2.2.2.2.2.1, projR_breaks.2.2.2.2.2.2.1⟩

/-- 関係 E の言い方に戻す: 印刷の 4 本と (E1)〜(E6) を満たし、ab ≡ ba が成り立たない構造がある。 -/
theorem rel_not_mulComm :
    ∃ (α : Type) (R : PrintedRel α), EquivCong R ∧ ¬ ∀ a b, R.E (R.mul a b) (R.mul b a) :=
  ⟨_, projR.toRel, projR.toRel_equivCong, projR_breaks.1⟩

/-- 印刷の 4 本と (E1)〜(E6) を満たし、(ab)c ≡ a(bc) が成り立たない構造がある。 -/
theorem rel_not_mulAssoc :
    ∃ (α : Type) (R : PrintedRel α), EquivCong R ∧
      ¬ ∀ a b c, R.E (R.mul (R.mul a b) c) (R.mul a (R.mul b c)) :=
  ⟨_, comm3.toRel, comm3.toRel_equivCong, comm3_breaks.1⟩

/-- 印刷の 4 本と (E1)〜(E6) を満たし、a(b + c) ≡ ab + ac が成り立たない構造がある。 -/
theorem rel_not_distribL :
    ∃ (α : Type) (R : PrintedRel α), EquivCong R ∧
      ¬ ∀ a b c, R.E (R.mul a (R.add b c)) (R.add (R.mul a b) (R.mul a c)) :=
  ⟨_, comm3.toRel, comm3.toRel_equivCong, comm3_breaks.2.2.1⟩

/-! ## 関係の構造: (E2)(E3)(E4)(E6) を一つずつ落とす

それぞれ、印刷の 4 本を関係 E の言明として満たし、4 つのうち 3 つを満たし、残る 1 つを破る有限の
構造。表は others/tp12/search_models.py の `rel` が見つけたもの (`relshow relNoSymm` などで同じ表が
出る)。どの構造でも (E5) が破れ、`relNoSymm`・`relNoTrans` では (E1) も破れる。
4 つの組のもとでは (E1)(E5)・a + b ≡ (āb̄ の否定)・(a + b)(ā + b) ≡ b が出る
(`PrintedRel.refl_of`・`congAdd_of`・`addEq_of`・`line4Dual_of`)。 -/

/-- 4 つの組のもとで a + b ≡ (āb̄ の否定) (同値類の上の `Printed4.add_eq` から)。 -/
theorem PrintedRel.addEq_of {α : Type} (R : PrintedRel α) (h : EquivCong4 R) : R.EAddEq := by
  intro a b
  have key : Quotient.mk (R.setoid h.toEquivCong) (R.add a b)
      = Quotient.mk (R.setoid h.toEquivCong) (R.neg (R.mul (R.neg a) (R.neg b))) :=
    (R.quot h.toEquivCong).add_eq (Quotient.mk _ a) (Quotient.mk _ b)
  exact Quotient.exact key

/-- 4 つの組のもとで (a + b)(ā + b) ≡ b (同値類の上の `Printed4.line4_dual` から)。 -/
theorem PrintedRel.line4Dual_of {α : Type} (R : PrintedRel α) (h : EquivCong4 R) :
    R.ELine4Dual := by
  intro a b
  have key : Quotient.mk (R.setoid h.toEquivCong) (R.mul (R.add a b) (R.add (R.neg a) b))
      = Quotient.mk (R.setoid h.toEquivCong) b :=
    (R.quot h.toEquivCong).line4_dual (Quotient.mk _ a) (Quotient.mk _ b)
  exact Quotient.exact key

/-- 真偽の表から関係を作る (行 = 左、列 = 右)。 -/
def relOfTable {n : ℕ} (t : List (List Bool)) (a b : Fin n) : Prop :=
  (t.getD a.val []).getD b.val false = true

instance {n : ℕ} (t : List (List Bool)) : DecidableRel (relOfTable (n := n) t) :=
  fun a b => inferInstanceAs (Decidable ((t.getD a.val []).getD b.val false = true))

/-- **(E2) を落とした構造** (台 3 点): E は 0 ≡ 0、0 ≡ 2、1 ≡ 1 だけ。 -/
def relNoSymm : PrintedRel (Fin 3) where
  mul := ofTable [[0, 1, 0], [0, 1, 0], [0, 1, 0]]
  add := ofTable [[0, 1, 0], [2, 1, 0], [0, 1, 0]]
  neg := ofRow [0, 1, 0]
  E := relOfTable [[true, false, true], [false, true, false], [false, false, false]]
  line1 := by decide
  line2 := by decide
  line3 := by decide
  line4 := by decide

instance : DecidableRel relNoSymm.E :=
  fun a b => inferInstanceAs (Decidable (relOfTable _ a b))

/-- `relNoSymm` は (E3)(E4)(E6) を満たす。 -/
theorem relNoSymm_keeps : relNoSymm.ETrans ∧ relNoSymm.ECongMul ∧ relNoSymm.ECongNeg := by
  decide

/-- `relNoSymm` は (E2) を破り、(E1)・(E5)・a + b ≡ (āb̄ の否定) も破れる。 -/
theorem relNoSymm_breaks :
    ¬ relNoSymm.ESymm ∧ ¬ relNoSymm.ERefl ∧ ¬ relNoSymm.ECongAdd ∧ ¬ relNoSymm.EAddEq := by
  decide

/-- **(E3) を落とした構造** (台 2 点): E は 1 ≡ 1 だけが成り立たない。積と否定は値が 0 だけ。 -/
def relNoTrans : PrintedRel (Fin 2) where
  mul := ofTable [[0, 0], [0, 0]]
  add := ofTable [[0, 1], [1, 0]]
  neg := ofRow [0, 0]
  E := relOfTable [[true, true], [true, false]]
  line1 := by decide
  line2 := by decide
  line3 := by decide
  line4 := by decide

instance : DecidableRel relNoTrans.E :=
  fun a b => inferInstanceAs (Decidable (relOfTable _ a b))

/-- `relNoTrans` は (E2)(E4)(E6) を満たす。 -/
theorem relNoTrans_keeps : relNoTrans.ESymm ∧ relNoTrans.ECongMul ∧ relNoTrans.ECongNeg := by
  decide

/-- `relNoTrans` は (E3) を破り、(E1)・(E5) も破れる。 -/
theorem relNoTrans_breaks :
    ¬ relNoTrans.ETrans ∧ ¬ relNoTrans.ERefl ∧ ¬ relNoTrans.ECongAdd := by
  decide

/-- **(E4) を落とした構造** (台 3 点): E は同値関係で、類は {0, 1} と {2}。否定は 0 と 1 の入れ替え。 -/
def relNoCongMul : PrintedRel (Fin 3) where
  mul := ofTable [[0, 2, 0], [2, 0, 1], [0, 0, 2]]
  add := ofTable [[0, 2, 0], [2, 0, 0], [0, 0, 2]]
  neg := ofRow [1, 0, 2]
  E := relOfTable [[true, true, false], [true, true, false], [false, false, true]]
  line1 := by decide
  line2 := by decide
  line3 := by decide
  line4 := by decide

instance : DecidableRel relNoCongMul.E :=
  fun a b => inferInstanceAs (Decidable (relOfTable _ a b))

/-- `relNoCongMul` は (E1)(E2)(E3)(E6) を満たす。 -/
theorem relNoCongMul_keeps :
    relNoCongMul.ERefl ∧ relNoCongMul.ESymm ∧ relNoCongMul.ETrans ∧ relNoCongMul.ECongNeg := by
  decide

/-- `relNoCongMul` は (E4) を破り、(E5)・(a + b)(ā + b) ≡ b も破れる。 -/
theorem relNoCongMul_breaks :
    ¬ relNoCongMul.ECongMul ∧ ¬ relNoCongMul.ECongAdd ∧ ¬ relNoCongMul.ELine4Dual := by
  decide

/-- **(E6) を落とした構造** (台 3 点): E は同値関係で、類は {0, 1} と {2}。否定は 1 と 2 の入れ替え。 -/
def relNoCongNeg : PrintedRel (Fin 3) where
  mul := ofTable [[0, 0, 2], [0, 0, 2], [0, 0, 2]]
  add := ofTable [[0, 1, 0], [2, 1, 0], [0, 1, 2]]
  neg := ofRow [0, 2, 1]
  E := relOfTable [[true, true, false], [true, true, false], [false, false, true]]
  line1 := by decide
  line2 := by decide
  line3 := by decide
  line4 := by decide

instance : DecidableRel relNoCongNeg.E :=
  fun a b => inferInstanceAs (Decidable (relOfTable _ a b))

/-- `relNoCongNeg` は (E1)(E2)(E3)(E4) を満たす。 -/
theorem relNoCongNeg_keeps :
    relNoCongNeg.ERefl ∧ relNoCongNeg.ESymm ∧ relNoCongNeg.ETrans ∧ relNoCongNeg.ECongMul := by
  decide

/-- `relNoCongNeg` は (E6) を破り、(E5)・a + b ≡ (āb̄ の否定)・(a + b)(ā + b) ≡ b も破れる。 -/
theorem relNoCongNeg_breaks :
    ¬ relNoCongNeg.ECongNeg ∧ ¬ relNoCongNeg.ECongAdd ∧ ¬ relNoCongNeg.EAddEq ∧
    ¬ relNoCongNeg.ELine4Dual := by
  decide

/-- **(E2) を落とすと破れる**: 印刷の 4 本と (E3)(E4)(E6) を満たし、(E2)・(E1)・(E5) を破る構造が
ある (`relNoSymm`)。 -/
theorem symm_not_from_rest :
    ∃ (α : Type) (R : PrintedRel α),
      R.ETrans ∧ R.ECongMul ∧ R.ECongNeg ∧ ¬ R.ESymm ∧ ¬ R.ERefl ∧ ¬ R.ECongAdd :=
  ⟨_, relNoSymm, relNoSymm_keeps.1, relNoSymm_keeps.2.1, relNoSymm_keeps.2.2,
    relNoSymm_breaks.1, relNoSymm_breaks.2.1, relNoSymm_breaks.2.2.1⟩

/-- **(E3) を落とすと破れる**: 印刷の 4 本と (E2)(E4)(E6) を満たし、(E3)・(E1)・(E5) を破る構造が
ある (`relNoTrans`)。 -/
theorem trans_not_from_rest :
    ∃ (α : Type) (R : PrintedRel α),
      R.ESymm ∧ R.ECongMul ∧ R.ECongNeg ∧ ¬ R.ETrans ∧ ¬ R.ERefl ∧ ¬ R.ECongAdd :=
  ⟨_, relNoTrans, relNoTrans_keeps.1, relNoTrans_keeps.2.1, relNoTrans_keeps.2.2,
    relNoTrans_breaks.1, relNoTrans_breaks.2.1, relNoTrans_breaks.2.2⟩

/-- **(E4) を落とすと破れる**: 印刷の 4 本と (E2)(E3)(E6) を満たし、(E4)・(E5)・
(a + b)(ā + b) ≡ b を破る構造がある (`relNoCongMul`)。 -/
theorem congMul_not_from_rest :
    ∃ (α : Type) (R : PrintedRel α),
      R.ESymm ∧ R.ETrans ∧ R.ECongNeg ∧ ¬ R.ECongMul ∧ ¬ R.ECongAdd ∧ ¬ R.ELine4Dual :=
  ⟨_, relNoCongMul, relNoCongMul_keeps.2.1, relNoCongMul_keeps.2.2.1, relNoCongMul_keeps.2.2.2,
    relNoCongMul_breaks.1, relNoCongMul_breaks.2.1, relNoCongMul_breaks.2.2⟩

/-- **(E6) を落とすと破れる**: 印刷の 4 本と (E2)(E3)(E4) を満たし、(E6)・(E5)・
a + b ≡ (āb̄ の否定) を破る構造がある (`relNoCongNeg`)。 -/
theorem congNeg_not_from_rest :
    ∃ (α : Type) (R : PrintedRel α),
      R.ESymm ∧ R.ETrans ∧ R.ECongMul ∧ ¬ R.ECongNeg ∧ ¬ R.ECongAdd ∧ ¬ R.EAddEq :=
  ⟨_, relNoCongNeg, relNoCongNeg_keeps.2.1, relNoCongNeg_keeps.2.2.1, relNoCongNeg_keeps.2.2.2,
    relNoCongNeg_breaks.1, relNoCongNeg_breaks.2.1, relNoCongNeg_breaks.2.2.1⟩

/-! ## 第 2 行 aa = a を落とす

印刷の第 1・3・4 行を等式として満たし、第 2 行を破る構造 (表は search_models.py の
`find mul_idem 3 --no-line2` が見つけたもの)。§ 2 で第 2 行を使って出した a + a = a
(`Printed4.add_self`) もこの構造で破れる。 -/

/-- 印刷の第 1・3・4 行を等式として満たす構造 (第 2 行は入れていない)。 -/
structure Printed134 (α : Type) extends Ops α where
  /-- 第 1 行: a + b の否定 = āb̄ -/
  line1 : ∀ a b, neg (add a b) = mul (neg a) (neg b)
  /-- 第 3 行: ā の否定 = a -/
  line3 : ∀ a, neg (neg a) = a
  /-- 第 4 行: ab + āb = b -/
  line4 : ∀ a b, add (mul a b) (mul (neg a) b) = b

/-- 4 本を満たす構造は、第 1・3・4 行を満たす。 -/
def Printed4.toPrinted134 {α : Type} (P : Printed4 α) : Printed134 α where
  toOps := P.toOps
  line1 := P.line1
  line3 := P.line3
  line4 := P.line4

/-- **台 2 点、第 2 行を落とした構造**: 積 ab := b̄、和 a + b := b̄、否定は 0 と 1 の入れ替え。 -/
def noLine2 : Printed134 (Fin 2) where
  mul := ofTable [[1, 0], [1, 0]]
  add := ofTable [[1, 0], [1, 0]]
  neg := ofRow [1, 0]
  line1 := by decide
  line3 := by decide
  line4 := by decide

/-- `noLine2` では第 2 行 aa = a も、a + a = a も破れる。 -/
theorem noLine2_breaks :
    ¬ (∀ a, noLine2.mul a a = a) ∧ ¬ (∀ a, noLine2.add a a = a) := by
  decide

/-- **第 2 行 aa = a は、第 1・3・4 行からは出ない** (`noLine2`)。a + a = a も出ない。 -/
theorem line2_not_from_lines134 :
    ∃ (α : Type) (Q : Printed134 α), ¬ (∀ a, Q.mul a a = a) ∧ ¬ (∀ a, Q.add a a = a) :=
  ⟨_, noLine2, noLine2_breaks⟩

end TP12

/-! # § 6 監査クエリ (判定数には数えない) -/

-- § 1 写し方
#print axioms TP12.Printed4.toRel_equivCong
#print axioms TP12.PrintedRel.quot
#print axioms TP12.PrintedRel.eval_quot
#print axioms TP12.rel_valid_iff
#print axioms TP12.termRel_not_refl
#print axioms TP12.termRel_not_symm
#print axioms TP12.termRel_not_trans
#print axioms TP12.termRel_not_cong_mul
#print axioms TP12.termRel_not_cong_add
#print axioms TP12.termRel_not_cong_neg
#print axioms TP12.termRel_not_equivCong
#print axioms TP12.termRel_not_add_self
-- § 2 印刷の 4 本だけから出るもの
#print axioms TP12.Printed4.add_eq
#print axioms TP12.Printed4.neg_mul
#print axioms TP12.Printed4.mul_eq
#print axioms TP12.Printed4.add_self
#print axioms TP12.Printed4.line4_neg
#print axioms TP12.Printed4.line4_dual
#print axioms TP12.Printed4.dual
#print axioms TP12.Printed4.dual_dual
#print axioms TP12.Printed4.line4_dual_neg
#print axioms TP12.Printed4.add_neg_mul_self
#print axioms TP12.Printed4.neg_mul_add_self
#print axioms TP12.Printed4.mul_neg_add_self
#print axioms TP12.Printed4.neg_add_mul_self
#print axioms TP12.Printed4.neg_injective
#print axioms TP12.Printed4.neg_surjective
#print axioms TP12.Printed4.fixed_mul
#print axioms TP12.Printed4.fixed_add
-- § 3 互いの同値
#print axioms TP12.Printed4.mulComm_iff_addComm
#print axioms TP12.Printed4.mulAssoc_iff_addAssoc
#print axioms TP12.Printed4.distribL_iff_distribDL
#print axioms TP12.Printed4.distribR_iff_distribDR
#print axioms TP12.Printed4.contraConst_iff_exMidConst
-- § 4 積の交換と積の結合を足すと出るもの
#print axioms TP12.Printed4.line4Swap_of_mulComm
#print axioms TP12.Printed4.absAdd_of_comm_assoc
#print axioms TP12.Printed4.absMul_of_comm_assoc
#print axioms TP12.Printed4.contraConst_of_comm_assoc
#print axioms TP12.Printed4.distribL_of_comm_assoc
#print axioms TP12.Printed4.distribR_of_comm_assoc
#print axioms TP12.Printed4.all_of_comm_assoc
-- § 5 有限モデル
#print axioms TP12.projR
#print axioms TP12.projRight
#print axioms TP12.projRight_not_mulComm
#print axioms TP12.projR_breaks
#print axioms TP12.projR_keeps
#print axioms TP12.comm3
#print axioms TP12.comm3_breaks
#print axioms TP12.comm3_keeps
#print axioms TP12.assoc4
#print axioms TP12.assoc4_breaks
#print axioms TP12.assoc4_keeps
#print axioms TP12.comm_not_from_printed4
#print axioms TP12.assoc_not_from_printed4
#print axioms TP12.distrib_not_from_printed4_comm
#print axioms TP12.distrib_not_from_printed4_assoc
#print axioms TP12.absorption_not_from_printed4
#print axioms TP12.contra_not_from_printed4
#print axioms TP12.rel_not_mulComm
#print axioms TP12.rel_not_mulAssoc
#print axioms TP12.rel_not_distribL
-- § 1 (E1)(E5) の導出と 4 つの組 (B83 r1)
#print axioms TP12.PrintedRel.refl_of
#print axioms TP12.PrintedRel.congAdd_of
#print axioms TP12.equivCong4_iff
#print axioms TP12.EquivCong4.refl
#print axioms TP12.EquivCong4.cong_add
#print axioms TP12.EquivCong4.toEquivCong
#print axioms TP12.EquivCong.toFour
#print axioms TP12.equivCong_iff_four
#print axioms TP12.rel_valid_iff_four
#print axioms TP12.termRel_not_equivCong4
-- § 5 (E2)(E3)(E4)(E6) を一つずつ落とした構造 (B83 r1)
#print axioms TP12.PrintedRel.addEq_of
#print axioms TP12.PrintedRel.line4Dual_of
#print axioms TP12.relNoSymm
#print axioms TP12.relNoSymm_keeps
#print axioms TP12.relNoSymm_breaks
#print axioms TP12.relNoTrans
#print axioms TP12.relNoTrans_keeps
#print axioms TP12.relNoTrans_breaks
#print axioms TP12.relNoCongMul
#print axioms TP12.relNoCongMul_keeps
#print axioms TP12.relNoCongMul_breaks
#print axioms TP12.relNoCongNeg
#print axioms TP12.relNoCongNeg_keeps
#print axioms TP12.relNoCongNeg_breaks
#print axioms TP12.symm_not_from_rest
#print axioms TP12.trans_not_from_rest
#print axioms TP12.congMul_not_from_rest
#print axioms TP12.congNeg_not_from_rest
-- § 5 第 2 行を落とした構造 (B83 r1)
#print axioms TP12.noLine2
#print axioms TP12.noLine2_breaks
#print axioms TP12.line2_not_from_lines134
