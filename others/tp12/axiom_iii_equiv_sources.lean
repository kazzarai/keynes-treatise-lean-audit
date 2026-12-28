/-
# others/tp12/axiom_iii_equiv_sources.lean — (E2)(E3)(E4)(E6) は頁のどこから来るか (B89)

Keynes の式の検証そのものではなく、報告者が足した定理 (台帳 docs/全数台帳 に対応する行は無い。
判定数にも数えない)。B83 (axiom_iii_printed_four.lean) は、公理 (iii.) の印刷の 4 本 (folio 135) を
関係 E x y := (x ≡ y)/h = 1 の言明に写すとき、印刷の 4 行に無い仮定として

    (E2) E a b ならば E b a                              (対称)
    (E3) E a b、E b c ならば E a c                       (推移)
    (E4) E a a′、E b b′ ならば E (ab) (a′b′)             (積との両立)
    (E6) E a a′ ならば E (ā) (a′ の否定)                 (否定との両立)

を置いた。このファイルは、この四つが 1921 年版の頁のどの定義・公理・式から出るかを、検証本体の
公理系 phase6c (`KeynesI`) の上で確かめる。新しい `axiom` は置かない。頁の箇所の表と仕分けは
docs/AXIOM_III_EQUIV_SOURCES.md。

## 頁の箇所 (1921 年版の頁画像 img_all/folio_115〜143 を読んだ。行 ID は台帳)

* folio 134 定義 VIII (ch12-012〜014): 「If b/ah = 1 and a/bh = 1, (a≡b)/h = 1. Def.」
  「This may be regarded as the definition of Equivalence. Thus we see that equivalence is relative
  to a premiss h. a is equivalent to b, given h, if b follows from ah, and a from bh.」
  印刷は → の向きだけ。逆向きは (12) の証明 (folio 141、ch13-077: 「b/ah = 1, a/bh = 1 by VIII.」) が
  使っている。
* folio 134 定義 VI (ch12-010): 「If a/h = 0, the conjunction ah is inconsistent. Def.」
* folio 135 公理 (i.) (ch12-015): 確率関係は h が矛盾する連言でないときに存在する。
* folio 135 公理 (ii.) (ch12-016・017): 「If (a≡b)/h = 1, and x is a proposition, x/ah = x/bh.
  This is the Axiom of Equivalence.」
* folio 135 公理 (iii.) の 4 行 (ch12-018〜021) と末尾の文 (ch12-022・023): 「If a/h = 1, ah≡h.
  That is to say, if a is included in the group specified by h, h and ah are equivalent.」
* folio 135 定義 X (ch12-027): 「ab/h = a/bh . b/h = b/ah . a/h.」
* folio 139 (1) とその証明 (ch13-001〜006): 「Put b/h = 1, then a/bh + ā/bh = 1 by (iv. b), since
  b/h = 1, bh≡h by (iii.). Thus a/h + ā/h = 1 by (ii.).」
* folio 141 (12)・(12.1) (ch13-074〜085) と、そのあとの文 (ch13-086): 「This is the principle of
  equivalence. In virtue of it and of axiom (ii.), if (a≡b)/h = 1, we can substitute a for b and
  vice versa, wherever they occur in a probability whose premisses include h.」
* folio 142 (16) の証明の最後の段 (ch13-117・118): 「∴ (h̄₁h₂ の否定)/h = 1 by (1.3),
  ∴ (h₁ + h̄₂)/h = 1 by (12) and (iii.).」

## 仕分け (定義 VIII を双方向に読み (印刷は片方の向きだけ)、前提の連言が整合な範囲に限れば、
## 四つとも「頁の公理・定義・式から導ける」)

§1 の定理は、phase6c の公理のうち定義 VIII の双方向の形 `def_VIII_i`・定義 X の二つの形・定義 VI の
印刷の向き `cons_of_pos_src` だけを使い、`ax_iii_taut` (恒真式すべて) を使わない (§5 の検査)。
phase6c が公理に置いていない頁の文 (公理 (ii.)、(1)、(1) の証明の段) は定理の仮定として受け取り、
§2 で phase6c の公理から出ることを示す。

* (E2) `symm_of_VIII`: 定義 VIII (双方向に読む) だけ。範囲: ah・bh が整合。
* (E3) `trans_of_VIII_ii`: 定義 VIII (双方向) と公理 (ii.)。範囲: ah・bh・ch が整合。
* (E6) `congNeg_of_VIII`: 定義 VIII (双方向)・定義 X・(1)・定義 VI。範囲: ah・a′h・āh・ā′h が整合。
* (E4) `congMul_of_VIII`: 定義 VIII (双方向)・定義 X・公理 (ii.)・(1) の証明の段 (b/h = 1 のとき
  前提 bh を h に取り替える。公理 (iii.) の末尾の文の使い方。頁でこの段を支えているのは
  「bh≡h by (iii.)」「by (ii.)」の二つの引用で、x/bh = x/h という式は印刷されていない)・定義 VI。
  範囲: ah・a′h・bh・b′h・(ab)h・(a′b′)h が整合。積の交換・結合の式は使っていない。

公理 (iii.) の印刷の 4 行は、§1 のどの導出にも使っていない。

この範囲の外 (前提の連言のどれかが整合でない場合。たとえば a/h = 0) では、定義 VIII は b/ah を
与えないので、§1 の導出は当たらない。phase6c の上では、h が整合であれば四つとも但し書きなしに
成り立つ (§2 `symm_gen`・`trans_gen`・`congMul_gen`・`congNeg_gen`、B83 の構造の言葉で
`keynesRel_equivCong4`)。ただし §2 は `ax_iii_taut` に、印刷の 4 本のどれでもない恒真式を渡して
いる (式は各定理の注釈)。印刷の 4 本だけを公理 (iii.) に置いた公理系で、この範囲の外でも四つが
出るかどうかは示していない。

頁の文がそのまま四つを述べている箇所は見当たらない。folio 141 の代入の文 (ch13-086) は、台帳の
Lean 欄の読み (式の中の 1 か所での代入。10b/th_13_r086) で取れば、印刷の第 3 行と合わせて四つを
与える (§3b `symm_of_subst`・`trans_of_subst`・`congMul_of_subst`・`congNeg_of_subst`)。この文の
「wherever they occur」が複合命題の中の現れまで含むかどうかは、ここでは決めていない。頁の式
(12)・(12.1)・公理 (ii.) が述べているのは、a が結論の全体である場合と、a が前提の連言の一方で
ある場合である。

## 内容

§0 読み方 `E` と、頁の文を写した言明 `StmtII` (公理 (ii.))・`StmtLast` ((1) の証明の段)・`Stmt1` ((1))。
§1 頁の定義・公理・式からの導出: `symm_of_VIII`・`th12_of_VIII`・`trans_of_VIII_ii`・
   `congNeg_of_VIII`・`congMul_of_VIII`。
§2 phase6c の上で、h が整合なら但し書きなしに: `cert_mp`・`refl_gen`・`symm_gen`・`trans_gen`・
   `congMul_gen`・`congAdd_gen`・`congNeg_gen`。§1 の仮定が phase6c で成り立つこと:
   `stmt1_holds`・`stmtLast_holds`・`stmtII_holds`。
§3 §1 の仮定を §2 で埋めた形: `trans_page`・`congNeg_page`・`congMul_page`。
§3b folio 141 の代入の文からの導出と、その文が phase6c で成り立つこと (`stmtSubst_holds`)。
§4 B83 の構造の言葉で: `keynesRel`・`keynesRel_equivCong4`。(16) の証明の段に当たる同値が四つと
   印刷の第 1・3 行から出ること (`step16_of_four`) と、B83 の四つの構造での成否 (`step16_in_models`)。
§5 依存の検査 (run_cmd)。

## 届いていない範囲

* §1 の範囲の外 (前提の連言が整合でない場合) の、頁の定義・公理・式だけからの導出。
* §1 の材料のそれぞれが要るかどうか (落とすと破れる構造) は示していない。phase6c の上では
  公理 (ii.)・(1)・(1) の証明の段はどれも定理なので、phase6c のモデルで破れる例は作れない。
* 定義 VIII を印刷の向きだけ (`def_VIII_i_src`) で読んだ場合に四つが §1 の形で出るかは示して
  いない (§1 は逆向きを使う)。
* 第 XIV 章より後の頁での ≡ の使い方は拾っていない。

## 実行方法
  bash tools/check_all.sh others/tp12/axiom_iii_equiv_sources.lean
-/

import phases.keynes_part_ii_phase6c
import others.tp12.axiom_iii_printed_four

namespace TP12.Sources

open KeynesI

/-! ## §0 読み方と、頁の文を写した言明 -/

/-- 関係 E の読み: `E h a b` は (a ≡ b)/h = 1 (前提 h を固定)。B83 の `PrintedRel.E` に当たる。 -/
def E (h a b : IProp) : Prop := PrI (iiff a b) h = 1

/-- 公理 (ii.) (folio 135、台帳 ch12-016・017): 「If (a≡b)/h = 1, and x is a proposition,
x/ah = x/bh. This is the Axiom of Equivalence.」 公理 (i.) の但し書き (h・ah・bh が矛盾する連言で
ない) を付けて書く。phase6c はこの文を公理に置いていないので、§1 では定理の仮定として受け取り、
§2 で phase6c の公理から出ることを示す (`stmtII_holds`)。 -/
def StmtII : Prop :=
  ∀ a b h x : IProp, Cons h → Cons (iand a h) → Cons (iand b h) →
    PrI (iiff a b) h = 1 → PrI x (iand a h) = PrI x (iand b h)

/-- (1) の証明の段 (folio 139、台帳 ch13-004〜006): 「Put b/h = 1, then a/bh + ā/bh = 1 …
since b/h = 1, bh≡h by (iii.). Thus a/h + ā/h = 1 by (ii.).」 この段は、b/h = 1 のとき前提 bh の
確率関係を前提 h の確率関係に取り替えている。ここではその取り替えを、公理 (iii.) の末尾の文
「If a/h = 1, ah≡h.」(folio 135、台帳 ch12-022・023) の使い方として、x/ah = x/h の形に書く。
§1 では仮定として受け取り、§2 で phase6c の公理から出ることを示す (`stmtLast_holds`)。 -/
def StmtLast : Prop :=
  ∀ a h x : IProp, Cons h → PrI a h = 1 → PrI x (iand a h) = PrI x h

/-- (1) (folio 139、台帳 ch13-001): 「a/h + ā/h = 1.」 公理 (i.) の但し書き (h が矛盾する連言でない)
を付けて書く。phase6c では定理 `KeynesI.th_13_1_i` (`stmt1_holds`)。 -/
def Stmt1 : Prop := ∀ a h : IProp, Cons h → PrI a h + PrI (inot a) h = 1

/-! ## §1 頁の定義・公理・式からの導出 (前提の連言が整合な範囲)

この節の定理は、phase6c の公理のうち定義 VIII (双方向の形 `def_VIII_i`)・定義 X (`def_X_left_i`・
`def_X_right_i`)・定義 VI の印刷の向き (`cons_of_pos_src`) だけを使い、公理 (ii.)・(1)・(1) の証明の
段は仮定として受け取る。`ax_iii_taut` (恒真式すべて) は使わない (§5 の検査)。 -/

/-- **(E2) 対称** は定義 VIII から出る (ah・bh が整合な範囲)。
定義 VIII (folio 134): 「If b/ah = 1 and a/bh = 1, (a≡b)/h = 1.」 印刷は → の向きだけで、逆向きは
(12) の証明 (folio 141: 「b/ah = 1, a/bh = 1 by VIII.」) が使っている。双方向に読めば、条件
「b/ah = 1 かつ a/bh = 1」は a と b を入れ替えても同じである。 -/
theorem symm_of_VIII (a b h : IProp) (hca : Cons (iand a h)) (hcb : Cons (iand b h))
    (hE : E h a b) : E h b a :=
  (def_VIII_i b a h hcb hca).mpr ((def_VIII_i a b h hca hcb).mp hE).symm

/-- (12) (folio 141) の印刷の証明そのまま: 定義 X の二つの形と定義 VIII の逆向き。
ah・bh が整合な範囲では、公理 (iii.) を使わない。 -/
theorem th12_of_VIII (a b h : IProp) (hca : Cons (iand a h)) (hcb : Cons (iand b h))
    (hE : E h a b) : PrI a h = PrI b h := by
  obtain ⟨hba, hab⟩ := (def_VIII_i a b h hca hcb).mp hE
  have hl := def_X_left_i a b h
  have hr := def_X_right_i a b h
  rw [hab, one_mul] at hl
  rw [hba, one_mul] at hr
  linarith

/-- **(E3) 推移** は定義 VIII と公理 (ii.) から出る (ah・bh・ch が整合な範囲)。
(a≡b)/h = 1 と公理 (ii.) で c/ah = c/bh = 1、(b≡c)/h = 1 と公理 (ii.) で a/ch = a/bh = 1。
定義 VIII で (a≡c)/h = 1。 -/
theorem trans_of_VIII_ii (hii : StmtII) (a b c h : IProp) (hc : Cons h)
    (hca : Cons (iand a h)) (hcb : Cons (iand b h)) (hcc : Cons (iand c h))
    (hab : E h a b) (hbc : E h b c) : E h a c := by
  obtain ⟨_, h2⟩ := (def_VIII_i a b h hca hcb).mp hab
  obtain ⟨h3, _⟩ := (def_VIII_i b c h hcb hcc).mp hbc
  refine (def_VIII_i a c h hca hcc).mpr ⟨?_, ?_⟩
  · rw [hii a b h c hc hca hcb hab]
    exact h3
  · rw [← hii b c h a hc hcb hcc hbc]
    exact h2

/-- (E6) の半分: a/a′h = 1 から ā′/āh = 1。(1) で ā/a′h = 0、定義 X の二つの形で
a′/āh · ā/h = ā/a′h · a′/h = 0、定義 VI の印刷の向きで ā/h ≠ 0、よって a′/āh = 0、(1) で ā′/āh = 1。 -/
theorem negHalf (h1 : Stmt1) (a a' h : IProp) (hca' : Cons (iand a' h))
    (hna : Cons (iand (inot a) h)) (p2 : PrI a (iand a' h) = 1) :
    PrI (inot a') (iand (inot a) h) = 1 := by
  have z : PrI (inot a) (iand a' h) = 0 := by
    have := h1 a (iand a' h) hca'
    linarith
  have xl := def_X_left_i (inot a) a' h
  have xr := def_X_right_i (inot a) a' h
  have nz : PrI (inot a) h ≠ 0 := cons_of_pos_src (inot a) h hna
  have z' : PrI a' (iand (inot a) h) = 0 := by
    rw [z, zero_mul] at xl
    rw [xl] at xr
    rcases mul_eq_zero.mp xr.symm with h0 | h0
    · exact h0
    · exact absurd h0 nz
  have := h1 a' (iand (inot a) h) hna
  linarith

/-- **(E6) 否定との両立** は定義 VIII・定義 X・(1)・定義 VI から出る
(ah・a′h・āh・ā′h が整合な範囲)。 -/
theorem congNeg_of_VIII (h1 : Stmt1) (a a' h : IProp)
    (hca : Cons (iand a h)) (hca' : Cons (iand a' h))
    (hna : Cons (iand (inot a) h)) (hna' : Cons (iand (inot a') h))
    (hE : E h a a') : E h (inot a) (inot a') := by
  obtain ⟨p1, p2⟩ := (def_VIII_i a a' h hca hca').mp hE
  exact (def_VIII_i (inot a) (inot a') h hna hna').mpr
    ⟨negHalf h1 a a' h hca' hna p2, negHalf h1 a' a h hca hna' p1⟩

/-- (E4) の半分: a′b′/(ab)h = 1。 -/
theorem mulHalf (hlast : StmtLast) (a a' b b' h : IProp)
    (hca : Cons (iand a h)) (hcb : Cons (iand b h)) (hk : Cons (iand (iand a b) h))
    (ea : PrI a h = PrI a' h) (eb : PrI b h = PrI b' h)
    (sa : ∀ x, PrI x (iand a' h) = PrI x (iand a h))
    (sb : ∀ x, PrI x (iand b' h) = PrI x (iand b h))
    (ca : PrI a (iand a h) = 1) (cb : PrI b (iand b h) = 1) :
    PrI (iand a' b') (iand (iand a b) h) = 1 := by
  have nz : PrI (iand a b) h ≠ 0 := cons_of_pos_src (iand a b) h hk
  -- b′/(ab)h = 1
  have A : PrI b' (iand (iand a b) h) = 1 := by
    have x1 := def_X_left_i b' (iand a b) h
    have x2 := def_X_right_i b' (iand a b) h
    have x3 := def_X_left_i a b (iand b h)
    have x4 := hlast b (iand b h) a hcb cb
    have x5 := def_X_left_i a b h
    have hM : PrI (iand a b) (iand b' h) = PrI a (iand b h) := by
      rw [sb, x3, x4, cb, mul_one]
    have e : PrI (iand b' (iand a b)) h = PrI (iand a b) h := by
      rw [x2, hM, ← eb, ← x5]
    rw [e] at x1
    exact mul_right_cancel₀ nz (by rw [one_mul]; exact x1.symm)
  -- a′/(ab)h = 1
  have B : PrI a' (iand (iand a b) h) = 1 := by
    have y1 := def_X_left_i a' (iand a b) h
    have y2 := def_X_right_i a' (iand a b) h
    have y3 := def_X_right_i a b (iand a h)
    have y4 := hlast a (iand a h) b hca ca
    have y5 := def_X_right_i a b h
    have hM : PrI (iand a b) (iand a' h) = PrI b (iand a h) := by
      rw [sa, y3, y4, ca, mul_one]
    have e : PrI (iand a' (iand a b)) h = PrI (iand a b) h := by
      rw [y2, hM, ← ea, ← y5]
    rw [e] at y1
    exact mul_right_cancel₀ nz (by rw [one_mul]; exact y1.symm)
  have z := def_X_left_i a' b' (iand (iand a b) h)
  have w := hlast b' (iand (iand a b) h) a' hk A
  rw [z, w, A, B, mul_one]

/-- **(E4) 積との両立** は定義 VIII・定義 X・公理 (ii.)・(1) の証明の段・定義 VI から出る
(ah・a′h・bh・b′h・(ab)h・(a′b′)h が整合な範囲)。積の交換・結合の式は使わない
(定義 X の二つの形 ab/h = a/bh . b/h = b/ah . a/h が、その代わりをしている)。 -/
theorem congMul_of_VIII (hii : StmtII) (hlast : StmtLast) (a a' b b' h : IProp) (hc : Cons h)
    (hca : Cons (iand a h)) (hca' : Cons (iand a' h))
    (hcb : Cons (iand b h)) (hcb' : Cons (iand b' h))
    (hk : Cons (iand (iand a b) h)) (hk' : Cons (iand (iand a' b') h))
    (hEa : E h a a') (hEb : E h b b') : E h (iand a b) (iand a' b') := by
  obtain ⟨p1, p2⟩ := (def_VIII_i a a' h hca hca').mp hEa
  obtain ⟨q1, q2⟩ := (def_VIII_i b b' h hcb hcb').mp hEb
  have ea := th12_of_VIII a a' h hca hca' hEa
  have eb := th12_of_VIII b b' h hcb hcb' hEb
  have sa : ∀ x, PrI x (iand a h) = PrI x (iand a' h) := fun x => hii a a' h x hc hca hca' hEa
  have sb : ∀ x, PrI x (iand b h) = PrI x (iand b' h) := fun x => hii b b' h x hc hcb hcb' hEb
  have ca : PrI a (iand a h) = 1 := by rw [sa]; exact p2
  have cb : PrI b (iand b h) = 1 := by rw [sb]; exact q2
  have ca' : PrI a' (iand a' h) = 1 := by rw [← sa]; exact p1
  have cb' : PrI b' (iand b' h) = 1 := by rw [← sb]; exact q1
  exact (def_VIII_i (iand a b) (iand a' b') h hk hk').mpr
    ⟨mulHalf hlast a a' b b' h hca hcb hk ea eb (fun x => (sa x).symm) (fun x => (sb x).symm) ca cb,
     mulHalf hlast a' a b' b h hca' hcb' hk' ea.symm eb.symm sa sb ca' cb'⟩

/-! ## §2 phase6c の公理系の上で (h が整合なら、但し書きなしに)

この節は `ax_iii_taut` (恒真式すべて) を使う。使う恒真式は、印刷の 4 本のどれでもない
(各定理の注釈に式を書く)。定義 VIII は使わない (§5 の検査)。 -/

/-- 群の中の推論: x/h = 1 かつ (x̄ + y)/h = 1 ならば y/h = 1。
使う恒真式は (x ȳ)(x̄ + y) の否定 (1 本) と、(1) の証明に入る ⊤。 -/
theorem cert_mp (x y h : IProp) (hc : Cons h) (hx : PrI x h = 1)
    (hxy : PrI (ior (inot x) y) h = 1) : PrI y h = 1 := by
  have z2 : PrI (iand (iand x (inot y)) (ior (inot x) y)) h = 0 :=
    taut_neg_zero
      (Form.conj (Form.conj (Form.var 0) (Form.neg (Form.var 1)))
        (Form.disj (Form.neg (Form.var 0)) (Form.var 1)))
      (fun n => match n with | 0 => x | _ => y) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])
  have z1 := conj_neg_cert_zero (iand x (inot y)) (ior (inot x) y) h hc hxy
  have s := def_IX_i (iand x (inot y)) (ior (inot x) y) h
  have e1 := def_IX_i x y h
  have e2 := def_X_right_i x y h
  have e3 := def_X_left_i y x h
  have e4 := def_IX_i y x h
  have e5 := conj_neg_cert_zero y x h hc hx
  linarith

/-- 恒真な含意 f̄ + g の前件が確実なら、後件も確実。 -/
theorem cert_of_taut_imp (f g : Form) (env : ℕ → IProp) (h : IProp) (hc : Cons h)
    (ht : Taut (Form.disj (Form.neg f) g)) (hf : PrI (interp env f) h = 1) :
    PrI (interp env g) h = 1 :=
  cert_mp _ _ h hc hf (ax_iii_taut (Form.disj (Form.neg f) g) env h hc ht)

/-- 前件が二つの形。 -/
theorem cert_of_taut_imp2 (f₁ f₂ g : Form) (env : ℕ → IProp) (h : IProp) (hc : Cons h)
    (ht : Taut (Form.disj (Form.neg f₁) (Form.disj (Form.neg f₂) g)))
    (h1 : PrI (interp env f₁) h = 1) (h2 : PrI (interp env f₂) h = 1) :
    PrI (interp env g) h = 1 :=
  cert_mp _ _ h hc h2 (cert_of_taut_imp f₁ (Form.disj (Form.neg f₂) g) env h hc ht h1)

/-- (E1) 反射。恒真式 p ≡ p。 -/
theorem refl_gen (a h : IProp) (hc : Cons h) : E h a a :=
  ax_iii_taut (Form.iffF (Form.var 0) (Form.var 0)) (fun _ => a) h hc
    (by intro v; simp [evalB])

/-- **(E2) 対称** (h が整合)。恒真式 (p ≡ q の否定) + (q ≡ p)。 -/
theorem symm_gen (a b h : IProp) (hc : Cons h) (hE : E h a b) : E h b a :=
  cert_of_taut_imp (Form.iffF (Form.var 0) (Form.var 1)) (Form.iffF (Form.var 1) (Form.var 0))
    (fun n => match n with | 0 => a | _ => b) h hc
    (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1]) hE

/-- **(E3) 推移** (h が整合)。恒真式 (p ≡ q の否定) + ((q ≡ r の否定) + (p ≡ r))。 -/
theorem trans_gen (a b c h : IProp) (hc : Cons h) (hab : E h a b) (hbc : E h b c) : E h a c :=
  cert_of_taut_imp2 (Form.iffF (Form.var 0) (Form.var 1)) (Form.iffF (Form.var 1) (Form.var 2))
    (Form.iffF (Form.var 0) (Form.var 2))
    (fun n => match n with | 0 => a | 1 => b | _ => c) h hc
    (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
          simp [evalB, h0, h1, h2]) hab hbc

/-- **(E4) 積との両立** (h が整合)。恒真式 (p ≡ p′ の否定) + ((q ≡ q′ の否定) + (pq ≡ p′q′))。 -/
theorem congMul_gen (a a' b b' h : IProp) (hc : Cons h) (hEa : E h a a') (hEb : E h b b') :
    E h (iand a b) (iand a' b') :=
  cert_of_taut_imp2 (Form.iffF (Form.var 0) (Form.var 1)) (Form.iffF (Form.var 2) (Form.var 3))
    (Form.iffF (Form.conj (Form.var 0) (Form.var 2)) (Form.conj (Form.var 1) (Form.var 3)))
    (fun n => match n with | 0 => a | 1 => a' | 2 => b | _ => b') h hc
    (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
          simp [evalB, h0, h1, h2, h3]) hEa hEb

/-- (E5) 和との両立 (h が整合)。恒真式 (p ≡ p′ の否定) + ((q ≡ q′ の否定) + (p + q ≡ p′ + q′))。 -/
theorem congAdd_gen (a a' b b' h : IProp) (hc : Cons h) (hEa : E h a a') (hEb : E h b b') :
    E h (ior a b) (ior a' b') :=
  cert_of_taut_imp2 (Form.iffF (Form.var 0) (Form.var 1)) (Form.iffF (Form.var 2) (Form.var 3))
    (Form.iffF (Form.disj (Form.var 0) (Form.var 2)) (Form.disj (Form.var 1) (Form.var 3)))
    (fun n => match n with | 0 => a | 1 => a' | 2 => b | _ => b') h hc
    (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
          simp [evalB, h0, h1, h2, h3]) hEa hEb

/-- **(E6) 否定との両立** (h が整合)。恒真式 (p ≡ p′ の否定) + (p̄ ≡ p′ の否定)。 -/
theorem congNeg_gen (a a' h : IProp) (hc : Cons h) (hE : E h a a') : E h (inot a) (inot a') :=
  cert_of_taut_imp (Form.iffF (Form.var 0) (Form.var 1))
    (Form.iffF (Form.neg (Form.var 0)) (Form.neg (Form.var 1)))
    (fun n => match n with | 0 => a | _ => a') h hc
    (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1]) hE

/-- (1) (folio 139) は phase6c の定理。 -/
theorem stmt1_holds : Stmt1 := fun a h hc => th_13_1_i a h hc

/-- (1) の証明の段 (folio 139) は phase6c の公理から出る: 定義 X・定義 IX と (1)。 -/
theorem stmtLast_holds : StmtLast := by
  intro a h x hc ha
  have e1 := def_X_left_i x a h
  have e2 := def_IX_i x a h
  have e3 := conj_neg_cert_zero x a h hc ha
  rw [ha, mul_one] at e1
  linarith

/-- 公理 (ii.) (folio 135) は phase6c の公理から出る (h・ah が整合な範囲。phase10i の
`th_12_r017` と同じ文。ここでは phase6c だけの上で証明し直す)。 -/
theorem stmtII_holds : StmtII := by
  intro a b h x hc hca _ hE
  have hE' : PrI (iiff (iand x a) (iand x b)) h = 1 :=
    congMul_gen x x a b h hc (refl_gen x h hc) hE
  have e := th_12_i_short (iand x a) (iand x b) h hc hE'
  have eab := th_12_i_short a b h hc hE
  have xa := def_X_left_i x a h
  have xb := def_X_left_i x b h
  have nz : PrI a h ≠ 0 := cons_of_pos_src a h hca
  rw [xa, xb, ← eab] at e
  exact mul_right_cancel₀ nz e

/-! ## §3 §1 の仮定を §2 で埋めた形

`trans_page`・`congMul_page` の仮定を埋める `stmtII_holds` の証明は §2 の `congMul_gen`・`refl_gen`
(`ax_iii_taut` に印刷の 4 本でない恒真式を渡す) を使うので、この二つは §2 と独立の裏づけではない。 -/

/-- (E3) 推移、§1 の導出で (仮定の公理 (ii.) を `stmtII_holds` で埋める)。 -/
theorem trans_page (a b c h : IProp) (hc : Cons h)
    (hca : Cons (iand a h)) (hcb : Cons (iand b h)) (hcc : Cons (iand c h))
    (hab : E h a b) (hbc : E h b c) : E h a c :=
  trans_of_VIII_ii stmtII_holds a b c h hc hca hcb hcc hab hbc

/-- (E6) 否定との両立、§1 の導出で。 -/
theorem congNeg_page (a a' h : IProp)
    (hca : Cons (iand a h)) (hca' : Cons (iand a' h))
    (hna : Cons (iand (inot a) h)) (hna' : Cons (iand (inot a') h))
    (hE : E h a a') : E h (inot a) (inot a') :=
  congNeg_of_VIII stmt1_holds a a' h hca hca' hna hna' hE

/-- (E4) 積との両立、§1 の導出で。 -/
theorem congMul_page (a a' b b' h : IProp) (hc : Cons h)
    (hca : Cons (iand a h)) (hca' : Cons (iand a' h))
    (hcb : Cons (iand b h)) (hcb' : Cons (iand b' h))
    (hk : Cons (iand (iand a b) h)) (hk' : Cons (iand (iand a' b') h))
    (hEa : E h a a') (hEb : E h b b') : E h (iand a b) (iand a' b') :=
  congMul_of_VIII stmtII_holds stmtLast_holds a a' b b' h hc hca hca' hcb hcb' hk hk' hEa hEb

/-! ## §3b folio 141 の代入の文からの導出

folio 141、(12.1) のあと (台帳 ch13-086): 「This is the principle of equivalence. In virtue of it and
of axiom (ii.), if (a≡b)/h = 1, we can substitute a for b and vice versa, wherever they occur in a
probability whose premisses include h.」 台帳 ch13-086 の Lean 欄 (10b/th_13_r086) は、この文の
「wherever they occur」を命題論理の文脈 f (式の中の 1 か所) での代入として書いている。同じ読みを
仮定 `StmtSubst` に置けば、四つはこの文と印刷の第 3 行から出る。 -/

/-- 代入の位置 (変数 0) に x を、ほかの変数に ctx を入れる割り当て (phase10b の `envAt` と同じ形)。 -/
def envAt (x : IProp) (ctx : ℕ → IProp) : ℕ → IProp
  | 0 => x
  | n + 1 => ctx n

/-- folio 141 の代入の文を、結論の側の式の中の 1 か所での代入として書いたもの
(台帳 ch13-086 の読み。10b/th_13_r086 の結論の側と同じ文)。 -/
def StmtSubst : Prop :=
  ∀ (a b h : IProp) (ctx : ℕ → IProp) (f : Form), Cons h → PrI (iiff a b) h = 1 →
    PrI (interp (envAt a ctx) f) h = PrI (interp (envAt b ctx) f) h

/-- 公理 (iii.) の印刷の第 3 行 (folio 135、台帳 ch12-020): (ā の否定 ≡ a)/h = 1。 -/
def StmtLine3 : Prop := ∀ a h : IProp, Cons h → PrI (iiff (inot (inot a)) a) h = 1

/-- (E1) 反射: 第 3 行 (ā の否定 ≡ a)/h = 1 の左辺に、代入の文で a を入れる。 -/
theorem refl_of_subst (hs : StmtSubst) (hl3 : StmtLine3) (a h : IProp) (hc : Cons h) : E h a a := by
  have e : PrI (iiff (inot (inot a)) a) h = PrI (iiff a a) h :=
    hs (inot (inot a)) a h (fun _ => a) (Form.iffF (Form.var 0) (Form.var 1)) hc (hl3 a h hc)
  unfold E
  rw [← e]
  exact hl3 a h hc

/-- **(E2) 対称**: (a ≡ a)/h = 1 の左辺の a に、代入の文で b を入れる。 -/
theorem symm_of_subst (hs : StmtSubst) (hl3 : StmtLine3) (a b h : IProp) (hc : Cons h)
    (hE : E h a b) : E h b a := by
  have e : PrI (iiff a a) h = PrI (iiff b a) h :=
    hs a b h (fun _ => a) (Form.iffF (Form.var 0) (Form.var 1)) hc hE
  unfold E
  rw [← e]
  exact refl_of_subst hs hl3 a h hc

/-- **(E3) 推移**: (b ≡ c)/h = 1 の左辺の b に、代入の文で a を入れる。 -/
theorem trans_of_subst (hs : StmtSubst) (a b c h : IProp) (hc : Cons h)
    (hab : E h a b) (hbc : E h b c) : E h a c := by
  have e : PrI (iiff a c) h = PrI (iiff b c) h :=
    hs a b h (fun _ => c) (Form.iffF (Form.var 0) (Form.var 1)) hc hab
  unfold E
  rw [e]
  exact hbc

/-- **(E4) 積との両立**: (ab ≡ ab)/h = 1 の右辺の a、b に、代入の文で a′、b′ を入れる。 -/
theorem congMul_of_subst (hs : StmtSubst) (hl3 : StmtLine3) (a a' b b' h : IProp) (hc : Cons h)
    (hEa : E h a a') (hEb : E h b b') : E h (iand a b) (iand a' b') := by
  have e1 : PrI (iiff (iand a b) (iand a b)) h = PrI (iiff (iand a b) (iand a' b)) h :=
    hs a a' h (fun n => match n with | 0 => iand a b | _ => b)
      (Form.iffF (Form.var 1) (Form.conj (Form.var 0) (Form.var 2))) hc hEa
  have e2 : PrI (iiff (iand a b) (iand a' b)) h = PrI (iiff (iand a b) (iand a' b')) h :=
    hs b b' h (fun n => match n with | 0 => iand a b | _ => a')
      (Form.iffF (Form.var 1) (Form.conj (Form.var 2) (Form.var 0))) hc hEb
  unfold E
  rw [← e2, ← e1]
  exact refl_of_subst hs hl3 (iand a b) h hc

/-- **(E6) 否定との両立**: (ā ≡ ā)/h = 1 の右辺の a に、代入の文で a′ を入れる。 -/
theorem congNeg_of_subst (hs : StmtSubst) (hl3 : StmtLine3) (a a' h : IProp) (hc : Cons h)
    (hE : E h a a') : E h (inot a) (inot a') := by
  have e : PrI (iiff (inot a) (inot a)) h = PrI (iiff (inot a) (inot a')) h :=
    hs a a' h (fun _ => inot a) (Form.iffF (Form.var 1) (Form.neg (Form.var 0))) hc hE
  unfold E
  rw [← e]
  exact refl_of_subst hs hl3 (inot a) h hc

/-- 同値どうしの同値との両立 (h が整合)。恒真式
(p ≡ p′ の否定) + ((q ≡ q′ の否定) + ((p ≡ q) ≡ (p′ ≡ q′)))。`stmtSubst_holds` の中で使う。 -/
theorem congIff_gen (a a' b b' h : IProp) (hc : Cons h) (hEa : E h a a') (hEb : E h b b') :
    E h (iiff a b) (iiff a' b') :=
  cert_of_taut_imp2 (Form.iffF (Form.var 0) (Form.var 1)) (Form.iffF (Form.var 2) (Form.var 3))
    (Form.iffF (Form.iffF (Form.var 0) (Form.var 2)) (Form.iffF (Form.var 1) (Form.var 3)))
    (fun n => match n with | 0 => a | 1 => a' | 2 => b | _ => b') h hc
    (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
          simp [evalB, h0, h1, h2, h3]) hEa hEb

/-- 文脈の中の同値: (a ≡ b)/h = 1 ならば (f[a] ≡ f[b])/h = 1 (h が整合)。式 f についての帰納法。 -/
theorem cert_ctx (a b h : IProp) (ctx : ℕ → IProp) (hc : Cons h) (hE : E h a b) (f : Form) :
    E h (interp (envAt a ctx) f) (interp (envAt b ctx) f) := by
  induction f with
  | var n =>
    cases n with
    | zero => exact hE
    | succ k => exact refl_gen (ctx k) h hc
  | tru => exact refl_gen itrue h hc
  | fls => exact refl_gen (inot itrue) h hc
  | conj f g ihf ihg => exact congMul_gen _ _ _ _ h hc ihf ihg
  | disj f g ihf ihg => exact congAdd_gen _ _ _ _ h hc ihf ihg
  | neg f ih => exact congNeg_gen _ _ h hc ih
  | iffF f g ihf ihg => exact congIff_gen _ _ _ _ h hc ihf ihg

/-- folio 141 の代入の文 (文脈 f での形) は phase6c の公理から出る (phase10b の `subst_ctx` と同じ文。
ここでは phase6c だけの上で証明し直す)。 -/
theorem stmtSubst_holds : StmtSubst :=
  fun a b h ctx f hc hE => th_12_i_short _ _ h hc (cert_ctx a b h ctx hc hE f)

/-- 印刷の第 3 行は `ax_iii_taut` に印刷の式を入れて得る。 -/
theorem stmtLine3_holds : StmtLine3 :=
  fun a h hc =>
    ax_iii_taut (Form.iffF (Form.neg (Form.neg (Form.var 0))) (Form.var 0)) (fun _ => a) h hc
      (by intro v; cases h0 : v 0 <;> simp [evalB, h0])

/-! ## §4 B83 の構造の言葉で -/

/-- phase6c の命題の型 `IProp` の上の、B83 の関係の構造。積 := `iand`、和 := `ior`、否定 := `inot`、
E a b := (a ≡ b)/h = 1 (h は整合な前提をひとつ固定)。印刷の 4 本は `ax_iii_taut` に印刷の式を
入れて得る (台帳 ch12-018〜021 の Lean 欄と同じ)。 -/
noncomputable def keynesRel (h : IProp) (hc : Cons h) : PrintedRel IProp where
  mul := iand
  add := ior
  neg := inot
  E := fun a b => PrI (iiff a b) h = 1
  line1 := fun a b =>
    ax_iii_taut
      (Form.iffF (Form.neg (Form.disj (Form.var 0) (Form.var 1)))
        (Form.conj (Form.neg (Form.var 0)) (Form.neg (Form.var 1))))
      (fun n => match n with | 0 => a | _ => b) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])
  line2 := fun a =>
    ax_iii_taut (Form.iffF (Form.conj (Form.var 0) (Form.var 0)) (Form.var 0)) (fun _ => a) h hc
      (by intro v; cases h0 : v 0 <;> simp [evalB, h0])
  line3 := fun a =>
    ax_iii_taut (Form.iffF (Form.neg (Form.neg (Form.var 0))) (Form.var 0)) (fun _ => a) h hc
      (by intro v; cases h0 : v 0 <;> simp [evalB, h0])
  line4 := fun a b =>
    ax_iii_taut
      (Form.iffF
        (Form.disj (Form.conj (Form.var 0) (Form.var 1)) (Form.conj (Form.neg (Form.var 0)) (Form.var 1)))
        (Form.var 1))
      (fun n => match n with | 0 => a | _ => b) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])

/-- **phase6c の公理系の上では、関係 E a b := (a ≡ b)/h = 1 (h は整合) は B83 の四つの組
(E2)(E3)(E4)(E6) を満たす。** -/
theorem keynesRel_equivCong4 (h : IProp) (hc : Cons h) : EquivCong4 (keynesRel h hc) where
  symm := fun {a b} hE => symm_gen a b h hc hE
  trans := fun {a b c} h₁ h₂ => trans_gen a b c h hc h₁ h₂
  cong_mul := fun {a a' b b'} h₁ h₂ => congMul_gen a a' b b' h hc h₁ h₂
  cong_neg := fun {a a'} hE => congNeg_gen a a' h hc hE

/-- 六つの組 (E1)〜(E6) も満たす。 -/
theorem keynesRel_equivCong (h : IProp) (hc : Cons h) : EquivCong (keynesRel h hc) :=
  (keynesRel_equivCong4 h hc).toEquivCong

/-- **(16) の証明の段 (folio 142、台帳 ch13-117・118)**: 「∴ (h̄₁h₂ の否定)/h = 1 by (1.3),
∴ (h₁ + h̄₂)/h = 1 by (12) and (iii.).」 (12) に渡す同値 (āb の否定) ≡ a + b̄ は、印刷の第 1 行・
第 3 行と四つの組 (E2)(E3)(E4)(E6) から出る。B83 の関係の構造の言葉で述べる。 -/
theorem step16_of_four {α : Type} (R : PrintedRel α) (h4 : EquivCong4 R) (a b : α) :
    R.E (R.neg (R.mul (R.neg a) b)) (R.add a (R.neg b)) := by
  -- 第 1 行 (b := b̄): (a + b̄ の否定) ≡ ā・(b̄ の否定)
  have s1 := R.line1 a (R.neg b)
  -- (E4) と第 3 行: ā・(b̄ の否定) ≡ āb
  have s2 : R.E (R.mul (R.neg a) (R.neg (R.neg b))) (R.mul (R.neg a) b) :=
    h4.cong_mul (h4.refl (R.neg a)) (R.line3 b)
  -- (E3) のあと (E6): (a + b̄ の否定の否定) ≡ (āb の否定)
  have s3 := h4.cong_neg (h4.trans s1 s2)
  -- 第 3 行と (E2)(E3)
  exact h4.trans (h4.symm s3) (R.line3 _)

/-- 同じ段を、4 つを一つずつ落とした B83 の構造 (台 2〜3 点) で確かめた結果: (āb の否定) ≡ a + b̄ は
`relNoSymm` ((E2) を落とす)・`relNoCongMul` ((E4) を落とす)・`relNoTrans` ((E3) を落とす) では
すべての a、b で成り立ち、`relNoCongNeg` ((E6) を落とす) では成り立たない a、b がある。
この 4 つの構造で分かるのは、(E6) を落とすとこの段が破れる構造があることまでである
((E2)(E3)(E4) を落としてこの段が破れる構造があるかは調べていない)。 -/
theorem step16_in_models :
    (∀ a b, relNoSymm.E (relNoSymm.neg (relNoSymm.mul (relNoSymm.neg a) b))
        (relNoSymm.add a (relNoSymm.neg b))) ∧
    (∀ a b, relNoCongMul.E (relNoCongMul.neg (relNoCongMul.mul (relNoCongMul.neg a) b))
        (relNoCongMul.add a (relNoCongMul.neg b))) ∧
    (¬ ∀ a b, relNoCongNeg.E (relNoCongNeg.neg (relNoCongNeg.mul (relNoCongNeg.neg a) b))
        (relNoCongNeg.add a (relNoCongNeg.neg b))) ∧
    (∀ a b, relNoTrans.E (relNoTrans.neg (relNoTrans.mul (relNoTrans.neg a) b))
        (relNoTrans.add a (relNoTrans.neg b))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end TP12.Sources

/-! ## §5 依存の検査 (外れればコンパイルが落ちる) -/

open Lean Elab Command in
run_cmd liftCoreM do
  -- §1 と §3b の導出 (頁の文を仮定に受け取る形) は `ax_iii_taut` に依存しない
  for n in [``TP12.Sources.symm_of_VIII, ``TP12.Sources.th12_of_VIII,
      ``TP12.Sources.trans_of_VIII_ii, ``TP12.Sources.negHalf, ``TP12.Sources.congNeg_of_VIII,
      ``TP12.Sources.mulHalf, ``TP12.Sources.congMul_of_VIII,
      ``TP12.Sources.refl_of_subst, ``TP12.Sources.symm_of_subst, ``TP12.Sources.trans_of_subst,
      ``TP12.Sources.congMul_of_subst, ``TP12.Sources.congNeg_of_subst] do
    if (← collectAxioms n).contains ``KeynesI.ax_iii_taut then
      throwError "{n} が ax_iii_taut に依存している"
  -- §3b の導出は、定義 VIII・定義 IX・定義 X・Cons の公理にも依存しない
  for n in [``TP12.Sources.refl_of_subst, ``TP12.Sources.symm_of_subst,
      ``TP12.Sources.trans_of_subst, ``TP12.Sources.congMul_of_subst,
      ``TP12.Sources.congNeg_of_subst] do
    for ax in [``KeynesI.def_VIII_i, ``KeynesI.def_VIII_i_src, ``KeynesI.def_IX_i,
        ``KeynesI.def_X_left_i, ``KeynesI.def_X_right_i, ``KeynesI.cons_of_pos,
        ``KeynesI.cons_of_pos_src, ``KeynesI.cons_iff_taut, ``KeynesI.cons_true] do
      if (← collectAxioms n).contains ax then
        throwError "{n} が {ax} に依存している"
  -- §2 の導出 (h が整合なら但し書きなし) は定義 VIII (どちらの形も) に依存しない
  for n in [``TP12.Sources.cert_mp, ``TP12.Sources.refl_gen, ``TP12.Sources.symm_gen,
      ``TP12.Sources.trans_gen, ``TP12.Sources.congMul_gen, ``TP12.Sources.congAdd_gen,
      ``TP12.Sources.congNeg_gen, ``TP12.Sources.congIff_gen, ``TP12.Sources.cert_ctx,
      ``TP12.Sources.stmt1_holds, ``TP12.Sources.stmtLast_holds, ``TP12.Sources.stmtII_holds,
      ``TP12.Sources.stmtSubst_holds, ``TP12.Sources.keynesRel_equivCong4] do
    for ax in [``KeynesI.def_VIII_i, ``KeynesI.def_VIII_i_src] do
      if (← collectAxioms n).contains ax then
        throwError "{n} が {ax} に依存している"
  -- どの定理も、印刷の向きだけの定義 VIII (`def_VIII_i_src`) と範囲の公理には依存しない
  for n in [``TP12.Sources.symm_of_VIII, ``TP12.Sources.trans_of_VIII_ii,
      ``TP12.Sources.congNeg_of_VIII, ``TP12.Sources.congMul_of_VIII,
      ``TP12.Sources.trans_page, ``TP12.Sources.congNeg_page, ``TP12.Sources.congMul_page,
      ``TP12.Sources.keynesRel_equivCong4] do
    for ax in [``KeynesI.def_VIII_i_src, ``KeynesI.ax_range_lo_i, ``KeynesI.ax_range_hi_i,
        ``KeynesI.def_XI_i] do
      if (← collectAxioms n).contains ax then
        throwError "{n} が {ax} に依存している"

/-! # 監査クエリ (判定数には数えない) -/

#print axioms TP12.Sources.symm_of_VIII
#print axioms TP12.Sources.th12_of_VIII
#print axioms TP12.Sources.trans_of_VIII_ii
#print axioms TP12.Sources.negHalf
#print axioms TP12.Sources.congNeg_of_VIII
#print axioms TP12.Sources.mulHalf
#print axioms TP12.Sources.congMul_of_VIII
#print axioms TP12.Sources.cert_mp
#print axioms TP12.Sources.cert_of_taut_imp
#print axioms TP12.Sources.cert_of_taut_imp2
#print axioms TP12.Sources.refl_gen
#print axioms TP12.Sources.symm_gen
#print axioms TP12.Sources.trans_gen
#print axioms TP12.Sources.congMul_gen
#print axioms TP12.Sources.congAdd_gen
#print axioms TP12.Sources.congNeg_gen
#print axioms TP12.Sources.stmt1_holds
#print axioms TP12.Sources.stmtLast_holds
#print axioms TP12.Sources.stmtII_holds
#print axioms TP12.Sources.trans_page
#print axioms TP12.Sources.congNeg_page
#print axioms TP12.Sources.congMul_page
#print axioms TP12.Sources.refl_of_subst
#print axioms TP12.Sources.symm_of_subst
#print axioms TP12.Sources.trans_of_subst
#print axioms TP12.Sources.congMul_of_subst
#print axioms TP12.Sources.congNeg_of_subst
#print axioms TP12.Sources.congIff_gen
#print axioms TP12.Sources.cert_ctx
#print axioms TP12.Sources.stmtSubst_holds
#print axioms TP12.Sources.stmtLine3_holds
#print axioms TP12.Sources.keynesRel
#print axioms TP12.Sources.keynesRel_equivCong4
#print axioms TP12.Sources.keynesRel_equivCong
#print axioms TP12.Sources.step16_of_four
#print axioms TP12.Sources.step16_in_models
