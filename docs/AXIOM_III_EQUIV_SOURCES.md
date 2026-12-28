# 公理 (iii.) の印刷の 4 本を代数に写すときの 4 つの仮定は、1921 年版の頁のどこから来るか (B89)

Keynes の式の検証そのものではなく、報告者が足した調べである (台帳 docs/全数台帳 に対応する行は無い。
判定数にも数えない)。裏づけの Lean は `others/tp12/axiom_iii_equiv_sources.lean` (名前空間 `TP12.Sources`。
import は phase6c と B83 のファイル)。新しい `axiom` は置いていない。

    bash tools/check_all.sh others/tp12/axiom_iii_equiv_sources.lean

## 0. 問い

B83 (`others/tp12/axiom_iii_printed_four.lean`) は、公理 (iii.) の印刷の 4 本 (folio 135) を、前提 h を
固定した関係 E x y := (x ≡ y)/h = 1 の言明に写すとき、印刷の 4 行に無い仮定として次の四つを置いた
(番号は B83 のファイルのもの)。

| 番号 | 中身 |
|---|---|
| (E2) | E a b ならば E b a (対称) |
| (E3) | E a b、E b c ならば E a c (推移) |
| (E4) | E a a′、E b b′ ならば E (ab) (a′b′) (積との両立) |
| (E6) | E a a′ ならば E (ā) (a′ の否定) (否定との両立) |

ここでは、この四つが頁のどの文・定義・公理・式から得られるかを調べる。Keynes の意図についての読みは
書かない。頁の文と、機械で確かめた定理で言えることだけを書く。

## 1. 頁の箇所 (第 X 章〜第 XIII 章、folio 115〜143)

1921 年版の頁画像 `img_all/folio_115.png`〜`folio_143.png` の 29 枚を全部読み、同値 (≡、equivalent、
equivalence) と、確率が 1 の関係 (a≡b)/h = 1 が出る箇所を拾った。folio 141 の代入の文と folio 139 の
(1) の証明は原寸画像 (`img_all/hires/`) の切り抜きでも確かめた。「既記録」は、その箇所の転記・読みが
台帳などに既にあることを指す。

### 1.1 ≡ と (a≡b)/h = 1 を述べる・使う箇所

| folio | 箇所 | 頁の語句 | 台帳の行 ID | 既記録 |
|---|---|---|---|---|
| 120 | 第 X 章 §4、定義 VIII の予告 | VIII. The Definition of *Equivalence* : if b/ah = 1 and a/bh = 1 (a≡b)/h = 1. | ch10-012〜014 | 既記録 (台帳 ch10-014 の備考: 前件と後件のあいだに「then」の語が無い) |
| 134 | 第 XII 章 §4、定義 VIII | VIII. If b/ah = 1 and a/bh = 1, (a≡b)/h = 1. Def. | ch12-012〜014 | 既記録 (台帳。Lean 欄は印刷の向きの `def_VIII_i_src`) |
| 134 | 定義 VIII のあとの文 | This may be regarded as the definition of *Equivalence*. Thus we see that equivalence is relative to a premiss h. a is equivalent to b, given h, if b follows from ah, and a from bh. | (式の行は無い) | 既記録 (phase6c の冒頭の注釈、台帳 ch12-023 の Lean 欄が引く) |
| 135 | 第 XII 章 §5、公理の前の文 | We shall assume that there is included in every premiss with which we are concerned the formal implications which allow us to assert the following axioms : | (式の行は無い) | 既記録 (B83 のファイルの冒頭、phase6c の `cons_true` の注釈) |
| 135 | 公理 (ii.) | (ii.) If (a≡b)/h = 1, and x is a proposition, x/ah = x/bh. This is the Axiom of Equivalence. | ch12-016・017 | 既記録 (台帳。Lean 欄は 10i/th_12_r017) |
| 135 | 公理 (iii.) の表示 4 行 | (a (+ b の上に横線) ≡ āb̄)/h = 1、(aa≡a)/h = 1、(ā の否定 ≡a)/h = 1、(ab + āb≡b)/h = 1. | ch12-018〜021 | 既記録 (台帳。第 1 行の横線は ch12-018 の備考) |
| 135 | 公理 (iii.) の末尾の文 | If a/h = 1, ah≡h. That is to say, if a is included in the group specified by h, h and ah are equivalent. | ch12-022・023 | 既記録 (台帳 ch12-023: 後件に「/h = 1」が付かない。B83 の冒頭にも) |
| 139 | (1) の証明 | since b/h = 1, bh≡h by (iii.). Thus a/h + ā/h = 1 by (ii.). | ch13-005・006 | 既記録 (台帳。phase6c の `true_conj` の注釈がこの段を説明する) |
| 141 | (12) | (12) If (a≡b)/h = 1, a/h = b/h, | ch13-074・075 | 既記録 (COLLATION_INDEX_1921 の第 13 章 (12) の 2 行) |
| 141 | (12) の証明 | b/ah . a/h = a/bh . b/h by X. and b/ah = 1, a/bh = 1 by VIII., ∴ a/h = b/h by (iv. b). | ch13-076〜078 | 既記録 (台帳 ch13-077 の備考: 定義 VIII を逆向きに使う箇所) |
| 141 | (12.1) とその証明 | (12.1) If (a≡b)/h = 1 and hx is not inconsistent, a/hx = b/hx. … x/ah = x/bh by (ii.), and a/h = b/h by (12), | ch13-079〜085 | 既記録 (台帳) |
| 141 | (12.1) のあとの文 | This is the *principle of equivalence*. In virtue of it and of axiom (ii.), if (a≡b)/h = 1, we can substitute a for b and *vice versa*, wherever they occur in a probability whose premisses include h. | ch13-086 | 既記録 (台帳。Lean 欄 10b/th_13_r086 は「wherever they occur」を命題論理の文脈 f で書く) |
| 141 | (13) の証明 | a/a = aa/a = a/aa . a/a by (iii.), (12), and X., whence a/aa = 1 by (ii.), unless a/a = 0, i.e. a/a = 1, unless a is inconsistent by (iii.), (12), and VI. | ch13-088〜091 | 既記録 (台帳) |
| 141 | (13.2) | This follows from (iii.) by writing ā for a in (13.1). | ch13-093 | 既記録 (台帳の備考) |
| 141 | (14) の証明 | then a/b = a/bf and b/a = b/af by (iii.) and (12), | ch13-096 | 既記録 (台帳) |
| 142 | (16) の証明の最後の段 | ∴ (h̄₁h₂ の否定)/h = 1 by (1.3), ∴ (h₁ + h̄₂)/h = 1 by (12) and (iii.). | ch13-117・118 | 既記録 (台帳。この段に渡す同値 ¬(¬a·b) ≡ a + ¬b は docs/AXIOM_III_SORTING_63.md の第 13 種) |
| 142 | (17) | (17) If (h₁ ⊃ : a≡b)/h = 1 and h₁h is not inconsistent, a/h₁h = b/h₁h. This follows from (16.3) and (12). | ch13-130・131 | 既記録 (台帳) |
| 143 | (20) の証明 | Since (aā ≡ (a + ā の否定))/h = 1 by (iii.), (a + ā の否定)/h = 0 by (19) and (12), | ch13-143・144 | 既記録 (台帳。この同値は docs/AXIOM_III_SORTING_63.md の第 33 種) |

### 1.2 群と確実性 (a/h = 1) を述べる箇所

| folio | 箇所 | 頁の語句 | 台帳の行 ID | 既記録 |
|---|---|---|---|---|
| 117 | 第 X 章 §2、群の予告 | a *group* of propositions, which is defined as a set of propositions such that—(i.) if a logical principle belongs to it, all propositions which are instances of that logical principle also belong to it ; (ii.) if the proposition p and the proposition ‘not-p or q’ both belong to it, then the proposition q also belongs to it ; (iii.) if any proposition p belongs to it, then the contradictory of p is *excluded* from it. | (式の行は無い) | 台帳 ch10.md のヘッダに「116–118 は群 (group) の説明」とあり、docs/ISOLATED_TYPE_2012.md の頁ごとの表の folio 117 の行に「“(i.)”“(ii.)”“(iii.)” は group の定義の条件の番号」とあるだけで、条件 (i.)〜(iii.) の文面は記録なし (COLLATION_INDEX_1921・7F にも無い) |
| 120 | 第 X 章 §4、定義 VII の予告 | VII. The Definition of a *Group* : the class of propositions a such that a/h = 1 is the group h. | ch10-011 | 既記録 (台帳) |
| 125 | 第 XI 章 §6、群の定義 | Let us define a *group* of propositions as a set of propositions such that : (i.) if the proposition ‘p is formally true’ belongs to the group, all propositions which are instances of the same formal propositional function also belong to it ; (ii.) if the proposition p and the proposition ‘p implies q’ both belong to it, then the proposition q also belongs to it ; (iii.) if any proposition p belongs to it, then the contradictory of p is excluded from it. | (式の行は無い) | 既記録 (台帳 ch11.md の章頭: 語で書かれ、関係記号を含まないので数えない。ch11-027 の備考が群の条件 (ii.)(iii.) を引く) |
| 128 | 第 XI 章 §9 | If a follows from h and is, therefore, included in the group specified by h, this is denoted by a/h = 1. | ch11-001 | 既記録 (台帳) |
| 130 | 第 XI 章 §13 | p/h = 1 means that p follows from h and is, therefore, included in the group specified by h. | ch11-027 | 既記録 (台帳) |
| 133 | 第 XII 章 §1 | we need only assume that our data always include those logical rules, of which the steps of our proofs are instances, together with the axioms relating to probability which we shall enunciate. | (式の行は無い) | 既記録 (phase6c の `cons_true` の注釈) |
| 134 | 定義 VI、定義 VII | VI. If a/h = 0, the conjunction ah is *inconsistent*. Def.／VII. The class of propositions a such that a/h = 1 is *the group specified by h* or (for short) *the group h*. Def. | ch12-010・011 | 既記録 (台帳) |
| 135 | 公理 (i.) | (i.) Provided that a and h are propositions or conjunctions of propositions or disjunctions of propositions, and that h is not an inconsistent conjunction, there exists one and only one relation of probability P between a as conclusion and h as premiss. | ch12-015 | 既記録 (台帳、phase6c の冒頭) |
| 142 | (16.3) のあとの文 | Thus, if we define a ‘group’ as a set of propositions, which follow from and are certain relatively to the proposition which specifies them, this proposition proves that, if h₂ ⊃ h₁ and h₂ belong to a group h₂h, then h₁ also belongs to this group. | ch13-129 | 既記録 (台帳) |

### 1.3 「equivalent」の語が、記号 ≡ とは別の言い回しで出る箇所

| folio | 頁の語句 |
|---|---|
| 118 | ‘p implies q’ is, according to his definition, exactly equivalent to the disjunction ‘q is true or p is false.’ |
| 121 | which is equivalent to the statement that the probability of a₁ when we know b is equal to q₁/(q₁ + q₂) |
| 124 脚注 1 | ‘a can be inferred from b,’ ‘a follows from b,’ ‘a is certain in relation to b,’ ‘a is logically involved in b,’ I regard as equivalent expressions … as the equivalent of ‘b or not-a.’ |
| 130 | Hypothetical inference is also equivalent to : ‘p implies q,’ and ‘p implies q’ does not require ‘q.’ |
| 131 | becomes, it will be seen, equivalent to that of relevance |

この 5 か所に台帳の式の行は無い (語であって式ではない)。

### 1.4 頁で確かめた事実 (依頼文と照らして)

* **第 XI 章 (folio 123〜132) に、同値 (≡) の定義は無い。** 第 XI 章にあるのは群の定義 (folio 125 §6) と
  a/h = 1 の読み (folio 128 §9、folio 130 §13) で、「equivalent」の語は 1.3 の 3 か所 (folio 124 脚注・
  130・131) だけである。同値の定義は、第 X 章 §4 の予告 (folio 120) と第 XII 章の定義 VIII (folio 134) にある。
* 定義 VIII の印刷は「If b/ah = 1 and a/bh = 1, (a≡b)/h = 1.」の向きだけである。逆向き
  ((a≡b)/h = 1 から b/ah = 1、a/bh = 1) は、(12) の証明 (folio 141) が「by VIII.」として使っている。
* 公理 (iii.) の末尾の文の後件は「ah≡h.」で、「/h = 1」が付いていない。(1) の証明 (folio 139) は、
  この文 (「by (iii.)」) と公理 (ii.) (「by (ii.)」) で、a/bh + ā/bh = 1 から a/h + ā/h = 1 に移る。
* 頁の式 (12)・(12.1)・公理 (ii.) が述べているのは、a が結論の全体である場合 ((12)・(12.1)) と、
  a が前提の連言の一方である場合 (公理 (ii.)) である。folio 141 の文は「wherever they occur in a
  probability whose premisses include h」と述べる。
* 第 X 章〜第 XIII 章に、(E2)(E3)(E4)(E6) を式として述べた行は無い。

## 2. 仕分け (定義 VIII を双方向に読み、前提の連言が整合な範囲に限って)

仕分けの区分は、(a) 頁の文がそのまま述べている、(b) 頁の公理・定義・式から導ける、(c) 頁に根拠が
見当たらない、の三つである。

| 番号 | 区分 (定義 VIII を双方向に読んだとき。印刷は片方の向きだけ) | 何から導けるか | 導出が当たる範囲 (前提の連言が整合な範囲に限る) | Lean の定理 |
|---|---|---|---|---|
| (E2) 対称 | (b) | 定義 VIII (双方向に読む) | ah・bh が整合 | `symm_of_VIII` |
| (E3) 推移 | (b) | 定義 VIII (双方向)、公理 (ii.) | ah・bh・ch が整合 | `trans_of_VIII_ii` |
| (E4) 積との両立 | (b) | 定義 VIII (双方向)、定義 X、公理 (ii.)、(1) の証明の段 (x/bh = x/h の形で使う。頁でこの段を支えているのは「bh≡h by (iii.)」「by (ii.)」の二つの引用で、式としては印刷されていない)、定義 VI | ah・a′h・bh・b′h・(ab)h・(a′b′)h が整合 | `congMul_of_VIII` |
| (E6) 否定との両立 | (b) | 定義 VIII (双方向)、定義 X、(1)、定義 VI | ah・a′h・āh・ā′h が整合 | `congNeg_of_VIII` |

定義 VIII を双方向に読み (印刷は片方の向きだけ)、前提の連言が整合な範囲に限れば、四つとも (b) である。
この二つの条件を外した場合に四つが頁の公理・定義・式から出るかは示していない (下の 1・2、§4)。
(a) と (c) に入るものは無い。

1. **定義 VIII を双方向に読む。** 印刷は片方の向きだけで、逆向きは (12) の証明が使っている (1.4)。
   四つの導出はどれも逆向きを使う。印刷の向きだけで四つが出るかは示していない。
2. **範囲。** 導出は、定義 VIII が b/ah・a/bh を与える範囲 (前提の連言が整合。公理 (i.)) に限る。その外
   (たとえば a/h = 0) では、この導出は当たらない (3.2)。
3. **(1) の証明の段。** (E4) の導出は、「b/h = 1 のとき、前提 bh の確率関係を前提 h の確率関係に取り替える」
   段を x/bh = x/h の形で使う。頁でこの段を支えているのは「bh≡h by (iii.)」「by (ii.)」の二つの引用で
   あり (1.4)、x/bh = x/h という式は頁に印刷されていない。
4. 公理 (iii.) の表示 4 行は、四つの導出のどれにも使っていない。積の交換・結合の式も使っていない
   ((E4) では、定義 X の二つの形 ab/h = a/bh . b/h = b/ah . a/h を使う)。

導出のあらすじ:

* (E2): 定義 VIII の条件「b/ah = 1 かつ a/bh = 1」は、a と b を入れ替えても同じである。
* (E3): (a≡b)/h = 1 と公理 (ii.) で c/ah = c/bh = 1。(b≡c)/h = 1 と公理 (ii.) で a/ch = a/bh = 1。
  定義 VIII で (a≡c)/h = 1。
* (E6): a/a′h = 1 と (1) で ā/a′h = 0。定義 X の二つの形で a′/āh . ā/h = ā/a′h . a′/h = 0。定義 VI で
  ā/h ≠ 0 なので a′/āh = 0、(1) で ā′/āh = 1。a と a′ を入れ替えて ā/ā′h = 1。定義 VIII。
* (E4): 公理 (ii.) で x/ah = x/a′h、x/bh = x/b′h、(12) (定義 VIII と定義 X から) で a/h = a′/h、b/h = b′/h。
  b′(ab)/h を定義 X の二つの形で開くと b′/(ab)h . ab/h = ab/b′h . b′/h = ab/bh . b/h = a/bh . b/h = ab/h
  (途中で b/bh = 1 と (1) の証明の段)。ab/h ≠ 0 (定義 VI) なので b′/(ab)h = 1。同じく a′/(ab)h = 1。
  (1) の証明の段と定義 X で a′b′/(ab)h = 1。入れ替えて ab/(a′b′)h = 1。定義 VIII。

### folio 141 の代入の文について

頁の文がそのまま四つを述べている箇所は見当たらない。folio 141 の文 (ch13-086) は、台帳の Lean 欄の読み
(式の中の 1 か所での代入。10b/th_13_r086) で取れば、公理 (iii.) の印刷の第 3 行と合わせて四つを与える
(`symm_of_subst`・`trans_of_subst`・`congMul_of_subst`・`congNeg_of_subst`。(E3) は第 3 行も使わない)。
この文の「wherever they occur」が複合命題の中の現れまで含むかどうかは、ここでは決めていない。

## 3. Lean の定理 (`others/tp12/axiom_iii_equiv_sources.lean`)

読み方は `E h a b := PrI (iiff a b) h = 1`。

### 3.1 頁の定義・公理・式からの導出 (§1)

phase6c の公理のうち `def_VIII_i` (定義 VIII、双方向、但し書き付き)・`def_X_left_i`・`def_X_right_i`
(定義 X の二つの形)・`cons_of_pos_src` (定義 VI の印刷の向き) だけを使う。phase6c が公理に置いていない
頁の文は、定理の仮定として受け取る: `StmtII` (公理 (ii.))、`Stmt1` ((1))、`StmtLast` ((1) の証明の段)。
`ax_iii_taut` には依存しない (ファイル §5 の run_cmd が検査する)。

| 定理 | 言明 | 依存する phase6c の公理 (`#print axioms`。型と演算の宣言を除く) | 仮定に受け取る頁の文 |
|---|---|---|---|
| `symm_of_VIII` | (E2) | `def_VIII_i` | — |
| `th12_of_VIII` | (12) | `def_VIII_i`、`def_X_left_i`、`def_X_right_i` | — |
| `trans_of_VIII_ii` | (E3) | `def_VIII_i` | `StmtII` |
| `congNeg_of_VIII` | (E6) | `def_VIII_i`、`def_X_left_i`、`def_X_right_i`、`cons_of_pos_src` | `Stmt1` |
| `congMul_of_VIII` | (E4) | `def_VIII_i`、`def_X_left_i`、`def_X_right_i`、`cons_of_pos_src` | `StmtII`、`StmtLast` |

仮定に受け取った三つの文は、phase6c の上で成り立つ (`stmtII_holds`・`stmt1_holds`・`stmtLast_holds`)。
仮定を埋めた形が `trans_page`・`congNeg_page`・`congMul_page` である。
ただし、`trans_page`・`congMul_page` の仮定を埋める `stmtII_holds` の証明は 3.2 (§2) の `congMul_gen`・`refl_gen`
(`ax_iii_taut` に印刷の 4 本でない恒真式を渡す) を使うので、この二つは §2 と独立の裏づけではない。

### 3.2 phase6c の上で、h が整合なら但し書きなしに (§2)

| 定理 | 言明 | `ax_iii_taut` に渡す恒真式 |
|---|---|---|
| `cert_mp` | x/h = 1、(x̄ + y)/h = 1 ならば y/h = 1 | (x ȳ)(x̄ + y) の否定 |
| `refl_gen` | (E1) | p ≡ p |
| `symm_gen` | (E2) | (p ≡ q の否定) + (q ≡ p) |
| `trans_gen` | (E3) | (p ≡ q の否定) + ((q ≡ r の否定) + (p ≡ r)) |
| `congMul_gen` | (E4) | (p ≡ p′ の否定) + ((q ≡ q′ の否定) + (pq ≡ p′q′)) |
| `congAdd_gen` | (E5) | (p ≡ p′ の否定) + ((q ≡ q′ の否定) + (p + q ≡ p′ + q′)) |
| `congNeg_gen` | (E6) | (p ≡ p′ の否定) + (p̄ ≡ p′ の否定) |

仮定は `Cons h` だけである。どの恒真式も印刷の 4 本ではない (このほか (1) の証明に入る ⊤ を使う)。
依存する公理は `ax_iii_taut`・`def_IX_i`・`def_X_left_i`・`def_X_right_i`・`cons_of_pos` で
(`refl_gen` は `ax_iii_taut` だけ)、定義 VIII には依存しない (§5 の検査)。B83 の構造の言葉では、`keynesRel h hc` (積 := `iand`、和 := `ior`、否定 := `inot`、
E a b := (a ≡ b)/h = 1) が `PrintedRel` で、四つの組 `EquivCong4` を満たす (`keynesRel_equivCong4`)。

### 3.3 folio 141 の代入の文からの導出 (§3b)

仮定 `StmtSubst` (代入の文を式の中の 1 か所での代入として書いたもの) と `StmtLine3` (印刷の第 3 行) から
`refl_of_subst`・`symm_of_subst`・`trans_of_subst`・`congMul_of_subst`・`congNeg_of_subst`。この五つは
phase6c の確率の公理 (定義 VIII・IX・X、`Cons` の公理、`ax_iii_taut`) のどれにも依存しない (§5 の検査)。
`StmtSubst` と `StmtLine3` は phase6c の上で成り立つ (`stmtSubst_holds`・`stmtLine3_holds`)。

### 3.4 (16) の証明の段 (§4)

folio 142 の「∴ (h₁ + h̄₂)/h = 1 by (12) and (iii.)」で (12) に渡す同値 (āb の否定) ≡ a + b̄ は、印刷の
第 1 行・第 3 行と四つの組 (E2)(E3)(E4)(E6) から出る (`step16_of_four`。B83 の `PrintedRel` と `EquivCong4`
の言葉で。等式の形では docs/AXIOM_III_SORTING_63.md の第 13 種に既記録)。B83 が四つを一つずつ落とした
構造では、この同値は `relNoSymm`・`relNoTrans`・`relNoCongMul` で成り立ち、`relNoCongNeg` で成り立たない
(`step16_in_models`)。

## 4. 届いていない範囲

* 3.1 の範囲の外 (前提の連言のどれかが整合でない場合) について、頁の定義・公理・式だけからの導出は
  示していない。phase6c の上では 3.2 のとおり成り立つが、3.2 は印刷の 4 本でない恒真式を使う。印刷の 4 本
  だけを公理 (iii.) に置いた公理系で、この範囲でも四つが出るかどうかは示していない。
* 3.1 の材料のそれぞれが要るかどうか (落とすと破れる構造があるか) は示していない。phase6c の上では
  公理 (ii.)・(1)・(1) の証明の段がどれも定理なので、phase6c のモデルで破れる例は作れない。
* 定義 VIII を印刷の向きだけで読んだ場合に、四つが 3.1 の形で出るかは示していない。
* `step16_in_models` が見たのは B83 の四つの構造だけである。(E2)(E3)(E4) を落として (16) の段の同値が
  破れる構造があるかは調べていない。
* 第 XIV 章より後の頁での ≡ の使い方は拾っていない。
