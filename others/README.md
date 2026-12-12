# others/ — 他の著者の原著の式 (比較用、台帳に対応する行なし)

**このディレクトリのファイルは比較用で、docs/全数台帳 に対応する行は無い。判定数・ファイル数
(tools/check_all.sh の [3]、logs/progress.json) にも数えない。**

## 線引き (2026-11-08 の裁定、B47)

- 台帳 docs/全数台帳 と判定数は『確率論』(1921) の印刷行だけ。他の著者の原著の式は台帳に入れない。
- Keynes が本文・脚注で引いた他の著者の式 (台帳の「他の著者の式」、例: ch17-002 Boole の方程式、
  ch17-005 Wilbraham) は従来どおり台帳側 (phases/) で扱う。原著そのものの式と、その比較だけを
  others/ に置く。
- phases/ は others/ を import しない (check_all の [1i] で検査)。phases/ と others/ を結ぶのは
  比較ファイル (例: boole/compare_keynes_56.lean) だけで、比較ファイルが phases/ の定理を import する。
- 他の著者の前提は、その著者の名前空間の名前付き公理 (例: `Boole.ax_*`) として置く。
  Keynes 側の定理の `#print axioms` にそれらが出ないことを比較ファイルの中で検査する。

## check_all での扱い

- 引数なしの check_all は phases/*.lean に続けて others/**/*.lean を検査する ([1o] コンパイル、
  [2o] sorryAx)。[3] の判定数・ファイル数は phases/ だけから数え、others/ の
  `#print axioms` の行は数えない。
- 比較ファイルの `import phases.X` / `import others.X.Y` は、check_all が一時ディレクトリに
  `lake env lean -R . -o` で olean を作り、LEAN_PATH に足してから解決する
  (lakefile は変えていない)。
- 単体の検査: `bash tools/check_all.sh others/boole/compare_keynes_56.lean`
  (phases/ のファイルを渡さないときは logs/progress.json を書き換えない)。

## 文の一致を型のハッシュ値でつなぐ場合 (B77 の裁定)

tp14x17/inverse_probability.lean (phase16a の側) と、付属の tp14x17/statement_check_10k.lean・
statement_check_10d.lean (phase10k・phase10d の側) は、同時に import できない二つの側の文が同じである
ことを、型の構造のハッシュ値 (`Expr.hash`) を同じ定数で両側から検査してつないでいる。付属ファイルの
なかでは、述べ直した文の型が phase10k・phase10d の定理の型と構文上 (定義の展開なしに) 一致することを
直接比べている。**型のハッシュ値でつなぐやり方は、構文上の一致そのものの検査ではない** (二つの側の
型を直接比べてはいない。片側の文だけが変われば落ちる、という検査である)。

## 内容

| ファイル | 名前空間 | 中身 |
|---|---|---|
| boole/boole_1854.lean | `Boole` | Boole の挑戦問題 (1851) の方程式・限界・解 (存在と一意性)、構成要素の理想的条件と積の形、Keynes の批判「do not reduce」の算術形。import Mathlib のみ。 |
| boole/compare_keynes_56.lean | `Boole` | phase16a の (56)–(56.5) と比べる。理想的条件から Boole の解 (KeynesI 担体)、比較定理 1 (Boole の解は Keynes の区間に入る)、比較定理 2 (Keynes の公理 13 本を満たすモデルで Boole の方程式が偽)、Wilbraham の形、外延 (真偽) 担体では data を置けないこと。 |
| gt12/interval_decision.lean | `GT12` | Keynes の式ではなく、(56.1) の区間の上に報告者が置いた決定モデル (B53)。Invest u k := k ⩽ u。内側 (k ⩽ L で Invest、U < k で ¬Invest)、沈黙 (L < k ⩽ U で公理 13 本と data を満たすモデルが両方の決定を与える、両端の実現)、慣行 (u を一意に定める追加前提: Boole の理想的条件・排反・独立 + 値; 無矛盾・公理から出ない・同じ data に違う u)、血気 (区間内の位置 ζ; u_ζ = L + ζ(U − L)、閾値 (k − L)/(U − L)、ζ は data と公理から定まらない。『確率論』の a/h = α と衝突しないよう α から改名)、数値例 (c = p = 1/2 で Boole の根 (3 − √2)/4)。帰属は区間の読み Brady (2004)、ζ による規準 (Hurwicz (1951) の α 規準にあたる)、血気の読み 新井 (2015)。 |
| tp17x20/problemX_pure_induction.lean | `TP17x20` | 他の著者の式ではなく、『確率論』の二つの印刷行を結ぶ比較 (B56)。第17章 (58)–(58.3) (Boole の第 X 問題、folio 192–194) は第20章 §3・§5 の純粋帰納の式 (folio 235–237) に g := t、p_0 := a を入れた特別な場合: t_n = a/(a + Y_n(1 − a)) は x_r/th = 1 と 0 < a だけから出て (58) に固有の前提 (x_s/x_r…x_t t̄h = x_s/t̄h、folio 192 脚注 1) を使わない、その前提で Y_n = q^n と指数 n − 1 の閉形式、第20章 §5 の y_n ≤ 1 − ε だけで t_n → 1、但し書き a ≠ 0 ⇔ 0 < p_0、p_{n+1} ≥ p_n (等号 ⇔ y_n = 1 または p_n = 1)、共通の形 A/(A + B)、数値例。phase9c の §0 は修復前の公理群 (False が出る) なので import せず、修復版 phase6c の上で第20章の式を証明し直す。phase7h は言明の形を並べるために import。 |
| tp15x17/interval_from_ch15.lean | `TP15x17` | 他の著者の式ではなく、同じ本の二つの印刷行を結ぶ比較 (B57)。第17章 (56.1) の区間 (folio 188–189) が第15章 (51) (folio 162) の当てはめだけで出ること: 下限 c_r p_r ⩽ u は (51) 上側 (x := e, y := a_r)、上限 1 − c_r(1 − p_r) は (51) 上側 (x := ā_r, y := e) と (51) の第一行 r033、上限 c₁p₁ + c₂p₂ は r038 (xy/h ≮ 0, x := e, y := a₁a₂) と u = c₁p₁ + c₂p₂ − y。(51) の下側は要らない。重なり y ⩽ min(c₁p₁, c₂p₂) も (51) 上側。Keynes は (56.1) で (51) を引いていない (引用は (24.2) と (4))。phase10e を import (phase16a とは同時に import できない)。 |
| tp15x17/statement_check_16a.lean | `TP15x17.Check16a` | 上の付属。interval_from_ch15 の定理 interval_56_1 と同じ文の言明が phase16a の th_17_56_1_i の型と構文上一致することを、phase16a を import して確かめる。 |
| tp15x17/interval_from_ch15_55.lean | `TP15x17.From55` | 同じ本の二つの印刷行を結ぶ比較 (B68)。第17章 (56.1) の区間が第15章 (55) の例 (folio 163) に挑戦問題の与件を入れると出ること (B57 とは別の道)。七つの文字 λ … υ を結果 e と原因 a₁, a₂ の組み合わせ (eā₁ā₂ は与件で 0) に、与件の文字を a := c₁p₁, b := c₂p₂, c := u, d := c₁, e := c₂ に対応させる (報告者の対応)。方程式 (i.)–(vi.) は Def. IX・Def. X 左形・連言の結合と交換・(1) から、範囲は r056、消去は th_15_55_r057 → … → r066 を印刷の順に呼ぶ (μ ⩾ 0 は使わない)。(56.1) の五つの不等式は r060 の三つと r066 の二つから `linarith only` で出す。μ = ēa₁a₂/h の範囲 max(0, u + c₁ + c₂ − c₁p₁ − c₂p₂ − 1) ⩽ μ ⩽ min(c₁(1 − p₁), c₂(1 − p₂))、数値例 (c = p = 1/2 で 1/4 ⩽ u ⩽ 1/2)。run_cmd で証明に現れる KeynesI の定理が (55) の行と申告した段だけで (51) の行が無いことを検査。Keynes は (56.1) で (55) を引いていない (引用は (24.2) と (4))。phase10e を import。 |
| tp15x17/statement_check_16a_from55.lean | `TP15x17.From55.Check16a` | 上の付属。interval_from_ch15_55 の定理 interval_56_1_from_55 と同じ文の言明が phase16a の th_17_56_1_i の型と構文上一致することを、phase16a を import して確かめる。 |
| tp15x17/worked_check_7g.lean | `TP15x17.From55.Check7g` | 上の付属。phase7g (名前空間 Keynes) と phase10e (KeynesI) は同時に import できる。interval_from_ch15_55 の消去の連鎖 elimination_rows の結論と phase7g の th_15_55_worked (単一 linarith) の結論が線形算術で互いに出ることを確かめる。 |
| tp15x17/limits_55_sharp.lean | `TP15x17.Sharp` | Keynes の式ではなく、報告者が足した定理 (B69): 第15章 (55) の限界 (folio 163) と第17章 (56.1) の区間は、これ以上狭められない ((56.1) の構造の上の定理は 0 < c₁、0 < c₂ の範囲で)。算術: 0 以上の七つの文字で (i.)–(vi.) が解ける ⇔ a ⩽ d、b ⩽ e、かつ c が印刷された限界のなかにある (解は μ を径数とする族)。μ の符号を問わなければ印刷された限界ちょうどで、μ ⩾ 0 は与件の側の条件 a ⩽ d、b ⩽ e を足すだけで c の限界を変えない。区間が空でない ⇔ 0 ⩽ a、0 ⩽ b、d ⩽ 1、e ⩽ 1、a + e ⩽ b + 1、b + d ⩽ a + 1。挑戦問題の形では、与件が範囲内のとき L ⩽ U ⇔ `TwoConds` (c₁p₁ ⩽ 1 − c₂(1 − p₂) かつ c₂p₂ ⩽ 1 − c₁(1 − p₁)) (範囲内でも空になりうる: c₁ = c₂ = p₁ = 1, p₂ = 0)。構造の上: 0 < c₁、0 < c₂ のとき、公理 13 本 (`Boole.SysK`; phase6c_model の `Sys` との欄の対応は sys_of_sysK) と (56) の与件を満たし e/h = u となる構造がある ⇔ p₁ ⩽ 1、p₂ ⩽ 1、かつ u が区間 (56.1) のなかにある (realized_iff)。モデルは七つの世界に (55) の七つの文字を重みとして置いたもので、重み 0 の世界があってよい (整合性 = 重みが正、整合でない前提の上の値は約定の 0)。ā₁ā₂h の整合まで求めると、起こる u は u < 1 − c₁(1 − p₁)、u < 1 − c₂(1 − p₂) のものにちょうど限られる (realized_cons_iff)。どちらを主に据えるか: Keynes の規則 (定義 VI folio 134、公理 (i.) の但し書き folio 135、第 11 章 §3 folio 124) に従えば、ā₁ā₂h が整合でない構造 (与件 e/ā₁ā₂h = 0 を約定の 0 で満たす構造) は「起こる」に数えず、上端が 1 − c_r(1 − p_r) で決まるとき、その上端は届かない限界である (realized_cons_iff)。約定の 0 を使う realized_iff は、その規則の外の構造を含む。この読みは暫定の裁定 (2026-12-06)。下限 max(c₁p₁, c₂p₂) と上限の候補 c₁p₁ + c₂p₂ にはこの制限は生じない (B74): 与件が範囲内で L < U ならば下限は ā₁ā₂h が整合な構造でも届き (lower_end_realized_cons; 必要十分は、与件が範囲内のとき L < 1 − c₁(1 − p₁)、L < 1 − c₂(1 − p₂) で lower_cons_iff)、ā₁ā₂h が整合な構造で e/h = U となる ⇔ U が和 c₁p₁ + c₂p₂ で決まり、ほかの二つより狭義に小さい (upper_end_cons_iff、sum_end_realized_cons; 数値例 c₁ = c₂ = 1/4、p₁ = p₂ = 1/2 で 1/8 と 1/4)。与件を満たす構造がある ⇔ 与件が範囲内で `TwoConds` が成り立つ (model_exists_iff)。両端、数値例 (c = p = 1/2 で 1/4 と 1/2; GT12.endpoints_realized と同じ値)。c₁ = 0 または c₂ = 0 の場合は扱っていない。Keynes は folio 186〜189 で `TwoConds` に当たる条件にも、限界のなかの値が起こるかにも触れていない。 |
| tp15x17/sharp_check_7g.lean | `TP15x17.Sharp.Check7g` | 上の付属。limits_55_sharp の `Limits55` が phase7g の th_15_55_worked の結論と同じ文であること、限界の向きが th_15_55_worked そのものから出ること、その逆向き (結論と a ⩽ d、b ⩽ e から前提を満たす七つの文字がある) を、phase7g を import して確かめる。 |
| tp15x17/variants_56_2_to_56_5.lean | `TP15x17.From55.Var` | Keynes の式の検証そのものではなく、報告者が足した定理 (B76): 第17章 (56.2)〜(56.5) (folio 189) は第15章 (55) の方法から出るか。B68 の七つの文字と eq_i〜eq_vi・five_from_55 を使い、各式でその式の与件だけを仮定に取る (消去される c_r・p_r には値の名前を与えない)。(56.2) u ⩽ p₁ + p₂ は r060 と範囲、(56.3) は r060・r066、(56.4) は r060・r064・r066 と μ ⩾ 0、(56.5) は独立が文字の上で一次式 (vii.) λ + μ = c₁c₂ になり (eq_vii)、印刷の限界は μ ⩾ 0 そのもの ((55) の印刷された消去が使わなかった不等式)。消去を続けると印刷に無い限界が出る: (56.2) u(1 − p₁p₂) ⩽ p₁ + p₂ − 2p₁p₂、(56.3) で p₂ も与件に取ると u ⩽ p₂ + c₁p₁(1 − p₂)、(56.5) u ⩽ c₂p₂ + c₁(1 − c₂)、u ⩽ c₁p₁ + c₂(1 − c₁)。頁の文では (56.3) で消去されるのは c₂ だけ (p₂ は既知のまま; 印刷の限界は p₂ を含まない)。(56.3) は与件 e/ā₁ā₂h = 0 を使わない (lim_56_3_without_exh)。等号の条件: (56.2) u = p₁ + p₂ ⇔ (p₁ = 0 または p₂ = 0) かつ (c₁ = 1 または p₁ = 0) かつ (c₂ = 1 または p₂ = 0)、0 < p₁、0 < p₂ なら印刷の狭義形が成り立つ; (56.5) 等号 ⇔ c₁ = 0 または c₂ = 0 または e/a₁a₂h = 1。Keynes は (56.2)〜(56.5) で (55) を引いていない。phase10e の側 (interval_from_ch15_55 を import)。 |
| tp15x17/variants_56_sharp.lean | `TP15x17.VarSharp` | 上と対の、構造の上の定理 (B76; phase16a の側、limits_55_sharp を import): (56.2)〜(56.5) の限界は狭められるか、ā₁ā₂h が整合な構造で端に届くか。消去される量は「ある値がある」と読み、a_r h は整合 (0 < c_r) とする。(56.2): 0 ⩽ p_r < 1、p₁ + p₂ > 0 のとき起こる u はちょうど 0 < u ⩽ M2 = (p₁ + p₂ − 2p₁p₂)/(1 − p₁p₂) (real2_iff; 0 < p₁、0 < p₂ なら M2 < p₁ + p₂ で、印刷の「The only limit」u < p₁ + p₂ より狭い)、ā₁ā₂h が整合なら u < M2。(56.3): c₂ も p₂ も未知の読みでは印刷の限界ちょうど (real3A_iff)、頁の文どおり c₂ だけ未知の読みでは上限 p₂ + c₁p₁(1 − p₂) が加わる (real3B_iff)。(56.4): 印刷の限界ちょうど (real4_iff; 二行目を u の上界と読む)。(56.3)・(56.4) の上限 1 − c₁ + c₁p₁ は、与件が少ない場合にも ā₁ā₂h が整合な構造では届かない (real3A_cons_iff・real4_cons_iff)。(56.4) の上端 c₁p₁ + c₂ は c₁ + c₂ < 1 のとき届く。(56.5): 独立のもとで起こる u はちょうど max(c₁p₁, c₂p₂, c₁p₁ + c₂p₂ − c₁c₂) ⩽ u ⩽ min(c₁p₁ + c₂p₂, c₂p₂ + c₁(1 − c₂), c₁p₁ + c₂(1 − c₁)) (real5_iff)、ā₁ā₂h の整合は c₁ < 1、c₂ < 1 で決まり u によらない (real5_cons_iff)。等号が起こる与件: (56.2) は (p₁ = 0 かつ p₂ < 1) または (p₂ = 0 かつ p₁ < 1)、(56.5) は c₁ ⩽ p₂ ⩽ 1 かつ c₂ ⩽ p₁ ⩽ 1。与件 e/ā₁ā₂h = 0 を外すと (56.2)・(56.4) が偽になる構造 (needs_exh)。数値例 c₁ = c₂ = 4/5、p₁ = p₂ = 9/10: (56.1)・(56.3)・(56.4) は 18/25 ⩽ u ⩽ 23/25、(56.2) は 0 < u ⩽ 18/19、(56.5) は 4/5 ⩽ u ⩽ 22/25。c_r = 0 の場合と、(56.2) で p_r = 1、(56.3) の c₂ だけ未知の読みで p₂ = 0・1 の場合は、例を示しただけで同値にはしていない。 |
| tp15x17/variants_56_arith.lean | `TP15x17.Variants` | 上の二つが使う実数の算術 (B76; import Mathlib のみ)。phase10e の側と phase16a の側は同時に import できないので、両方が使う算術をここに分けた: (56.1) の五つの不等式 `Five` から c₁, c₂ (または c₂、p₂) を消去した限界と、その限界のなかの u に対して消去した量が取れること、独立のもとでの限界 `Lim5`、数値例の値。依存公理の検査の道具 (onlyStd ほか) もここに置く。 |
| tp03/diagram_lattice.lean | `TP03` | Keynes の式ではなく、報告者が足した定理 (B71): 第 3 章の図 (folio 39) の 9 点は束をなすか、第 3 章の性質の一覧から束であることは出るか。問い 1: phase12a の D9 (図の 9 点、本文が書いている大小だけ) のどの 2 点にも最小の上界と最大の下界がある (d9_has_lub・d9_has_glb、`IsLUB`・`IsGLB` の形; 上限・下限の表 sup9・inf9 と `Lattice D9`)。(V, Z) の上限は W、(X, Y) の下限は W、(A, X)・(A, W) の下限は V、U とほかの中間の点とは上限 I・下限 O。この束は分配束でなく (U, A, Z)、モジュラー束でもない (V ≤ A と U)。問い 2: 図から W を除いた 8 点 D8 (順序・数値経路・加法・乗法は D9 のものの制限) は `Core` と `IncompArg` を満たすが、V と Z に最小の上界が無く、X と Y に最大の下界が無い (diagramNoW_full・d8_no_lub・d8_no_glb)。したがって束であることは `Full` から独立 (lattice_independent_of_full)。§19 (i.)(iv.)・§21 (i.)–(iii.) に当たる性質と、§21 (iv.) の非狭義形 (A ≤ B) と修正形 (A ≠ B を足した形) は `Core` を満たすどの構造でも成り立ち (core_ch3; §21 (iv.) の印刷どおりの形 B > A は台帳 ch03-022 で ✎、phase12a の th_3_21_iv_printed_refuted)、§19 (iii.) は `Full` から出る (full_19_iii)。何を足せば束になるか: 補間の条件 Interp (a, b ≤ c, d ならば間に e がある) と有限性 (整礎性)。有限で `Core` を満たす構造では Interp ⇔ 束 (core_interp_iff_lattice)。有限性は落とせない (無限に下る列をもつ構造 descending は `Full` と Interp を満たすが束でない)。Interp と有限性は Keynes の本文に無い条件で、定理の仮定に明示してある。folio 38–40 の §19–21 に最小の上界・最大の下界の記述は無い。どの定理も phase12a が宣言した公理に依らない (run_cmd で検査)。phase12a を import。 |

## 典拠と未照合

Boole『思考の法則』(*Laws of Thought*, 1854) は materials/原著/ にある (Boole(1854).pdf。
Project Gutenberg #15114 の再組版で、1854 年の印刷の頁画像ではない; docs/COLLATION_INDEX_7F.md の
「Boole (1854) 二次照合」のソース欄)。7F の「Boole (1854) 二次照合」(2026-07-11) は、この再組版の
本文と『確率論』第17章の式 ((56)–(58.3)) との内容照合 (頁割が違うので 1854 年版の頁ではなくテキスト
行番号で引いている) であり、本節の「未照合」は others/boole の式を原著の印刷の頁 (Boole については
1854 年版) と突き合わせていないことを指す。Boole (1851)、Boole (1853/1854, Phil. Mag.)、Cayley、
Wilbraham の原著は無い。Boole の方程式と限界、
Wilbraham の形は Keynes の転記 (folio 187 本文と脚注 3) から取った (未照合)。
Cayley の解は Keynes の本文・脚注に式が無く、原著も無いので置いていない。
入手予定 (公開域): Boole (1851) Camb. & Dublin Math. J. 6, p. 286; Boole (1853) Phil. Mag.
4th ser. 7, 29–32; Cayley (1853) Phil. Mag. 6, p. 259; Wilbraham (1854) Phil. Mag. 7, 465–476;
Boole (1854) Phil. Mag. 8, 91–98 と 431–444; Boole, *Laws of Thought* (1854) pp. 321–326。
