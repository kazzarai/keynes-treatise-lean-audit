/-
# others/tp14x17/inverse_probability.lean — 逆確率: 「ブールの挑戦問題」(56) と第 14 章 (38)・(38.1) は、どこが同じでどこが違うか (B77)

## 位置づけ
Keynes の式の検証そのものではなく、報告者が足す定理である (台帳の行は無く、判定数に数えない)。
問い: 逆確率とは何か。第 14 章 (38)・(38.1) で逆確率が求められる場合と、第 17 章 (56) の挑戦問題とは、
何が同じで何が違うか。第 14 章 §6 の (38) と (38.1) (いわゆる Bayes の定理の形) と、挑戦問題
(第 17 章 (56)) とを、同じ公理 (phase16a の 13 本) の上に並べ、一致する所と分かれる所を
定理と反例で示す。

## 頁で確かめたこと (1921 年初版の頁画像 folio 148・149・186〜189)
* **folio 148、第 14 章 §6 の見出し語は「The Inverse Principle」**。印刷の文:
  「6. *The Inverse Principle* : (38) a₁/bh ÷ a₂/bh = b/a₁h ÷ b/a₂h . a₁/h ÷ a₂/h, provided bh, a₁h,
  and a₂h are each consistent. For a₁/bh . b/h = b/a₁h . a₁/h, and a₂/bh . b/h = b/a₂h . a₂/h by X.,
  whence the result follows, since b/h ≠ 0, unless bh is inconsistent.」
  (38) は比の形で印刷されている。但し書きは「bh、a₁h、a₂h が整合」で、証明の文に b/h ≠ 0 がある。
  「(38.1) If a₁/h = p₁, a₂/h = p₂, b/a₁h = q₁, b/a₂h = q₂, and a₁/bh + a₂/bh = 1, then it easily
  follows that a₁/bh = p₁q₁/(p₁q₁ + p₂q₂), and a₂/bh = p₂q₂/(p₁q₁ + p₂q₂).」(folio 148–149)
* **folio 149 の言い直し**: 「Let b represent the occurrence of an event B, a₁ and a₂ the hypotheses
  of the existence of two possible causes A₁ and A₂ of B, and h the general data of the problem. Then
  p₁ and p₂ are the *à priori* probabilities of the existence of A₁ and A₂ respectively, when it is
  not known whether or not the event B has occurred ; q₁ and q₂ the probabilities that each of the
  causes A₁ and A₂, if it exists, will be followed by the event B. Then p₁q₁/(p₁q₁ + p₂q₂) and
  p₂q₂/(p₁q₁ + p₂q₂) are the probabilities of the existence of A₁ and A₂ respectively *after* the
  event, i.e. when, in addition to our other data, we know that the event B has occurred.」
  「The reason why this theorem has generally been known as the Inverse Principle of Probability is
  obvious. The causal problems to which the Calculus of Probability has been applied are naturally
  divided into two classes—the direct in which, given the cause, we deduce the effect ; the indirect
  or inverse in which, given the effect, we investigate the cause. The Inverse Principle has been
  usually employed to deal with the latter class of problem.」
* **Keynes の語**: 読んだ頁では、定理の名は「The Inverse Principle」「the Inverse Principle of
  Probability」、値の名は「*à priori* probabilities」と「the probabilities … *after* the event」。
  「inverse probability」という並びは、読んだ頁のなかでは第 17 章の表題「SOME PROBLEMS IN INVERSE
  PROBABILITY, INCLUDING AVERAGES」(folio 186) にだけ出る。第 14 章 §6 の文 (folio 148–149) に Bayes の
  名は出ない。同じ §6 に「The initial condition, that bh must not be inconsistent, simply ensures that
  the problem is a possible one, i.e. that the occurrence of the event B is on the initial data at
  least possible.」とある (folio 149)。
* **folio 188、(56) の解**: 「Then we have a₁/h = c₁, a₂/h = c₂, e/a₁h = p₁, e/a₂h = p₂ : we require
  e/h. Let e/h = u, and let a₁a₂/eh = z. Since the event cannot occur in the absence of both the
  causes, e/ā₁ā₂h = 0. It follows from this that ā₁ā₂/eh = 0, unless e/h = 0, i.e. (a₁ + a₂)/eh = 1,
  whence a₁/eh + a₂/eh = 1 + a₁a₂/eh by (24). Now a₁/eh = c₁p₁/u and a₂/eh = c₂p₂/u, ∴ u =
  (c₁p₁ + c₂p₂)/(1 + z), where z is the probability after the event that *both* the causes were
  present. If we write ea₁a₂/h = y, y = a₁a₂/eh . e/h = uz, so that u = (c₁p₁ + c₂p₂) − y.」
  Keynes は解の途中で、事象のあとの確率 a₁/eh、a₂/eh、z = a₁a₂/eh を使っている (z には
  「the probability after the event」の語が付く)。
* **Keynes は (56) で (38) を引いていない**。folio 188 の引用は「by (24).」と、(56.1) の
  「by (24.2) and (4).」だけで、「Now a₁/eh = c₁p₁/u and a₂/eh = c₂p₂/u」の行には引用が無い
  (既記録: phase16a の冒頭の表、台帳 ch17-018 の Lean 欄)。

## 記号
a₁/h = c₁、a₂/h = c₂、e/a₁h = p₁、e/a₂h = p₂、e/ā₁ā₂h = 0 (以上が挑戦問題の与件。Lean では
`GT12.DataI` (KeynesI 担体)・`GT12.DataS` (構造の上) で、Cons h を含む)、u = e/h、y = ea₁a₂/h、
z = a₁a₂/eh。逆確率は a₁/eh・a₂/eh。L = max(c₁p₁, c₂p₂)、
U = min(c₁p₁ + c₂p₂, 1 − c₁(1 − p₁), 1 − c₂(1 − p₂)) は (56.1) の下限・上限 (`GT12.L`・`GT12.U`)。
「(38.1) の値」は c₁p₁/(c₁p₁ + c₂p₂) (第 14 章 (38.1) の右辺に p_r := c_r、q_r := p_r を入れたもの。
(38.1) の前件 a₁/bh + a₂/bh = 1 が成り立つときの値)。
依存の欄の K は phase16a の公理 (`KeynesI.*`) の上の定理、標 は Lean 標準の公理 3 本だけの定理
(公理 13 本を満たすどの構造でも、の形か、構造の存在、算術)。

## 同じ所と違う所
| 同じ所 (乗法の定義 X. の反転) | 違う所 (分母 u = e/h を決めるもの) |
|---|---|
| a/bh . b/h = b/ah . a/h は但し書き無しで成り立つ (inv_mul)。(38) の証明の一行でも (56) の「Now」の行でも同じ式 | (38.1) は a₁/bh + a₂/bh = 1 を仮定に取り、分母 b/h = p₁q₁ + p₂q₂ が決まる (bayes_38_1)。挑戦問題の与件からは a₁/eh + a₂/eh = 1 + z しか出ない (sum_one_iff_z_zero) |
| b/h ≠ 0 のとき a/bh = b/ah . a/h ÷ b/h (bayes_step = th_14_38_full_i)。ch17-018 の a_r/eh = c_r p_r/u はこの文に a := a_r、b := e を入れたもの (challenge_step、l018_iff_steps、inverse_l018 = th_17_56_l018_i) | u ≠ 0 のとき逆確率 a_r/eh は (38.1) の値の (1 + z) 倍 (inverse_with_z)。u(1 + z) = c₁p₁ + c₂p₂ (u_mul_one_add_z; u ≠ 0 は要らない)。u ≠ 0 のとき z = 0 ⇔ u = c₁p₁ + c₂p₂ (z_zero_iff_u_eq_sum)、z = 0 ⇔ a₁/eh + a₂/eh = 1 (sum_one_iff_z_zero)。u ≠ 0 で z = 0 ならば a_r/eh は (38.1) の値 (inverse_of_z_zero; 定理はこの向きだけで、逆向きは定理にしていない) |
| 比 a₁/eh ÷ a₂/eh = c₁p₁ ÷ c₂p₂ は与件だけで決まり、y にも z にも e/ā₁ā₂h = 0 にも依らない (ratio_data_only、ratio_cross、ratio_s)。(38) の比の形は挑戦問題でもそのまま成り立つ (ratio_38、ratio_from_38) | 与件だけでは逆確率は決まらない (inverse_not_determined、half_same_ratio_different_inverse)。起こる値はちょうど c₁p₁/U ⩽ a₁/eh ⩽ c₁p₁/L (inverse_limits_i、inverse_realized_iff) |
| 依存する公理は Def. X の両形と、割る段の Def. XI だけ ((38)・(38.1) の但し書き「bh が整合」から b/h ≠ 0 を出す所で cons_of_pos_src が加わる)。公理 (iii.) の恒真式の図式も Def. IX も使わない (末尾の run_cmd (4)) | 分母の側は Def. IX・補完律 (1)・(24) を経て公理 (iii.) の恒真式の図式に依存する (末尾の run_cmd (5)) |
| 排反 a₁a₂/h = 0 から z = 0 を出すのも同じ反転の一段 (z_zero_of_excl) | (38.1) の形に戻る条件: (1) 原因が排反 (excl_inverse_i; c₁ + c₂ ⩽ 1 の与件でしか起こりえない、excl_possible_iff)、(2) 二分割で q = e/ā₁h が与えられる (bayes_two_i; 挑戦問題の与件は q を qLo ⩽ q ⩽ qHi にしか縛らない、q_limits_i、q_realized_iff) |
| | (38.1) の値は限界の内側には来ない: U が和で決まるとき下の端、そうでなければ限界の外 (textbook_le_lower_limit、excl_is_lower_end_i、nine_textbook_outside) |

## 項目と定理 (依頼の A・B・C)
| 項 | 内容 | 定理 | 依存 |
|---|---|---|---|
| A1 | 反転の一段。(38) の証明の一行 | inv_mul、bayes_step、challenge_step、inverse_l018、l018_iff_steps、inverse_eq_i | K |
| A1 | 既にある定理との文の一致 | run_cmd (1)(2)(3): inverse_l018 の型 = th_17_56_l018_i の型、th_17_56_l018_i の証明は th_14_38_full_i を呼び依存公理の集合も等しい。10d/th_17_56_l018・10k/th_14_r102 とは付属ファイルで | — |
| A2 | 比は与件だけで決まる | ratio_data_only、ratio_from_38 (ratio_38 から)、ratio_shape、ratio_cross | K |
| A2 | 構造の上 | inv_mul_s、inverse_eq_s、ratio_s | 標 |
| B3 | 排反ならば (38.1) の形 | z_zero_of_excl、excl_inverse_i (th_17_56_l004_i と l018_i)、excl_sum_s | K・標 |
| B3 | 排反が起こりうる与件 | conj_ge_s、excl_possible_iff | 標 |
| B4 | 全確率の式と二分割の (38.1) | total_prob_i、bayes_two_i、total_prob_s | K・標 |
| B4 | q = e/ā₁h の範囲 | q_limits_i、q_range_iff、q_limits_in_range、q_realized_iff | K・標 |
| B5 | 与件だけでは決まらない | inverse_not_determined、half_same_ratio_different_inverse | 標 |
| B6 | 逆確率の限界 | inverse_limits_i、inverse_limits_s | K・標 |
| B6 | 限界は狭められない | inverse_realized_iff (Sharp.every_value_realized から) | 標 |
| B6 | ā₁ā₂h が整合な構造 | inverse_lower_strict (Sharp.strict_of_cons_absent から)、inverse_lower_end_cons_iff、inverse_realized_cons_iff | 標 |
| B7 | z の値と限界、u の限界との対応 | u_mul_one_add_z、z_formula_i、z_limits_i、z_eq_s、u_z_correspondence、z_realized_iff | K・標 |
| B7 | z = 0 と排反、(38.1) の前件 | bayes_38_1、sum_one_iff_z_zero、inverse_of_z_zero、inverse_with_z、z_zero_iff_u_eq_sum、quarter_z_zero_not_excl | K・標 |
| B8 | (38.1) の値は限界のどこか | textbook_le_lower_limit、U_eq_sum_of_add_le_one、excl_is_lower_end_i、excl_is_lower_end_s | K・標 |
| C9 | c = 4/5、p = 9/10 | nine_limits、nine_ends_realized、nine_no_excl、nine_lower_not_reached_cons、nine_upper_reached_cons、nine_textbook_outside、nine_q | 標 |
| C10 | c = 1/4、p = 1/2 | quarter_limits、quarter_excl_model、quarter_upper_model、quarter_z_zero_not_excl、quarter_q | 標 |

得られたこと (項ごと):
* **A1**: ch17-018 の結論は、記号の約束のもとで「InvStep a₁ e h かつ InvStep a₂ e h」と同じ文で
  (l018_iff_steps)、InvStep は th_14_38_full_i の結論そのものである。
* **A2**: 依頼文の但し書き c₂p₂ ≠ 0 は仮定に置いていない。c₂p₂ = 0 のときは a₂/eh = 0 で、両辺とも
  Lean の除法の約定 (x/0 = 0) の 0 になる。約定に依らない形は ratio_cross。
* **B3**: 排反 a₁a₂/h = 0 は z = 0 より強い (quarter_z_zero_not_excl: z = 0 だが a₁a₂/h = 1/8)。
  (38.1) の形を出すのに使うのは z = 0 のほうである (inverse_of_z_zero)。
* **B4**: qLo = max(0, c₂p₂ − c₁p₁)/(1 − c₁)、qHi = min(c₂p₂, 1 − c₁, 1 − c₁p₁ − c₂(1 − p₂))/(1 − c₁)。
* **B6**: 0 < c₁、0 < c₂、0 < p₁ のとき、起こる逆確率はちょうど c₁p₁/U ⩽ v ⩽ c₁p₁/L。ā₁ā₂h が整合な
  構造に限ると、u < 1 − c_r(1 − p_r) に当たる二つの狭義の不等式が加わる (inverse_realized_cons_iff)。
  下の端 c₁p₁/U が ā₁ā₂h の整合な構造で起こるのは、U が和で決まり、ほかの二つより狭義に小さいとき、
  かつそのときに限る (inverse_lower_end_cons_iff)。ā₁ā₂h が整合でない構造 (与件 e/ā₁ā₂h = 0 を約定の
  0 で満たす構造) を「起こる」に数えるかは、others/README.md の limits_55_sharp の行にある暫定の扱い
  (数えない) に従えば inverse_realized_cons_iff のほうを読む。
* **B7**: u の下限は z の上限に、u の上限は z の下限に当たる (u_z_correspondence)。
* **B8**: (38.1) の値 ⩽ c₁p₁/U で、等しい ⇔ U = c₁p₁ + c₂p₂ (0 < c₁p₁、0 < U)。c₁ + c₂ ⩽ 1 の与件では
  U は和で決まる (U_eq_sum_of_add_le_one) ので、(38.1) の値は下の端。U が和より狭義に小さい与件では、
  (38.1) の値は限界の外 (下) にある。内側に来る与件は無い。
* **C9**: 18/25 ⩽ u ⩽ 23/25、18/23 ⩽ a₁/eh ⩽ 1 (依頼文の手計算と一致)。a₁a₂/h ⩾ 3/5 で排反は
  起こりえない。(38.1) の値 1/2 は限界の外。ā₁ā₂h が整合な構造では 18/23 < a₁/eh で、1 は届く。
  q の限界は 0 と 1 (与件は q を縛らない)。
* **C10**: 1/8 ⩽ u ⩽ 1/4、1/2 ⩽ a₁/eh ⩽ 1。排反の構造で a₁/eh = 1/2 (下の端、ā₁ā₂h は整合)。
  q の限界は 0 と 1/6。

得られなかったこと・範囲の外:
* 限界は a₁/eh について述べた。a₂/eh は記号の入れ替えで同じだが、定理としては書いていない。
* 存在の同値 (inverse_realized_iff、z_realized_iff、inverse_realized_cons_iff) は 0 < p₁ の範囲。
  p₁ = 0 のとき (u = 0 が起こりうる) の起こる値は同値にしていない (反例 realized_iff_needs_p_pos だけ)。
* c₁ = 0 または c₂ = 0 の場合は扱っていない (B69 から受け継ぐ範囲)。
* 存在の言明は公理 13 本を満たす構造 (`Boole.SysK`) の上で述べた。KeynesI 担体そのものの上の存在の
  言明は無い (担体は公理で与えられていて、そのなかに特定の値をもつ命題を作れない)。
* q の範囲は与件 (56) のもとでの e/ā₁h の範囲で、ā₁ā₂h が整合な構造に限った範囲は出していない。

## 公理 (iii.) の恒真式の図式を使った定理 (末尾の run_cmd が検査する)
* KeynesI 担体で ax_iii_taut に依存する (13 本): sum_one_iff_z_zero、inverse_of_z_zero、excl_inverse_i、
  inverse_with_z、total_prob_i、bayes_two_i、q_limits_i、inverse_limits_i、u_mul_one_add_z、
  z_formula_i、z_limits_i、z_zero_iff_u_eq_sum、excl_is_lower_end_i。
* KeynesI 担体で ax_iii_taut に依存しない (13 本): inv_mul、bayes_step、challenge_step、inverse_l018、
  l018_iff_steps、ratio_38、ratio_data_only、ratio_from_38、ratio_cross、u_ne_zero_of_cp、
  inverse_eq_i、bayes_38_1、z_zero_of_excl。このうち u_ne_zero_of_cp は Def. IX と範囲の公理を使い、
  l018_iff_steps は担体の定数 (IProp・PrI・iand) のほかに KeynesI の公理を使わない (文の書き換えだけ)。ほかの 11 本は Def. X の両形に依存し、Def. IX に
  依存しない。
* 構造の上の定理 (依存公理は 標 なので、証明が欄 `SysNoX.iii_taut` を参照するかで見る):
  参照しない = inv_mul_s、inverse_eq_s、ratio_s。参照する = u_pos_s、inverse_limits_s、
  inverse_lower_strict、total_prob_s、raw_s、sum_minus_y_s、z_eq_s、conj_ge_s、excl_sum_s、
  excl_is_lower_end_s。存在の定理と数値例は、これらと limits_55_sharp のモデルを使う。

## 仮定を落とすとどうなるか
| 仮定 | 置いた定理 | 落とすと |
|---|---|---|
| u = e/h ≠ 0 | A1 の割った形 (bayes_step、inverse_l018、inverse_eq_i、inverse_eq_s) | 偽。step_needs_u_ne_zero (真理値の構造)。分母を払った inv_mul は但し書き無しで成り立つ |
| u ≠ 0 | A2 の比 (ratio_data_only、ratio_s) | 偽。ratio_needs_u_ne_zero。(38) の但し書き「bh が整合」を落とした形も同じ与件で偽。分母を払った ratio_cross は但し書き無し |
| a₁h、a₂h が整合 ((38) の但し書き) | ratio_38、ratio_from_38 | 証明に使っていない (印刷の但し書きとして置いた。整合でないときは Lean の除法の約定で値が決まる場合を含む) |
| bh が整合 ((38.1)) | bayes_38_1 | 偽。bayes_38_1_needs_cons |
| a₁/bh + a₂/bh = 1 ((38.1) の前件) | bayes_38_1 | 挑戦問題では z = 0 と同値 (sum_one_iff_z_zero; Cons h、e/h ≠ 0、e/ā₁ā₂h = 0 のもとで)。z ≠ 0 のとき a_r/eh は (38.1) の値の (1 + z) 倍になる (inverse_with_z。例 quarter_upper_model: a₁/eh = 1、(38.1) の値は 1/2) |
| e/ā₁ā₂h = 0 | sum_one_iff_z_zero、excl_inverse_i ほか B の定理 | 偽。excl_needs_exh、sum_one_iff_needs (a) |
| e/h ≠ 0 | sum_one_iff_z_zero | 偽。sum_one_iff_needs (b) |
| a₁a₂/h = 0 (排反) | excl_inverse_i、excl_is_lower_end_i | (38.1) の値に決まらない。inverse_not_determined、quarter_upper_model |
| u ≠ 0 | B6 の限界 (inverse_limits_i、inverse_limits_s) | 偽。limits_need_u_ne_zero (c₁ = c₂ = 1、p₁ = p₂ = 0) |
| u ≠ 0 | B7 (z_formula_i、z_limits_i、z_zero_iff_u_eq_sum、z_eq_s) | 偽。z_needs_u_ne_zero。分母を払った u_mul_one_add_z は但し書き無し |
| 0 < p₁ | inverse_realized_iff、z_realized_iff、inverse_realized_cons_iff | 偽。realized_iff_needs_p_pos (inverse_realized_iff について示した) |
| 0 < c₁、0 < c₂ | 存在の定理 | B69 の Sharp.every_value_realized の仮定 (a_r h の整合) を受け継ぐ。落とした形は調べていない |
| c₁ < 1 | q_range_iff、q_limits_i、q_realized_iff | 偽。q_iff_needs_c_lt_one (c₁ = 1 では ā₁h が整合でなく、q は公理が縛らない値) |
| ā₁ā₂h が整合 | inverse_lower_strict | 偽。nine_ends_realized (18/23 が起こる) |
| U が 1 − c_r(1 − p_r) で決まる (hmin) | inverse_lower_strict | 偽。U が和だけで決まるときは下の端が届く (inverse_lower_end_cons_iff、quarter_excl_model) |
| 0 < c₁p₁ | textbook_le_lower_limit の同値 | 偽。textbook_iff_needs_pos |
| L < U | inverse_not_determined | L = U なら u は一点で、逆確率も一つに決まる (inverse_limits_s の両端が一致する) |
| Cons h | 与件の一部 (`DataI.cons`)、total_prob_i、bayes_two_i | 落とした形は調べていない。補完律 (1) が Cons h を前提に取る (公理 (i.) の但し書き。COLLATION_INDEX_1921 の (1) の行 T) |
| 0 < U (textbook_le_lower_limit)、0 < L・0 < U・−1 < z (u_z_correspondence) | 算術の補題 | 落とした形は調べていない。与件を満たす構造があり 0 < c₁p₁ なら、0 < c₁p₁ ⩽ L ⩽ u ⩽ U と z ⩾ 0 から出る |

真理値の構造 (§ 6 の tvOps): 命題 = 真偽、x/h := x が真なら 1・偽なら 0 (前提によらない)、Cons h := h が
真。公理 13 本を満たし (tv_sysK)、整合でない前提の上でも値が 0 と限らないので、u ≠ 0 を落とした言明の
反例になる。

## 必要性の記録 (公理を落とした写しを lake env lean で検査。写しは残していない)
* `axiom def_X_right_i` を除いた写し: inv_mul と u_mul_one_add_z で「Unknown identifier
  `def_X_right_i`」。#print axioms に sorryAx が出たのは、A の側の 11 本 (inv_mul、bayes_step、
  challenge_step、inverse_l018、ratio_38、ratio_data_only、ratio_from_38、ratio_cross、inverse_eq_i、
  bayes_38_1、z_zero_of_excl) と、B の側の KeynesI 担体の 12 本 (total_prob_i を除く)。total_prob_i・
  l018_iff_steps・u_ne_zero_of_cp と 標 の定理は通る。
* `axiom ax_iii_taut` を除いた写し: sorryAx が出たのは B の側の 13 本ちょうど。A の側の 13 本は通る。
* どちらも、あとから足した 標 の定理 5 本 (z_needs_u_ne_zero、bayes_38_1_needs_cons、
  sum_one_iff_needs、textbook_iff_needs_pos、inverse_realized_cons_iff) を足す前の写しで行った。
  この 5 本は KeynesI の公理に依存しない (run_cmd (6))。
* モデルの側: Def. X を満たさず残りの 11 本を満たす構造で ch17-018 が偽になることは、phase16a の
  `NoX.model_18_fails` に既にある。

## import の扱い (B68 と同じやり方)
* 本ファイルは `others.tp15x17.limits_55_sharp` (B69・B74) を import する。その先で
  others/gt12/interval_decision.lean、others/boole/、phase16a (公理 13 本と th_14_38_full_i、
  th_17_56_l004_i・l016_i・l017_i・l018_i・l019_i・l022_i) と phase6c_model が読まれる。
* 依頼が挙げた 10k/th_14_r102 ((38))、10k/th_14_r112 ((38.1))、10d/th_17_56_l018、10d/th_17_56_l004 は
  phase10k・phase10d にあり、どちらも `KeynesI.*` の公理を自分で宣言するので、phase16a と同時には
  import できない。そこで本ファイルでは同じ文を phase16a の公理の上で述べて証明し (ratio_38、
  bayes_38_1。th_17_56_l018_i・l004_i は phase16a に既にある)、付属ファイル
  statement_check_10k.lean・statement_check_10d.lean が、phase10k・phase10d を import して、同じ文の
  言明の型がその phase の定理の型と構文上一致することを検査する。
* 二つの側の文が同じであることは、型の構造のハッシュ値 (`Expr.hash`) を同じ定数で両側から検査して
  つないでいる (末尾の run_cmd (3) と付属ファイル)。ハッシュ値の一致は構文上の一致そのものの検査
  ではない (片側だけが変われば落ちる、という検査である)。

## 実行方法
`bash tools/check_all.sh others/tp14x17/inverse_probability.lean others/tp14x17/statement_check_10k.lean others/tp14x17/statement_check_10d.lean`
-/

import others.tp15x17.limits_55_sharp

namespace TP14x17

open KeynesI KeynesI.NoX TP15x17

/-! ## § 0 算術 -/

/-- 分子 N ⩾ 0 を、限界 L ⩽ u ⩽ U のなかの u (u ≠ 0) で割った値の限界: N/U ⩽ N/u ⩽ N/L。
L = 0 のときは N = 0 (仮定 hNL) で、右の不等式は 0 ⩽ 0 になる。 -/
theorem div_limits {N u L U : ℝ} (hN : 0 ≤ N) (hL0 : 0 ≤ L) (hNL : L = 0 → N = 0)
    (hL : L ≤ u) (hU : u ≤ U) (hu0 : u ≠ 0) : N / U ≤ N / u ∧ N / u ≤ N / L := by
  have hu : 0 < u := lt_of_le_of_ne (hL0.trans hL) (Ne.symm hu0)
  have hUpos : 0 < U := lt_of_lt_of_le hu hU
  refine ⟨(div_le_div_iff₀ hUpos hu).mpr (mul_le_mul_of_nonneg_left hU hN), ?_⟩
  rcases hL0.eq_or_lt with h0 | hpos
  · rw [hNL h0.symm]
    simp
  · exact (div_le_div_iff₀ hu hpos).mpr (mul_le_mul_of_nonneg_left hL hN)

theorem cp₁_le_L (c₁ c₂ p₁ p₂ : ℝ) : c₁ * p₁ ≤ GT12.L c₁ c₂ p₁ p₂ := le_max_left _ _

theorem cp₂_le_L (c₁ c₂ p₁ p₂ : ℝ) : c₂ * p₂ ≤ GT12.L c₁ c₂ p₁ p₂ := le_max_right _ _

theorem U_le_sum (c₁ c₂ p₁ p₂ : ℝ) : GT12.U c₁ c₂ p₁ p₂ ≤ c₁ * p₁ + c₂ * p₂ := min_le_left _ _

/-- L = 0 ならば c₁p₁ = c₂p₂ = 0 (0 ⩽ c_r p_r のとき)。 -/
theorem cp_zero_of_L_zero {c₁ c₂ p₁ p₂ : ℝ} (h1 : 0 ≤ c₁ * p₁) (h2 : 0 ≤ c₂ * p₂)
    (h0 : GT12.L c₁ c₂ p₁ p₂ = 0) : c₁ * p₁ = 0 ∧ c₂ * p₂ = 0 := by
  have a := cp₁_le_L c₁ c₂ p₁ p₂
  have b := cp₂_le_L c₁ c₂ p₁ p₂
  rw [h0] at a b
  exact ⟨le_antisymm a h1, le_antisymm b h2⟩

/-- **u の限界と z の限界の対応** (u = s/(1 + z)、s = c₁p₁ + c₂p₂): 0 < L、0 < U、−1 < z のとき、
L ⩽ s/(1 + z) ⩽ U ⇔ s/U − 1 ⩽ z ⩽ s/L − 1。u の下限が z の上限に、u の上限が z の下限に当たる。 -/
theorem u_z_correspondence {s L U z : ℝ} (hL : 0 < L) (hU : 0 < U) (hz : -1 < z) :
    (L ≤ s / (1 + z) ∧ s / (1 + z) ≤ U) ↔ (s / U - 1 ≤ z ∧ z ≤ s / L - 1) := by
  have h1 : 0 < 1 + z := by linarith
  rw [le_div_iff₀ h1, div_le_iff₀ h1, sub_le_iff_le_add, div_le_iff₀ hU, le_sub_iff_add_le,
    le_div_iff₀ hL]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨a, b⟩
    exact ⟨by nlinarith, by nlinarith⟩

/-- q = e/ā₁h の下の限界 max(0, c₂p₂ − c₁p₁)/(1 − c₁)。 -/
noncomputable def qLo (c₁ c₂ p₁ p₂ : ℝ) : ℝ := max 0 (c₂ * p₂ - c₁ * p₁) / (1 - c₁)

/-- q = e/ā₁h の上の限界 min(c₂p₂, 1 − c₁, 1 − c₁p₁ − c₂(1 − p₂))/(1 − c₁)。 -/
noncomputable def qHi (c₁ c₂ p₁ p₂ : ℝ) : ℝ :=
  min (c₂ * p₂) (min (1 - c₁) (1 - c₁ * p₁ - c₂ * (1 - p₂))) / (1 - c₁)

/-- c₁ < 1 のとき、u = c₁p₁ + (1 − c₁)q が区間 (56.1) のなかにある ⇔ qLo ⩽ q ⩽ qHi。 -/
theorem q_range_iff {c₁ c₂ p₁ p₂ q : ℝ} (hc₁' : c₁ < 1) :
    (GT12.L c₁ c₂ p₁ p₂ ≤ c₁ * p₁ + (1 - c₁) * q
        ∧ c₁ * p₁ + (1 - c₁) * q ≤ GT12.U c₁ c₂ p₁ p₂)
      ↔ (qLo c₁ c₂ p₁ p₂ ≤ q ∧ q ≤ qHi c₁ c₂ p₁ p₂) := by
  have h1 : 0 < 1 - c₁ := by linarith
  unfold qLo qHi GT12.L GT12.U
  rw [div_le_iff₀ h1, le_div_iff₀ h1]
  simp only [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨a, b⟩, c, d, e⟩
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨⟨a, b⟩, c, d, e⟩
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith, by nlinarith⟩

/-- 0 ⩽ qLo、qHi ⩽ 1 (c₁ < 1)。 -/
theorem q_limits_in_range {c₁ c₂ p₁ p₂ : ℝ} (hc₁' : c₁ < 1) :
    0 ≤ qLo c₁ c₂ p₁ p₂ ∧ qHi c₁ c₂ p₁ p₂ ≤ 1 := by
  have h1 : 0 < 1 - c₁ := by linarith
  unfold qLo qHi
  refine ⟨div_nonneg (le_max_left _ _) h1.le, ?_⟩
  rw [div_le_one h1]
  exact (min_le_right _ _).trans (min_le_left _ _)

/-- 排反が起こりうる与件 (c₁ + c₂ ⩽ 1、与件は範囲内) では、上限 U は和 c₁p₁ + c₂p₂ で決まる。 -/
theorem U_eq_sum_of_add_le_one {c₁ c₂ p₁ p₂ : ℝ} (hd : Boole.Data c₁ c₂ p₁ p₂)
    (h : c₁ + c₂ ≤ 1) : GT12.U c₁ c₂ p₁ p₂ = c₁ * p₁ + c₂ * p₂ := by
  obtain ⟨k1, -, k3, -, -, k6, -, k8⟩ := hd
  have m1 := mul_le_of_le_one_right k1 k6
  have m2 := mul_le_of_le_one_right k3 k8
  unfold GT12.U
  exact min_eq_left (le_min (by linarith) (by linarith))

/-- **B8 (算術)**: (38.1) の値 c₁p₁/(c₁p₁ + c₂p₂) は、逆確率の下の限界 c₁p₁/U を超えない。
等しいのは U が和で決まるとき、かつそのときに限る (0 < c₁p₁、0 < U)。 -/
theorem textbook_le_lower_limit {c₁ c₂ p₁ p₂ : ℝ} (hN : 0 < c₁ * p₁)
    (hU : 0 < GT12.U c₁ c₂ p₁ p₂) :
    c₁ * p₁ / (c₁ * p₁ + c₂ * p₂) ≤ c₁ * p₁ / GT12.U c₁ c₂ p₁ p₂
      ∧ (c₁ * p₁ / (c₁ * p₁ + c₂ * p₂) = c₁ * p₁ / GT12.U c₁ c₂ p₁ p₂
          ↔ GT12.U c₁ c₂ p₁ p₂ = c₁ * p₁ + c₂ * p₂) := by
  have hle := U_le_sum c₁ c₂ p₁ p₂
  have hs : 0 < c₁ * p₁ + c₂ * p₂ := lt_of_lt_of_le hU hle
  refine ⟨(div_le_div_iff₀ hs hU).mpr (mul_le_mul_of_nonneg_left hle hN.le), ?_⟩
  rw [div_eq_div_iff hs.ne' hU.ne', mul_right_inj' hN.ne']

/-! ## § 1 同じ所 (A): 乗法の定義の反転 (KeynesI 担体、phase16a の公理の上) -/

/-- **乗法の定義の反転の一段** (文の形): a/bh = b/ah · a/h ÷ b/h。第 14 章 (38) の証明の一行
「a₁/bh . b/h = b/a₁h . a₁/h … by X.」(folio 148) を b/h で割った形で、phase16a の
th_14_38_full_i の結論と同じ文。 -/
def InvStep (a b h : IProp) : Prop :=
  PrI a (iand b h) = PrI b (iand a h) * PrI a h / PrI b h

/-- (38) の証明の一行 (folio 148、台帳 ch14-103・104): a/bh . b/h = b/ah . a/h (by X.)。
但し書きは要らない。 -/
theorem inv_mul (a b h : IProp) :
    PrI a (iand b h) * PrI b h = PrI b (iand a h) * PrI a h := by
  rw [← def_X_left_i a b h, def_X_right_i a b h]

/-- **A1 ((38) の反転)**: b/h ≠ 0 のとき InvStep a b h (th_14_38_full_i そのもの)。 -/
theorem bayes_step (a b h : IProp) (hb : PrI b h ≠ 0) : InvStep a b h :=
  th_14_38_full_i a b h hb

/-- **A1 (挑戦問題)**: e/h ≠ 0 のとき InvStep a₁ e h かつ InvStep a₂ e h。bayes_step に
a := a_r、b := e を入れただけである。 -/
theorem challenge_step (a₁ a₂ e h : IProp) (hu0 : PrI e h ≠ 0) :
    InvStep a₁ e h ∧ InvStep a₂ e h :=
  ⟨bayes_step a₁ e h hu0, bayes_step a₂ e h hu0⟩

/-- ch17-018 (folio 188)「Now a₁/eh = c₁p₁/u and a₂/eh = c₂p₂/u」: phase16a の th_17_56_l018_i と
同じ文 (末尾の run_cmd が型の一致を検査する)。 -/
theorem inverse_l018 (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hu0 : u ≠ 0) :
    PrI a₁ (iand e h) = c₁ * p₁ / u ∧ PrI a₂ (iand e h) = c₂ * p₂ / u :=
  th_17_56_l018_i a₁ a₂ e h c₁ c₂ p₁ p₂ u hc₁ hc₂ hp₁ hp₂ hu hu0

/-- **A1 (文の一致)**: 記号の約束 a_r/h = c_r、e/a_r h = p_r、e/h = u のもとで、ch17-018 の結論は
InvStep a₁ e h かつ InvStep a₂ e h と同じ文である (積の順序だけが違う)。 -/
theorem l018_iff_steps (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u) :
    (PrI a₁ (iand e h) = c₁ * p₁ / u ∧ PrI a₂ (iand e h) = c₂ * p₂ / u)
      ↔ (InvStep a₁ e h ∧ InvStep a₂ e h) := by
  subst hc₁ hc₂ hp₁ hp₂ hu
  unfold InvStep
  rw [mul_comm (PrI a₁ h), mul_comm (PrI a₂ h)]

set_option linter.unusedVariables false in
/-- **(38) (folio 148)** a₁/bh ÷ a₂/bh = (b/a₁h ÷ b/a₂h) . (a₁/h ÷ a₂/h), provided bh, a₁h, and
a₂h are each consistent。phase10k の th_14_r102 (台帳 ch14-102) と同じ文を phase16a の公理の上で
述べたもの (付属ファイル statement_check_10k.lean が文の一致を検査する)。証明に要るのは b/h ≠ 0 だけ。 -/
theorem ratio_38 (a₁ a₂ b h : IProp) (hcb : Cons (iand b h)) (hc1 : Cons (iand a₁ h))
    (hc2 : Cons (iand a₂ h)) :
    PrI a₁ (iand b h) / PrI a₂ (iand b h)
      = (PrI b (iand a₁ h) / PrI b (iand a₂ h)) * (PrI a₁ h / PrI a₂ h) := by
  have hb := cons_of_pos_src b h hcb
  have e1 := th_14_38_full_i a₁ b h hb
  have e2 := th_14_38_full_i a₂ b h hb
  rw [e1, e2, div_div_div_cancel_right₀ hb, div_mul_div_comm]

/-- **A2 (比は与件だけで決まる)**: u ≠ 0 のとき a₁/eh ÷ a₂/eh = c₁p₁ ÷ c₂p₂。仮定に y = ea₁a₂/h も
z = a₁a₂/eh も与件 e/ā₁ā₂h = 0 も現れない。c₂p₂ = 0 のときは a₂/eh = 0 で、両辺とも Lean の除法の
約定の 0 になる (中身のある形は ratio_cross)。 -/
theorem ratio_data_only (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hu0 : u ≠ 0) :
    PrI a₁ (iand e h) / PrI a₂ (iand e h) = c₁ * p₁ / (c₂ * p₂) := by
  obtain ⟨k1, k2⟩ := th_17_56_l018_i a₁ a₂ e h c₁ c₂ p₁ p₂ u hc₁ hc₂ hp₁ hp₂ hu hu0
  rw [k1, k2, div_div_div_cancel_right₀ hu0]

/-- **A2 ((38) の比の形は挑戦問題でもそのまま成り立つ)**: (38) に b := e を入れ、記号の約束で
書き直したもの。但し書きは (38) の三つ (eh、a₁h、a₂h が整合)。 -/
theorem ratio_from_38 (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ : ℝ)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂)
    (hceh : Cons (iand e h)) (hca₁ : Cons (iand a₁ h)) (hca₂ : Cons (iand a₂ h)) :
    PrI a₁ (iand e h) / PrI a₂ (iand e h) = (p₁ / p₂) * (c₁ / c₂) := by
  have k := ratio_38 a₁ a₂ e h hceh hca₁ hca₂
  rw [hp₁, hp₂, hc₁, hc₂] at k
  exact k

/-- (p₁ ÷ p₂) . (c₁ ÷ c₂) = c₁p₁ ÷ c₂p₂ (ratio_from_38 と ratio_data_only の右辺は同じ値)。 -/
theorem ratio_shape (c₁ c₂ p₁ p₂ : ℝ) : (p₁ / p₂) * (c₁ / c₂) = c₁ * p₁ / (c₂ * p₂) := by
  rw [div_mul_div_comm, mul_comm p₁ c₁, mul_comm p₂ c₂]

/-- **A2 (分母を払った形)**: a₁/eh . (c₂p₂) = a₂/eh . (c₁p₁)。但し書きは一つも要らない
(Def. X の両形だけ)。 -/
theorem ratio_cross (a₁ a₂ e h : IProp) :
    PrI a₁ (iand e h) * (PrI a₂ h * PrI e (iand a₂ h))
      = PrI a₂ (iand e h) * (PrI a₁ h * PrI e (iand a₁ h)) := by
  have k1 := inv_mul a₁ e h
  have k2 := inv_mul a₂ e h
  linear_combination (-(PrI a₁ (iand e h))) * k2 + PrI a₂ (iand e h) * k1

/-- 分子 c_r p_r が 0 でなければ u ≠ 0 (u ⩾ ea_r/h = c_r p_r; Def. IX、Def. X 左形、範囲)。 -/
theorem u_ne_zero_of_cp (a e h : IProp) (hcp : PrI a h * PrI e (iand a h) ≠ 0) :
    PrI e h ≠ 0 := by
  have s := def_IX_i e a h
  have x := def_X_left_i e a h
  have l1 := ax_range_lo_i (iand e (inot a)) h
  have l2 := ax_range_lo_i (iand e a) h
  have hne : PrI (iand e a) h ≠ 0 := by
    rw [x, mul_comm]
    exact hcp
  have hpos : 0 < PrI (iand e a) h := lt_of_le_of_ne l2 (Ne.symm hne)
  exact (by linarith : 0 < PrI e h).ne'

/-- 逆確率 (DataI の形): u ≠ 0 のとき a_r/eh = c_r p_r/u (th_17_56_l018_i)。 -/
theorem inverse_eq_i {a₁ a₂ e h : IProp} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataI a₁ a₂ e h c₁ c₂ p₁ p₂) (hu0 : PrI e h ≠ 0) :
    PrI a₁ (iand e h) = c₁ * p₁ / PrI e h ∧ PrI a₂ (iand e h) = c₂ * p₂ / PrI e h :=
  th_17_56_l018_i a₁ a₂ e h c₁ c₂ p₁ p₂ _ hd.hc₁ hd.hc₂ hd.hp₁ hd.hp₂ rfl hu0

/-! ## § 2 違う所 (B): 分母 u を決めるもの (KeynesI 担体) -/

/-- **(38.1) (folio 148–149)** If a₁/h = p₁, a₂/h = p₂, b/a₁h = q₁, b/a₂h = q₂, and
a₁/bh + a₂/bh = 1, then a₁/bh = p₁q₁/(p₁q₁ + p₂q₂) and a₂/bh = p₂q₂/(p₁q₁ + p₂q₂)。phase10k の
th_14_r112 (台帳 ch14-106〜112) と同じ文を phase16a の公理の上で述べたもの (付属ファイルが文の
一致を検査する)。 -/
theorem bayes_38_1 (a₁ a₂ b h : IProp) (p₁ p₂ q₁ q₂ : ℝ)
    (hp₁ : PrI a₁ h = p₁) (hp₂ : PrI a₂ h = p₂)
    (hq₁ : PrI b (iand a₁ h) = q₁) (hq₂ : PrI b (iand a₂ h) = q₂)
    (hsum : PrI a₁ (iand b h) + PrI a₂ (iand b h) = 1) (hcb : Cons (iand b h)) :
    PrI a₁ (iand b h) = p₁ * q₁ / (p₁ * q₁ + p₂ * q₂) ∧
      PrI a₂ (iand b h) = p₂ * q₂ / (p₁ * q₁ + p₂ * q₂) := by
  have hb := cons_of_pos_src b h hcb
  have k₁ : PrI a₁ (iand b h) * PrI b h = p₁ * q₁ := by
    rw [inv_mul a₁ b h, hq₁, hp₁]
    ring
  have k₂ : PrI a₂ (iand b h) * PrI b h = p₂ * q₂ := by
    rw [inv_mul a₂ b h, hq₂, hp₂]
    ring
  have hB : PrI b h = p₁ * q₁ + p₂ * q₂ := by
    linear_combination k₁ + k₂ - PrI b h * hsum
  rw [← hB]
  exact ⟨by rw [eq_div_iff hb]; exact k₁, by rw [eq_div_iff hb]; exact k₂⟩

/-- **B7 ((38.1) の前件は挑戦問題では z = 0)**: Cons h、e/h ≠ 0、e/ā₁ā₂h = 0 のとき、
a₁/eh + a₂/eh = 1 ⇔ a₁a₂/eh = 0 (ch17-016・017: a₁/eh + a₂/eh = 1 + a₁a₂/eh)。 -/
theorem sum_one_iff_z_zero (a₁ a₂ e h : IProp) (hc : Cons h) (hu0 : PrI e h ≠ 0)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    PrI a₁ (iand e h) + PrI a₂ (iand e h) = 1 ↔ PrI (iand a₁ a₂) (iand e h) = 0 := by
  have hceh := cons_of_pos e h hu0 hc
  have h016 := th_17_56_l016_i a₁ a₂ e h hc hu0 hexh
  have h017 := th_17_56_l017_i a₁ a₂ e h hceh h016
  constructor <;> intro k <;> linarith

/-- **B3・B7 (z = 0 のとき (38.1) の形)**: 挑戦問題の与件に z = a₁a₂/eh = 0 を足すと、(38.1) が
そのまま当てはまり、a_r/eh = c_r p_r/(c₁p₁ + c₂p₂)。 -/
theorem inverse_of_z_zero (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) (hu0 : PrI e h ≠ 0)
    (hz0 : PrI (iand a₁ a₂) (iand e h) = 0) :
    PrI a₁ (iand e h) = c₁ * p₁ / (c₁ * p₁ + c₂ * p₂) ∧
      PrI a₂ (iand e h) = c₂ * p₂ / (c₁ * p₁ + c₂ * p₂) :=
  bayes_38_1 a₁ a₂ e h c₁ c₂ p₁ p₂ hc₁ hc₂ hp₁ hp₂
    ((sum_one_iff_z_zero a₁ a₂ e h hc hu0 hexh).mpr hz0) (cons_of_pos e h hu0 hc)

/-- **B3 (排反ならば z = 0)**: a₁a₂/h = 0 かつ e/h ≠ 0 ならば a₁a₂/eh = 0。これも反転の一段で、
Def. X の両形だけから出る (a₁a₂/eh . e/h = e/a₁a₂h . a₁a₂/h = 0)。 -/
theorem z_zero_of_excl (a₁ a₂ e h : IProp) (hu0 : PrI e h ≠ 0)
    (hexcl : PrI (iand a₁ a₂) h = 0) : PrI (iand a₁ a₂) (iand e h) = 0 := by
  have k := inv_mul (iand a₁ a₂) e h
  rw [hexcl, mul_zero] at k
  exact (mul_eq_zero.mp k).resolve_right hu0

/-- **B3 ((38.1) の形に戻る条件 (1): 原因が排反)**: 挑戦問題の与件に a₁a₂/h = 0 を足すと、
u = c₁p₁ + c₂p₂ (ch17-004、th_17_56_l004_i) で、u ≠ 0 のとき a_r/eh = c_r p_r/(c₁p₁ + c₂p₂)。
仮説が排反で、事象のもとで尽くされている場合の (38.1) の形である。 -/
theorem excl_inverse_i (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0)
    (hexcl : PrI (iand a₁ a₂) h = 0) (hu0 : u ≠ 0) :
    u = c₁ * p₁ + c₂ * p₂
      ∧ PrI a₁ (iand e h) = c₁ * p₁ / (c₁ * p₁ + c₂ * p₂)
      ∧ PrI a₂ (iand e h) = c₂ * p₂ / (c₁ * p₁ + c₂ * p₂) := by
  have hsum := th_17_56_l004_i a₁ a₂ e h c₁ c₂ p₁ p₂ u hc hc₁ hc₂ hp₁ hp₂ hu hexh hexcl
  obtain ⟨k1, k2⟩ := th_17_56_l018_i a₁ a₂ e h c₁ c₂ p₁ p₂ u hc₁ hc₂ hp₁ hp₂ hu hu0
  rw [hsum] at k1 k2
  exact ⟨hsum, k1, k2⟩

/-- **B7 (逆確率は (38.1) の値の (1 + z) 倍)**: 挑戦問題の与件のもとで (u ≠ 0)、
a_r/eh = c_r p_r/(c₁p₁ + c₂p₂) . (1 + z)、z = a₁a₂/eh (ch17-018 と ch17-019)。 -/
theorem inverse_with_z (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u z : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hz : PrI (iand a₁ a₂) (iand e h) = z)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) (hu0 : u ≠ 0) :
    PrI a₁ (iand e h) = c₁ * p₁ / (c₁ * p₁ + c₂ * p₂) * (1 + z)
      ∧ PrI a₂ (iand e h) = c₂ * p₂ / (c₁ * p₁ + c₂ * p₂) * (1 + z) := by
  have h019 := th_17_56_l019_i a₁ a₂ e h c₁ c₂ p₁ p₂ u z hc hc₁ hc₂ hp₁ hp₂ hu hz hexh hu0
  obtain ⟨k1, k2⟩ := th_17_56_l018_i a₁ a₂ e h c₁ c₂ p₁ p₂ u hc₁ hc₂ hp₁ hp₂ hu hu0
  rw [k1, k2]
  rw [h019]
  exact ⟨by rw [div_div_eq_mul_div, div_mul_eq_mul_div],
    by rw [div_div_eq_mul_div, div_mul_eq_mul_div]⟩

/-- **B4 (全確率の式)**: Cons h のとき e/h = a/h . e/ah + (1 − a/h) . e/āh (Def. IX、Def. X 左形、
補完律 (1))。 -/
theorem total_prob_i (a e h : IProp) (hc : Cons h) :
    PrI e h = PrI a h * PrI e (iand a h) + (1 - PrI a h) * PrI e (iand (inot a) h) := by
  have s := def_IX_i e a h
  have x1 := def_X_left_i e a h
  have x2 := def_X_left_i e (inot a) h
  have n := th_13_1_i a h hc
  rw [show PrI (inot a) h = 1 - PrI a h by linarith] at x2
  linear_combination x1 + x2 - s

/-- **B4 ((38.1) の形に戻る条件 (2): 二分割 {a₁, ā₁} で e/ā₁h = q が与えられている)**:
u = c₁p₁ + (1 − c₁)q、u ≠ 0 のとき a₁/eh = c₁p₁/(c₁p₁ + (1 − c₁)q)。第二の原因 a₂ も与件
e/ā₁ā₂h = 0 も使わない。 -/
theorem bayes_two_i (a₁ e h : IProp) (c₁ p₁ q u : ℝ) (hc : Cons h) (hc₁ : PrI a₁ h = c₁)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hq : PrI e (iand (inot a₁) h) = q) (hu : PrI e h = u)
    (hu0 : u ≠ 0) :
    u = c₁ * p₁ + (1 - c₁) * q ∧ PrI a₁ (iand e h) = c₁ * p₁ / (c₁ * p₁ + (1 - c₁) * q) := by
  have t := total_prob_i a₁ e h hc
  rw [hc₁, hp₁, hq, hu] at t
  have b := th_14_38_full_i a₁ e h (by rw [hu]; exact hu0)
  rw [hp₁, hc₁, hu] at b
  exact ⟨t, by rw [b, ← t, mul_comm p₁ c₁]⟩

/-- **B4 (q の限界)**: 挑戦問題の与件のもとで (c₁ < 1)、q = e/ā₁h は qLo ⩽ q ⩽ qHi。 -/
theorem q_limits_i {a₁ a₂ e h : IProp} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataI a₁ a₂ e h c₁ c₂ p₁ p₂) (hc₁' : c₁ < 1) :
    qLo c₁ c₂ p₁ p₂ ≤ PrI e (iand (inot a₁) h) ∧ PrI e (iand (inot a₁) h) ≤ qHi c₁ c₂ p₁ p₂ := by
  have t := total_prob_i a₁ e h hd.cons
  rw [hd.hc₁, hd.hp₁] at t
  obtain ⟨i1, i2⟩ := GT12.interval_i hd
  rw [t] at i1 i2
  exact (q_range_iff hc₁').mp ⟨i1, i2⟩

/-- **B6 (逆確率の限界)**: 挑戦問題の与件のもとで (u ≠ 0)、c₁p₁/U ⩽ a₁/eh ⩽ c₁p₁/L
(L・U は (56.1) の下限・上限)。 -/
theorem inverse_limits_i {a₁ a₂ e h : IProp} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataI a₁ a₂ e h c₁ c₂ p₁ p₂) (hu0 : PrI e h ≠ 0) :
    c₁ * p₁ / GT12.U c₁ c₂ p₁ p₂ ≤ PrI a₁ (iand e h)
      ∧ PrI a₁ (iand e h) ≤ c₁ * p₁ / GT12.L c₁ c₂ p₁ p₂ := by
  obtain ⟨i1, i2⟩ := GT12.interval_i hd
  have hN : 0 ≤ c₁ * p₁ := by
    rw [← hd.hc₁, ← hd.hp₁]
    exact mul_nonneg (ax_range_lo_i _ _) (ax_range_lo_i _ _)
  rw [(inverse_eq_i hd hu0).1]
  exact div_limits hN (hN.trans (cp₁_le_L _ _ _ _))
    (fun h0 => le_antisymm (by rw [← h0]; exact cp₁_le_L _ _ _ _) hN) i1 i2 hu0

/-- **B7 (u と z の関係、分母を払った形)**: 挑戦問題の与件のもとで u(1 + z) = c₁p₁ + c₂p₂
(ch17-019 の分母を払った形。u ≠ 0 は要らない: ch17-022 u = c₁p₁ + c₂p₂ − y と ch17-021 y = uz)。 -/
theorem u_mul_one_add_z {a₁ a₂ e h : IProp} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataI a₁ a₂ e h c₁ c₂ p₁ p₂) :
    PrI e h * (1 + PrI (iand a₁ a₂) (iand e h)) = c₁ * p₁ + c₂ * p₂ := by
  have h022 := th_17_56_l022_i a₁ a₂ e h c₁ c₂ p₁ p₂ _ _ hd.cons hd.hc₁ hd.hc₂ hd.hp₁ hd.hp₂
    rfl rfl hd.hexh
  have y := def_X_right_i e (iand a₁ a₂) h
  linear_combination h022 - y

/-- **B7 (z の値)**: u ≠ 0 のとき z = (c₁p₁ + c₂p₂)/u − 1。 -/
theorem z_formula_i {a₁ a₂ e h : IProp} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataI a₁ a₂ e h c₁ c₂ p₁ p₂) (hu0 : PrI e h ≠ 0) :
    PrI (iand a₁ a₂) (iand e h) = (c₁ * p₁ + c₂ * p₂) / PrI e h - 1 := by
  have k := u_mul_one_add_z hd
  rw [eq_sub_iff_add_eq, eq_div_iff hu0]
  linear_combination k

/-- **B7 (z の限界)**: 挑戦問題の与件のもとで (u ≠ 0)、
(c₁p₁ + c₂p₂)/U − 1 ⩽ z ⩽ (c₁p₁ + c₂p₂)/L − 1。 -/
theorem z_limits_i {a₁ a₂ e h : IProp} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataI a₁ a₂ e h c₁ c₂ p₁ p₂) (hu0 : PrI e h ≠ 0) :
    (c₁ * p₁ + c₂ * p₂) / GT12.U c₁ c₂ p₁ p₂ - 1 ≤ PrI (iand a₁ a₂) (iand e h)
      ∧ PrI (iand a₁ a₂) (iand e h) ≤ (c₁ * p₁ + c₂ * p₂) / GT12.L c₁ c₂ p₁ p₂ - 1 := by
  obtain ⟨i1, i2⟩ := GT12.interval_i hd
  have hN1 : 0 ≤ c₁ * p₁ := by
    rw [← hd.hc₁, ← hd.hp₁]
    exact mul_nonneg (ax_range_lo_i _ _) (ax_range_lo_i _ _)
  have hN2 : 0 ≤ c₂ * p₂ := by
    rw [← hd.hc₂, ← hd.hp₂]
    exact mul_nonneg (ax_range_lo_i _ _) (ax_range_lo_i _ _)
  obtain ⟨j1, j2⟩ := div_limits (add_nonneg hN1 hN2) (hN1.trans (cp₁_le_L _ _ _ _))
    (fun h0 => by
      obtain ⟨a, b⟩ := cp_zero_of_L_zero hN1 hN2 h0
      rw [a, b, add_zero]) i1 i2 hu0
  rw [z_formula_i hd hu0]
  exact ⟨by linarith, by linarith⟩

/-- **B7 (z = 0 ⇔ u が和に等しい)**: u ≠ 0 のとき、z = 0 ⇔ u = c₁p₁ + c₂p₂。 -/
theorem z_zero_iff_u_eq_sum {a₁ a₂ e h : IProp} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataI a₁ a₂ e h c₁ c₂ p₁ p₂) (hu0 : PrI e h ≠ 0) :
    PrI (iand a₁ a₂) (iand e h) = 0 ↔ PrI e h = c₁ * p₁ + c₂ * p₂ := by
  have k := u_mul_one_add_z hd
  constructor
  · intro h0
    rw [h0, add_zero, mul_one] at k
    exact k
  · intro hs
    have hz : PrI e h * PrI (iand a₁ a₂) (iand e h) = 0 := by linear_combination k - hs
    exact (mul_eq_zero.mp hz).resolve_left hu0

/-- **B8 (排反の場合は下の端)**: 挑戦問題の与件に a₁a₂/h = 0 を足すと (u ≠ 0)、U は和で決まり、
逆確率 a₁/eh は限界の下の端 c₁p₁/U に等しい。 -/
theorem excl_is_lower_end_i {a₁ a₂ e h : IProp} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataI a₁ a₂ e h c₁ c₂ p₁ p₂) (hexcl : PrI (iand a₁ a₂) h = 0)
    (hu0 : PrI e h ≠ 0) :
    GT12.U c₁ c₂ p₁ p₂ = c₁ * p₁ + c₂ * p₂
      ∧ PrI a₁ (iand e h) = c₁ * p₁ / GT12.U c₁ c₂ p₁ p₂ := by
  have hsum := th_17_56_l004_i a₁ a₂ e h c₁ c₂ p₁ p₂ _ hd.cons hd.hc₁ hd.hc₂ hd.hp₁ hd.hp₂ rfl
    hd.hexh hexcl
  have hU : GT12.U c₁ c₂ p₁ p₂ = c₁ * p₁ + c₂ * p₂ :=
    le_antisymm (U_le_sum _ _ _ _) (by rw [← hsum]; exact (GT12.interval_i hd).2)
  exact ⟨hU, by rw [hU, ← hsum]; exact (inverse_eq_i hd hu0).1⟩

/-! ## § 3 公理 13 本を満たすどの構造でも (導出の向き) -/

section Generic

variable {S : Ops}

/-- 反転の一段 (構造の上): a/eh . e/h = e/ah . a/h。 -/
theorem inv_mul_s (hS : Boole.SysK S) (a e h : S.P) :
    S.pr a (S.and_ e h) * S.pr e h = S.pr e (S.and_ a h) * S.pr a h := by
  rw [← Sharp.xl_of_sysK hS a e h, Sharp.xr_of_sysK hS a e h]

/-- 逆確率 (構造の上): u ≠ 0 のとき a_r/eh = c_r p_r/u。 -/
theorem inverse_eq_s (hS : Boole.SysK S) {a₁ a₂ e h : S.P} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂) (hu0 : S.pr e h ≠ 0) :
    S.pr a₁ (S.and_ e h) = c₁ * p₁ / S.pr e h ∧ S.pr a₂ (S.and_ e h) = c₂ * p₂ / S.pr e h := by
  obtain ⟨-, rfl, rfl, rfl, rfl, -⟩ := hd
  exact ⟨by rw [eq_div_iff hu0, inv_mul_s hS a₁ e h, mul_comm],
    by rw [eq_div_iff hu0, inv_mul_s hS a₂ e h, mul_comm]⟩

/-- 比 (構造の上): u ≠ 0 のとき a₁/eh ÷ a₂/eh = c₁p₁ ÷ c₂p₂。 -/
theorem ratio_s (hS : Boole.SysK S) {a₁ a₂ e h : S.P} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂) (hu0 : S.pr e h ≠ 0) :
    S.pr a₁ (S.and_ e h) / S.pr a₂ (S.and_ e h) = c₁ * p₁ / (c₂ * p₂) := by
  obtain ⟨k1, k2⟩ := inverse_eq_s hS hd hu0
  rw [k1, k2, div_div_div_cancel_right₀ hu0]

/-- 0 < c₁p₁ ならば u > 0 (u ⩾ L ⩾ c₁p₁)。 -/
theorem u_pos_s (hS : Boole.SysK S) {a₁ a₂ e h : S.P} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂) (hcp : 0 < c₁ * p₁) : 0 < S.pr e h :=
  lt_of_lt_of_le hcp ((cp₁_le_L _ _ _ _).trans (Sharp.interval_of_dataS hS hd).1)

/-- **B6 (構造の上)**: u ≠ 0 のとき c₁p₁/U ⩽ a₁/eh ⩽ c₁p₁/L。 -/
theorem inverse_limits_s (hS : Boole.SysK S) {a₁ a₂ e h : S.P} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂) (hu0 : S.pr e h ≠ 0) :
    c₁ * p₁ / GT12.U c₁ c₂ p₁ p₂ ≤ S.pr a₁ (S.and_ e h)
      ∧ S.pr a₁ (S.and_ e h) ≤ c₁ * p₁ / GT12.L c₁ c₂ p₁ p₂ := by
  obtain ⟨i1, i2⟩ := Sharp.interval_of_dataS hS hd
  obtain ⟨k1, -, -, -, k5, -, -, -⟩ := Sharp.data_range_of_dataS hS hd
  have hN : 0 ≤ c₁ * p₁ := mul_nonneg k1 k5
  rw [(inverse_eq_s hS hd hu0).1]
  exact div_limits hN (hN.trans (cp₁_le_L _ _ _ _))
    (fun h0 => le_antisymm (by rw [← h0]; exact cp₁_le_L _ _ _ _) hN) i1 i2 hu0

/-- **B6 (ā₁ā₂h が整合な構造では下の限界に届かない場合)**: 公理 13 本と与件を満たし、ā₁ā₂h が
整合で、0 < c₁p₁ で、上限 U が 1 − c_r(1 − p_r) の側で決まる
(min(1 − c₁(1 − p₁), 1 − c₂(1 − p₂)) ⩽ c₁p₁ + c₂p₂) ならば、c₁p₁/U < a₁/eh (狭義)。 -/
theorem inverse_lower_strict (hS : Boole.SysK S) {a₁ a₂ e h : S.P} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂)
    (hcq : S.cons (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h)) (hcp : 0 < c₁ * p₁)
    (hmin : min (1 - c₁ * (1 - p₁)) (1 - c₂ * (1 - p₂)) ≤ c₁ * p₁ + c₂ * p₂) :
    c₁ * p₁ / GT12.U c₁ c₂ p₁ p₂ < S.pr a₁ (S.and_ e h) := by
  obtain ⟨s1, s2⟩ := Sharp.strict_of_cons_absent hS hd hcq
  have hu := u_pos_s hS hd hcp
  have hU : GT12.U c₁ c₂ p₁ p₂ = min (1 - c₁ * (1 - p₁)) (1 - c₂ * (1 - p₂)) := by
    unfold GT12.U
    exact min_eq_right hmin
  have huU : S.pr e h < GT12.U c₁ c₂ p₁ p₂ := by
    rw [hU]
    exact lt_min s1 s2
  rw [(inverse_eq_s hS hd hu.ne').1]
  exact (div_lt_div_iff₀ (hu.trans huU) hu).mpr (mul_lt_mul_of_pos_left huU hcp)

/-- **B4 (全確率の式、構造の上)**。 -/
theorem total_prob_s (hS : Boole.SysK S) (a e h : S.P) (hc : S.cons h) :
    S.pr e h = S.pr a h * S.pr e (S.and_ a h)
      + (1 - S.pr a h) * S.pr e (S.and_ (S.not_ a) h) := by
  have s := (Sharp.noX_of_sysK hS).def_IX e a h
  have x1 := Sharp.xl_of_sysK hS e a h
  have x2 := Sharp.xl_of_sysK hS e (S.not_ a) h
  have n := Sharp.compl_law hS a h hc
  rw [show S.pr (S.not_ a) h = 1 - S.pr a h by linarith] at x2
  linear_combination x1 + x2 - s

/-- (56) の生の分解 (構造の上; phase16a th_17_56_raw_i と同じ式): e/ā₁ā₂h = 0 ならば
e/h = ea₁/h + ea₂/h − ea₁a₂/h。 -/
theorem raw_s (hS : Boole.SysK S) (a₁ a₂ e h : S.P) (hc : S.cons h)
    (hexh : S.pr e (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h) = 0) :
    S.pr e h = S.pr (S.and_ e a₁) h + S.pr (S.and_ e a₂) h
      - S.pr (S.and_ e (S.and_ a₁ a₂)) h := by
  have hN := Sharp.noX_of_sysK hS
  have d1 := hN.def_IX e a₁ h
  have d2 := hN.def_IX (S.and_ e (S.not_ a₁)) a₂ h
  have d3 := hN.def_IX (S.and_ e a₂) a₁ h
  have z : S.pr (S.and_ e (S.and_ (S.not_ a₁) (S.not_ a₂))) h = 0 := by
    rw [Sharp.xl_of_sysK hS e (S.and_ (S.not_ a₁) (S.not_ a₂)) h, hexh, zero_mul]
  have e1 : S.pr (S.and_ (S.and_ e (S.not_ a₁)) (S.not_ a₂)) h
      = S.pr (S.and_ e (S.and_ (S.not_ a₁) (S.not_ a₂))) h :=
    Sharp.subst_taut_s hS
      (Form.conj (Form.conj (.var 0) (Form.neg (.var 1))) (Form.neg (.var 2)))
      (Form.conj (.var 0) (Form.conj (Form.neg (.var 1)) (Form.neg (.var 2))))
      (fun n => match n with | 0 => e | 1 => a₁ | _ => a₂) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
            simp [evalB, h0, h1, h2])
  have e2 : S.pr (S.and_ (S.and_ e a₂) (S.not_ a₁)) h
      = S.pr (S.and_ (S.and_ e (S.not_ a₁)) a₂) h :=
    Sharp.subst_taut_s hS
      (Form.conj (Form.conj (.var 0) (.var 2)) (Form.neg (.var 1)))
      (Form.conj (Form.conj (.var 0) (Form.neg (.var 1))) (.var 2))
      (fun n => match n with | 0 => e | 1 => a₁ | _ => a₂) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
            simp [evalB, h0, h1, h2])
  have e3 : S.pr (S.and_ (S.and_ e a₂) a₁) h = S.pr (S.and_ e (S.and_ a₁ a₂)) h :=
    Sharp.subst_taut_s hS
      (Form.conj (Form.conj (.var 0) (.var 2)) (.var 1))
      (Form.conj (.var 0) (Form.conj (.var 1) (.var 2)))
      (fun n => match n with | 0 => e | 1 => a₁ | _ => a₂) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
            simp [evalB, h0, h1, h2])
  linarith

/-- ch17-022 (構造の上): u = c₁p₁ + c₂p₂ − y、y = ea₁a₂/h。 -/
theorem sum_minus_y_s (hS : Boole.SysK S) {a₁ a₂ e h : S.P} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂) :
    S.pr e h = c₁ * p₁ + c₂ * p₂ - S.pr (S.and_ e (S.and_ a₁ a₂)) h := by
  obtain ⟨hc, rfl, rfl, rfl, rfl, hx⟩ := hd
  have r := raw_s hS a₁ a₂ e h hc hx
  have x1 := Sharp.xl_of_sysK hS e a₁ h
  have x2 := Sharp.xl_of_sysK hS e a₂ h
  linear_combination r + x1 + x2

/-- **B7 (z の値、構造の上)**: u ≠ 0 のとき z = a₁a₂/eh = (c₁p₁ + c₂p₂)/u − 1。 -/
theorem z_eq_s (hS : Boole.SysK S) {a₁ a₂ e h : S.P} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂) (hu0 : S.pr e h ≠ 0) :
    S.pr (S.and_ a₁ a₂) (S.and_ e h) = (c₁ * p₁ + c₂ * p₂) / S.pr e h - 1 := by
  have k := sum_minus_y_s hS hd
  have y := Sharp.xr_of_sysK hS e (S.and_ a₁ a₂) h
  rw [eq_sub_iff_add_eq, eq_div_iff hu0]
  linear_combination k - y

/-- a₁a₂/h ⩾ c₁ + c₂ − 1 (Cons h; Def. IX、Def. X 左形、補完律、範囲)。 -/
theorem conj_ge_s (hS : Boole.SysK S) (a₁ a₂ h : S.P) (hc : S.cons h) :
    S.pr a₁ h + S.pr a₂ h - 1 ≤ S.pr (S.and_ a₁ a₂) h := by
  have hN := Sharp.noX_of_sysK hS
  have d := hN.def_IX a₁ a₂ h
  have x := Sharp.xl_of_sysK hS a₁ (S.not_ a₂) h
  have n := Sharp.compl_law hS a₂ h hc
  have b : S.pr a₁ (S.and_ (S.not_ a₂) h) * S.pr (S.not_ a₂) h ≤ S.pr (S.not_ a₂) h :=
    mul_le_of_le_one_left (hN.range_lo _ _) (hN.range_hi _ _)
  linarith

/-- **B3 (構造の上)**: 与件に a₁a₂/h = 0 を足すと u = c₁p₁ + c₂p₂。 -/
theorem excl_sum_s (hS : Boole.SysK S) {a₁ a₂ e h : S.P} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂) (hexcl : S.pr (S.and_ a₁ a₂) h = 0) :
    S.pr e h = c₁ * p₁ + c₂ * p₂ := by
  have k := sum_minus_y_s hS hd
  have y : S.pr (S.and_ e (S.and_ a₁ a₂)) h = 0 := by
    rw [Sharp.xl_of_sysK hS e (S.and_ a₁ a₂) h, hexcl, mul_zero]
  linarith

/-- **B8 (構造の上)**: 与件に a₁a₂/h = 0 を足すと (u ≠ 0)、U は和で決まり、逆確率は
c₁p₁/(c₁p₁ + c₂p₂) で、限界の下の端 c₁p₁/U に等しい。 -/
theorem excl_is_lower_end_s (hS : Boole.SysK S) {a₁ a₂ e h : S.P} {c₁ c₂ p₁ p₂ : ℝ}
    (hd : GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂) (hexcl : S.pr (S.and_ a₁ a₂) h = 0)
    (hu0 : S.pr e h ≠ 0) :
    GT12.U c₁ c₂ p₁ p₂ = c₁ * p₁ + c₂ * p₂
      ∧ S.pr a₁ (S.and_ e h) = c₁ * p₁ / (c₁ * p₁ + c₂ * p₂)
      ∧ S.pr a₁ (S.and_ e h) = c₁ * p₁ / GT12.U c₁ c₂ p₁ p₂ := by
  have hsum := excl_sum_s hS hd hexcl
  have hU : GT12.U c₁ c₂ p₁ p₂ = c₁ * p₁ + c₂ * p₂ :=
    le_antisymm (U_le_sum _ _ _ _) (by rw [← hsum]; exact (Sharp.interval_of_dataS hS hd).2)
  have k := (inverse_eq_s hS hd hu0).1
  rw [hsum] at k
  exact ⟨hU, k, by rw [hU]; exact k⟩

end Generic

/-! ## § 4 起こる値 (構造の存在): 逆確率は与件だけでは決まらない -/

/-- 公理 13 本と (56) の与件を満たす構造で、逆確率 a₁/eh が v となるものがある。 -/
def InvRealized (c₁ c₂ p₁ p₂ v : ℝ) : Prop :=
  ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂
    ∧ S.pr a₁ (S.and_ e h) = v

/-- **B6 (逆確率の限界は狭められない)**: 0 < c₁、0 < c₂、0 < p₁ のとき、公理 13 本と与件を満たし
a₁/eh = v となる構造がある ⇔ p₁ ⩽ 1、p₂ ⩽ 1、L ⩽ U、かつ c₁p₁/U ⩽ v ⩽ c₁p₁/L。 -/
theorem inverse_realized_iff {c₁ c₂ p₁ p₂ v : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp₁ : 0 < p₁) :
    InvRealized c₁ c₂ p₁ p₂ v
      ↔ (p₁ ≤ 1 ∧ p₂ ≤ 1 ∧ GT12.L c₁ c₂ p₁ p₂ ≤ GT12.U c₁ c₂ p₁ p₂
          ∧ c₁ * p₁ / GT12.U c₁ c₂ p₁ p₂ ≤ v ∧ v ≤ c₁ * p₁ / GT12.L c₁ c₂ p₁ p₂) := by
  have hN : 0 < c₁ * p₁ := mul_pos hc₁ hp₁
  have hLpos : 0 < GT12.L c₁ c₂ p₁ p₂ := lt_of_lt_of_le hN (cp₁_le_L _ _ _ _)
  constructor
  · rintro ⟨S, a₁, a₂, e, h, hS, hD, rfl⟩
    obtain ⟨i1, i2⟩ := Sharp.interval_of_dataS hS hD
    obtain ⟨-, -, -, -, -, k6, -, k8⟩ := Sharp.data_range_of_dataS hS hD
    obtain ⟨j1, j2⟩ := inverse_limits_s hS hD (lt_of_lt_of_le hLpos i1).ne'
    exact ⟨k6, k8, i1.trans i2, j1, j2⟩
  · rintro ⟨h1, h2, hLU, h3, h4⟩
    have hUpos : 0 < GT12.U c₁ c₂ p₁ p₂ := lt_of_lt_of_le hLpos hLU
    have hv : 0 < v := lt_of_lt_of_le (div_pos hN hUpos) h3
    have hL : GT12.L c₁ c₂ p₁ p₂ ≤ c₁ * p₁ / v := by
      rw [le_div_iff₀ hv]
      exact (mul_comm _ _).trans_le ((le_div_iff₀ hLpos).mp h4)
    have hU : c₁ * p₁ / v ≤ GT12.U c₁ c₂ p₁ p₂ := by
      rw [div_le_iff₀ hv]
      exact ((div_le_iff₀ hUpos).mp h3).trans_eq (mul_comm _ _)
    obtain ⟨S, a₁, a₂, e, h, hS, hD, hu⟩ := Sharp.every_value_realized hc₁ hc₂ h1 h2 hL hU
    refine ⟨S, a₁, a₂, e, h, hS, hD, ?_⟩
    have hu0 : S.pr e h ≠ 0 := by
      rw [hu]
      exact (div_pos hN hv).ne'
    rw [(inverse_eq_s hS hD hu0).1, hu, div_div_eq_mul_div, mul_div_cancel_left₀ v hN.ne']

/-- **B5 (挑戦問題の与件だけでは逆確率は決まらない)**: 0 < c₁、0 < c₂、0 < p₁、p₁ ⩽ 1、p₂ ⩽ 1 で
区間 (56.1) が一点でなければ (L < U)、同じ与件を満たす二つの構造で a₁/eh の値が違う
(c₁p₁/U と c₁p₁/L)。 -/
theorem inverse_not_determined {c₁ c₂ p₁ p₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp₁ : 0 < p₁)
    (hp₁' : p₁ ≤ 1) (hp₂' : p₂ ≤ 1) (hLU : GT12.L c₁ c₂ p₁ p₂ < GT12.U c₁ c₂ p₁ p₂) :
    InvRealized c₁ c₂ p₁ p₂ (c₁ * p₁ / GT12.U c₁ c₂ p₁ p₂)
      ∧ InvRealized c₁ c₂ p₁ p₂ (c₁ * p₁ / GT12.L c₁ c₂ p₁ p₂)
      ∧ c₁ * p₁ / GT12.U c₁ c₂ p₁ p₂ < c₁ * p₁ / GT12.L c₁ c₂ p₁ p₂ := by
  have hN : 0 < c₁ * p₁ := mul_pos hc₁ hp₁
  have hLpos : 0 < GT12.L c₁ c₂ p₁ p₂ := lt_of_lt_of_le hN (cp₁_le_L _ _ _ _)
  have hUpos : 0 < GT12.U c₁ c₂ p₁ p₂ := hLpos.trans hLU
  have hlt : c₁ * p₁ / GT12.U c₁ c₂ p₁ p₂ < c₁ * p₁ / GT12.L c₁ c₂ p₁ p₂ :=
    (div_lt_div_iff₀ hUpos hLpos).mpr (mul_lt_mul_of_pos_left hLU hN)
  exact ⟨(inverse_realized_iff hc₁ hc₂ hp₁).mpr ⟨hp₁', hp₂', hLU.le, le_refl _, hlt.le⟩,
    (inverse_realized_iff hc₁ hc₂ hp₁).mpr ⟨hp₁', hp₂', hLU.le, hlt.le, le_refl _⟩, hlt⟩

/-- **A2 と B5 を同じ二つの構造で**: c₁ = c₂ = p₁ = p₂ = 1/2 の与件を満たす二つの構造で、逆確率
a₁/eh は 1 と 1/2 で違うが、比 a₁/eh ÷ a₂/eh はどちらも 1 (= c₁p₁ ÷ c₂p₂)。 -/
theorem half_same_ratio_different_inverse :
    (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S
        ∧ GT12.DataS S a₁ a₂ e h (1/2) (1/2) (1/2) (1/2)
        ∧ S.pr a₁ (S.and_ e h) = 1 ∧ S.pr a₁ (S.and_ e h) / S.pr a₂ (S.and_ e h) = 1)
    ∧ (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S
        ∧ GT12.DataS S a₁ a₂ e h (1/2) (1/2) (1/2) (1/2)
        ∧ S.pr a₁ (S.and_ e h) = 1/2 ∧ S.pr a₁ (S.and_ e h) / S.pr a₂ (S.and_ e h) = 1) := by
  obtain ⟨⟨S, a₁, a₂, e, h, hS, hD, hu⟩, ⟨S', a₁', a₂', e', h', hS', hD', hu'⟩⟩ :=
    Sharp.half_endpoints_realized
  have hu0 : S.pr e h ≠ 0 := by rw [hu]; norm_num
  have hu0' : S'.pr e' h' ≠ 0 := by rw [hu']; norm_num
  refine ⟨⟨S, a₁, a₂, e, h, hS, hD, ?_, ?_⟩, ⟨S', a₁', a₂', e', h', hS', hD', ?_, ?_⟩⟩
  · rw [(inverse_eq_s hS hD hu0).1, hu]; norm_num
  · rw [ratio_s hS hD hu0]; norm_num
  · rw [(inverse_eq_s hS' hD' hu0').1, hu']; norm_num
  · rw [ratio_s hS' hD' hu0']; norm_num

/-- **B6 (下の限界は、ā₁ā₂h が整合な構造では U が和で決まるときにだけ届く)**: 0 < c₁、0 < c₂、
0 < p₁ で与件が範囲内のとき、公理 13 本と与件を満たし、ā₁ā₂h が整合で a₁/eh = c₁p₁/U となる構造が
ある ⇔ c₁p₁ + c₂p₂ < 1 − c₁(1 − p₁) かつ c₁p₁ + c₂p₂ < 1 − c₂(1 − p₂) (`Sharp.SumStrict`)。 -/
theorem inverse_lower_end_cons_iff {c₁ c₂ p₁ p₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hp₁ : 0 < p₁) (hd : Boole.Data c₁ c₂ p₁ p₂) :
    (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂
        ∧ S.pr a₁ (S.and_ e h) = c₁ * p₁ / GT12.U c₁ c₂ p₁ p₂
        ∧ S.cons (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h))
      ↔ Sharp.SumStrict c₁ c₂ p₁ p₂ := by
  have hN : 0 < c₁ * p₁ := mul_pos hc₁ hp₁
  constructor
  · rintro ⟨S, a₁, a₂, e, h, hS, hD, hv, hcq⟩
    have hu := u_pos_s hS hD hN
    have hUpos : 0 < GT12.U c₁ c₂ p₁ p₂ := lt_of_lt_of_le hu (Sharp.interval_of_dataS hS hD).2
    rw [(inverse_eq_s hS hD hu.ne').1, div_eq_div_iff hu.ne' hUpos.ne', mul_right_inj' hN.ne'] at hv
    exact Sharp.sumStrict_of_cons_upper hS hD hcq hv.symm
  · intro hs
    obtain ⟨S, a₁, a₂, e, h, hS, hD, hu, hcq⟩ := (Sharp.upper_cons_iff hc₁ hc₂).mpr ⟨hd, hs⟩
    refine ⟨S, a₁, a₂, e, h, hS, hD, ?_, hcq⟩
    have hupos := u_pos_s hS hD hN
    rw [(inverse_eq_s hS hD hupos.ne').1, hu]

/-- **B6 (ā₁ā₂h が整合な構造で起こる逆確率)**: 0 < c₁、0 < c₂、0 < p₁ のとき、公理 13 本と与件を
満たし、ā₁ā₂h が整合で a₁/eh = v となる構造がある ⇔ inverse_realized_iff の条件に加えて
c₁p₁ < v(1 − c₁(1 − p₁)) かつ c₁p₁ < v(1 − c₂(1 − p₂)) (u = c₁p₁/v < 1 − c_r(1 − p_r) の分母を
払った形)。 -/
theorem inverse_realized_cons_iff {c₁ c₂ p₁ p₂ v : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hp₁ : 0 < p₁) :
    (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂
        ∧ S.pr a₁ (S.and_ e h) = v
        ∧ S.cons (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h))
      ↔ (p₁ ≤ 1 ∧ p₂ ≤ 1 ∧ GT12.L c₁ c₂ p₁ p₂ ≤ GT12.U c₁ c₂ p₁ p₂
          ∧ c₁ * p₁ / GT12.U c₁ c₂ p₁ p₂ ≤ v ∧ v ≤ c₁ * p₁ / GT12.L c₁ c₂ p₁ p₂
          ∧ c₁ * p₁ < v * (1 - c₁ * (1 - p₁)) ∧ c₁ * p₁ < v * (1 - c₂ * (1 - p₂))) := by
  have hN : 0 < c₁ * p₁ := mul_pos hc₁ hp₁
  have hLpos : 0 < GT12.L c₁ c₂ p₁ p₂ := lt_of_lt_of_le hN (cp₁_le_L _ _ _ _)
  constructor
  · rintro ⟨S, a₁, a₂, e, h, hS, hD, rfl, hcq⟩
    obtain ⟨k1, k2, k3, k4, k5⟩ :=
      (inverse_realized_iff hc₁ hc₂ hp₁).mp ⟨S, a₁, a₂, e, h, hS, hD, rfl⟩
    obtain ⟨s1, s2⟩ := Sharp.strict_of_cons_absent hS hD hcq
    have hu := u_pos_s hS hD hN
    refine ⟨k1, k2, k3, k4, k5, ?_, ?_⟩
    · rw [(inverse_eq_s hS hD hu.ne').1, div_mul_eq_mul_div, lt_div_iff₀ hu]
      exact mul_lt_mul_of_pos_left s1 hN
    · rw [(inverse_eq_s hS hD hu.ne').1, div_mul_eq_mul_div, lt_div_iff₀ hu]
      exact mul_lt_mul_of_pos_left s2 hN
  · rintro ⟨h1, h2, hLU, h3, h4, h5, h6⟩
    have hUpos : 0 < GT12.U c₁ c₂ p₁ p₂ := lt_of_lt_of_le hLpos hLU
    have hv : 0 < v := lt_of_lt_of_le (div_pos hN hUpos) h3
    have hL : GT12.L c₁ c₂ p₁ p₂ ≤ c₁ * p₁ / v := by
      rw [le_div_iff₀ hv]
      exact (mul_comm _ _).trans_le ((le_div_iff₀ hLpos).mp h4)
    have hU : c₁ * p₁ / v ≤ GT12.U c₁ c₂ p₁ p₂ := by
      rw [div_le_iff₀ hv]
      exact ((div_le_iff₀ hUpos).mp h3).trans_eq (mul_comm _ _)
    have hs₁ : c₁ * p₁ / v < 1 - c₁ * (1 - p₁) := by
      rw [div_lt_iff₀ hv]
      linarith
    have hs₂ : c₁ * p₁ / v < 1 - c₂ * (1 - p₂) := by
      rw [div_lt_iff₀ hv]
      linarith
    obtain ⟨S, a₁, a₂, e, h, hS, hD, hu, hcq⟩ :=
      Sharp.every_value_realized_cons hc₁ hc₂ h1 h2 hL hU hs₁ hs₂
    refine ⟨S, a₁, a₂, e, h, hS, hD, ?_, hcq⟩
    have hu0 : S.pr e h ≠ 0 := by
      rw [hu]
      exact (div_pos hN hv).ne'
    rw [(inverse_eq_s hS hD hu0).1, hu, div_div_eq_mul_div, mul_div_cancel_left₀ v hN.ne']

/-- **B4 (q = e/ā₁h がとりうる範囲)**: 0 < c₁ < 1、0 < c₂ のとき、公理 13 本と挑戦問題の与件を
満たし e/ā₁h = q となる構造がある ⇔ p₁ ⩽ 1、p₂ ⩽ 1、かつ qLo ⩽ q ⩽ qHi。 -/
theorem q_realized_iff {c₁ c₂ p₁ p₂ q : ℝ} (hc₁ : 0 < c₁) (hc₁' : c₁ < 1) (hc₂ : 0 < c₂) :
    (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂
        ∧ S.pr e (S.and_ (S.not_ a₁) h) = q)
      ↔ (p₁ ≤ 1 ∧ p₂ ≤ 1 ∧ qLo c₁ c₂ p₁ p₂ ≤ q ∧ q ≤ qHi c₁ c₂ p₁ p₂) := by
  constructor
  · rintro ⟨S, a₁, a₂, e, h, hS, hD, rfl⟩
    obtain ⟨i1, i2⟩ := Sharp.interval_of_dataS hS hD
    obtain ⟨-, -, -, -, -, k6, -, k8⟩ := Sharp.data_range_of_dataS hS hD
    have t := total_prob_s hS a₁ e h hD.1
    rw [hD.2.1, hD.2.2.2.1] at t
    rw [t] at i1 i2
    exact ⟨k6, k8, (q_range_iff hc₁').mp ⟨i1, i2⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨i1, i2⟩ := (q_range_iff hc₁').mpr ⟨h3, h4⟩
    obtain ⟨S, a₁, a₂, e, h, hS, hD, hu⟩ := Sharp.every_value_realized hc₁ hc₂ h1 h2 i1 i2
    refine ⟨S, a₁, a₂, e, h, hS, hD, ?_⟩
    have t := total_prob_s hS a₁ e h hD.1
    rw [hD.2.1, hD.2.2.2.1, hu] at t
    have h1c : (1 - c₁) ≠ 0 := by linarith
    have : (1 - c₁) * S.pr e (S.and_ (S.not_ a₁) h) = (1 - c₁) * q := by linarith
    exact mul_left_cancel₀ h1c this

/-- **B7 (z の限界は狭められない)**: 0 < c₁、0 < c₂、0 < p₁ のとき、公理 13 本と与件を満たし
a₁a₂/eh = z となる構造がある ⇔ p₁ ⩽ 1、p₂ ⩽ 1、L ⩽ U、かつ
(c₁p₁ + c₂p₂)/U − 1 ⩽ z ⩽ (c₁p₁ + c₂p₂)/L − 1。 -/
theorem z_realized_iff {c₁ c₂ p₁ p₂ z : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp₁ : 0 < p₁) :
    (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂
        ∧ S.pr (S.and_ a₁ a₂) (S.and_ e h) = z)
      ↔ (p₁ ≤ 1 ∧ p₂ ≤ 1 ∧ GT12.L c₁ c₂ p₁ p₂ ≤ GT12.U c₁ c₂ p₁ p₂
          ∧ (c₁ * p₁ + c₂ * p₂) / GT12.U c₁ c₂ p₁ p₂ - 1 ≤ z
          ∧ z ≤ (c₁ * p₁ + c₂ * p₂) / GT12.L c₁ c₂ p₁ p₂ - 1) := by
  have hN : 0 < c₁ * p₁ := mul_pos hc₁ hp₁
  have hLpos : 0 < GT12.L c₁ c₂ p₁ p₂ := lt_of_lt_of_le hN (cp₁_le_L _ _ _ _)
  constructor
  · rintro ⟨S, a₁, a₂, e, h, hS, hD, rfl⟩
    obtain ⟨i1, i2⟩ := Sharp.interval_of_dataS hS hD
    obtain ⟨k1, -, k3, -, k5, k6, k7, k8⟩ := Sharp.data_range_of_dataS hS hD
    have hu0 : S.pr e h ≠ 0 := (lt_of_lt_of_le hLpos i1).ne'
    obtain ⟨j1, j2⟩ := div_limits (add_nonneg hN.le (mul_nonneg k3 k7)) hLpos.le
      (fun h0 => absurd h0 hLpos.ne') i1 i2 hu0
    rw [z_eq_s hS hD hu0]
    exact ⟨k6, k8, i1.trans i2, by linarith, by linarith⟩
  · rintro ⟨h1, h2, hLU, h3, h4⟩
    have hUpos : 0 < GT12.U c₁ c₂ p₁ p₂ := lt_of_lt_of_le hLpos hLU
    have hs : 0 < c₁ * p₁ + c₂ * p₂ := lt_of_lt_of_le hUpos (U_le_sum _ _ _ _)
    have hz : -1 < z := by
      have := div_pos hs hUpos
      linarith
    obtain ⟨i1, i2⟩ := (u_z_correspondence hLpos hUpos hz).mpr ⟨h3, h4⟩
    obtain ⟨S, a₁, a₂, e, h, hS, hD, hu⟩ := Sharp.every_value_realized hc₁ hc₂ h1 h2 i1 i2
    refine ⟨S, a₁, a₂, e, h, hS, hD, ?_⟩
    have h1z : (0 : ℝ) < 1 + z := by linarith
    have hu0 : S.pr e h ≠ 0 := by
      rw [hu]
      exact (div_pos hs h1z).ne'
    rw [z_eq_s hS hD hu0, hu, div_div_eq_mul_div, mul_div_cancel_left₀ _ hs.ne']
    ring

/-! ## § 5 七つの世界のモデルでの a₁a₂/h と、排反が起こりうる与件 -/

theorem s_A₁A₂ (lam mu nu rho sig tau ups : ℝ) :
    Sharp.wsum (Sharp.w7 lam mu nu rho sig tau ups) ((Sharp.A₁ ∩ Sharp.A₂) ∩ Finset.univ)
      = lam + mu := by
  rw [Sharp.wsum7]
  simp [Sharp.w7, Sharp.A₁, Sharp.A₂]

/-- 七つの世界のモデルでは a₁a₂/h = (λ + μ) ÷ (重みの合計)。 -/
theorem m7_conj (lam mu nu rho sig tau ups : ℝ) :
    (Sharp.M7 lam mu nu rho sig tau ups).pr
        ((Sharp.M7 lam mu nu rho sig tau ups).and_ Sharp.A₁ Sharp.A₂) Finset.univ
      = (lam + mu) / (lam + mu + nu + rho + sig + tau + ups) := by
  show Sharp.wpr (Sharp.w7 lam mu nu rho sig tau ups) (Sharp.A₁ ∩ Sharp.A₂) Finset.univ = _
  unfold Sharp.wpr
  rw [s_A₁A₂, Sharp.s_univ]

/-- **B3 (排反が起こりうる与件)**: 0 < c₁、0 < c₂ のとき、公理 13 本と与件を満たし a₁a₂/h = 0 と
なる構造がある ⇔ 与件が範囲内で c₁ + c₂ ⩽ 1。 -/
theorem excl_possible_iff {c₁ c₂ p₁ p₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h c₁ c₂ p₁ p₂
        ∧ S.pr (S.and_ a₁ a₂) h = 0)
      ↔ (Boole.Data c₁ c₂ p₁ p₂ ∧ c₁ + c₂ ≤ 1) := by
  constructor
  · rintro ⟨S, a₁, a₂, e, h, hS, hD, hx⟩
    have k := conj_ge_s hS a₁ a₂ h hD.1
    rw [hD.2.1, hD.2.2.1, hx] at k
    exact ⟨Sharp.data_range_of_dataS hS hD, by linarith⟩
  · rintro ⟨⟨k1, k2, k3, k4, k5, k6, k7, k8⟩, hle⟩
    have hE : Sharp.Eqs 0 0 (c₁ * p₁) (c₁ * (1 - p₁)) (c₂ * p₂) (c₂ * (1 - p₂)) (1 - c₁ - c₂)
        (c₁ * p₁) (c₂ * p₂) (c₁ * p₁ + c₂ * p₂) c₁ c₂ := by
      unfold Sharp.Eqs
      refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
    obtain ⟨hS, hD, -, -⟩ := Sharp.seven_model (le_refl 0) (le_refl 0) (mul_nonneg k1 k5)
      (mul_nonneg k1 (by linarith)) (mul_nonneg k3 k7) (mul_nonneg k3 (by linarith))
      (by linarith) hE hc₁.ne' hc₂.ne'
    refine ⟨Sharp.M7 0 0 (c₁ * p₁) (c₁ * (1 - p₁)) (c₂ * p₂) (c₂ * (1 - p₂)) (1 - c₁ - c₂),
      Sharp.A₁, Sharp.A₂, Sharp.Ev, Finset.univ, hS, hD, ?_⟩
    rw [m7_conj]
    simp

/-! ## § 6 仮定を落とすと偽になる構造: 真理値の構造

命題 = 真偽 (Bool)、x/h := x が真なら 1、偽なら 0 (前提 h によらない)、Cons h := h が真。
公理 13 本をすべて満たす。整合でない前提 (h = 偽) の上でも x/h が 0 と限らないので、u ≠ 0 の
但し書きを落とした言明の反例になる (limits_55_sharp.lean のモデル nnOps では、整合でない前提の上の値は約定の 0)。 -/

/-- 真理値の構造。 -/
noncomputable def tvOps : Ops where
  P := Bool
  and_ := fun p q => p && q
  or_ := fun p q => p || q
  not_ := fun p => !p
  iff_ := fun p q => p == q
  tru := true
  pr := fun p _ => if p = true then 1 else 0
  cons := fun h => h = true

theorem tv_interp (env : ℕ → Bool) (f : Form) : tvOps.interp env f = evalB env f := by
  induction f with
  | var n => rfl
  | tru => rfl
  | fls => rfl
  | conj f g ihf ihg => simp only [Ops.interp]; rw [ihf, ihg]; rfl
  | disj f g ihf ihg => simp only [Ops.interp]; rw [ihf, ihg]; rfl
  | neg f ihf => simp only [Ops.interp]; rw [ihf]; rfl
  | iffF f g ihf ihg => simp only [Ops.interp]; rw [ihf, ihg]; rfl

theorem tv_sysNoX : SysNoX tvOps where
  def_IX := by
    intro (p : Bool) (q : Bool) _
    show (if (p && !q) = true then (1 : ℝ) else 0) + (if (p && q) = true then (1 : ℝ) else 0)
      = if p = true then (1 : ℝ) else 0
    cases p <;> cases q <;> simp
  def_XI := fun _ _ _ hQ H => (eq_div_iff hQ).mpr H
  range_lo := by
    intro (p : Bool) _
    show (0 : ℝ) ≤ if p = true then (1 : ℝ) else 0
    split_ifs <;> norm_num
  range_hi := by
    intro (p : Bool) _
    show (if p = true then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num
  def_VIII := by
    intro (a : Bool) (b : Bool) (h : Bool) hca hcb
    have hca' : (a && h) = true := hca
    have hcb' : (b && h) = true := hcb
    show (if (a == b) = true then (1 : ℝ) else 0) = 1
      ↔ ((if b = true then (1 : ℝ) else 0) = 1 ∧ (if a = true then (1 : ℝ) else 0) = 1)
    cases a <;> cases b <;> cases h <;> simp at hca' hcb' ⊢
  def_VIII_src := by
    intro (a : Bool) (b : Bool) _
    show (if b = true then (1 : ℝ) else 0) = 1 → (if a = true then (1 : ℝ) else 0) = 1
      → (if (a == b) = true then (1 : ℝ) else 0) = 1
    cases a <;> cases b <;> simp
  iii_taut := by
    intro f env _ _ ht
    have hi : tvOps.interp env f = true := by
      rw [tv_interp]
      exact ht env
    have key : ∀ b : Bool, b = true → (if b = true then (1 : ℝ) else 0) = 1 :=
      fun _ hb => if_pos hb
    exact key _ hi
  cons_tru := rfl
  pos_src := by
    intro (a : Bool) (h : Bool) hc
    have hc' : (a && h) = true := hc
    show (if a = true then (1 : ℝ) else 0) ≠ 0
    cases a
    · simp at hc'
    · simp
  pos := by
    intro (a : Bool) (h : Bool) hne hc
    have hne' : (if a = true then (1 : ℝ) else 0) ≠ 0 := hne
    have hc' : h = true := hc
    show (a && h) = true
    cases a
    · simp at hne'
    · simpa using hc'
  iff_taut := by
    intro f g env ht
    show tvOps.interp env f = true ↔ tvOps.interp env g = true
    rw [tv_interp, tv_interp]
    have H := ht env
    simp only [evalB, beq_iff_eq] at H
    rw [H]

/-- 真理値の構造は公理 13 本を満たす。 -/
theorem tv_sysK : Boole.SysK tvOps := by
  refine ⟨tv_sysNoX, ?_, ?_⟩
  · intro (p : Bool) (q : Bool) _
    show (if (p && q) = true then (1 : ℝ) else 0)
      = (if p = true then (1 : ℝ) else 0) * (if q = true then (1 : ℝ) else 0)
    cases p <;> cases q <;> simp
  · intro (p : Bool) (q : Bool) _
    show (if (p && q) = true then (1 : ℝ) else 0)
      = (if q = true then (1 : ℝ) else 0) * (if p = true then (1 : ℝ) else 0)
    cases p <;> cases q <;> simp

/-- ch17-018 の第 1 成分から但し書き u ≠ 0 を除いた言明 (phase16a の `Stmt56_18` から前件を
除いた形)。 -/
def StepNoProviso (S : Ops) : Prop :=
  ∀ a e h : S.P, S.pr a (S.and_ e h) = S.pr a h * S.pr e (S.and_ a h) / S.pr e h

/-- **A1 の但し書き u ≠ 0 は落とせない**: 真理値の構造 (公理 13 本を満たす) で、a := 真、
e := 偽、h := 真 とすると e/h = 0、a/eh = 1 ≠ 0 = (a/h . e/ah) ÷ (e/h)。 -/
theorem step_needs_u_ne_zero : Boole.SysK tvOps ∧ ¬ StepNoProviso tvOps := by
  refine ⟨tv_sysK, fun H => ?_⟩
  have k := H true false true
  simp [tvOps] at k

/-- A2 の比から但し書き u ≠ 0 を除いた言明。 -/
def RatioNoProviso (S : Ops) : Prop :=
  ∀ a₁ a₂ e h : S.P, S.pr a₁ (S.and_ e h) / S.pr a₂ (S.and_ e h)
    = S.pr a₁ h * S.pr e (S.and_ a₁ h) / (S.pr a₂ h * S.pr e (S.and_ a₂ h))

/-- **A2 の但し書き u ≠ 0 は落とせない**: 真理値の構造で a₁ := a₂ := 真、e := 偽、h := 真 とすると
a₁/eh ÷ a₂/eh = 1 ≠ 0 = c₁p₁ ÷ c₂p₂ (右辺は 0 ÷ 0 で、除法の約定の 0)。 -/
theorem ratio_needs_u_ne_zero : Boole.SysK tvOps ∧ ¬ RatioNoProviso tvOps := by
  refine ⟨tv_sysK, fun H => ?_⟩
  have k := H true true false true
  simp [tvOps] at k

/-- **B3 の与件 e/ā₁ā₂h = 0 は落とせない**: 真理値の構造で a₁ := a₂ := 偽、e := 真、h := 真 と
すると Cons h、a₁a₂/h = 0 だが、e/h = 1 ≠ 0 = c₁p₁ + c₂p₂。 -/
theorem excl_needs_exh :
    ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ S.cons h ∧ S.pr (S.and_ a₁ a₂) h = 0
      ∧ S.pr e h ≠ S.pr a₁ h * S.pr e (S.and_ a₁ h) + S.pr a₂ h * S.pr e (S.and_ a₂ h) := by
  refine ⟨tvOps, false, false, true, true, tv_sysK, rfl, ?_, ?_⟩
  · simp [tvOps]
  · simp [tvOps]

/-- **B6 の但し書き u ≠ 0 (存在の同値では 0 < p₁) は落とせない**: 真理値の構造で
a₁ := a₂ := 真、e := 偽、h := 真 とすると、与件 c₁ = c₂ = 1、p₁ = p₂ = 0 を満たし、e/h = 0、
L = U = 0 で、a₁/eh = 1 は上の限界 c₁p₁/L (= 0 ÷ 0 = 0) を超える。 -/
theorem limits_need_u_ne_zero :
    ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h 1 1 0 0
      ∧ S.pr e h = 0 ∧ S.pr a₁ (S.and_ e h) = 1
      ∧ ¬ (S.pr a₁ (S.and_ e h) ≤ 1 * 0 / GT12.L 1 1 0 0) := by
  refine ⟨tvOps, true, true, false, true, tv_sysK, ?_, ?_, ?_, ?_⟩
  · unfold GT12.DataS
    simp [tvOps]
  · simp [tvOps]
  · simp [tvOps]
  · simp [tvOps]

/-- 0 < p₁ を落とすと inverse_realized_iff は偽: c₁ = c₂ = 1、p₁ = p₂ = 0 で、a₁/eh = 1 となる
構造があるが、右辺 (v ⩽ c₁p₁/L = 0) は成り立たない。 -/
theorem realized_iff_needs_p_pos :
    InvRealized 1 1 0 0 1 ∧ ¬ ((1 : ℝ) ≤ 1 * 0 / GT12.L 1 1 0 0) := by
  obtain ⟨S, a₁, a₂, e, h, hS, hD, -, hv, hn⟩ := limits_need_u_ne_zero
  exact ⟨⟨S, a₁, a₂, e, h, hS, hD, hv⟩, by rw [hv] at hn; exact hn⟩

/-- **B7 の但し書き u ≠ 0 は落とせない**: limits_need_u_ne_zero と同じ構造 (c₁ = c₂ = 1、
p₁ = p₂ = 0、e/h = 0) で z = a₁a₂/eh = 1。u = 0 = c₁p₁ + c₂p₂ だが z ≠ 0 で、z は上の限界
(c₁p₁ + c₂p₂)/L − 1 (= −1) を超える (z_formula_i・z_limits_i・z_zero_iff_u_eq_sum の但し書き)。 -/
theorem z_needs_u_ne_zero :
    ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h 1 1 0 0
      ∧ S.pr e h = 1 * 0 + 1 * 0 ∧ S.pr (S.and_ a₁ a₂) (S.and_ e h) = 1
      ∧ ¬ (S.pr (S.and_ a₁ a₂) (S.and_ e h) ≤ (1 * 0 + 1 * 0) / GT12.L 1 1 0 0 - 1) := by
  refine ⟨tvOps, true, true, false, true, tv_sysK, ?_, ?_, ?_, ?_⟩
  · unfold GT12.DataS
    simp [tvOps]
  · simp [tvOps]
  · simp [tvOps]
  · have h1 : tvOps.pr (tvOps.and_ true true) (tvOps.and_ false true) = 1 := by simp [tvOps]
    rw [h1]
    norm_num

/-- **(38.1) の但し書き (bh が整合) は落とせない**: 真理値の構造で a₁ := 真、a₂ := 偽、b := 偽、
h := 真 とすると a₁/bh + a₂/bh = 1 だが、bh は整合でなく、a₁/bh = 1 ≠ 0 = p₁q₁/(p₁q₁ + p₂q₂)。 -/
theorem bayes_38_1_needs_cons :
    ∃ (S : Ops) (a₁ a₂ b h : S.P), Boole.SysK S
      ∧ S.pr a₁ (S.and_ b h) + S.pr a₂ (S.and_ b h) = 1 ∧ ¬ S.cons (S.and_ b h)
      ∧ S.pr a₁ (S.and_ b h) ≠ S.pr a₁ h * S.pr b (S.and_ a₁ h)
          / (S.pr a₁ h * S.pr b (S.and_ a₁ h) + S.pr a₂ h * S.pr b (S.and_ a₂ h)) := by
  refine ⟨tvOps, true, false, false, true, tv_sysK, ?_, ?_, ?_⟩
  · simp [tvOps]
  · simp [tvOps]
  · simp [tvOps]

/-- **sum_one_iff_z_zero の仮定は落とせない**: (a) 与件 e/ā₁ā₂h = 0 を落とすと偽 (a₁ := a₂ := 偽、
e := 真、h := 真: e/h = 1、z = 0 だが a₁/eh + a₂/eh = 0)。(b) e/h ≠ 0 を落とすと偽 (a₁ := a₂ := 偽、
e := 偽、h := 真: e/ā₁ā₂h = 0、z = 0 だが a₁/eh + a₂/eh = 0)。 -/
theorem sum_one_iff_needs :
    (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ S.cons h ∧ S.pr e h ≠ 0
        ∧ S.pr (S.and_ a₁ a₂) (S.and_ e h) = 0
        ∧ S.pr a₁ (S.and_ e h) + S.pr a₂ (S.and_ e h) ≠ 1)
    ∧ (∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ S.cons h
        ∧ S.pr e (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h) = 0
        ∧ S.pr (S.and_ a₁ a₂) (S.and_ e h) = 0
        ∧ S.pr a₁ (S.and_ e h) + S.pr a₂ (S.and_ e h) ≠ 1) := by
  constructor
  · refine ⟨tvOps, false, false, true, true, tv_sysK, rfl, ?_, ?_, ?_⟩
    · simp [tvOps]
    · simp [tvOps]
    · simp [tvOps]
  · refine ⟨tvOps, false, false, false, true, tv_sysK, rfl, ?_, ?_, ?_⟩
    · simp [tvOps]
    · simp [tvOps]
    · simp [tvOps]

/-- textbook_le_lower_limit の仮定 0 < c₁p₁ を落とすと、同値は偽: c₁ = 1、p₁ = 0、c₂ = 1/2、p₂ = 1 で
両辺とも 0 だが、U = 0 ≠ 1/2 = c₁p₁ + c₂p₂。 -/
theorem textbook_iff_needs_pos :
    (1 : ℝ) * 0 / (1 * 0 + 1/2 * 1) = 1 * 0 / GT12.U 1 (1/2) 0 1
      ∧ GT12.U 1 (1/2) 0 1 ≠ 1 * 0 + 1/2 * 1 := by
  have hU : GT12.U 1 (1/2) 0 1 = 0 := by
    unfold GT12.U; norm_num
  rw [hU]
  constructor <;> norm_num

/-- c₁ < 1 を落とすと q_realized_iff は偽: c₁ = c₂ = p₁ = p₂ = 1 では
u = c₁p₁ + (1 − c₁)q は q によらず 1 で区間のなかにあるが、q = 2 となる構造は無い (範囲の公理)。 -/
theorem q_iff_needs_c_lt_one :
    (GT12.L 1 1 1 1 ≤ 1 * 1 + (1 - 1) * 2 ∧ (1 : ℝ) * 1 + (1 - 1) * 2 ≤ GT12.U 1 1 1 1)
      ∧ ¬ ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S ∧ GT12.DataS S a₁ a₂ e h 1 1 1 1
          ∧ S.pr e (S.and_ (S.not_ a₁) h) = 2 := by
  refine ⟨by unfold GT12.L GT12.U; norm_num, ?_⟩
  rintro ⟨S, a₁, a₂, e, h, hS, -, hq⟩
  have := (Sharp.noX_of_sysK hS).range_hi e (S.and_ (S.not_ a₁) h)
  rw [hq] at this
  norm_num at this

/-! ## § 7 数値例 (C) -/

/-! ### C9: c₁ = c₂ = 4/5、p₁ = p₂ = 9/10 -/

theorem nine_L : GT12.L (4/5) (4/5) (9/10) (9/10) = 18/25 := by
  unfold GT12.L; norm_num

theorem nine_U : GT12.U (4/5) (4/5) (9/10) (9/10) = 23/25 := by
  unfold GT12.U; norm_num

/-- **C9 (限界)**: c₁ = c₂ = 4/5、p₁ = p₂ = 9/10 の与件を満たすどの構造でも、
18/23 ⩽ a₁/eh ⩽ 1 (18/25 ⩽ u ⩽ 23/25)。 -/
theorem nine_limits {S : Ops} (hS : Boole.SysK S) {a₁ a₂ e h : S.P}
    (hd : GT12.DataS S a₁ a₂ e h (4/5) (4/5) (9/10) (9/10)) :
    18/23 ≤ S.pr a₁ (S.and_ e h) ∧ S.pr a₁ (S.and_ e h) ≤ 1 := by
  have hu : 0 < S.pr e h := u_pos_s hS hd (by norm_num)
  obtain ⟨j1, j2⟩ := inverse_limits_s hS hd hu.ne'
  rw [nine_U, show (4/5 : ℝ) * (9/10) / (23/25) = 18/23 by norm_num] at j1
  rw [nine_L, show (4/5 : ℝ) * (9/10) / (18/25) = 1 by norm_num] at j2
  exact ⟨j1, j2⟩

/-- **C9 (両端は起こる)**: a₁/eh = 18/23 となる構造と、a₁/eh = 1 となる構造がある。 -/
theorem nine_ends_realized :
    InvRealized (4/5) (4/5) (9/10) (9/10) (18/23) ∧ InvRealized (4/5) (4/5) (9/10) (9/10) 1 := by
  have key : ∀ v : ℝ, 18/23 ≤ v → v ≤ 1 → InvRealized (4/5) (4/5) (9/10) (9/10) v := by
    intro v h1 h2
    refine (inverse_realized_iff (by norm_num) (by norm_num) (by norm_num)).mpr
      ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
    · rw [nine_L, nine_U]; norm_num
    · rw [nine_U, show (4/5 : ℝ) * (9/10) / (23/25) = 18/23 by norm_num]; exact h1
    · rw [nine_L, show (4/5 : ℝ) * (9/10) / (18/25) = 1 by norm_num]; exact h2
  exact ⟨key _ (le_refl _) (by norm_num), key _ (by norm_num) (le_refl _)⟩

/-- **C9 (排反は起こりえない)**: この与件を満たすどの構造でも a₁a₂/h ⩾ 3/5 で、0 にならない
(c₁ + c₂ = 8/5 > 1)。 -/
theorem nine_no_excl {S : Ops} (hS : Boole.SysK S) {a₁ a₂ e h : S.P}
    (hd : GT12.DataS S a₁ a₂ e h (4/5) (4/5) (9/10) (9/10)) :
    3/5 ≤ S.pr (S.and_ a₁ a₂) h ∧ S.pr (S.and_ a₁ a₂) h ≠ 0 := by
  have k := conj_ge_s hS a₁ a₂ h hd.1
  rw [hd.2.1, hd.2.2.1] at k
  have k' : (3/5 : ℝ) ≤ S.pr (S.and_ a₁ a₂) h := by linarith
  exact ⟨k', fun h0 => by rw [h0] at k'; norm_num at k'⟩

/-- **C9 (下の限界 18/23 は ā₁ā₂h が整合な構造では届かない)**: U = 23/25 は 1 − c_r(1 − p_r) で
決まるので、ā₁ā₂h が整合な構造では 18/23 < a₁/eh。 -/
theorem nine_lower_not_reached_cons {S : Ops} (hS : Boole.SysK S) {a₁ a₂ e h : S.P}
    (hd : GT12.DataS S a₁ a₂ e h (4/5) (4/5) (9/10) (9/10))
    (hcq : S.cons (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h)) :
    18/23 < S.pr a₁ (S.and_ e h) := by
  have k := inverse_lower_strict hS hd hcq (by norm_num) (by norm_num)
  rw [nine_U, show (4/5 : ℝ) * (9/10) / (23/25) = 18/23 by norm_num] at k
  exact k

/-- **C9 (上の限界 1 は ā₁ā₂h が整合な構造でも届く)**: u = 18/25 の構造。 -/
theorem nine_upper_reached_cons :
    ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S
      ∧ GT12.DataS S a₁ a₂ e h (4/5) (4/5) (9/10) (9/10) ∧ S.pr a₁ (S.and_ e h) = 1
      ∧ S.cons (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h) := by
  obtain ⟨S, a₁, a₂, e, h, hS, hD, hu, hcq⟩ :=
    Sharp.every_value_realized_cons (c₁ := 4/5) (c₂ := 4/5) (p₁ := 9/10) (p₂ := 9/10)
      (u := 18/25) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [nine_L]) (by rw [nine_U]; norm_num) (by norm_num) (by norm_num)
  refine ⟨S, a₁, a₂, e, h, hS, hD, ?_, hcq⟩
  have hu0 : S.pr e h ≠ 0 := by rw [hu]; norm_num
  rw [(inverse_eq_s hS hD hu0).1, hu]
  norm_num

/-- **C9 ((38.1) の値は限界の外)**: c₁p₁/(c₁p₁ + c₂p₂) = 1/2 < 18/23。 -/
theorem nine_textbook_outside :
    (4/5 : ℝ) * (9/10) / (4/5 * (9/10) + 4/5 * (9/10)) = 1/2 ∧ (1/2 : ℝ) < 18/23 := by
  constructor <;> norm_num

/-- **C9 (q の限界)**: qLo = 0、qHi = 1 (この与件は q = e/ā₁h を範囲 0 ⩽ q ⩽ 1 のほかに縛らない)。 -/
theorem nine_q : qLo (4/5) (4/5) (9/10) (9/10) = 0 ∧ qHi (4/5) (4/5) (9/10) (9/10) = 1 := by
  unfold qLo qHi
  constructor <;> norm_num

/-! ### C10: c₁ = c₂ = 1/4、p₁ = p₂ = 1/2 (排反が起こりうる与件) -/

/-- **C10 (限界)**: c₁ = c₂ = 1/4、p₁ = p₂ = 1/2 の与件を満たすどの構造でも、
1/2 ⩽ a₁/eh ⩽ 1 (1/8 ⩽ u ⩽ 1/4)。 -/
theorem quarter_limits {S : Ops} (hS : Boole.SysK S) {a₁ a₂ e h : S.P}
    (hd : GT12.DataS S a₁ a₂ e h (1/4) (1/4) (1/2) (1/2)) :
    1/2 ≤ S.pr a₁ (S.and_ e h) ∧ S.pr a₁ (S.and_ e h) ≤ 1 := by
  have hu : 0 < S.pr e h := u_pos_s hS hd (by norm_num)
  obtain ⟨j1, j2⟩ := inverse_limits_s hS hd hu.ne'
  rw [Sharp.quarter_U, show (1/4 : ℝ) * (1/2) / (1/4) = 1/2 by norm_num] at j1
  rw [Sharp.quarter_L, show (1/4 : ℝ) * (1/2) / (1/8) = 1 by norm_num] at j2
  exact ⟨j1, j2⟩

/-- **C10 (排反の構造)**: 重み (λ, μ, ν, ρ, σ, τ, υ) = (0, 0, 1/8, 1/8, 1/8, 1/8, 1/2) の構造は
与件を満たし、a₁a₂/h = 0、ā₁ā₂h は整合で、a₁/eh = 1/2 = c₁p₁/(c₁p₁ + c₂p₂) (限界の下の端)。 -/
theorem quarter_excl_model :
    ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S
      ∧ GT12.DataS S a₁ a₂ e h (1/4) (1/4) (1/2) (1/2) ∧ S.pr (S.and_ a₁ a₂) h = 0
      ∧ S.pr a₁ (S.and_ e h) = 1/2
      ∧ S.cons (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h) := by
  obtain ⟨hS, hD, hu, hcq⟩ := Sharp.quarter_upper_model
  refine ⟨Sharp.M7 0 0 (1/8) (1/8) (1/8) (1/8) (1/2), Sharp.A₁, Sharp.A₂, Sharp.Ev,
    Finset.univ, hS, hD, ?_, ?_, hcq⟩
  · rw [m7_conj]
    simp
  · have hu0 : (Sharp.M7 0 0 (1/8) (1/8) (1/8) (1/8) (1/2)).pr Sharp.Ev Finset.univ ≠ 0 := by
      rw [hu]; norm_num
    rw [(inverse_eq_s hS hD hu0).1, hu]
    norm_num

/-- **C10 (上の端)**: 重み (1/8, 1/8, 0, 0, 0, 0, 3/4) の構造は与件を満たし、ā₁ā₂h は整合で、
a₁/eh = 1 (限界の上の端; この構造では a₁a₂/h = 1/4)。 -/
theorem quarter_upper_model :
    ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S
      ∧ GT12.DataS S a₁ a₂ e h (1/4) (1/4) (1/2) (1/2) ∧ S.pr (S.and_ a₁ a₂) h = 1/4
      ∧ S.pr a₁ (S.and_ e h) = 1
      ∧ S.cons (S.and_ (S.and_ (S.not_ a₁) (S.not_ a₂)) h) := by
  obtain ⟨hS, hD, hu, hcq⟩ := Sharp.quarter_lower_model
  refine ⟨Sharp.M7 (1/8) (1/8) 0 0 0 0 (3/4), Sharp.A₁, Sharp.A₂, Sharp.Ev,
    Finset.univ, hS, hD, ?_, ?_, hcq⟩
  · rw [m7_conj]
    norm_num
  · have hu0 : (Sharp.M7 (1/8) (1/8) 0 0 0 0 (3/4)).pr Sharp.Ev Finset.univ ≠ 0 := by
      rw [hu]; norm_num
    rw [(inverse_eq_s hS hD hu0).1, hu]
    norm_num

/-- **C10・B7 (z = 0 は排反より弱い)**: 重み (0, 1/8, 1/8, 0, 1/8, 0, 5/8) の構造は同じ与件を満たし、
z = a₁a₂/eh = 0、a₁/eh = 1/2 だが、a₁a₂/h = 1/8 ≠ 0 (二つの原因はともに起こりうるが、事象 e と
ともには起こらない)。 -/
theorem quarter_z_zero_not_excl :
    ∃ (S : Ops) (a₁ a₂ e h : S.P), Boole.SysK S
      ∧ GT12.DataS S a₁ a₂ e h (1/4) (1/4) (1/2) (1/2)
      ∧ S.pr (S.and_ a₁ a₂) (S.and_ e h) = 0 ∧ S.pr a₁ (S.and_ e h) = 1/2
      ∧ S.pr (S.and_ a₁ a₂) h = 1/8 := by
  have hE : Sharp.Eqs 0 (1/8) (1/8) 0 (1/8) 0 (5/8) (1/4 * (1/2)) (1/4 * (1/2)) (1/4) (1/4)
      (1/4) := by
    unfold Sharp.Eqs; norm_num
  obtain ⟨hS, hD, hu, -⟩ := Sharp.seven_model (le_refl 0) (by norm_num) (by norm_num)
    (le_refl 0) (by norm_num) (le_refl 0) (by norm_num) hE (by norm_num) (by norm_num)
  have hu0 : (Sharp.M7 0 (1/8) (1/8) 0 (1/8) 0 (5/8)).pr Sharp.Ev Finset.univ ≠ 0 := by
    rw [hu]; norm_num
  refine ⟨Sharp.M7 0 (1/8) (1/8) 0 (1/8) 0 (5/8), Sharp.A₁, Sharp.A₂, Sharp.Ev,
    Finset.univ, hS, hD, ?_, ?_, ?_⟩
  · rw [z_eq_s hS hD hu0, hu]
    norm_num
  · rw [(inverse_eq_s hS hD hu0).1, hu]
    norm_num
  · rw [m7_conj]
    norm_num

/-- **C10 (q の限界)**: qLo = 0、qHi = 1/6。 -/
theorem quarter_q : qLo (1/4) (1/4) (1/2) (1/2) = 0 ∧ qHi (1/4) (1/4) (1/2) (1/2) = 1/6 := by
  unfold qLo qHi
  constructor <;> norm_num

end TP14x17

/-! ## § 8 依存公理と文の一致の検査 (外れればコンパイルが落ちる) -/

open Lean in
/-- 定数 n の依存公理に ax があるか。 -/
def TP14x17.usesAxiom (ax n : Name) : CoreM Bool := do
  let axs ← collectAxioms n
  return axs.contains ax

open Lean in
/-- 二つの定数の依存公理の集合が等しいか。 -/
def TP14x17.sameAxioms (m n : Name) : CoreM Bool := do
  let a ← collectAxioms m
  let b ← collectAxioms n
  return a.all (b.contains ·) && b.all (a.contains ·)

open Lean in
/-- 定数 n の依存公理が、Lean 標準の 3 本と phase16a の `KeynesI.*` だけか (新しい公理が無い)。 -/
def TP14x17.onlyStdOrKeynes (n : Name) : CoreM Bool := do
  let axs ← collectAxioms n
  return axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound
    || (`KeynesI).isPrefixOf a)

open Lean in
/-- 定理 n の証明が、`TP14x17`・`TP15x17.Sharp` の定理を中へたどって、定数 fld (構造の欄) を
参照するか。 -/
partial def TP14x17.fieldClosure (env : Environment) (fld : Name) (seen : NameSet) (n : Name) :
    Bool × NameSet :=
  if seen.contains n then (false, seen) else
  let seen := seen.insert n
  match env.find? n with
  | some (.thmInfo ti) =>
    ti.value.getUsedConstants.foldl (init := (false, seen)) fun (found, seen) c =>
      if found then (true, seen)
      else if c == fld then (true, seen)
      else if (`TP14x17).isPrefixOf c || (`TP15x17.Sharp).isPrefixOf c then
        TP14x17.fieldClosure env fld seen c
      else (false, seen)
  | _ => (false, seen)

open Lean in
def TP14x17.usesField (fld n : Name) : CoreM Bool := do
  return (TP14x17.fieldClosure (← getEnv) fld {} n).1

open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  -- (1) 文の一致: inverse_l018 の型は phase16a の th_17_56_l018_i の型と構文上一致する
  let some a := env.find? ``TP14x17.inverse_l018 | throwError "not found"
  let some b := env.find? ``KeynesI.th_17_56_l018_i | throwError "not found"
  unless a.type == b.type do
    throwError "inverse_l018 の文が th_17_56_l018_i の型と構文上一致しない"
  -- (2) 同じ一段: th_17_56_l018_i の証明は th_14_38_full_i を呼び、依存公理の集合も等しい
  unless b.value!.getUsedConstants.contains ``KeynesI.th_14_38_full_i do
    throwError "th_17_56_l018_i の証明に th_14_38_full_i が現れない"
  unless ← TP14x17.sameAxioms ``KeynesI.th_17_56_l018_i ``KeynesI.th_14_38_full_i do
    throwError "th_17_56_l018_i と th_14_38_full_i の依存公理の集合が違う"
  -- (3) 付属ファイルとの突き合わせ: 型の構造のハッシュ値 (statement_check_10k・10d と同じ定数)
  for (n, hsh) in [(``TP14x17.ratio_38, (2817229586 : UInt64)),
      (``TP14x17.bayes_38_1, 258343337), (``KeynesI.th_17_56_l018_i, 664078538),
      (``KeynesI.th_17_56_l004_i, 3307360810)] do
    let some c := env.find? n | throwError "not found"
    unless c.type.hash == hsh do
      throwError "{n} の型のハッシュ値 {c.type.hash} が付属ファイルの定数 {hsh} と違う"
  -- (4) A (同じ所): Def. X の両形を使い、公理 (iii.) の恒真式の図式も Def. IX も使わない
  for n in [``TP14x17.inv_mul, ``TP14x17.bayes_step, ``TP14x17.challenge_step,
      ``TP14x17.inverse_l018, ``TP14x17.ratio_38, ``TP14x17.ratio_data_only,
      ``TP14x17.ratio_from_38, ``TP14x17.ratio_cross, ``TP14x17.inverse_eq_i,
      ``TP14x17.bayes_38_1, ``TP14x17.z_zero_of_excl] do
    unless ← TP14x17.usesAxiom ``KeynesI.def_X_left_i n do
      throwError "{n} が def_X_left_i に依存していない"
    unless ← TP14x17.usesAxiom ``KeynesI.def_X_right_i n do
      throwError "{n} が def_X_right_i に依存していない"
    if ← TP14x17.usesAxiom ``KeynesI.ax_iii_taut n then
      throwError "{n} が ax_iii_taut に依存している"
    if ← TP14x17.usesAxiom ``KeynesI.def_IX_i n then
      throwError "{n} が def_IX_i に依存している"
    unless ← TP14x17.onlyStdOrKeynes n do
      throwError "{n} が phase16a のもの以外の公理に依存している"
  -- 文の書き換えだけの定理と、u ≠ 0 を出す定理: (iii.) を使わない
  for n in [``TP14x17.l018_iff_steps, ``TP14x17.u_ne_zero_of_cp] do
    if ← TP14x17.usesAxiom ``KeynesI.ax_iii_taut n then
      throwError "{n} が ax_iii_taut に依存している"
    unless ← TP14x17.onlyStdOrKeynes n do
      throwError "{n} が phase16a のもの以外の公理に依存している"
  -- (5) B (違う所、KeynesI 担体): 公理 (iii.) の恒真式の図式を使う
  for n in [``TP14x17.sum_one_iff_z_zero, ``TP14x17.inverse_of_z_zero,
      ``TP14x17.excl_inverse_i, ``TP14x17.inverse_with_z, ``TP14x17.total_prob_i,
      ``TP14x17.bayes_two_i, ``TP14x17.q_limits_i, ``TP14x17.inverse_limits_i,
      ``TP14x17.u_mul_one_add_z, ``TP14x17.z_formula_i, ``TP14x17.z_limits_i,
      ``TP14x17.z_zero_iff_u_eq_sum, ``TP14x17.excl_is_lower_end_i] do
    unless ← TP14x17.usesAxiom ``KeynesI.ax_iii_taut n do
      throwError "{n} が ax_iii_taut に依存していない"
    unless ← TP14x17.onlyStdOrKeynes n do
      throwError "{n} が phase16a のもの以外の公理に依存している"
  -- (6) 標: Lean 標準の公理だけ (算術、構造の上の定理、モデル、数値例)
  let stdA := [``TP14x17.inv_mul_s, ``TP14x17.inverse_eq_s, ``TP14x17.ratio_s]
  let stdB := [``TP14x17.u_pos_s, ``TP14x17.inverse_limits_s, ``TP14x17.inverse_lower_strict,
      ``TP14x17.total_prob_s, ``TP14x17.raw_s, ``TP14x17.sum_minus_y_s, ``TP14x17.z_eq_s,
      ``TP14x17.conj_ge_s, ``TP14x17.excl_sum_s, ``TP14x17.excl_is_lower_end_s]
  for n in [``TP14x17.div_limits, ``TP14x17.cp₁_le_L, ``TP14x17.cp₂_le_L, ``TP14x17.U_le_sum,
      ``TP14x17.cp_zero_of_L_zero, ``TP14x17.u_z_correspondence, ``TP14x17.q_range_iff,
      ``TP14x17.q_limits_in_range, ``TP14x17.U_eq_sum_of_add_le_one,
      ``TP14x17.textbook_le_lower_limit, ``TP14x17.ratio_shape,
      ``TP14x17.inverse_realized_iff, ``TP14x17.inverse_not_determined,
      ``TP14x17.half_same_ratio_different_inverse, ``TP14x17.inverse_lower_end_cons_iff,
      ``TP14x17.inverse_realized_cons_iff,
      ``TP14x17.q_realized_iff, ``TP14x17.z_realized_iff, ``TP14x17.s_A₁A₂, ``TP14x17.m7_conj,
      ``TP14x17.excl_possible_iff, ``TP14x17.tv_interp, ``TP14x17.tv_sysNoX, ``TP14x17.tv_sysK,
      ``TP14x17.step_needs_u_ne_zero, ``TP14x17.ratio_needs_u_ne_zero,
      ``TP14x17.excl_needs_exh, ``TP14x17.limits_need_u_ne_zero,
      ``TP14x17.realized_iff_needs_p_pos, ``TP14x17.q_iff_needs_c_lt_one,
      ``TP14x17.z_needs_u_ne_zero, ``TP14x17.bayes_38_1_needs_cons,
      ``TP14x17.sum_one_iff_needs, ``TP14x17.textbook_iff_needs_pos,
      ``TP14x17.nine_L, ``TP14x17.nine_U, ``TP14x17.nine_limits, ``TP14x17.nine_ends_realized,
      ``TP14x17.nine_no_excl, ``TP14x17.nine_lower_not_reached_cons,
      ``TP14x17.nine_upper_reached_cons, ``TP14x17.nine_textbook_outside, ``TP14x17.nine_q,
      ``TP14x17.quarter_limits, ``TP14x17.quarter_excl_model, ``TP14x17.quarter_upper_model,
      ``TP14x17.quarter_z_zero_not_excl, ``TP14x17.quarter_q] ++ stdA ++ stdB do
    unless ← GT12.onlyStd n do
      throwError "{n} が Lean 標準以外の公理に依存している"
  -- (7) 構造の上の定理: 公理 (iii.) の欄 SysNoX.iii_taut を証明が参照するか
  --     (TP14x17・TP15x17.Sharp の定理を中へたどる)。A の側は参照しない、B の側は参照する。
  for n in stdA do
    if ← TP14x17.usesField ``KeynesI.NoX.SysNoX.iii_taut n then
      throwError "{n} の証明が SysNoX.iii_taut を参照している"
    unless ← TP14x17.usesField ``TP15x17.Sharp.xl_of_sysK n do
      throwError "{n} の証明が Def. X 左形 (xl_of_sysK) を参照していない"
    unless ← TP14x17.usesField ``TP15x17.Sharp.xr_of_sysK n do
      throwError "{n} の証明が Def. X 右形 (xr_of_sysK) を参照していない"
  for n in stdB do
    unless ← TP14x17.usesField ``KeynesI.NoX.SysNoX.iii_taut n do
      throwError "{n} の証明が SysNoX.iii_taut を参照していない"

/-! # 監査クエリ (判定数には数えない) -/

-- phase16a の既にある定理 (A1 の対応)
#print axioms KeynesI.th_14_38_full_i
#print axioms KeynesI.th_17_56_l018_i
#print axioms KeynesI.th_17_56_l004_i
-- A: 同じ所 (KeynesI 担体)
#print axioms TP14x17.inv_mul
#print axioms TP14x17.bayes_step
#print axioms TP14x17.challenge_step
#print axioms TP14x17.inverse_l018
#print axioms TP14x17.l018_iff_steps
#print axioms TP14x17.ratio_38
#print axioms TP14x17.ratio_data_only
#print axioms TP14x17.ratio_from_38
#print axioms TP14x17.ratio_cross
#print axioms TP14x17.u_ne_zero_of_cp
#print axioms TP14x17.inverse_eq_i
-- B: 違う所 (KeynesI 担体)
#print axioms TP14x17.bayes_38_1
#print axioms TP14x17.z_zero_of_excl
#print axioms TP14x17.sum_one_iff_z_zero
#print axioms TP14x17.inverse_of_z_zero
#print axioms TP14x17.excl_inverse_i
#print axioms TP14x17.inverse_with_z
#print axioms TP14x17.total_prob_i
#print axioms TP14x17.bayes_two_i
#print axioms TP14x17.q_limits_i
#print axioms TP14x17.inverse_limits_i
#print axioms TP14x17.u_mul_one_add_z
#print axioms TP14x17.z_formula_i
#print axioms TP14x17.z_limits_i
#print axioms TP14x17.z_zero_iff_u_eq_sum
#print axioms TP14x17.excl_is_lower_end_i
-- 構造の上の定理 (標)
#print axioms TP14x17.inverse_eq_s
#print axioms TP14x17.ratio_s
#print axioms TP14x17.inverse_limits_s
#print axioms TP14x17.inverse_lower_strict
#print axioms TP14x17.total_prob_s
#print axioms TP14x17.z_eq_s
#print axioms TP14x17.excl_sum_s
#print axioms TP14x17.excl_is_lower_end_s
-- 起こる値 (標)
#print axioms TP14x17.inverse_realized_iff
#print axioms TP14x17.inverse_not_determined
#print axioms TP14x17.half_same_ratio_different_inverse
#print axioms TP14x17.inverse_lower_end_cons_iff
#print axioms TP14x17.inverse_realized_cons_iff
#print axioms TP14x17.q_realized_iff
#print axioms TP14x17.z_realized_iff
#print axioms TP14x17.excl_possible_iff
-- 算術 (標)
#print axioms TP14x17.u_z_correspondence
#print axioms TP14x17.q_range_iff
#print axioms TP14x17.U_eq_sum_of_add_le_one
#print axioms TP14x17.textbook_le_lower_limit
-- 仮定を落とすと偽になる構造 (標)
#print axioms TP14x17.tv_sysK
#print axioms TP14x17.step_needs_u_ne_zero
#print axioms TP14x17.ratio_needs_u_ne_zero
#print axioms TP14x17.excl_needs_exh
#print axioms TP14x17.limits_need_u_ne_zero
#print axioms TP14x17.realized_iff_needs_p_pos
#print axioms TP14x17.q_iff_needs_c_lt_one
#print axioms TP14x17.z_needs_u_ne_zero
#print axioms TP14x17.bayes_38_1_needs_cons
#print axioms TP14x17.sum_one_iff_needs
#print axioms TP14x17.textbook_iff_needs_pos
-- 数値例 (標)
#print axioms TP14x17.nine_limits
#print axioms TP14x17.nine_ends_realized
#print axioms TP14x17.nine_no_excl
#print axioms TP14x17.nine_lower_not_reached_cons
#print axioms TP14x17.nine_upper_reached_cons
#print axioms TP14x17.nine_textbook_outside
#print axioms TP14x17.nine_q
#print axioms TP14x17.quarter_limits
#print axioms TP14x17.quarter_excl_model
#print axioms TP14x17.quarter_upper_model
#print axioms TP14x17.quarter_z_zero_not_excl
#print axioms TP14x17.quarter_q
