# 第 14 章の式の導出にある、番号のない指示 (folio 144〜155)

**`docs/part_ii_statements/pointers/check_pointers.py` が `pointers_ch14.json` から作る。手で直さない (直すのは json)。**

基準は J. M. Keynes, A Treatise on Probability (London: Macmillan, 1921), Part II, chapter XIV の頁。語句は頁の画像から写した。数式の書き方は `statements.json` の言明にそろえた (LaTeX)。

## 1. 対象

- 対象は、`statements.json` で `kind` が `formula`、`chapter` が 14 の項目 54 個 ((24)〜(49.1)、folio 144〜155)。うち `citations` が空のものは 26 個。
- 1 つの論理式の範囲は、その番号から、つぎの番号つきの項目 (式・定義・公理) が始まるまで。節の見出しをまたぐ所も同じに扱った (依頼の決め)。そのため §7 の導入の文は (38.2) に付いている (場所「つぎの節の導入」)。
- 定義 XV・XVI (folio 150) とその後の文、第 14 章の付録 (folio 155 の下から) は対象の外。
- 拾うのは、番号を書かずに、ほかの番号つきの項目 (第 II 部の 139 項目) かその導出を指している語句。定理は作っていない。Lean は触っていない。
- `statements.json` の版: v1.49 (SHA-256 `1afb5099a17881817a9d230e46a92ebfcee33ab001b004019ec2f932969bd7a1`)。

## 2. 拾う種類

- (a) 同じ導出を指す語 (Similarly、In the same way、as before など)。
- (b) 前の式・上の式を指す語 (the above、this theorem、the two preceding など)。あとの式を指す語 (the following theorems) と、何から follows かを書かない `it easily follows`、その項目に無い仮定を指す `by hypothesis` もここに入れた (「読みによる」)。
- (c) 書き換え・一般化・特別な場合であることを言う語 (may be written、i.e.、in general、reduces to、A fortiori、That is to say など) で、番号が書かれていないもの。
- (d) 定義・公理・定理を、番号でなく名前で呼ぶ語 (the Multiplication Theorem、the Inverse Principle、the coefficient of influence など)。番号つきの項目の中で定められた語 (inconsistent、independent、irrelevant、exclusive and exhaustive alternatives) を、式とのあいだの行き来に使う箇所もここに入れた (「読みによる」)。
- (e) 語句は無いが、式が、定義 XV・XVI・XVII・XVIII・XIX で導入された記法を使っているもの (第 12 章の定義 I〜XIV の記法は挙げない)。第 14 章の式に出るのは XV・XVI の波括弧だけ (XVII〜XIX は第 15 章 folio 158 にあり、第 14 章より後)。ほかの番号つきの式の中で約束された記号・文字を番号なしで使う式も拾い、「線引きの外」と印を付けた (「読みによる」)。

- 場所: 「言明」(`statements.json` の言明の中)・「導出」・「導出のあと」(導出が終わってから、つぎの番号つきの項目まで)・「つぎの節の導入」。
- 指し方: 「1 つ」(指す先が 1 つ)・「すべて」(並べた項目のすべてを指す)・「候補」(どれか決まらず、候補を並べた。理由は注)。
- 確かさ: 「確か」は、指す語句 (種類 e では記法) が頁にあり、指す先が決まるもの。「読みによる」は、指す先が決まらないもの、指す語が無く番号つきの項目の語を使っているだけのもの、種類 (e) の線引きの外のもの。確かさは、語句が番号つきのどの項目を指すかについての区別である。指す先の項目に印刷された文と、その箇所で使われる向き (どちらからどちらへ進むか) が合うかどうかは、確かさに入れず、注に書く (P14-05・P14-14)。
- 既記録: `statements.json` の citations・mentions に、重なる語句で同じ指す先のものがあれば「既記録」。
- 波括弧の記法は、上つきが 1 つの形を定義 XV、上つきが 2 つ以上の形を定義 XVI に付けた (定義 XVI の式の左辺にある `$\{ab^{h}c\}$` は上つきが 1 つの形)。
- 頁の語句の書き方: 数式は `$…$` の LaTeX、斜体は `\textit{…}`、`\mathbin{.}` は並び線の上の積の点、`\cdot` は中ほどの高さの積の点 (`statements.json` と同じ)。引用符は字 ‘ ’ “ ” で書く (`statements.json` は LaTeX の書き方で、逆引用符を使う。この表は語句を逆引用符で囲むので、字に替えた)。

## 3. 拾わないもの

- すぐ前の行を受けるだけの語 (Hence、Therefore、∴、whence、so that、Thus、Then、Also、Summing、Now、and、For、since)。
- 同じ項目の導出の中の、番号のない行を指す語 (the preceding proof、which may be written、this expression、for the same reason、from which it follows、(43) の Similarly)。
- その項目自身を指す語 (This important theorem、This result、This formula、whence the result、その項目の名)、その項目の言明の仮定を指す by hypothesis。
- 番号を書いた指示 (by IX.、As in (20)、the same reasoning as (33) など)。`statements.json` の citations・mentions にある。
- 章・節・頁だけを挙げ、指す先に番号つきの項目が無いもの ((see Chap. V. § 4)、See p 180 below.)。章・節で指し、その節に番号つきの項目があるものは拾った (P14-01、P14-16)。
- 節の見出し。
- 第 XII 章の定義 I〜XIV の語 (inconsistent・consistent・independent・irrelevant) を、条件として使うだけの箇所。式とその語のあいだを行き来する箇所は拾った (P14-05・P14-12〜P14-14・P14-20・P14-23・P14-45)。記法についての線引き (定義 I〜XIV の記法は挙げない) にならった。
- 番号のない文で述べられた語 (favourable、more favourable、favourably relevant、counterdependent) を使うだけの箇所。
- 語句が無く、式の形だけがほかの項目と同じ箇所 (たとえば (24) の `That is to say,` の行の `$1-a/bh$`、(25) の `Also $p_ra/h=p_r/ah\mathbin{.}a/h.$`、(41) の `since` の行は、番号なしで定義 X などの形)。これは集めていない。

## 4. 確かめた範囲

- folio 144〜155 の 12 頁を `img_all/folio_NNN.png` で 1 頁ずつ読んだ (2026-12-29、読み手 1 人、1 回)。
- 記録の語句 (7 節の表の「頁の語句」) は、全部 `img_all/hires/folio_NNN.png` の切り抜きで見直した。見た帯 (y は原寸の画素、x は 80〜1400): 144 y 880〜1640; 145 y 160〜1100・1780〜2130; 146 y 280〜480・640〜1060・1560〜2000・2080〜2330; 147 y 140〜2280; 148 y 140〜800・1500〜2330; 149 y 180〜2230; 150 y 900〜2100; 151 y 140〜2060; 152 y 760〜2260; 153 y 130〜1000・1380〜2300; 154 y 130〜1960; 155 y 130〜800。この 12 頁の hires は黒地に白。
- 指す先に挙げた項目 (定義 VI・IX・X・XII〜XVI、公理 (i.)・(v.)、(16.1)、第 14 章の式) は、その頁を見た: folio 121・135〜139・142 (`img_all`)、folio 134 (hires の切り抜き y 1100〜2000)。
- 道具 `check_pointers.py` で確かめたこと: 番号がすべて `statements.json` にある; 対象の論理式が全部、記録か none の一方に出る; 台帳の行 ID がある; 場所が「言明」の語句が `statements.json` の言明の中にそのままある; 「既記録」と数が道具の数えと同じ; この表が json と同じ。

## 5. 確かめていない範囲

- 読み手は 1 人、読みは 1 回。別の読み手との突き合わせはしていない。
- 場所が「導出」「導出のあと」「つぎの節の導入」の語句は、機械で照らす相手が無い (頁の画像と目で照らした)。
- 8 節の「見たが拾わなかった語句」は、hires で見直していないものがある (`img_all` で読んだ)。
- 語句が無く、式の形だけがほかの項目と同じ箇所は集めていない (3 節の最後の項)。
- 「読みによる」とした記録は、候補と理由を並べただけで、どれかに決めていない。
- 第 15〜17 章の頁が第 14 章の式を番号なしで指す箇所、第 12・13 章の式の導出は、この記録の対象の外で、見ていない。
- 第 I 部の語 (Chapter IV. §14 の irrelevance、favourable relevance) とのつながりは見ていない。
- `mode` が「すべて」の記録 (P14-29・P14-42・P14-58・P14-66) で、並べた項目のほかに指す先が無いことは、頁の語と記号の形から読んだもので、機械では確かめていない。

## 6. 数

| 事柄 | 数 |
|---|---|
| 対象の論理式 | 54 |
| 記録のある論理式 | 35 |
| 何も見つからなかった論理式 (none) | 19 |
| 記録 | 66 |
| 種類 (a) の付いた記録 | 0 |
| 種類 (b) の付いた記録 | 17 |
| 種類 (c) の付いた記録 | 16 |
| 種類 (d) の付いた記録 | 22 |
| 種類 (e) の付いた記録 | 22 |
| 種類が 2 つ付いた記録 (上の種類ごとの数では両方に数えた) | 11 |
| (e) のうち、定義 XV〜XIX の記法 | 18 |
| (e) のうち、線引きの外 (ほかの番号つきの式で約束された記号・文字) | 4 |
| 確かさ「確か」 | 30 |
| 確かさ「読みによる」 | 36 |
| 場所「言明」 | 38 |
| 場所「導出」 | 9 |
| 場所「導出のあと」 | 18 |
| 場所「つぎの節の導入」 | 1 |
| `statements.json` の citations・mentions と同じ箇所 (既記録) | 0 |
| 見たが拾わなかった語句 (8 節) | 45 |

## 7. 記録 (頁順)

欄「同じ語句の中の番号」は、その語句と重なる citations・mentions の番号 (あれば)。欄「項目の中で番号つき」は、指す先のうち、同じ項目のほかの箇所で番号つきで挙げられているもの。どちらも道具が `statements.json` から数えた。

| 記録 | 式 | folio | 場所 | 台帳の行 | 頁の語句 | 種類 | 指す先 | 指し方 | 確かさ | 既記録 | 同じ語句の中の番号 | 項目の中で番号つき | 注 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| P14-01 | (24) | 144 | 導出のあと | ch14-007 | `In accordance with the principles of Chapter XII. \S\,6, this should be written, strictly, in the form $a/h+(b/h-ab/h)$, or in the form $b/h+(a/h-ab/h)$.` | d | Def. IX、Def. XII、Ax. (v.) | 候補 | 読みによる | — | — | Def. IX | 章と節で指し、番号は無い。第 XII 章 §6 (folio 135〜137) に番号つきで立つのは定義 IX〜XII と公理 (iv. a)〜(vi.)。括弧を付けて書くことを述べる段落 (`The equation must be written $\mathrm{P}+(\mathrm{S}+\mathrm{T})=\mathrm{R}$`) は folio 137 にあり、番号が無く、公理 (v.) のすぐ前に立つ。候補に並べたのは、和を定める IX、差を定める XII、その段落に続く (v.)。1 つに決まらない。 |
| P14-02 | (24.5) | 145 | 言明 | ch14-017 | `And in general` | c | (24.4)、(24) | 候補 | 読みによる | — | — | — | すぐ前の番号つきの式は (24.4) (選言が 3 つ)。選言が 2 つの式は (24)。語がどこまでを受けるかは頁に書かれていない。導出は印刷されていない。 |
| P14-03 | (24.7) | 145 | 言明 | ch14-020 | `If $p_sp_t/h=0$, etc., and` | b | (24.6) | 1 つ | 読みによる | — | — | — | `etc.` が何を略すかは頁に書かれていない。すぐ前の (24.6) の言明は同じ式で始まり、`for all pairs of values of $s$ and $t$` と続く。 |
| P14-04 | (25) | 145 | 言明 | ch14-023 | `If $p_1p_2\ldots p_n$ form, relative to $h$, a set of exclusive and exhaustive alternatives,` | d | (24.7) | 1 つ | 読みによる | — | — | — | 語 `a set of exclusive and exhaustive alternatives` は、すぐ前の (24.7) の言明で `\textit{i.e.}` のあとに印刷されている (そこでは `relatively to $h$`)。(25) の導出は `Since $(p_1+p_2+\ldots+p_n)/h=1$ by hypothesis,` `and since $p_sp_t/h=0$ by hypothesis,` と進み、この 2 つの式は (24.7) の言明の 2 つの条件と同じ式 (台帳 ch14-024・ch14-026 の再掲の欄は ch14-021・ch14-020)。番号は書かれていない。語を使うことを指示に数えるかどうかは読みによる。 |
| P14-05 | (25) | 145 | 導出 | ch14-033 | `If $ah$ is inconsistent, \textit{i.e.} if $a/h=0$` | c | Def. VI | 1 つ | 確か | — | — | — | `inconsistent` は定義 VI の語。定義 VI の印刷は `If $a/h=0$, the conjunction $ah$ is \textit{inconsistent}.` (folio 134) で、`$a/h=0$` から inconsistent へ進む。この箇所は inconsistent から `$a/h=0$` へ進み、すぐ後の括弧 (P14-06) が `$h$` の整合を足している。同じ文は `the result follows at once by (8).` で終わる (citations にある)。 |
| P14-06 | (25) | 145 | 導出 | ch14-033 | `(for $h$ is by hypothesis consistent)` | b | Ax. (i.) | 1 つ | 読みによる | — | — | — | (25) の言明に、`$h$` が整合であるという仮定は印刷されていない。前提が整合であることを条件として印刷している番号つきの項目は公理 (i.) (`that $h$ is not an inconsistent conjunction`、folio 135)。`hypothesis` がどれを指すかは頁から決まらない。 |
| P14-07 | (25.1) | 145 | 言明 | ch14-034、ch14-035 | `If $p_ra/h=\mathrm{X}_r$, the above may be written` | b・c | (25) | 1 つ | 確か | — | — | — | すぐ前の番号つきの式は (25) で、あいだにほかの番号つきの項目は無い。導出は印刷されていない。 |
| P14-08 | (26.1) | 146 | 言明 | ch14-039 | `This may be written` | b・c | (26) | 1 つ | 確か | — | — | — | すぐ前の番号つきの式は (26) で、あいだにほかの番号つきの項目は無い。 |
| P14-09 | (26.1) | 146 | 言明 | ch14-039 | `$a/h=(h\supset a)/h.$` | e (線引きの外) | (16.1) | 1 つ | 読みによる | — | — | — | 記号 `$\supset$` は (16.1) の言明に `where ‘$\supset$’ symbolises ‘implies.’` と印刷されている (folio 142)。(26.1) に番号も語も無い。種類 (e) の線引き (定義 XV〜XIX の記法) の外。 |
| P14-10 | (28) | 146 | 導出のあと | — | `That is to say, a certain proposition is implied by every proposition.` | c | (16.1) | 1 つ | 読みによる | — | — | — | (28) の結論は `$(a+\bar{b})/h=1$`。`$(h_1+\bar{h}_2)$` を `$(h_2\supset h_1)$` と書き、`$\supset$` を `implies` と読むことは (16.1) に印刷されている (folio 142)。この文に番号は無い。`That is to say` は同じ項目の結論を語で言い直す語でもあり、ほかの項目への指示に数えるかどうかは読みによる。 |
| P14-11 | (28.1) | 146 | 導出のあと | — | `That is to say, a certainly false proposition implies every proposition.` | c | (16.1) | 1 つ | 読みによる | — | — | — | (28.1) の結論は `$(\bar{a}+b)/h=1$`。P14-10 と同じ事情。 |
| P14-12 | (30) | 146 | 導出 | ch14-074、ch14-075 | `whence $a/h_1=a/h_1\bar{h}_2$, unless $\bar{h}_2/h_1=0$, \textit{i.e.} if $h_1\bar{h}_2$ is not inconsistent.` | c | Def. VI | 1 つ | 確か | — | — | — | `inconsistent` は定義 VI の語 (`If $a/h=0$, the conjunction $ah$ is \textit{inconsistent}.`、folio 134)。`$\bar{h}_2/h_1=0$` と `$h_1\bar{h}_2$ is not inconsistent` を `\textit{i.e.}` でつなぎ、番号は無い。 |
| P14-13 | (30) | 147 | 導出のあと | — | `Thus, if a proposition is irrelevant to an argument, then the contradictory of the proposition is also irrelevant.` | d | Def. XIV | 1 つ | 読みによる | — | — | — | `irrelevant` は定義 XIV の語 (folio 138)。(30) の言明と導出にこの語は無い。つぎの (31) のあとの文には `(see XIV.)` と番号が印刷されている (mentions にある) が、この文には無い。定義 XIV の見出しの脚注は Chapter IV. §14 を挙げる (第 II 部の番号つきの項目ではない)。語を使うことを指示に数えるかどうかは読みによる。 |
| P14-14 | (32) | 147 | 導出 | ch14-082 | `$ah$ is consistent since, otherwise, $a/hh_1=a/h=0$.` | d | Def. VI | 1 つ | 読みによる | — | — | — | `consistent` と `$a/h=0$` のあいだの行き来に番号が無い。`inconsistent` は定義 VI の語で、定義 VI の印刷は `$a/h=0$` から inconsistent へ進む。この行は、整合でなければ `$a/h=0$`、という逆の向き。`$a/hh_1=0$` の根拠も書かれていない。 |
| P14-15 | (32) | 147 | 導出のあと | ch14-086 | `In the following theorems` | b | (33)、(33.1)、(34)、(35) | 候補 | 読みによる | — | — | — | あとに続く §4 の番号つきの式は (33)・(33.1)・(34)・(35) で、どれも語 `favourable` で述べられている。`the following theorems` がどこまでかは頁に書かれていない (§8 の (49) の言明は `in favour of` という別の語で述べられている)。この文は (32) の導出のあと、(33) の前に立つ番号のない段落の始まりで、位置で (32) に付けた。 |
| P14-16 | (32) | 147 | 導出のあと | ch14-086 | `if $\dfrac{a/ph}{a/h}>\dfrac{b/qh}{b/h}$, \textit{i.e.} if, in the language of \S\,8 below, the coefficient of influence of $p$ on $a/h$ is greater than the coefficient of influence of $q$ on $b/h$.` | c・d | Def. XV | 1 つ | 確か | — | — | — | `the coefficient of influence` の名は、§8 の定義 XV のすぐ後に印刷されている (`We may call $\{a^{h}b\}$ \textit{the coefficient of influence} of $b$ upon $a$ on hypothesis $h$.`、folio 150)。この文は P14-15 と同じ段落で、位置で (32) に付けた。 |
| P14-17 | (33.1) | 147 | 言明 | ch14-089 | `\textit{A fortiori}, if $x$ is favourable to $a/h$ and not favourable to $a/hh_1$,` | c | (33) | 1 つ | 確か | — | — | — | すぐ前の番号つきの式は (33)。導出は印刷されていない。`docs/ISOLATED_TYPE_2012.md` の (33.1) の節に、この語で直前の (33) に続き番号は書かれていない、とある。 |
| P14-18 | (34) | 147 | 導出 | ch14-091 | `This follows by the same reasoning as (33), since by an application of the Multiplication Theorem` | d | (36)、(37)、Def. X | 候補 | 読みによる | — | (33) | — | `the Multiplication Theorem` に番号は無い (同じ文の `the same reasoning as (33)` は番号つきで、citations にある)。§5 の見出しは `\textit{The Multiplication Theorems} :` (folio 148) で、その下の番号つきの式は (36)・(37)。第 X 章 §6 (folio 121) は `\textit{Multiplication Theorem} :` の名で (36) と同じ文を挙げている。定義 X は folio 136 で `the ordinary rule for the multiplication of the probabilities of events which are not ‘independent.’` と呼ばれている。語のあとに続く等式 (台帳 ch14-091、folio 148) に、independent の仮定は書かれていない。どれを指すかは頁の語からは決まらない。 |
| P14-19 | (35) | 148 | 導出のあと | — | `This result is a little more substantial than the two preceding.` | b | (33)、(33.1)、(34) | 候補 | 読みによる | — | — | — | (35) の前に、語 `favourable` で述べられた番号つきの式は (33)・(33.1)・(34) の 3 つ (§4 にはその前に (32) もある)。`the two preceding` がどの 2 つかは頁に書かれていない。 |
| P14-20 | (38) | 148 | 導出 | ch14-105 | `whence the result follows, since $b/h\neq 0$, unless $bh$ is inconsistent.` | d | Def. VI | 1 つ | 読みによる | — | — | — | `$b/h\neq 0$` と `$bh$ is inconsistent` のあいだに番号が無い。`inconsistent` は定義 VI の語 (`If $a/h=0$, the conjunction $ah$ is \textit{inconsistent}.`)。指す語 (`\textit{i.e.}` など) は無い。語を使うことを指示に数えるかどうかは読みによる。 |
| P14-21 | (38.1) | 148 | 言明 | ch14-110 | `then it easily follows that` | b | (38) | 1 つ | 読みによる | — | — | — | 何から follows かは頁に書かれていない。すぐ前の番号つきの式は (38) で、同じ §6 の見出しの下にある。導出は印刷されていない。 |
| P14-22 | (38.2) | 149 | 言明 | ch14-113 | `If $a_1/h=a_2/h$ the above reduces to` | b・c | (38.1) | 1 つ | 確か | — | — | — | すぐ前の番号つきの式は (38.1)。あとに続く 2 つの式は、(38.1) の 2 つの式と同じ文字 `$q_1$`、`$q_2$` で書かれている。 |
| P14-23 | (38.2) | 149 | 導出 | ch14-116 | `since $a_1/h\neq 0$, unless $a_1h$ is inconsistent.` | d | Def. VI | 1 つ | 読みによる | — | — | — | P14-20 と同じ事情 (定義 VI の語、番号も指す語も無い)。 |
| P14-24 | (38.2) | 149 | 導出のあと | — | `The proposition is easily extended to the cases in which the number of $a$'s is greater than two.` | b・c | (38.1)、(38) | 候補 | 読みによる | — | — | — | `The proposition` に番号は無い。この文は (38.2) の導出のすぐ後にあり、(38.2) 自身を指すとも読める (その場合はほかの項目への指示にならない)。その前が (38.1)・(38) で、どれも `$a_1$`、`$a_2$` の 2 つについて書かれている。 |
| P14-25 | (38.2) | 149 | 導出のあと | — | `It will be worth while to translate this theorem into familiar language.` | b | (38.1)、(38) | 候補 | 読みによる | — | — | — | `this theorem` に番号は無い。同じ段落は `$p_1$`、`$p_2$`、`$q_1$`、`$q_2$` と (38.1) の 2 つの分数を語で言い直し (台帳 ch14-117)、続いて (38) の条件にふれる (P14-26)。 |
| P14-26 | (38.2) | 149 | 導出のあと | — | `The initial condition, that $bh$ must not be inconsistent, simply ensures that the problem is a possible one,` | b | (38) | 1 つ | 確か | — | — | — | `$bh$` についての条件が印刷されているのは (38) の言明 (`provided $bh$, $a_1h$, and $a_2h$ are each consistent.`) とその導出 (`unless $bh$ is inconsistent.`)。(38.1)・(38.2) の言明に `$bh$` の条件は無い。 |
| P14-27 | (38.2) | 149 | 導出のあと | — | `The reason why this theorem has generally been known as the Inverse Principle of Probability is obvious.` | b・d | (38)、(38.1) | 候補 | 読みによる | — | — | — | §6 の見出しは `\textit{The Inverse Principle} :` (folio 148) で、その下の番号つきの式は (38)・(38.1)・(38.2)。`this theorem` がどれかは頁に書かれていない。(38.2) 自身も同じ見出しの下にある。 |
| P14-28 | (38.2) | 149 | 導出のあと | — | `The Inverse Principle has been usually employed to deal with the latter class of problem.` | d | (38)、(38.1) | 候補 | 読みによる | — | — | — | P14-27 と同じ事情。 |
| P14-29 | (38.2) | 149 | つぎの節の導入 | ch14-118 | `The Multiplication Theorems given above deal with the combination of \textit{conclusions} ; given $a/h_1$ and $a/h_2$ we considered the relation of $a_1a_2/h$ to these probabilities.` | b・d | (36)、(37) | すべて | 確か | — | — | — | 語は §5 の見出し `\textit{The Multiplication Theorems} :` (folio 148) と同じで、その下の番号つきの式は (36)・(37)。この文は §7 の見出しのあと、(39) の前にあり、(38.2) の導出の文ではない (範囲の決めで (38.2) に付けた)。頁の字は `given $a/h_1$ and $a/h_2$` で、(36) の言明の `$a_1/h$`、`$a_2/h$` と違う (台帳 ch14-118 の転記も頁と同じ)。 |
| P14-30 | (40.1) | 150 | 言明 | ch14-126 | `If $p=\tfrac{1}{2}$,` | e (線引きの外) | (40) | 1 つ | 読みによる | — | — | — | 文字 `$p$` は (40) の言明の `where $p=a/h_1$ and $q=a/h_2$.` で約束されている。(40.1) に番号も語も無い。種類 (e) の線引き (定義 XV〜XIX の記法) の外。 |
| P14-31 | (40.1) | 150 | 導出のあと | — | `These results are not very valuable and show the need of an original method of reduction.` | b | (39)、(40) | 候補 | 読みによる | — | — | — | §7 の番号つきの式は (39)・(40)・(40.1)。`These results` がどこまでかは頁に書かれていない ((40.1) 自身も同じ節にある)。 |
| P14-32 | (40.1) | 150 | 導出のあと | — | `This is supplied by Mr.~W.~E. Johnson's \textit{Cumulative Formula}, which is at present unpublished but which I have his permission to print below.\textsuperscript{1}` | d | (46) | 1 つ | 確か | — | — | — | (46) は `\textit{The Cumulative Formula} :` の名で印刷されている (folio 151)。この文に番号は無い。文の終わりの脚注 1 は `propositions (41) to (49) below` と番号を挙げる (mentions にある)。 |
| P14-33 | (41) | 150 | 言明 | ch14-133 | `$ab/h=\{a^{h}b\}\mathbin{.}a/h\mathbin{.}b/h,$` | e | Def. XV | 1 つ | 確か | — | — | — | 波括弧の記号 `$\{a^{h}b\}$` は定義 XV の記号。番号は無い (導出は `since $ab/h=a/bh\mathbin{.}b/h.$` の 1 行)。 |
| P14-34 | (41.1) | 151 | 言明 | ch14-137 | `$abc/h=\{a^{h}b^{h}c\}\mathbin{.}a/h\mathbin{.}b/h\mathbin{.}c/h.$` | e | Def. XVI | 1 つ | 確か | — | — | — | 上つきの `$h$` が 2 つある記号 `$\{a^{h}b^{h}c\}$` は定義 XVI の式に出る。導出の 2 行は `$\{ab^{h}c\}$` と `$\{a^{h}b\}$` (上つきの `$h$` が 1 つの形) で書かれ、`by (41),` `by (41).` とある。その積を `$\{a^{h}b^{h}c\}$` に置き換える所には番号も語も無い (定義 XVI の 1 番めの式と同じ形)。 |
| P14-35 | (41.2) | 151 | 言明 | ch14-140 | `And in general` | c | (41.1)、(41) | 候補 | 読みによる | — | — | — | すぐ前の番号つきの式は (41.1) (命題が 3 つ)。命題が 2 つの式は (41)。語がどこまでを受けるかは頁に書かれていない。導出は印刷されていない。 |
| P14-36 | (41.2) | 151 | 言明 | ch14-140 | `$abcd\ldots/h=\{a^{h}b^{h}c^{h}d^{h}\ldots\}\mathbin{.}a/h\mathbin{.}b/h\mathbin{.}c/h\mathbin{.}d/h\ldots$` | e | Def. XVI | 1 つ | 確か | — | — | — | 上つきの `$h$` が 2 つ以上ある波括弧は定義 XVI の式に出る。項が 4 つ以上で、どの項のあいだにも上つきの `$h$` がある形は、定義 XVI の 2 つの式には印刷されていない。 |
| P14-37 | (42) | 151 | 言明 | ch14-141 | `$\{a^{h}b\}=\{b^{h}a\},$` | e | Def. XV | 1 つ | 確か | — | — | — | 定義 XV の記号。導出は `since $a/bh\mathbin{.}b/h=b/ah\mathbin{.}a/h.$` の 1 行で、番号は無い。 |
| P14-38 | (42.1) | 151 | 言明 | ch14-143 | `$\{a^{h}b^{h}c\}=\{a^{h}c^{h}b\},$` | e | Def. XVI | 1 つ | 確か | — | — | — | 定義 XVI の式に出る記号。導出は `since $a/h\mathbin{.}b/h\mathbin{.}c/h=a/h\mathbin{.}c/h\mathbin{.}b/h.$` の 1 行で、番号は無い。 |
| P14-39 | (42.2) | 151 | 言明 | — | `And in general we have \textit{a commutative rule}, by which the order of the terms may be always commuted---` | c | (42.1)、(42) | 候補 | 読みによる | — | — | — | すぐ前の番号つきの式は (42.1)、その前が (42)。語がどこまでを受けるかは頁に書かれていない。導出は印刷されていない。 |
| P14-40 | (42.2) | 151 | 言明 | ch14-145 | `$\{a^{h}bc^{h}\,def\,{}^{h}g\}=\{bc^{h}a^{h}g^{h}\,def\}$` | e | Def. XVI | 1 つ | 確か | — | — | — | 上つきの `$h$` が 2 つ以上ある波括弧 (定義 XVI の式に出る形)。2 つめの例 (台帳 ch14-146) も同じ。 |
| P14-41 | (43) | 151 | 言明 | — | `As a multiplier the separative factor operates so as to separate the terms that may be associated (or joined) in the multiplicand.` | d | Def. XVI、Def. XV | 候補 | 読みによる | — | — | — | `separative factors` の名は定義 XVI のすぐ後に印刷されている (`These coefficients thus belong by definition to a general class of operators, which we may call \textit{separative factors}.`、folio 150)。`These coefficients` が定義 XV の係数と定義 XVI の係数のどこまでかは頁に書かれていない。 |
| P14-42 | (43) | 151 | 言明 | ch14-147 | `$\{ab^{h}cd^{h}e\}\mathbin{.}\{a^{h}b\}=\{a^{h}b^{h}cd^{h}e\},$` | e | Def. XV、Def. XVI | すべて | 確か | — | — | — | `$\{a^{h}b\}$` は定義 XV の記号、ほかの 2 つは定義 XVI の式に出る記号。この等式は、定義 XVI の 2 番めの式 (`and similarly`) と、左辺の 2 つの因子の順序と積の点の高さを除いて同じ形。番号も語も無い (導出は `for … and also …` の 3 行、台帳 ch14-148〜ch14-150)。 |
| P14-43 | (44) | 151 | 言明 | ch14-152 | `$\{a^{h}b\}\cdot\{ab\}=\{a^{h}b\}.$` | e | Def. XV | 1 つ | 確か | — | — | — | `$\{a^{h}b\}$` は定義 XV の記号。上つきの `$h$` の無い `$\{ab\}$` は、定義 XV・XVI の式には印刷されていない。 |
| P14-44 | (44.1) | 151 | 言明 | ch14-155 | `If $\{a^{h}b\}=1$,` | e | Def. XV | 1 つ | 確か | — | — | — | 定義 XV の記号。 |
| P14-45 | (44.1) | 151 | 言明 | ch14-156 | `it follows that $a/h$ and $b/h$ are independent arguments ; and conversely.` | d | Def. XIII | 1 つ | 読みによる | — | — | — | `independent` は定義 XIII の語 (`the probabilities $a_1/h$ and $a_2/h$ are \textit{independent}.`、folio 138)。ここは `independent arguments` で、番号は無い。何から follows かは書かれておらず、導出は印刷されていない。語を使うことを指示に数えるかどうかは読みによる。 |
| P14-46 | (45) | 151 | 言明 | ch14-157 | `Rule of Repetition $\{aa^{h}b\}=\{a^{h}b\}$.` | e | Def. XV | 1 つ | 確か | — | — | — | 定義 XV の記号 (上つきの `$h$` が 1 つ)。 |
| P14-47 | (46) | 151 | 導出 | ch14-161 | `Take $n+1$ propositions $a$, $b$, $c\ldots$ Then by repetition` | d | (45) | 1 つ | 読みによる | — | — | — | すぐ上の (45) は `Rule of Repetition` の名で印刷されている。番号 (46) のすぐ後の比例式は `$a$` について書かれ、この語のあとの比例式は `$a$`、`$b$`、`$c\ldots$` についての積で書かれている。`repetition` が (45) の名を指すのか、同じ項目の比例式を繰り返すことを言うのか (その場合はほかの項目への指示にならない) は、頁の語からは決まらない。 |
| P14-48 | (46) | 152 | 言明 | ch14-171 | `$(x/h)^{n}\mathbin{.}x/habc\ldots\propto\{a^{xh}b^{xh}c\ldots\}\mathbin{.}x/ah\mathbin{.}x/bh\mathbin{.}x/ch\ldots$` | e | Def. XVI | 1 つ | 確か | — | — | — | 上つきが 2 つ以上ある波括弧 (定義 XVI の式に出る形で、上つきは `$xh$`)。場所を「言明」としたのは `statements.json` の言明の範囲 (`where variations of $x$ are involved` まで) による。番号 (46) のすぐ後の比例式 (folio 151) に波括弧は無く、波括弧は `by (41.2),` とある行から出る。 |
| P14-49 | (46) | 152 | 導出のあと | ch14-172 | `and (2) $\{a^{xh}b^{xh}c\ldots\}$, etc., \textit{i.e.} the coefficients of dependence between $a$, $b$, and $c\ldots$ on hypotheses $xh$, etc.` | c・d | Def. XV、Def. XVI | 候補 | 読みによる | — | — | — | `the coefficient of dependence` の名は、(41) の導出のあとに、`$\{a^{h}b\}$` (定義 XV の記号) について印刷されている (`Thus we may also call $\{a^{h}b\}$ \textit{the coefficient of dependence} between $a$ and $b$ on hypothesis $h$.`、folio 151)。ここでは、上つきが 2 つ以上ある記号 (定義 XVI の式に出る形) にその名が付けられている。 |
| P14-50 | (46.1) | 152 | 言明 | ch14-176 | `$abc\ldots/xh=\{a^{xh}b^{xh}c\ldots\}\,a/xh\mathbin{.}b/xh\mathbin{.}c/xh\ldots$` | e | Def. XVI | 1 つ | 確か | — | — | — | 定義 XVI の式に出る形の記号。前件のこの式は、(46) の導出で `by (41.2),` とある行と同じ形 (そこでは右辺が `$\overset{n+1}{\Pi}a/xh$`)。(46.1) に番号も語も無く、導出は印刷されていない。 |
| P14-51 | (46.1) | 153 | 導出のあと | — | `Mr.~Johnson is the first to arrive at the simple relation, expressed above, between the direct and the inverse formul\ae{} :` | b・d | (41.2)、(46) | 候補 | 読みによる | — | — | — | `expressed above` のすぐ前の番号つきの式は (46.1) 自身 (その場合はほかの項目への指示にならない)。`the direct and the inverse formul\ae{}` に番号は無い。(46.1) の前件は (41.2) の式で `$h$` を `$xh$` にした形、後件は (46) の最後の式から因子 `$(x/h)^{n}$` を除いた形 (COLLATION_INDEX_1921 の (46.1) の行)。どの項目を指すかは頁の語からは決まらない。 |
| P14-52 | (46.1) | 153 | 導出のあと | — | `viz. that the \textit{same} coefficient is required for correcting the simple formul\ae{} of multiplication in both cases.` | d | (36)、(37) | 候補 | 読みによる | — | — | — | `the simple formul\ae{} of multiplication` に番号は無い。§5 `\textit{The Multiplication Theorems} :` の下の番号つきの式は (36)・(37)。どの式を指すかは頁に書かれていない。 |
| P14-53 | (46.1) | 153 | 導出のあと | — | `As he remarks, however, while the direct formula gives the required probability directly by multiplication, the inverse formula gives only the \textit{comparative} probability.` | d | (41.2)、(46) | 候補 | 読みによる | — | — | — | P14-51 と同じ事情。 |
| P14-54 | (46.2) | 153 | 言明 | ch14-178 | `If $x$, $x'$, $x''\ldots$ are exclusive and exhaustive alternatives,` | d | (24.7) | 1 つ | 読みによる | — | — | (24.7) | 語 `exclusive and exhaustive alternatives` は (24.7) の言明に印刷されている。同じ項目の導出の 2 行めに `by (24.7).` と番号がある (citations にある)。言明のこの語には番号が無い。語を使うことを指示に数えるかどうかは読みによる。 |
| P14-55 | (46.2) | 153 | 言明 | ch14-178 | `$\{a^{xh}b^{xh}c\ldots\}\overset{n-1}{\Pi}x/ah$` | e | Def. XVI | 1 つ | 確か | — | — | — | 定義 XVI の式に出る形の記号 (上つきは `$xh$`)。 |
| P14-56 | (46.2) | 153 | 言明 | ch14-178 | `$(x/h)^{-n}\mathbin{.}\{a^{xh}b^{xh}c\ldots\}\overset{n-1}{\Pi}x/ah$` | e (線引きの外) | (46) | 1 つ | 読みによる | — | — | — | 文字 `$n$` は (46) の中の `Take $n+1$ propositions $a$, $b$, $c\ldots$` で、上に数を載せた `$\Pi$` は同じ (46) の `which may be written` のあとで印刷されている。(46.2) に `$n$` と `$\Pi$` の約束は無い。導出の 1 行め `since $x/habc\ldots\propto(x/h)^{-n}\{a^{xh}b^{xh}c\ldots\}\overset{n-1}{\Pi}x/ah,$` にも番号が無い。種類 (e) の線引き (定義 XV〜XIX の記法) の外。 |
| P14-57 | (47.1) | 153 | 言明 | ch14-187 | `The above formula may be written in the condensed form` | b・c | (47) | 1 つ | 確か | — | — | — | すぐ前の番号つきの式は (47) で、あいだにほかの番号つきの項目は無い。導出は印刷されていない。 |
| P14-58 | (47.1) | 153 | 言明 | ch14-187 | `$\{abc\ldots{}^{h}x\}=\frac{1}{\{a^{h}b^{h}c^{h}\ldots\}}\cdot\{a^{xh}b^{xh}c^{xh}\ldots\}\cdot[\{a^{h}x\}\cdot\{b^{h}x\}\cdot\{c^{h}x\}\ldots].$` | e | Def. XV、Def. XVI | すべて | 確か | — | — | — | `$\{abc\ldots{}^{h}x\}$`、`$\{a^{h}x\}$` などは上つきが 1 つ (定義 XV の記号)、`$\{a^{h}b^{h}c^{h}\ldots\}$`、`$\{a^{xh}b^{xh}c^{xh}\ldots\}$` は上つきが 2 つ以上 (定義 XVI の式に出る形)。 |
| P14-59 | (48) | 153 | 言明 | ch14-188 | `$\frac{\{a^{xh}b^{xh}c^{xh}\ldots\}}{\{a^{\bar{x}h}b^{\bar{x}h}c^{\bar{x}h}\ldots\}}$` | e | Def. XVI | 1 つ | 確か | — | — | — | 定義 XVI の式に出る形の記号 (上つきは `$xh$`、`$\bar{x}h$`)。 |
| P14-60 | (48) | 153 | 言明 | ch14-188 | `$\{x/h\}^{n}x/habc\ldots$` | e (線引きの外) | (46) | 1 つ | 読みによる | — | — | — | 文字 `$n$` は (46) の中の `Take $n+1$ propositions $a$, $b$, $c\ldots$` で約束されている。(48) に `$n$` の約束は無い (導出は `This follows at once from (46.2),` と番号つき)。種類 (e) の線引き (定義 XV〜XIX の記法) の外。 |
| P14-61 | (48) | 153 | 導出 | — | `This follows at once from (46.2), since $x$ and $\bar{x}$ are exclusive and exhaustive alternatives.` | d | (24.7) | 1 つ | 読みによる | — | (46.2) | — | 語 `exclusive and exhaustive alternatives` は (24.7) の言明に印刷されている。同じ文の `from (46.2),` は番号つき (citations にある) で、(46.2) の言明は同じ語で始まる。語を使うことを指示に数えるかどうかは読みによる。 |
| P14-62 | (48.1) | 154 | 言明 | ch14-190 | `$\{a^{xh}bcd\ldots\}\cdot x/ah$` | e | Def. XV | 1 つ | 確か | — | — | — | 上つきが 1 つの波括弧 (定義 XV の記号の形で、上つきは `$xh$`)。(48.1) に番号も語も無く、導出は印刷されていない。 |
| P14-63 | (49) | 154 | 言明 | ch14-192 | `\textit{I.e.} if $\{a^{xh}b^{xh}c\ldots\}$ and $\{a^{\bar{x}h}b^{\bar{x}h}c\ldots\}$ are not less than unity,` | e | Def. XVI | 1 つ | 確か | — | — | — | 定義 XVI の式に出る形の記号。同じ言明の `$\{a^{h}b^{h}c^{h}d\ldots\}$` も同じ (台帳 ch14-194)。 |
| P14-64 | (49.1) | 155 | 言明 | — | `The above proposition can be generalised for the case of exclusive alternatives $x$, $x'$, $x''\ldots$ (in place of $x$, $\bar{x}$).` | b・c | (49) | 1 つ | 確か | — | — | — | すぐ前の番号つきの式は (49) で、あいだにほかの番号つきの項目は無い。 |
| P14-65 | (49.1) | 155 | 言明 | — | `The above proposition can be generalised for the case of exclusive alternatives $x$, $x'$, $x''\ldots$ (in place of $x$, $\bar{x}$).` | d | (24.1)、(24.7) | 候補 | 読みによる | — | — | — | 語 `exclusive alternatives` は (24.1) の言明 (`$a$ and $b$ are exclusive alternatives relative to the hypothesis`) と (24.7) の言明 (`a set of exclusive and exhaustive alternatives`) に印刷されている。ここに番号は無い。語を使うことを指示に数えるかどうかは読みによる。 |
| P14-66 | (49.1) | 155 | 言明 | ch14-209、ch14-210 | `For $\{a^{h}b^{h}c^{h}\ldots\}$ $=x/h\mathbin{.}\{a^{xh}b^{xh}c\ldots\}\{a^{h}x\}\ \{b^{h}x\}\{c^{h}x\}\ldots$` | e | Def. XV、Def. XVI | すべて | 確か | — | — | — | `$\{a^{h}x\}$` などは定義 XV の記号、`$\{a^{h}b^{h}c^{h}\ldots\}$`、`$\{a^{xh}b^{xh}c\ldots\}$` は定義 XVI の式に出る形。この展開の式に番号も語も無い。 |

### 確かさが「読みによる」の記録

P14-01 (24)、P14-02 (24.5)、P14-03 (24.7)、P14-04 (25)、P14-06 (25)、P14-09 (26.1)、P14-10 (28)、P14-11 (28.1)、P14-13 (30)、P14-14 (32)、P14-15 (32)、P14-18 (34)、P14-19 (35)、P14-20 (38)、P14-21 (38.1)、P14-23 (38.2)、P14-24 (38.2)、P14-25 (38.2)、P14-27 (38.2)、P14-28 (38.2)、P14-30 (40.1)、P14-31 (40.1)、P14-35 (41.2)、P14-39 (42.2)、P14-41 (43)、P14-45 (44.1)、P14-47 (46)、P14-49 (46)、P14-51 (46.1)、P14-52 (46.1)、P14-53 (46.1)、P14-54 (46.2)、P14-56 (46.2)、P14-60 (48)、P14-61 (48)、P14-65 (49.1)

### 何も見つからなかった論理式 (none)

(24.1)、(24.2)、(24.3)、(24.4)、(24.6)、(26)、(27)、(27.1)、(29)、(29.1)、(29.2)、(29.3)、(31)、(33)、(36)、(37)、(39)、(40)、(47)

## 8. 見たが拾わなかった語句

拾うかどうかを決めた箇所の控え。3 節の決まりのどれにあたるかを書く。網羅ではない (すぐ前の行を受けるだけの語は 1 つずつ挙げていない)。

| 式 | folio | 頁の語句 | 拾わなかった理由 |
|---|---|---|---|
| — | 144〜149 | `2. \textit{The Addition Theorems} : / 3. \textit{Irrelevance and Independence} : / 4. \textit{Theorems of Relevance} : / 5. \textit{The Multiplication Theorems} : / 6. \textit{The Inverse Principle} : / 7. \textit{Theorems on the Combination of Premisses} :` | 節の見出しで、式の言明・導出の語ではない (見出しの語と同じ名で呼ぶ箇所は拾った: P14-18・P14-27〜P14-29)。 |
| (24) | 144 | `The argument is valid, since the probability $(b/h-ab/h)$ is equal to $\bar{a}b/h$, as appears from the preceding proof, and, therefore, exists.` | 同じ項目の導出の中の、番号のない行を指す。 |
| (24) | 144 | `This important theorem gives the probability of` | その項目自身を指す。 |
| (24.1) | 144 | `\textit{i.e.} if $a$ and $b$ are exclusive alternatives relative to the hypothesis,` | 同じ言明の条件を語で言い直す。指す先になる番号つきの項目が無い。 |
| (24.1) | 144 | `This is the ordinary rule for the addition of the probabilities of exclusive alternatives.` | その項目自身を指す。 |
| (24.3) | 144 | `This follows from (24) and (24.2).` | 番号が書かれている (citations・mentions にある)。 |
| (24.6) | 145 | `it follows by repeated application of X. that` | 番号が書かれている (citations・mentions にある)。 |
| (24.7) | 145 | `\textit{i.e.} if $p_1p_2\ldots p_n$ form, relatively to $h$, a set of exclusive and exhaustive alternatives,` | 同じ言明の条件を語で言い直す。指す先になる番号つきの項目が無い。 |
| (25) | 145 | `by hypothesis,` | その項目の言明の仮定を指す。 仮定の語については P14-04。 |
| (25) | 145 | `by (9) if $ah$ is not inconsistent ;` | 番号が書かれている (citations・mentions にある)。 `not inconsistent` は第 XII 章の定義の語を条件として使うだけで、式とのあいだの行き来が無い。 |
| (27) | 146 | `by (24) and hypothesis` | その項目の言明の仮定を指す。 |
| (28) | 146 | `together with the hypothesis.` | その項目の言明の仮定を指す。 |
| (29) | 146 | `whence the result.` | その項目自身を指す。 (29.1) の同じ語も同じ。 |
| (29.1) | 146 | `As in (20)` | 番号が書かれている (citations・mentions にある)。 |
| (30) | 146 | `if $h_1\bar{h}_2$ is not inconsistent.` | 第 XII 章の定義の語を条件として使うだけで、式とのあいだの行き来が無い。 導出の終わりの同じ語は拾った (P14-12)。 |
| (31) | 147 | `and $a_2h$ is not inconsistent,` | 第 XII 章の定義の語を条件として使うだけで、式とのあいだの行き来が無い。 |
| (31) | 147 | `If, that is to say, $a_1$ is irrelevant to the argument $a_2/h$ (see XIV.), and $a_2$ is not inconsistent with $h$ : then $a_2$ is irrelevant to the argument $a_1/h$ ; and $a_1/h$ and $a_2/h$ are independent (see XIII.).` | 番号が書かれている (citations・mentions にある)。 |
| (32) | 147 | `by hypothesis ;` | その項目の言明の仮定を指す。 |
| (32) | 147 | `Thus if $h_1$ is favourably relevant to the argument $a/h$, $a$ is favourably relevant to the argument $h_1/h$.` | 語 favourably relevant を定める番号つきの項目が第 II 部の 139 項目に無い。 |
| (32) | 147 | `This constitutes a formal demonstration of the generally accepted principle that` | その項目自身を指す。 |
| (33) | 147 | `If $x$ is favourable to $a/h$, and $h_1$ is not less favourable to $a/hx$ than $x$ is to $a/hh_1$,` | 語 favourable・more favourable は (33) の前の番号のない文 (folio 147、P14-15・P14-16 の段落) で述べられ、番号つきの項目を直接には指さない。(33.1)・(34)・(35) の言明の同じ語も同じ。 |
| (33) | 147 | `and by hypothesis the second term on the right is greater than unity` | その項目の言明の仮定を指す。 |
| (34) | 147 | `This follows by the same reasoning as (33),` | 番号が書かれている (citations・mentions にある)。 同じ文の続きは拾った (P14-18)。 |
| (35) | 148 | `By judging the influence of $x$ and $h_1x$ on the arguments $a/h$ and $a/hh_1$,` | その項目自身を指す。 |
| (36) | 148 | `Hence, when $a_1/h$ and $a_2/h$ are independent, we can arrive at the probability of $a_1$ and $a_2$ jointly` | その項目自身を指す。 語 independent は導出に `by XIII.` と番号つきである。 |
| (38) | 148 | `provided $bh$, $a_1h$, and $a_2h$ are each consistent.` | 第 XII 章の定義の語を条件として使うだけで、式とのあいだの行き来が無い。 導出の終わりの語は拾った (P14-20)。 |
| (38.2) | 149〜150 | `In this paragraph the corresponding problem of the combination of \textit{premisses} will be treated ; given $a/h_1$ and $a/h_2$ we shall consider the relation of $a/h_1h_2$ to these probabilities.` | 節 (§7) を指し、番号つきの項目を指す語が無い。 |
| (41) | 151 | `Thus we may also call $\{a^{h}b\}$ \textit{the coefficient of dependence} between $a$ and $b$ on hypothesis $h$.` | 名を付ける文で、ほかの項目を指さない (記号は P14-33 と同じ定義 XV の記号)。 |
| (43) | 151 | `Thus` | すぐ前の文を受けるだけ。 |
| (43) | 151 | `Similarly (for example)` | 同じ項目の中の 1 つめの例とその導出を指す。 |
| (44) | 151 | `By a symbolic convention, therefore, we may put $\{ab\}=1$.` | 約束を置く文で、ほかの項目を指さない。 |
| (45) | 151 | `Rule of Repetition` | その項目自身の名。 |
| (46) | 151 | `\textit{The Cumulative Formula} :` | その項目自身の名。あとの `The cumulative formula is to be applied when,` `What corresponds to the cumulative formula` `this second incorrect statement of the formula` (folio 152) も同じ。 |
| (46) | 152 | `which may be written` | 同じ項目の導出の中の、番号のない行を指す。 (46) の中に 2 回ある。 |
| (46) | 152 | `See p 180 below.` | 脚注 1。頁だけを挙げ、番号つきの項目を指さない。 |
| (46.1) | 153 | `This result is exceedingly interesting.` | その項目自身を指す。 |
| (47) | 153 | `whence the result, since` | その項目自身を指す。 |
| (48) | 153 | `(It is assumed that $xh$, $\bar{x}h$, and $ah$, etc., are not inconsistent.)` | 第 XII 章の定義の語を条件として使うだけで、式とのあいだの行き来が無い。 |
| (48) | 154 | `This formula gives $x/habc\ldots$ in terms of $x/ah$, $x/bh$, etc.,` | その項目自身を指す。 |
| (48.1) | 154 | `This gives the effect on the odds` | その項目自身を指す。 |
| (49) | 154 | `\textit{I.e.}` | 同じ言明の語の部分を記号で書き直す。ほかの項目を指さない (記号は P14-63)。 |
| (49) | 154 | `(since $\{a^{xh}b^{xh}c\ldots\}$ and $\{a^{\bar{x}h}b^{\bar{x}h}c\ldots\}$ are not less than unity),` | その項目の言明の仮定を指す。 `by the hypothesis that the evidence favours $x$` も同じ。 |
| (49) | 154 | `increases the value of this expression.` | 同じ項目の導出の中の、番号のない行を指す。 `for the same reason` も同じ。 |
| (49.1) | 155 | `from which it follows that,` | 同じ項目の導出の中の、番号のない行を指す。 |
| (49.1) | 155 | `Mr.~Johnson describes this result as a generalisation of the corrected “\,middle term fallacy\,” (see Chap.~V. \S\,4).` | その項目自身を指す。 括弧の中は章と節 (第 I 部) で、番号つきの項目を指さない。 |
