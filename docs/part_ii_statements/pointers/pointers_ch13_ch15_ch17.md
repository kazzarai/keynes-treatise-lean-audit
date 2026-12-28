# 第 13 章・第 15 章・第 17 章の式の導出にある「番号のない指示」

このファイルは `build_pointers.py` が `pointers_ch13_ch15_ch17.source.txt` から作る。手で直さない。同じ中身のデータは `pointers_ch13_ch15_ch17.json`。

## 対象

J. M. Keynes, *A Treatise on Probability* (London: Macmillan, 1921) 第 II 部の、第 13 章・第 15 章・第 17 章の番号つきの論理式 57 個 (第 13 章 34・第 15 章 6・第 17 章 17。folio 139〜143、159〜163、186〜194)。
`docs/part_ii_statements/statements.json` (v1.49、SHA-256 `1afb5099a17881817a9d230e46a92ebfcee33ab001b004019ec2f932969bd7a1`) の、`kind` が `formula` で `chapter` がこの 3 章の項目である。このうち `citations` が空のものは 20 個。

`statements.json` は、導出が**番号で**挙げた根拠 (`citations`) と、番号が別の目的で出る箇所 (`mentions`) を記録している。ここに記録するのは、頁が**番号を書かずに**ほかの番号つきの項目、またはその導出を指している語句である。基準は 1921 年版の頁で、語句は頁の画像から読んだ。

## 拾う種類

- **(a)** 同じ導出を指す語 (Similarly、In the same way、as before など)
- **(b)** 前の式・上の式を指す語 (the above、the preceding、this formula など)
- **(c)** 書き換え・一般化・特別な場合であることを言う語 (may be written、i.e.、generalise など) で、番号が書かれていないもの
- **(d)** 定義・公理・定理を、番号でなく名や語で呼ぶ語
- **(e)** 指す語は無いが、式が、ほかの項目で導入された記法を使っているもの

(e) は 2 つに分けて記録した (`e_scope`)。

- 「定義 XV〜XIX」: 定義 XV・XVI・XVII・XVIII・XIX で導入された記法 (依頼の線引き)。第 12 章の定義 I〜XIV の記法は、ほとんどの式が使うので挙げない。
- 「番号つきの式が導入した記法」: 番号つきの**式**の中で導入された記号や文字 ((16.1) の ⊃、(56) の u・y・z、(57) の nᵣ、(57.1) の mᵣ、(58) の yₙ・t など) を、番号を書かずに使うもの。依頼の (e) の線引きの外にあり、迷うものとして拾った。この組はすべて「読みによる」にしてある。

`certainty` は、「確か」＝語句が頁にあり、指す先が 1 つに決まる／「読みによる」＝それ以外 (指す先が 1 つに決まらない、拾うかどうかが決まらない)。指す先が 1 つに決まらないときは候補を並べ、決まらない理由を注に書いた。候補の挙げ方は作業役によるもので、頁に書いてあるのは語句だけである。

`already` は、同じ項目について `statements.json` の `citations`・`mentions` にある語句を、拾った語句が含むときに「既記録」とする (道具が機械で付ける)。その場合も、ここで拾った指す先が記録にあるとは限らない (注に書いた)。

語句は `statements.json` の言明と同じ書き方 (LaTeX) で写した。`\kOmit` は、間の語を略した所。導出の行は `statements.json` に無いので、頁から写した。

## 拾わないもの

1. 「Hence」「Therefore」「∴」「whence」のように、すぐ前の行を受けるだけの語。
2. 同じ導出の中の、番号のない行を指す語 (同じ項目の言明や条件を指す「the result」「by hypothesis」も含む)。ただし、導出の中の「i.e.」が、番号の付いていない書き換えを言う 2 箇所 ((51)・(56)) は、依頼が (c) に「i.e.」を挙げているので、迷うものとして拾い、「読みによる」にした。
3. 定義 I〜XIV の語 (certain・impossible・inconsistent・group・equivalent など) を、指す語を伴わずに使っている所。第 13 章の言明と導出のほとんどにあるので、(e) の線引きにならって挙げなかった (作業役の線引き)。ただし、定義 XIII・XIV の語 (independent・relevant) が出る所と、「define」「we assume」の語がある所は、数が少ないので (d) として拾い、「読みによる」にした。
4. 番号も、ほかの項目を指す語も無しに使われている手順 (たとえば (21) の「積が 0 なら因子の一方が 0」、(57.6) の式)。これは語句の記録ではないので、今回は拾っていない。
5. 章・節・頁・Boole の問題番号を指す語、第 III 部を指す語。

見たうえで拾わなかった語句のうち、紛れやすいものは下の「見たが拾わなかった語句」に理由つきで挙げた (全部ではない)。

## 確かめた範囲と確かめていない範囲

- 読んだ頁: folio 139・140・141・142・143・159・160・161・162・163・186・187・188・189・190・191・192・193・194 (19 頁)。`materials/原典照合1921/img_all/folio_NNN.png` で 1 頁ずつ読み、folio 139・141・142・162・190 は原寸の画像 (`img_all/hires/`) の切り抜きでも語句を見た。
- 指す先の語を確かめるために読んだ頁: folio 133・134・135・158 (定義 VII、公理 (i.)・(iii.) と §1・§5 の文、定義 XVII〜XIX)。
- 読んでいない頁にある指す先: 定義 XIII・XIV (folio 138)、(24.1) (folio 144)、第 XI 章の「real group」(folio 129・130)。これらの語は `statements.json` の言明と台帳の原文欄によった。
- 読み手は 1 人で、1 回読んだ。拾いもれが無いことは確かめていない。とくに「拾わないもの」の 3・4 に当たる所は全部を数えていない。
- 台帳の行 ID は、語句が式の行にあるものだけ付けた。地の文だけの語句には行が無い (注に近くの行を書いた)。
- 第 14 章・第 16 章と、第 17 章の folio 195 以降 (番号のふり直しの (1)〜(12) を含む) は対象の外で、見ていない。

## 数

| | 数 |
|---|---|
| 対象の論理式 | 57 |
| 記録のある式 | 27 |
| 何も見つからなかった式 (`none`) | 30 |
| 記録 (1 箇所 1 行。前を指す側と後ろを指す側は別の行) | 42 |
| 　種類 (a) | 2 |
| 　種類 (b) | 11 |
| 　種類 (c) | 4 |
| 　種類 (d) | 7 |
| 　種類 (e) | 18 |
| 　　(e) のうち「定義 XV〜XIX」 | 4 |
| 　　(e) のうち「番号つきの式が導入した記法」 | 14 |
| 　「確か」 | 6 |
| 　「読みによる」 | 36 |
| 　後ろの項目を指すもの | 2 |
| 　番号つきの項目でない所を指すもの | 1 |
| 　`already` が「既記録」 | 2 |
| `citations` が空の式 20 個のうち、記録のあるもの | 17 |

## 記録 (頁順)

| ID | 式 | folio | 台帳の行 | 所 | 語句 (頁のまま) | 種類 | 指す先 | certainty | already | 注 |
|---|---|---|---|---|---|---|---|---|---|---|
| p01 | (1.2) | 139 | ch13-012 ch13-013 | 言明 | Similarly, if $\bar{a}/h=1$, $a/h=0$. | (a) | (1.1) | 確か | — | 番号 (1.2) のもとにあるのはこの 1 文だけで、導出の行も「by …」も無い。すぐ前にあるのは (1.1) とその導出 (by (1),・by (iv. b),・by (iv. c).)。 |
| p02 | (1.4) | 139 | ch13-019 ch13-020 | 言明 | Similarly, if $\bar{a}/h=0$, $a/h=1$. | (a) | (1.3) | 確か | — | 番号 (1.4) のもとにあるのはこの 1 文だけで、導出の行も「by …」も無い。すぐ前にあるのは (1.3) とその導出 (by (1),・by (iv. b),・by (iv. c).)。 |
| p03 | (14) | 141 | — | 導出 | Let $f$ be the group of assumptions, common to $a$ and $b$, which we have supposed to be included in every real group ; | (b) | 番号つきの項目ではない: 第 XII 章 §5 の公理 (i.)〜(iii.) の前に置かれた文 (folio 135)「We shall assume that there is included in every premiss with which we are concerned the formal implications which allow us to assert the following axioms :」と、§1 (folio 133) の「we need only assume that our data always include those logical rules, of which the steps of our proofs are instances, together with the axioms relating to probability which we shall enunciate.」。どちらも番号つきの項目ではない。 | 読みによる | — | 「which we have supposed」が指す所を頁は挙げていない。上の 2 つの文は、前提に含まれるものについての仮定を述べる所として作業役が第 XII 章の頁から拾ったもので、頁の (14) がそこを指すと書いてあるわけではない。「real group」の語は第 XI 章にある (台帳 ch11-012・ch11-018 の原文欄、folio 129・130。この 2 頁は今回読んでいない)。この文には台帳の行が無い (次の式の行は ch13-096)。 |
| p04 | (15) | 142 | ch13-109 | 導出 | since we assume that $h$ is not inconsistent, and hence | (d) | Ax. (i.) | 読みによる | — | 公理 (i.) (folio 135) に「and that $h$ is not an inconsistent conjunction」がある。頁はここで公理 (i.) の番号も名も挙げていない。すぐ前の「by (14),」は citations に既記録 (別の語句)。 |
| p05 | (16.3) | 142 | ch13-129 | 言明のあとの地の文 | Thus, if we define a &#96;\,group\,' as a set of propositions, which follow from and are certain relatively to the proposition which specifies them, this proposition proves that, if $h_2\supset h_1$ and $h_2$ belong to a group $h_2h$, then $h_1$ also belongs to this group. | (d) | Def. VII | 読みによる | — | 定義 VII (folio 134) は「The class of propositions $a$ such that $a/h=1$ is \textit{the group specified by $h$} or (for short) \textit{the group $h$}.」。頁は「if we define」と書き、定義 VII の番号を挙げていない。語も定義 VII と同じではない。「this proposition」は (16.3) 自身。 |
| p06 | (16.3) | 142 | ch13-127 | 言明 | If $(h_2\supset h_1)/h=1$ and $h_2h$ is not inconsistent, $h_1/h_2h=1$. | (e) 番号つきの式が導入した記法 | (16.1) | 読みによる | — | 記号 $\supset$ は (16.1) の「where &#96;\,$\supset$\,' symbolises &#96;\,implies.'」で導入される (folio 142)。(16.1) の番号は書かれていない。指す先は 1 つだが、定義 XV〜XIX の記法ではなく、依頼の (e) の線引きの外なので「読みによる」。前の文「We may write (16.2) :」は mentions に既記録 (別の語句)。 |
| p07 | (17) | 142 | ch13-130 | 言明 | If $(h_1\supset\,:\,a\equiv b)/h=1$ and $h_1h$ is not inconsistent, $a/h_1h=b/h_1h$. | (e) 番号つきの式が導入した記法 | (16.1) | 読みによる | — | 記号 $\supset$ は (16.1) で導入される。導出は「This follows from (16.3) and (12).」で、(16.1) の番号は無い。指す先は 1 つだが、依頼の (e) の線引きの外なので「読みによる」。 |
| p08 | (50) | 159 | — | 言明の前の地の文 | From these axioms and definitions combined with those of Chapter XII., it is easy to show \kOmit Of the kind of proofs necessary for the complete demonstration of this the following is given as an example : | (b) | Def. XVII、Def. XVIII、Def. XIX、Ax. (vii.) | 読みによる | — | §3 の書き出しで、番号 (50) のすぐ前に立つ。第 XV 章 §2 (folio 158〜159) が番号つきで置くのは定義 XVII.・XVIII.・XIX. と公理 (vii.) の 4 つ (頁の語は複数形の「axioms」)。頁は番号を挙げない。「those of Chapter XII.」は章を指し、ここでは項目に開いていない。番号の前の文なので、(50) の記録に入れるかどうかは読みによる。この文には台帳の行が無い。 |
| p09 | (50) | 159 | ch15-014 ch15-015 ch15-016 | 言明 | If $a/f=\dfrac{1}{m}$ and $b/h=\dfrac{1}{n}$, $a/f+b/h=\dfrac{m+n}{mn}$. | (e) 定義 XV〜XIX | Def. XVII、Def. XVIII、Def. XIX、Ax. (vii.) | 読みによる | — | 確率の値を分数で書く書き方。公理 (vii.) (folio 159) は「can be expressed, by means of the convention of the foregoing definitions, as $\dfrac{q}{r}$」と言い、「the foregoing definitions」は XVII.・XVIII.・XIX.。言明のどの分数がどの定義の記法かを頁は言わない。導出は (vii.) と (XIX.) を番号で引く (citations に既記録、別の語句)。 |
| p10 | (50) | 159 | ch15-020 ch15-021 | 導出 | $\therefore\ a/f+b/h=n\mathbin{.}\mathrm{P}+m\mathbin{.}\mathrm{P}$, if this probability exists, $=\mathrm{P}+\mathrm{P}\ldots$ to $n$ terms $+\mathrm{P}+\mathrm{P}\ldots$ to $m$ terms, | (e) 定義 XV〜XIX | Def. XVII | 確か | — | $n\mathbin{.}\mathrm{P}$ は定義 XVII の $r\mathbin{.}a/h$ の書き方で、「to $n$ terms」は定義 XVII の「$r$ terms」。この 2 行に番号は無い (同じ導出の「by (XIX.),」「by (XIX.).」は別の行に付く)。 |
| p11 | (51) | 162 | ch15-031 | 脚注 | In this and the following theorems the term &#96;\,between\,' includes the limits. | (b) | [後ろ] (55)、(56.1)、(57.2)、(57.3) | 読みによる | — | (51) の言明の「between」に付いた脚注 1。「the following theorems」がどこまでかを頁は言わない。挙げたのは、statements.json の言明に語「between」がある、(51) より後の式 (機械で引いた 4 つ)。(52)・(53)・(54) の言明に「between」は無い。脚注の文は statements.json の footnotes にある (citations・mentions には無い)。 |
| p12 | (51) | 162 | ch15-036 ch15-037 | 導出 | $\therefore\ xy/h$ lies between $x/h$ and $x/h-\bar{y}/h$, \textit{i.e.} between $x/h$ and $x/h+y/h-1$. | (c) | (1) | 読みによる | — | 「i.e.」は同じ導出のすぐ前の行を受ける。前の行の $-\bar{y}/h$ が後の行で $+y/h-1$ になる書き換えに、頁は番号を付けていない。$y/h$ と $\bar{y}/h$ をつなぐ言明をもつ項目として (1) $a/h+\bar{a}/h=1$ を挙げた (挙げ方は作業役による)。依頼の「すぐ前の行を受けるだけの語は拾わない」に当たるとも読めるので「読みによる」。 |
| p13 | (51) | 162 | — | 導出のあとの地の文 | We thus have limits for $xy/h$, close enough sometimes to be useful, which are available whether or not $x/h$ and $y/h$ are \textit{independent} arguments. | (d) | Def. XIII | 読みによる | — | 「independent」は頁で斜体。定義 XIII (folio 138) は「the probabilities $a_1/h$ and $a_2/h$ are \textit{independent}」。頁は定義の番号を挙げない。続く文にも「quite independently of whether or not $x$ and $y$ are independent」がある。この文には台帳の行が無い。 |
| p14 | (52) | 162 | ch15-041 ch15-042 ch15-043 | 言明 | $x_1x_2\ldots x_{n+1}/h$ is always greater than $\sum\limits_{1}^{n+1}x_r/h-n$. | (e) 定義 XV〜XIX | Def. XVII | 読みによる | — | 確率の和から整数 $n$ を引く (導出の 2 行では $-1$、$-2$)。1 を超える整数を確率の式に書くことが定義 XVII ($r\mathbin{.}a/h$) の記法に当たるかどうかは頁に書かれていない。迷うので拾った。 |
| p15 | (53) | 162 | ch15-048 | 導出 | $\therefore\ xy/h+\bar{x}\bar{y}/h=x/h-y/h+1-2x\bar{y}/h$, | (e) 定義 XV〜XIX | Def. XVII | 読みによる | — | $2x\bar{y}/h$ は整数と確率の積。定義 XVII は $r\mathbin{.}a/h$ と点を入れて書く。頁のこの行は点なしで、番号も無い。同じ導出の「For as in (51)」は citations に既記録 (別の語句)。 |
| p16 | (54) | 162 | — | 言明のあとの地の文 | This proposition, which follows immediately from the above, is really out of place here. | (b) | (53)、(51) | 読みによる | — | 「the above」が何かを頁は言わない。すぐ上は (53) とその導出 ($xy/h=x/h-x\bar{y}/h$ と $\bar{x}\bar{y}/h=\bar{y}/h-x\bar{y}/h$) で、その 1 行めは「as in (51)」。続く文は「its close connection with conclusions (51) and (53)」と番号で言う (mentions に既記録、別の文)。この文は statements.json の notes に引かれている。台帳の行は無い (言明の行は ch15-049)。 |
| p17 | (54) | 162 | — | 言明のあとの地の文 | It is slightly unexpected, perhaps, that the difference of the probabilities that both of two events will occur and that neither of them will, is independent of whether or not the events themselves are independent. | (d) | Def. XIII | 読みによる | — | 「the events themselves are independent」。定義 XIII は確率 $a_1/h$・$a_2/h$ について「independent」と言う。頁は番号を挙げない。この文には台帳の行が無い。 |
| p18 | (56) | 188 | ch17-014 ch17-015 ch17-016 | 導出 | It follows from this that $\bar{a}_1\bar{a}_2/eh=0$, unless $e/h=0$, \textit{i.e.} $(a_1+a_2)/eh=1$, | (c) | Ax. (iii.)、(1.4) | 読みによる | — | 「i.e.」は同じ導出のすぐ前の行を受ける。$\bar{a}_1\bar{a}_2/eh=0$ を $(a_1+a_2)/eh=1$ に書き換える所に、頁は番号を付けていない。この 2 つの形をつなぐ言明をもつ項目として、公理 (iii.) の 1 行め $(a\,\overline{+\,b}\equiv\bar{a}\bar{b})/h=1$ と (1.4)「if $\bar{a}/h=0$, $a/h=1$」を挙げた (挙げ方は作業役による)。(51) の「i.e.」と同じ理由で「読みによる」。次の行は「by (24).」と番号で引く (citations に既記録、別の語句)。 |
| p19 | (56.1) | 188 | ch17-023 ch17-024 | 言明 | Suppose that we wish to find limits for the solution which are independent of $y$ and $z$ : then, since $y\geqslant 0$, $u\leqslant c_1p_1+c_2p_2$. | (b) | (56) | 確か | — | 「the solution」と文字 $y$・$z$・$u$ は (56) のもの ((56) の「Let $e/h=u$, and let $a_1a_2/eh=z$.」「If we write $ea_1a_2/h=y$,」「$u=(c_1p_1+c_2p_2)-y$.」、folio 188)。番号 (56) は書かれていない。 |
| p20 | (56.1) | 189 | — | 導出のあとの地の文 | It will be seen that these numerical limits are the same as the limits obtained by Boole for the roots of his equations. | (b) | (56) | 読みによる | — | Boole の限界は、番号 (56) のもとで Boole の解を述べる段 (folio 187、台帳 ch17-003) に「which is not less than $c_1p_1$ and $c_2p_2$ and not greater than $1-c_1(1-p_1)$, $1-c_2(1-p_2)$, or $c_1p_1+c_2p_2$.」と刷られている。頁のこの文は Boole の名を挙げ、その段を指すとは書いていない。この文は statements.json の notes に引かれている。台帳の行は無い (限界の行は ch17-029)。 |
| p21 | (56.2) | 189 | ch17-030 | 言明 | Suppose that the \textit{\&#96;a priori} probabilities of the causes $c_1$ and $c_2$ are to be eliminated. The only limit we then have is $u&lt;p_1+p_2$. | (e) 番号つきの式が導入した記法 | (56)、(56.1) | 読みによる | — | 文字 $c_1$・$c_2$・$u$・$p_1$・$p_2$ と「the causes」は (56) のもの。導出の行は無く、番号も無い。「The only limit we then have」が (56.1) の限界から来るとは頁に書かれていない ((56.1) は候補)。 |
| p22 | (56.3) | 189 | ch17-031 | 言明 | Suppose that one of the \textit{\&#96;a priori} probabilities $c_2$ is to be eliminated. We then have limits $c_1p_1\leqslant u\leqslant 1-c_1+c_1p_1$. | (e) 番号つきの式が導入した記法 | (56)、(56.1) | 読みによる | — | 文字 $c_1$・$c_2$・$u$・$p_1$ は (56) のもの。導出の行は無く、番号も無い。「We then have limits」が (56.1) の限界から来るとは頁に書かれていない ((56.1) は候補)。 |
| p23 | (56.4) | 189 | ch17-032 ch17-033 | 言明 | Suppose $p_2$ is to be eliminated. We then have | (e) 番号つきの式が導入した記法 | (56)、(56.1) | 読みによる | — | 文字 $p_2$ と、続く表示の $c_1$・$c_2$・$p_1$・$u$ は (56) のもの。導出の行は無く、番号も無い。「We then have」が (56.1) の限界から来るとは頁に書かれていない ((56.1) は候補)。 |
| p24 | (56.5) | 189 | ch17-034 | 言明 | If $a_1/a_2h=a_1/h$, \textit{i.e.} if our knowledge of each of the causes is independent, | (d) | Def. XIII、Def. XIV | 読みによる | — | 式 $a_1/a_2h=a_1/h$ は定義 XIV (folio 138) の条件と同じ形で、定義 XIII の 2 つの条件の一方。「independent」は定義 XIII の語。頁は定義の番号を挙げない。 |
| p25 | (56.5) | 189 | ch17-034 | 言明 | we have a closer approximation. | (b) | (56.1)、(56.2)、(56.3)、(56.4) | 読みによる | — | 「closer」が何と比べてかを頁は言わない。前にあるのは (56.1)〜(56.4) の限界。迷うので拾った。 |
| p26 | (56.5) | 189 | ch17-035 ch17-036 | 導出 | For $y=ea_1a_2/h=e/a_1a_2h\mathbin{.}a_1/a_2h\mathbin{.}a_2/h=e/a_1a_2h\mathbin{.}c_1c_2$, $\therefore\ u=c_1p_1+c_2p_2-c_1c_2\mathbin{.}e/a_1a_2h$, | (e) 番号つきの式が導入した記法 | (56) | 読みによる | — | 文字 $y$・$u$ は (56) で導入される。2 行めは (56) の最後の式 $u=(c_1p_1+c_2p_2)-y$ の形。番号は無い。指す先は 1 つだが、依頼の (e) の線引きの外なので「読みによる」。 |
| p27 | (57) | 189 | ch17-039 | 導出 | The solution is as follows : $e/h=e\bar{a}_1/h+ea_1/h=e\bar{a}_1/h+e/a_1h\mathbin{.}a_1/h=e\bar{a}_1/h+c_1p_1$ | (e) 番号つきの式が導入した記法 | (56) | 読みによる | — | 文字 $e$・$a_1$・$h$ は (57) の中で導入されない。(56) に「Let $a_1$, $a_2$, $e$ assert the occurrences of the two causes and the event respectively, and let $h$ be the \textit{data} of the problem.」がある (folio 188)。言明の「We may now generalise (56)」は mentions に既記録 (別の語句)。指す先は 1 つだが、依頼の (e) の線引きの外なので「読みによる」。 |
| p28 | (57.1) | 190 | ch17-056 | 言明 | If our knowledge of the several causes is independent, if, that is to say, our knowledge of the existence of any one of them is not relevant to the probability of the existence of any other, so that $a_r/a_sh=a_r/h=c_r$, then | (d) | Def. XIII、Def. XIV | 読みによる | — | 「independent」は定義 XIII の語。定義 XIV の語は「irrelevant」で、頁のここは「not relevant」。式 $a_r/a_sh=a_r/h$ は定義 XIV の条件の形。頁は定義の番号を挙げない。 |
| p29 | (57.1) | 190 | ch17-057 ch17-061 | 導出 | $e\overline{\bar{a}_1\ldots\bar{a}_{r-1}}a_r/h=e\overline{\bar{a}_1\ldots\bar{a}_{r-1}}/a_rh\mathbin{.}c_r$ \kOmit then $e/h=\sum_{r=1}^{r=n}c_rp_r-\sum_{r=2}^{r=n}c_r[1-\prod_{s=1}^{s=r-1}(1-c_s)]m_r$. | (e) 番号つきの式が導入した記法 | (57) | 読みによる | — | 書き換えられる項 $e\overline{\bar{a}_1\ldots\bar{a}_{r-1}}a_r/h$ は (57) が $n_r$ と名づけた項で、最後の式は (57) の (iii.) $e/h=\sum c_rp_r-\sum n_r$ の形。頁は (57) の番号も (iii.) の札も挙げない。指す先は 1 つだが、依頼の (e) の線引きの外なので「読みによる」。 |
| p30 | (57.1) | 190 | — | 導出のあとの地の文 | These results do not look very promising as they stand, but they lead to some useful approximations on the elimination of $m_r$ and $n_r$ and to some interesting special cases. | (b) | (57) | 確か | — | 「These results」は $n_r$ と $m_r$ の式。$n_r$ は (57) (「Let … $=n_r$ ;」)、$m_r$ は (57.1) 自身 (「Let … $=m_r$,」) で導入される。番号は書かれていない。この文には台帳の行が無い。 |
| p31 | (57.1) | 190 | — | 導出のあとの地の文 | These results do not look very promising as they stand, but they lead to some useful approximations on the elimination of $m_r$ and $n_r$ and to some interesting special cases. | (b) | [後ろ] (57.2)、(57.3)、(57.4)、(57.5) | 読みによる | — | p30 と同じ文の、後ろを指す側。「some useful approximations」「some interesting special cases」が後のどの項目かを頁は言わない。後に続くのは (57.2)〜(57.6)。挙げたのは、言明が限界 (lies between) を述べる (57.2)・(57.3) と、「Now consider the case」「Let … be small quantities」で始まる (57.4)・(57.5)。(57.6) は挙げなかった。 |
| p32 | (57.2) | 191 | ch17-062 ch17-063 ch17-064 | 言明 | From equation (i.) it follows that $e/h\geqslant c_1p_1$ and $e/h\leqslant 1-c_1(1-p_1)$ ; and from equation (ii.) that $e/h\leqslant\sum\limits_{1}^{n}c_rp_r$ ; | (b) | (57) | 確か | — | (i.)・(ii.) は (57) の解の中の式に付いた札 (folio 189・190)。項目の番号 (57) は書かれていない。札 (i.)・(ii.) は公理 (i.)・(ii.) と (55) の中の式にも付いているが、$e/h$ の式は (57) のもの。statements.json はこの 2 つを citations・mentions に入れず、notes に書いている。 |
| p33 | (57.3) | 191 | ch17-066 ch17-067 | 言明 | Further, if the causes are independent it follows from (57.1) that \kOmit so that $e/h$ lies between | (b) | (57.2) | 読みによる | 既記録<br>citations: 「it follows from (57.1) that」→ (57.1) | 「Further,」が何に足すのかを頁は言わない。2 つめの表示の限界は、(57.2) の限界の並びの先頭に 1 つ足したもの。(57.2) の番号は書かれていない。(57.1) を指すことは citations に既記録で、(57.2) は記録に無い。 |
| p34 | (57.3) | 191 | ch17-066 | 言明 | Further, if the causes are independent it follows from (57.1) that | (d) | Def. XIII | 読みによる | 既記録<br>citations: 「it follows from (57.1) that」→ (57.1) | 「the causes are independent」は、(57.1) の言明の条件「If our knowledge of the several causes is independent, …」と同じ語で、定義 XIII の語。頁は定義の番号を挙げない。(57.1) を指すことは citations に既記録で、定義 XIII は記録に無い。 |
| p35 | (57.4) | 191 | ch17-068 | 言明 | Now consider the case in which $p_1=p_2=\ldots=p_n=1$, \textit{i.e.} in which any of the causes would be sufficient, and in which the causes are independent. | (c) | (57)、(57.1) | 読みによる | — | 何の「the case」かを頁は番号で言わない。$p_r$ と「the causes」は (57) の問題のもの、「the causes are independent」は (57.1) の言明の条件の語 (定義 XIII の語でもある)。 |
| p36 | (57.4) | 191 | ch17-069 ch17-070 | 言明 | Then $m_r=1$ ; so that | (e) 番号つきの式が導入した記法 | (57.1) | 読みによる | — | $m_r$ は (57.1) の「Let … $=m_r$,」だけが導入する。続く表示の式は、(57.1) の最後の式で $p_r=1$・$m_r=1$ と置いた形。番号は無い。指す先は 1 つだが、依頼の (e) の線引きの外なので「読みによる」。 |
| p37 | (57.5) | 191 | ch17-072 | 言明 | Let $c_1$, $c_2\ldots c_n$ be small quantities so that their squares and products may be neglected. Then \[ e/h=\Sigma c_rp_r, \] | (e) 番号つきの式が導入した記法 | (57)、(57.1) | 読みによる | — | 文字 $c_r$・$p_r$・$e/h$ は (57) のもの。どの式から出るかを頁は書いていない ((57) の (ii.)・(iii.) と (57.1) の最後の式は、どちらも $\sum c_rp_r$ から引く形)。 |
| p38 | (57.5) | 191 | — | 言明 | \textit{i.e.} the smaller the probabilities of the causes the more do they approach the condition of being mutually exclusive.\textsuperscript{1} | (c) | (24.1)、(56) | 読みによる | — | 「the condition of being mutually exclusive」がどの項目のことかを頁は言わない。候補 2 つ: (24.1) の言明 (folio 144) に「if $a$ and $b$ are exclusive alternatives relative to the hypothesis」がある。番号 (56) のもと (folio 187〜188、台帳 ch17-004) に「in the case where $\mathrm{A}_1$ and $\mathrm{A}_2$ cannot both occur, the solution is $u=c_1p_1+c_2p_2$」がある (「mutually exclusive」の語はそこには無い)。folio 144 は今回読んでいない (statements.json の言明による)。 |
| p39 | (57.6) | 191 | ch17-073 | 言明 | The \textit{\&#96;a post\&#96;eriori} probability of a particular cause $a_r$ after the event has been observed is | (e) 番号つきの式が導入した記法 | (57) | 読みによる | — | $a_r$・「the event」と、続く式の $e$・$h$・$p_r$・$c_r$ は (57) のもの。式に番号は付いていない。指す先は 1 つだが、依頼の (e) の線引きの外なので「読みによる」。 |
| p40 | (58.1) | 193 | ch17-087 ch17-088 | 言明 | If $p=a$, $y_n=1$ ; | (e) 番号つきの式が導入した記法 | (58) | 読みによる | — | $p$・$a$・$y_n$ は (58) で導入される (「$x_r/h=p,\ t/h=a,\ x_r/th=1,$」「$x_{n+1}/x_1\ldots x_nh=y_{n+1}.$」、folio 192)。続く「for if an event can only occur as the result of a permanent cause, …」は語による理由で、番号は無い。指す先は 1 つだが、依頼の (e) の線引きの外なので「読みによる」。 |
| p41 | (58.2) | 193 | ch17-089 | 言明 | (by easy algebra) ; | (e) 番号つきの式が導入した記法 | (58) | 読みによる | — | 表示 $y_{n+1}-y_n=\ldots$ のあとの語。何からの代数かを頁は書かない。$y_{n+1}$ の式は (58) の最後の式 (folio 193 の上)。番号は無い。指す先は 1 つだが、依頼の (e) の線引きの外なので「読みによる」。 |
| p42 | (58.3) | 193 | ch17-096 ch17-097 | 言明 | \[ t/x_1\ldots x_nh=\frac{x_1\ldots x_n/th\mathbin{.}t/h}{x_1\ldots x_n/h}=\frac{a}{y_1y_2\ldots y_n}, \] \textit{i.e.} \[ t_n=\frac{a}{a+(p-a)\left(\dfrac{p-a}{1-a}\right)^{n}}, \] | (e) 番号つきの式が導入した記法 | (58) | 読みによる | — | $t$・$x_r$・$a$・$p$・$y_r$ は (58) で導入される。「i.e.」の前後をつなぐ $y_r$ の式は (58) の解の中 (folio 192、台帳 ch17-084) にあり、番号は無い。指す先は 1 つだが、依頼の (e) の線引きの外なので「読みによる」。 |

## 何も見つからなかった式 (`none`)

言明と導出 (次の番号つきの項目が始まるまで) を頁で読み、上の種類に当たる語句が見つからなかった式。30 個。

(1)、(1.1)、(1.3)、(2)、(3)、(4)、(5)、(6)、(7)、(8)、(9)、(10)、(11)、(12)、(12.1)、(13)、(13.1)、(13.2)、(15.1)、(16)、(16.1)、(16.2)、(18)、(19)、(20)、(21)、(22)、(23)、(55)、(58)

## 見たが拾わなかった語句

| ID | 式 | folio | 語句 (頁のまま) | 拾わなかった理由 |
|---|---|---|---|---|
| n01 | (3) | 139 | \textit{i.e.} there are no negative probabilities. | (3) 自身を語で言い直したもの。ほかの項目を指さない。 |
| n02 | (5) | 140 | Hence, if $\mathrm{P}+\mathrm{Q}=0$, $\mathrm{Q}=0$ and similarly $\mathrm{P}=0$. | 「similarly」は同じ導出の中の、番号のない行を指す。 |
| n03 | (6) | 140 | Whence, if $\mathrm{PQ}=0$, the result follows. | 「the result」は (6) 自身の言明。同じ導出の「\textit{i.e.}」の行には「by (iv. b).」と番号がある。 |
| n04 | (7) | 140 | Hence $\mathrm{P}=1$ ; similarly $\mathrm{Q}=1$. | 「similarly」は同じ導出の中の、番号のない行を指す。 |
| n05 | (8) | 140 | Thus, if a conclusion is impossible, we may add to the conclusion or add consistently to the premisses without affecting the argument. | (8) 自身を語で言い直したもの。「impossible」は定義 III の語、「consistently」は定義 VI の「inconsistent」に当たる語で、どちらも指す語を伴わない使用 (「拾わないもの」の 3)。(9) のあとの「Thus we may add to premisses, which make a conclusion certain, …」も同じ。 |
| n06 | (12.1) | 141 | This is the \textit{principle of equivalence}. In virtue of it and of axiom (ii.), | (12.1) 自身に名を付ける文で、「it」も (12.1) 自身。「axiom (ii.)」は番号つきで、mentions に既記録。 |
| n07 | (13) | 141 | \textit{i.e.} $a/a=1$, unless $a$ is inconsistent by (iii.), (12), and VI. | 「i.e.」の行に番号がある (citations に既記録)。 |
| n08 | (14) | 141 | Since $a/bf=0$ by hypothesis, and $a/f\neq 0$, since $a$ is not inconsistent, | 「by hypothesis」「since $a$ is not inconsistent」は (14) 自身の言明の条件を指す。 |
| n09 | (15) | 142 | Thus, if $h_1$ is impossible given $h_2$, $h_1h_2$ is always impossible and is excluded from every group. | (15) 自身を語で言い直したもの。「impossible」「group」は定義 III・VII の語の、指す語を伴わない使用。(14) のあとの「Thus, if $a$ is impossible given $b$, then $b$ is impossible given $a$.」も同じ。 |
| n10 | (16.1) | 142 | where &#96;\,$\supset$\,' symbolises &#96;\,implies.' Thus if $h_1$ follows from $h_2$, then it is always certain that $h_2$ implies $h_1$. | 記号を (16.1) 自身が導入する所と、(16.1) 自身の語による言い直し。「We may write (16) :」は番号つきで mentions に既記録。 |
| n11 | (18) | 142 | If $a$ is inconsistent, $a/h=0$, where $h$ is not inconsistent, and therefore | 番号も、ほかの項目を指す語も無い。「inconsistent」は定義 VI の語の、指す語を伴わない使用。(15) の「since we assume that …」(p04) と違い、「we assume」の語が無い。 |
| n12 | (19) | 143 | Thus it is impossible that both $a$ and its contradictory should be true. This is the Law of Contradiction. | (19) 自身を語で言い直し、名を付ける文。(20) のあとの「This is the Law of Excluded Middle.」も同じ。(19)・(21) の「In either case」は同じ導出のすぐ前の行を受ける。 |
| n13 | (21) | 143 | since, by hypothesis and (1), $\bar{a}/h_1=0$ and $a/h_2=0$, | 「by hypothesis」は (21) 自身の言明の条件。(1) は番号つきで citations に既記録。 |
| n14 | (51) | 162 | As $xy/h\nless 0$, the above limits may be replaced by $x/h$ and 0, if $x/h+y/h-1&lt;0$. | 「the above limits」は (51) 自身の限界。「$xy/h\nless 0$」には番号も指す語も無い。 |
| n15 | (52) | 162 | and so on. | 同じ導出の中の手順のくり返しを言う語。 |
| n16 | (53) | 162 | whence the required result. | (53) 自身の言明を指す。 |
| n17 | (55) | 163 | A general method of solving these problems | 「these problems」は §7 の地の文 (「This is the general problem for solution.」、folio 163) を指し、番号つきの項目ではない。 |
| n18 | (55) | 163 | $\lambda$, $\mu$, etc., must all lie between 0 and 1. | 番号も、ほかの項目を指す語も無い ((51) の導出では同じ言い方に「by (2) and (3),」が付く)。導出の「From (i.) and (iii.)」などの札は (55) の中の式の札。 |
| n19 | (55) | 163 | This example, which is only slightly modified from one given by Boole, represents the actual conditions of a well-known problem in probability. | Boole の例と「a well-known problem」を言い、番号つきの項目を挙げない。どの項目のことかを頁は言わない。 |
| n20 | (56) | 187 | For in the case where $\mathrm{A}_1$ and $\mathrm{A}_2$ cannot both occur, the solution is $u=c_1p_1+c_2p_2$ ; | (56) 自身の問題の、場合を限った解。ほかの項目を指す語が無い。同じ段の「referred to in Chapter XVI., \S\,6.」(folio 188) は章と節を指す。 |
| n21 | (56) | 188 | Since the event cannot occur in the absence of both the causes, | (56) 自身の問題の文 (「the event $\mathrm{E}$ cannot appear in the absence of both the causes」) を指す。続く「It follows from this that」の「this」はすぐ前の行。 |
| n22 | (56.1) | 188 | Similarly $e/h\leqslant 1-c_2+c_2p_2$. From the same equations it appears that $e/h\geqslant c_1p_1$ and $\geqslant c_2p_2$. | 「Similarly」「the same equations」は同じ導出の中の、番号のない行 (「Again $e/h=e\bar{a}_1/h+ea_1/h\leqslant\ldots$ by (24.2) and (4).」) を指す。 |
| n23 | (57) | 190 | But since the $n$ causes are supposed to be exhaustive | (57) 自身の問題の文 (「can only happen as a consequence of one \textit{or more} of certain causes」) を指す。同じ解の「In general」「$\therefore$ finally we have」は同じ導出の中の行を受ける。 |
| n24 | (58) | 192 | Boole arrives by his own method at the same result as that given below. | 「that given below」は (58) 自身の結果。 |
| n25 | (58) | 192 | It is also assumed that if there is \textit{no} permanent cause the probability of $x_s$ is not affected by the observations $x_r$, etc., \textit{i.e.} | 続く式 $x_s/x_r\ldots x_t\bar{t}h=x_s/\bar{t}h$ は定義 XIV の条件の形だが、頁の語は「not affected by」で、定義 XIII・XIV の語 (independent・irrelevant) も番号も無い。脚注 1 の「will be discussed in dealing with Pure Induction」は第 III 部を指す。 |
| n26 | (58.2) | 193 | and $p$ is always $&gt;a$ and $&lt;1$. | 番号も、ほかの項目を指す語も無い。 |

## どの式にも属さない地の文にあった語句

読んだ頁のうち、対象の式の言明・導出に入らない所 (別の節の地の文など) にあった語句。記録の数には入れていない。

| ID | folio | 語句 (頁のまま) | 注 |
|---|---|---|---|
| o01 | 159 | are numerically measurable in the sense that there is \textit{some} other probability with which they are comparable in the manner described above. | 第 XV 章 §4。「the manner described above」が指す所を頁は番号で言わない。§4 は (50) とは別の節で、どの番号つきの項目にも属さない。 |
| o02 | 160 | it follows from (32) that $ab/h=\dfrac{q_1q_2}{r_1r_2}$ only if $a/h$ and $b/h$ are independent arguments. | 第 XV 章 §4。(32) は番号つき (どの項目にも属さない語として statements.json の README に既記録)。「independent arguments」は定義 XIII の語。 |
| o03 | 161 | The theorems given below are chiefly suggested by some work of Boole's. | 第 XV 章 §6 の書き出し ((51) の前)。「The theorems given below」がどこまでかを頁は言わない。 |
| o04 | 162 | Some less systematic approximations of the same kind are given in the course of the solutions in Chapter XVII. | 第 XV 章 §7 の書き出し ((54) のあと、節が変わる)。第 XVII 章のどの項目かを頁は言わない。 |
| o05 | 186 | applications to particular abstract questions of some of the fundamental theorems demonstrated in Chapter XIV. | 第 XVII 章 §1。章を指し、項目の番号は無い。 |
| o06 | 194 | The application of the theorem of inverse probability yields the following result : | 第 XVII 章 §4 (台帳 ch17-100、項目 ID は U1)。定理を名で呼ぶ語 (種類 d に当たる) だが、導かれる式は対象の 57 個に入らない。指す先の番号は調べていない。 |
