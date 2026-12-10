/-
# others/tp15x17/variants_56_2_to_56_5.lean — (56.2)〜(56.5) は第15章 (55) の方法から出るか

**比較用。docs/全数台帳 に対応する行は無く、判定数 (check_all の [3]) にも数えない。**
**ここに置くのは Keynes の式の検証そのものではなく、報告者が足した定理である (B76)。**
B68 (interval_from_ch15_55.lean) は「(55) の例に挑戦問題の与件を入れると (56.1) が出る」を定理に
した。本ファイルは同じ問いを、(56.1) のあとに置かれた (56.2)〜(56.5) (folio 189) のそれぞれに
立てる (問い 1)。あわせて、印刷が狭義の不等号である (56.2)・(56.5) で等号が成り立つ条件を
定理にする。限界が狭められるか (問い 2)、整合な構造で端に届くか (問い 3) は、公理を満たす
構造の上の命題なので variants_56_sharp.lean に置く。

**Keynes は (56.2)〜(56.5) で (55) を引いていない。(55) の七つの文字を挑戦問題に対応させること、
その対応で各式が出ることは、報告者が定理にしたものである (B68 と同じ)。**

## 原文 (1921 年版の頁画像 img_all/folio_188・189 で照合。式は印刷のとおり)
  (与件; folio 188) "Let a₁, a₂, e assert the occurrences of the two causes and the event
    respectively, and let h be the data of the problem. Then we have a₁/h = c₁, a₂/h = c₂,
    e/a₁h = p₁, e/a₂h = p₂ : we require e/h. Let e/h = u, and let a₁a₂/eh = z. Since the event
    cannot occur in the absence of both the causes, e/ā₁ā₂h = 0." … "If we write ea₁a₂/h = y,
    y = a₁a₂/eh . e/h = uz, so that u = (c₁p₁ + c₂p₂) − y."
  (56.2; folio 189) "(56.2) Suppose that the à priori probabilities of the causes c₁ and c₂ are
    to be eliminated. The only limit we then have is u < p₁ + p₂."
  (56.3; folio 189) "(56.3) Suppose that one of the à priori probabilities c₂ is to be
    eliminated. We then have limits c₁p₁ ⩽ u ⩽ 1 − c₁ + c₁p₁. If, therefore, c₁ is large, u does
    not differ widely from c₁p₁."
  (56.4; folio 189) "(56.4) Suppose p₂ is to be eliminated. We then have
    c₁p₁ ⩽ u ⩽ c₁p₁ + c₂ / ⩽ c₁p₁ + 1 − c₁. If therefore c₁ is large or c₂ small, u does not
    differ widely from c₁p₁." (二行目の「⩽ c₁p₁ + 1 − c₁」は一行目の「⩽ c₁p₁ + c₂」の真下に
    組まれている)
  (56.5; folio 189) "(56.5) If a₁/a₂h = a₁/h, i.e. if our knowledge of each of the causes is
    independent, we have a closer approximation. For y = ea₁a₂/h = e/a₁a₂h . a₁/a₂h . a₂/h
    = e/a₁a₂h . c₁c₂, ∴ u = c₁p₁ + c₂p₂ − c₁c₂ . e/a₁a₂h, ∴ u > c₁p₁ + c₂p₂ − c₁c₂."
  活字: (56.2) は狭義の <、(56.3)・(56.4) は < の下に = (⩽)、(56.5) の結びは狭義の >
  (台帳 ch17-030〜037 の転記・備考と一致)。

## 何が与件で、何が消去されるか (頁の文)
  | 式 | 頁の文 | 既知 | 消去 (未知) | 求める限界 |
  |---|---|---|---|---|
  | (56.2) | c₁ and c₂ are to be eliminated | p₁, p₂ | c₁, c₂ | u < p₁ + p₂ |
  | (56.3) | one of the à priori probabilities c₂ is to be eliminated | c₁, p₁, p₂ | c₂ | c₁p₁ ⩽ u ⩽ 1 − c₁ + c₁p₁ |
  | (56.4) | p₂ is to be eliminated | c₁, p₁, c₂ | p₂ | c₁p₁ ⩽ u ⩽ c₁p₁ + c₂、⩽ c₁p₁ + 1 − c₁ |
  | (56.5) | If a₁/a₂h = a₁/h | c₁, c₂, p₁, p₂ と独立 | — | u > c₁p₁ + c₂p₂ − c₁c₂ |
  **(56.3) について依頼文の読み (c₁ と p₁ だけが知られている) は頁の文と違う。** 頁で消去されるのは
  c₂ だけで、p₂ は既知のまま残る。ただし印刷された限界は p₂ を含まない。本ファイルと
  variants_56_sharp.lean は両方の読みを扱う: 読み A = c₂ も p₂ も未知 (依頼文の読み)、
  読み B = c₂ だけ未知 (頁の文)。
  **与件 e/ā₁ā₂h = 0 は folio 188 で (56) の設定として一度だけ置かれ、(56.2)〜(56.5) では
  繰り返されない** (どの式も同じ問題の続きとして書かれている)。定理の上では、(56.2) と (56.4) の
  u ⩽ c₁p₁ + c₂、(56.5) の等式 u = c₁p₁ + c₂p₂ − c₁c₂ . e/a₁a₂h はこの与件を使い、(56.3) は
  使わない (lim_56_3_without_exh; phase16a の th_17_56_3_i もこの与件を取っていない)。
  (55) の七つの文字は eā₁ā₂ の文字を持たないので、(55) の行を通る証明 (lim_56_3_from_55) は
  この与件を仮定に取る。与件を外すと (56.2) と (56.4) が偽になる構造は
  variants_56_sharp.lean の needs_exh。

## import について
  (55) の行 th_15_55_r056〜r066 と B68 の eq_i〜eq_vi・elimination_rows・five_from_55 は
  phase10e の側にある。phase16a の (56.2)〜(56.5) (th_17_56_2_i ほか) は同じ名前の公理を宣言する
  ので同時には import できない (B57・B68 と同じ事情)。本ファイルは interval_from_ch15_55 (phase10e)
  を import し、phase16a の定理と同じ形の結論を phase10e の公理の上で証明する。構造の上の定理
  (問い 2・3) は phase16a の側の limits_55_sharp を使うので、別ファイル variants_56_sharp.lean に
  分け、両方が使う実数の算術を variants_56_arith.lean に置いた。

## 問い 1 の答え (定理と、使った (55) の行)
  | 式 | 定理 | 使う与件 | (55) の行 | (55) の行のほかに使うもの |
  |---|---|---|---|---|
  | (56.2) u ⩽ p₁ + p₂ | lim_56_2_from_55 | p₁, p₂, e/ā₁ā₂h = 0 | r060 の a + b − c ⩾ 0 | 範囲 c_r ⩽ 1、p_r ⩾ 0 (r056 と同じ公理) |
  | (56.2) 狭い限界 | narrow_56_2_from_55 | 同上 | r060 の a + b − c ⩾ 0、r066 の二つ | 範囲 0 ⩽ p_r ⩽ 1 と、c₁, c₂ の消去 (積を含む算術) |
  | (56.3) | lim_56_3_from_55 | c₁, p₁, e/ā₁ā₂h = 0 | r060 の c − a ⩾ 0、r066 の e − b ⩾ … | — |
  | (56.3) 読み B の狭い限界 | narrow_56_3_from_55 | c₁, p₁, p₂, e/ā₁ā₂h = 0 | r060 の a + b − c ⩾ 0、r066 の d − a ⩾ … | 範囲 0 ⩽ p₂ ⩽ 1 と c₂ の消去 |
  | (56.4) | lim_56_4_from_55 | c₁, p₁, c₂, e/ā₁ā₂h = 0 | r060 の c − a ⩾ 0 と a + b − c ⩾ 0、r064 の μ ⩽ e − b、r066 の e − b ⩾ … | μ ⩾ 0 (r056) |
  | (56.5) u ⩾ c₁p₁ + c₂p₂ − c₁c₂ | lim_56_5_from_55 | 四つの与件、独立、e/ā₁ā₂h = 0 | r059 の λ = a + b − c | (vii.) λ + μ = c₁c₂ (eq_vii) と μ ⩾ 0 (r056) |
  | (56.5) 狭い限界 | narrow_56_5_from_55 | 同上 | r059、r060 の三つ、r064 の二つ | (vii.) と μ ⩾ 0 |
  - 使う与件を限るため、消去される量 (たとえば (56.2) の c₁, c₂) には値の名前を与えず、
    a₁/h・a₂/h そのものを (55) の文字 d, e に入れている (証明の中の `rfl`)。
  - (56.2)〜(56.4) の印刷の限界は、(56.1) を出したのと同じ行 (r060・r066) に範囲を足すだけで出る。
    c₁, c₂ を消去する段は、消去される量について一次式なので (55) の方法 (不等式の組から一つの
    文字を消す) がそのまま続けられ、続けると印刷に無い限界が出る (narrow_56_2_from_55、
    narrow_56_3_from_55)。
  - (56.5) の前件 a₁/a₂h = a₁/h は、七つの文字の上では一次式 (vii.) λ + μ = c₁c₂ になる
    (eq_vii: Def. IX と Def. X 左形)。(55) の方法はそのまま当てはまり、r062 の μ の式に (vii.) を
    入れると μ = c₁c₂ − a − b + c。印刷の限界 u ⩾ c₁p₁ + c₂p₂ − c₁c₂ は μ ⩾ 0 そのもので、
    これは (55) の印刷された消去が使わなかった不等式である (B68 の記録)。r064 の二つからは
    印刷に無い上限 u ⩽ c₂p₂ + c₁(1 − c₂)、u ⩽ c₁p₁ + c₂(1 − c₁) が出る。
  - (56.4) の u ⩽ c₁p₁ + c₂ も μ ⩾ 0 を使う (b ⩽ e、つまり c₂p₂ ⩽ c₂)。

## 等号の条件 (印刷が狭義の (56.2)・(56.5); 台帳 ch17-030・037 は ✎)
  | 式 | 定理 | 言明 |
  |---|---|---|
  | (56.2) | eq_56_2_iff | u = p₁ + p₂ ⇔ (p₁ = 0 または p₂ = 0) かつ (c₁ = 1 または p₁ = 0) かつ (c₂ = 1 または p₂ = 0) |
  | (56.2) | strict_56_2_of_pos | 0 < p₁、0 < p₂ ならば u < p₁ + p₂ (印刷の狭義形はこの場合に成り立つ) |
  | (56.5) | eq_56_5_iff_mu | u = c₁p₁ + c₂p₂ − c₁c₂ ⇔ ēa₁a₂/h = 0 |
  | (56.5) | eq_56_5_iff | u = c₁p₁ + c₂p₂ − c₁c₂ ⇔ c₁ = 0 または c₂ = 0 または e/a₁a₂h = 1 |
  既にある反例 (phase15a の th_17_56_2_strict_cm・th_17_56_2_eq_model、th_17_56_5_strict_cm・
  th_17_56_5_eq_model) は、上の同値の右辺の一つの場合である: (56.2) の例は p₂ = 0、c₁ = 1、
  (56.5) の例は e/a₁a₂h = 1。等号が起こりうること自体は既記録 (COLLATION_INDEX_1921 の (56.2)・
  (56.5) の行、台帳 ch17-030・037)。同値の形と、0 < p₁、0 < p₂ のとき (56.2) の狭義形が
  成り立つことは、本ファイルで足した。

## 仮定の一覧 (落とせるか)
  | 仮定 | 置いた定理 | 落とすと |
  |---|---|---|
  | Cons h | すべて | 公理 (i) の但し書き。B68 の eq_i〜eq_vi が連言の付け替え (subst_taut) と (1) に使う。本文の明示条件ではない |
  | e/ā₁ā₂h = 0 | lim_56_3_without_exh 以外 | (56.2)・(56.4) は偽になる (variants_56_sharp の needs_exh)。(56.3) は要らない (lim_56_3_without_exh) |
  | 独立 a₁/a₂h = a₁/h | (56.5) の定理 | 落とすと (56.1) に戻る。下限 c₁p₁ + c₂p₂ − c₁c₂ は成り立たなくなる (variants_56_sharp の indep_needed) |
  | 0 < p₁、0 < p₂ | strict_56_2_of_pos | 片方が 0 なら等号が起こる (eq_56_2_iff; phase15a の反例) |

## 依存公理
  どの定理も Lean 標準の 3 本と KeynesI の公理のほかに依らない (末尾の run_cmd が検査する)。
  公理 (iii.) の恒真式の図式 `ax_iii_taut` (subst_taut・th_13_1_i を通る) を使う定理の一覧も
  末尾の run_cmd が出力し、想定と違えばコンパイルが落ちる。

## 実行方法
  bash tools/check_all.sh others/tp15x17/variants_56_2_to_56_5.lean
-/

import others.tp15x17.interval_from_ch15_55
import others.tp15x17.variants_56_arith

namespace TP15x17.From55.Var

open KeynesI TP15x17.From55 TP15x17.Variants

/-! ## § 0 (56.1) の五つの不等式を (55) の行から (B68 の five_from_55 の言い直し) -/

/-- (56.1) の五つの不等式。各々を (55) の一つの行から `linarith only` で出す (B68 の対応表 2)。 -/
theorem five_from_rows (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    Five c₁ c₂ p₁ p₂ u := by
  obtain ⟨⟨r060a, r060b, r060c⟩, -, r066a, r066b⟩ :=
    five_from_55 a₁ a₂ e h c₁ c₂ p₁ p₂ u hc hc₁ hc₂ hp₁ hp₂ hu hexh
  exact ⟨⟨by linarith only [r060a], by linarith only [r060b]⟩, by linarith only [r060c],
    by linarith only [r066b], by linarith only [r066a]⟩

/-! ## § 1 (56.2): c₁, c₂ を消去する。与件は p₁, p₂ と e/ā₁ā₂h = 0 -/

/-- **(56.2) 問い 1**: u ⩽ p₁ + p₂ (印刷の狭義形の非狭義形; phase16a の th_17_56_2_i と同じ結論)。
与件は p₁, p₂ と e/ā₁ā₂h = 0 だけ (c₁, c₂ の値は仮定に取らない)。(55) の行 r060 の
a + b − c ⩾ 0 (a := (a₁/h)p₁, b := (a₂/h)p₂, c := u) と、範囲 a_r/h ⩽ 1、p_r ⩾ 0 から。 -/
theorem lim_56_2_from_55 (a₁ a₂ e h : IProp) (p₁ p₂ u : ℝ) (hc : Cons h)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    u ≤ p₁ + p₂ := by
  obtain ⟨⟨-, -, r060c⟩, -, -⟩ :=
    five_from_55 a₁ a₂ e h (PrI a₁ h) (PrI a₂ h) p₁ p₂ u hc rfl rfl hp₁ hp₂ hu hexh
  have q1 : 0 ≤ p₁ := hp₁ ▸ ax_range_lo_i e (iand a₁ h)
  have q2 : 0 ≤ p₂ := hp₂ ▸ ax_range_lo_i e (iand a₂ h)
  have k1 : PrI a₁ h * p₁ ≤ p₁ := mul_le_of_le_one_left q1 (ax_range_hi_i a₁ h)
  have k2 : PrI a₂ h * p₂ ≤ p₂ := mul_le_of_le_one_left q2 (ax_range_hi_i a₂ h)
  linarith only [r060c, k1, k2]

/-- **(56.2) c₁, c₂ の消去を最後まで続けた限界** (印刷に無い): u(1 − p₁p₂) ⩽ p₁ + p₂ − 2p₁p₂。
(55) の行 r060・r066 から出る五つの不等式と範囲 0 ⩽ p_r ⩽ 1 から (算術は narrow_56_2)。 -/
theorem narrow_56_2_from_55 (a₁ a₂ e h : IProp) (p₁ p₂ u : ℝ) (hc : Cons h)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    u * (1 - p₁ * p₂) ≤ p₁ + p₂ - 2 * p₁ * p₂ :=
  narrow_56_2 (hp₁ ▸ ax_range_lo_i e (iand a₁ h)) (hp₁ ▸ ax_range_hi_i e (iand a₁ h))
    (hp₂ ▸ ax_range_lo_i e (iand a₂ h)) (hp₂ ▸ ax_range_hi_i e (iand a₂ h))
    (five_from_rows a₁ a₂ e h (PrI a₁ h) (PrI a₂ h) p₁ p₂ u hc rfl rfl hp₁ hp₂ hu hexh)

/-- **(56.2) 等号の条件**: u = p₁ + p₂ ⇔ (p₁ = 0 または p₂ = 0) かつ (c₁ = 1 または p₁ = 0) かつ
(c₂ = 1 または p₂ = 0)。七つの文字の方程式 (eq_i〜eq_vi) と範囲から (算術は eq_56_2_letters)。 -/
theorem eq_56_2_iff (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    u = p₁ + p₂ ↔ ((p₁ = 0 ∨ p₂ = 0) ∧ (c₁ = 1 ∨ p₁ = 0) ∧ (c₂ = 1 ∨ p₂ = 0)) := by
  obtain ⟨rl, -, rn, rr, rs, rt, ru⟩ := range_seven a₁ a₂ e h
  exact eq_56_2_letters (eq_i a₁ a₂ e h c₁ p₁ hc hc₁ hp₁) (eq_ii a₁ a₂ e h c₂ p₂ hc hc₂ hp₂)
    (eq_iii a₁ a₂ e h u hc hu hexh) (eq_iv a₁ a₂ e h c₁ hc hc₁) (eq_v a₁ a₂ e h c₂ hc hc₂)
    (eq_vi a₁ a₂ e h hc hexh) rl.1 rn.1 rr.1 rs.1 rt.1 ru.1
    (hp₁ ▸ ax_range_lo_i e (iand a₁ h)) (hp₂ ▸ ax_range_lo_i e (iand a₂ h))

/-- **(56.2) 印刷の狭義形が成り立つ場合**: 0 < p₁、0 < p₂ ならば u < p₁ + p₂。 -/
theorem strict_56_2_of_pos (a₁ a₂ e h : IProp) (p₁ p₂ u : ℝ) (hc : Cons h)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0)
    (h1 : 0 < p₁) (h2 : 0 < p₂) : u < p₁ + p₂ := by
  refine lt_of_le_of_ne (lim_56_2_from_55 a₁ a₂ e h p₁ p₂ u hc hp₁ hp₂ hu hexh) ?_
  intro heq
  obtain ⟨d0, -, -⟩ :=
    (eq_56_2_iff a₁ a₂ e h (PrI a₁ h) (PrI a₂ h) p₁ p₂ u hc rfl rfl hp₁ hp₂ hu hexh).mp heq
  rcases d0 with k | k <;> linarith

/-! ## § 2 (56.3): c₂ を消去する。印刷の限界は c₁, p₁ だけで書かれている -/

/-- **(56.3) 問い 1**: c₁p₁ ⩽ u ⩽ 1 − c₁ + c₁p₁ (phase16a の th_17_56_3_i と同じ結論)。
与件は c₁, p₁ と e/ā₁ā₂h = 0 (c₂, p₂ の値は仮定に取らない)。下限は (55) の行 r060 の
c − a ⩾ 0、上限は r066 の e − b ⩾ c + d + e − a − b − 1 (= c ⩽ a + 1 − d)。 -/
theorem lim_56_3_from_55 (a₁ a₂ e h : IProp) (c₁ p₁ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hp₁ : PrI e (iand a₁ h) = p₁) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    c₁ * p₁ ≤ u ∧ u ≤ 1 - c₁ + c₁ * p₁ := by
  obtain ⟨⟨r060a, -, -⟩, -, -, r066b⟩ :=
    five_from_55 a₁ a₂ e h c₁ (PrI a₂ h) p₁ (PrI e (iand a₂ h)) u hc hc₁ rfl hp₁ rfl hu hexh
  exact ⟨by linarith only [r060a], by linarith only [r066b]⟩

/-- **(56.3) は与件 e/ā₁ā₂h = 0 を使わない**: 同じ限界が、a₂ にも e/ā₁ā₂h = 0 にも触れずに出る
(e/h = eā₁/h + ea₁/h、ea₁/h = c₁p₁、0 ⩽ eā₁/h ⩽ ā₁/h = 1 − c₁; Keynes の (56.1) の導出の
「e/h = eā₁/h + ea₁/h ⩽ ā₁/h + ea₁/h ⩽ 1 − c₁ + c₁p₁ by (24.2) and (4)」と同じ道)。
(55) の七つの文字は eā₁ā₂ の文字を持たないので、この形は (55) の行を通らない。 -/
theorem lim_56_3_without_exh (a₁ e h : IProp) (c₁ p₁ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hp₁ : PrI e (iand a₁ h) = p₁) (hu : PrI e h = u) :
    c₁ * p₁ ≤ u ∧ u ≤ 1 - c₁ + c₁ * p₁ := by
  have s1 := def_IX_i e a₁ h
  have x1 := def_X_left_i e a₁ h
  have f := split_first e (inot a₁) h hc
  have one := th_13_1_i a₁ h hc
  have n1 := ax_range_lo_i (iand e (inot a₁)) h
  have n2 := ax_range_lo_i (iand (inot e) (inot a₁)) h
  rw [hp₁, hc₁] at x1
  rw [hu] at s1
  rw [hc₁] at one
  constructor <;> linarith

/-- **(56.3) 頁の文どおり c₂ だけを消去した残り (読み B; 印刷に無い)**: p₂ も与件に取ると
u ⩽ p₂ + c₁p₁(1 − p₂)。(55) の行 r060 の a + b − c ⩾ 0 と r066 の d − a ⩾ … から c₂ を消す
(算術は narrow_56_3B)。 -/
theorem narrow_56_3_from_55 (a₁ a₂ e h : IProp) (c₁ p₁ p₂ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂)
    (hu : PrI e h = u) (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    u ≤ p₂ + c₁ * p₁ * (1 - p₂) :=
  narrow_56_3B (hp₂ ▸ ax_range_lo_i e (iand a₂ h)) (hp₂ ▸ ax_range_hi_i e (iand a₂ h))
    (five_from_rows a₁ a₂ e h c₁ (PrI a₂ h) p₁ p₂ u hc hc₁ rfl hp₁ hp₂ hu hexh)

/-! ## § 3 (56.4): p₂ を消去する。与件は c₁, p₁, c₂ と e/ā₁ā₂h = 0 -/

/-- **(56.4) 問い 1**: c₁p₁ ⩽ u ⩽ c₁p₁ + c₂、u ⩽ c₁p₁ + 1 − c₁ (phase16a の th_17_56_4_i と同じ
結論; 連鎖の二行目は u の上界として読む)。与件は c₁, p₁, c₂ と e/ā₁ā₂h = 0 (p₂ の値は仮定に
取らない)。第一成分は r060 の c − a ⩾ 0、第二成分は r060 の a + b − c ⩾ 0 と r064 の μ ⩽ e − b と
μ ⩾ 0 (r056)、第三成分は r066 の e − b ⩾ c + d + e − a − b − 1。 -/
theorem lim_56_4_from_55 (a₁ a₂ e h : IProp) (c₁ c₂ p₁ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂) (hp₁ : PrI e (iand a₁ h) = p₁)
    (hu : PrI e h = u) (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    c₁ * p₁ ≤ u ∧ u ≤ c₁ * p₁ + c₂ ∧ u ≤ c₁ * p₁ + 1 - c₁ := by
  obtain ⟨⟨r060a, -, r060c⟩, ⟨⟨-, u064b⟩, -⟩, -, r066b⟩ :=
    five_from_55 a₁ a₂ e h c₁ c₂ p₁ (PrI e (iand a₂ h)) u hc hc₁ hc₂ hp₁ rfl hu hexh
  have mu0 := (range_seven a₁ a₂ e h).2.1.1
  exact ⟨by linarith only [r060a], by linarith only [r060c, u064b, mu0],
    by linarith only [r066b]⟩

/-! ## § 4 (56.5): 独立 a₁/a₂h = a₁/h。七つの文字の上では (vii.) λ + μ = c₁c₂ -/

/-- **(vii.) λ + μ = c₁c₂**: 独立 a₁/a₂h = a₁/h から。a₁a₂/h を e で分け (split_first: Def. IX と
交換)、a₁a₂/h = a₁/a₂h . a₂/h (Def. X 左形) = c₁c₂。確率の積を含むが、文字の上では一次式。 -/
theorem eq_vii (a₁ a₂ e h : IProp) (c₁ c₂ : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hind : PrI a₁ (iand a₂ h) = PrI a₁ h) :
    PrI (iand e (iand a₁ a₂)) h + PrI (iand (inot e) (iand a₁ a₂)) h = c₁ * c₂ := by
  rw [split_first e (iand a₁ a₂) h hc, def_X_left_i a₁ a₂ h, hind, hc₁, hc₂]

/-- **(56.5) 問い 1**: u ⩾ c₁p₁ + c₂p₂ − c₁c₂ (印刷の狭義形の非狭義形; phase16a の
th_17_56_5_i と同じ結論)。(55) の行 r059 の λ = a + b − c に (vii.) を入れると
μ = c₁c₂ − a − b + c、これと μ ⩾ 0 (r056)。 -/
theorem lim_56_5_from_55 (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0)
    (hind : PrI a₁ (iand a₂ h) = PrI a₁ h) :
    u ≥ c₁ * p₁ + c₂ * p₂ - c₁ * c₂ := by
  have e059 := th_15_55_r059 _ _ _ (c₁ * p₁) (c₂ * p₂) u
    (eq_i a₁ a₂ e h c₁ p₁ hc hc₁ hp₁) (eq_ii a₁ a₂ e h c₂ p₂ hc hc₂ hp₂)
    (eq_iii a₁ a₂ e h u hc hu hexh)
  have e7 := eq_vii a₁ a₂ e h c₁ c₂ hc hc₁ hc₂ hind
  have mu0 := (range_seven a₁ a₂ e h).2.1.1
  linarith only [e059, e7, mu0]

/-- **(56.5) 独立のもとで (55) の消去を続けた限界** (上限の二つは印刷に無い): `Lim5`。
下限 c₁p₁、c₂p₂ は r060、c₁p₁ + c₂p₂ − c₁c₂ は μ ⩾ 0、上限 c₁p₁ + c₂p₂ は r060、
c₂p₂ + c₁(1 − c₂) は r064 の μ ⩽ d − a、c₁p₁ + c₂(1 − c₁) は r064 の μ ⩽ e − b。 -/
theorem narrow_56_5_from_55 (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0)
    (hind : PrI a₁ (iand a₂ h) = PrI a₁ h) :
    Lim5 c₁ c₂ p₁ p₂ u := by
  obtain ⟨⟨r060a, r060b, r060c⟩, ⟨⟨u064a, u064b⟩, -⟩, -⟩ :=
    five_from_55 a₁ a₂ e h c₁ c₂ p₁ p₂ u hc hc₁ hc₂ hp₁ hp₂ hu hexh
  have e059 := th_15_55_r059 _ _ _ (c₁ * p₁) (c₂ * p₂) u
    (eq_i a₁ a₂ e h c₁ p₁ hc hc₁ hp₁) (eq_ii a₁ a₂ e h c₂ p₂ hc hc₂ hp₂)
    (eq_iii a₁ a₂ e h u hc hu hexh)
  have e7 := eq_vii a₁ a₂ e h c₁ c₂ hc hc₁ hc₂ hind
  have mu0 := (range_seven a₁ a₂ e h).2.1.1
  exact ⟨⟨by linarith only [r060a], by linarith only [r060b], by linarith only [e059, e7, mu0]⟩,
    by linarith only [r060c], by linarith only [u064a, e059, e7],
    by linarith only [u064b, e059, e7]⟩

/-- **(56.5) 等号の条件 (文字 μ で)**: u = c₁p₁ + c₂p₂ − c₁c₂ ⇔ ēa₁a₂/h = 0。 -/
theorem eq_56_5_iff_mu (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0)
    (hind : PrI a₁ (iand a₂ h) = PrI a₁ h) :
    u = c₁ * p₁ + c₂ * p₂ - c₁ * c₂ ↔ PrI (iand (inot e) (iand a₁ a₂)) h = 0 := by
  have e059 := th_15_55_r059 _ _ _ (c₁ * p₁) (c₂ * p₂) u
    (eq_i a₁ a₂ e h c₁ p₁ hc hc₁ hp₁) (eq_ii a₁ a₂ e h c₂ p₂ hc hc₂ hp₂)
    (eq_iii a₁ a₂ e h u hc hu hexh)
  have e7 := eq_vii a₁ a₂ e h c₁ c₂ hc hc₁ hc₂ hind
  constructor <;> intro k <;> linarith only [e059, e7, k]

/-- ēa₁a₂/h = c₁c₂(1 − e/a₁a₂h) (独立のもとで; Def. X 左形を 2 回と (vii.))。 -/
theorem mu_eq_indep (a₁ a₂ e h : IProp) (c₁ c₂ : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hind : PrI a₁ (iand a₂ h) = PrI a₁ h) :
    PrI (iand (inot e) (iand a₁ a₂)) h = c₁ * c₂ * (1 - PrI e (iand (iand a₁ a₂) h)) := by
  have e7 := eq_vii a₁ a₂ e h c₁ c₂ hc hc₁ hc₂ hind
  have x1 := def_X_left_i e (iand a₁ a₂) h
  have x2 := def_X_left_i a₁ a₂ h
  rw [hind, hc₁, hc₂] at x2
  rw [x2] at x1
  linarith

/-- **(56.5) 等号の条件**: u = c₁p₁ + c₂p₂ − c₁c₂ ⇔ c₁ = 0 または c₂ = 0 または e/a₁a₂h = 1。
印刷の狭義形 u > c₁p₁ + c₂p₂ − c₁c₂ が成り立つのは、c₁ ≠ 0、c₂ ≠ 0 かつ e/a₁a₂h ≠ 1 のとき。 -/
theorem eq_56_5_iff (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0)
    (hind : PrI a₁ (iand a₂ h) = PrI a₁ h) :
    u = c₁ * p₁ + c₂ * p₂ - c₁ * c₂
      ↔ (c₁ = 0 ∨ c₂ = 0 ∨ PrI e (iand (iand a₁ a₂) h) = 1) := by
  rw [eq_56_5_iff_mu a₁ a₂ e h c₁ c₂ p₁ p₂ u hc hc₁ hc₂ hp₁ hp₂ hu hexh hind,
    mu_eq_indep a₁ a₂ e h c₁ c₂ hc hc₁ hc₂ hind, mul_eq_zero, mul_eq_zero, or_assoc]
  constructor
  · rintro (k | k | k)
    · exact Or.inl k
    · exact Or.inr (Or.inl k)
    · exact Or.inr (Or.inr (by linarith))
  · rintro (k | k | k)
    · exact Or.inl k
    · exact Or.inr (Or.inl k)
    · exact Or.inr (Or.inr (by linarith))

/-- **(56.5) 印刷の狭義形が成り立つ場合**: c₁ ≠ 0、c₂ ≠ 0、e/a₁a₂h ≠ 1 ならば
u > c₁p₁ + c₂p₂ − c₁c₂。 -/
theorem strict_56_5_of_ne (a₁ a₂ e h : IProp) (c₁ c₂ p₁ p₂ u : ℝ) (hc : Cons h)
    (hc₁ : PrI a₁ h = c₁) (hc₂ : PrI a₂ h = c₂)
    (hp₁ : PrI e (iand a₁ h) = p₁) (hp₂ : PrI e (iand a₂ h) = p₂) (hu : PrI e h = u)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0)
    (hind : PrI a₁ (iand a₂ h) = PrI a₁ h)
    (n1 : c₁ ≠ 0) (n2 : c₂ ≠ 0) (n3 : PrI e (iand (iand a₁ a₂) h) ≠ 1) :
    u > c₁ * p₁ + c₂ * p₂ - c₁ * c₂ := by
  refine lt_of_le_of_ne
    (lim_56_5_from_55 a₁ a₂ e h c₁ c₂ p₁ p₂ u hc hc₁ hc₂ hp₁ hp₂ hu hexh hind) ?_
  intro heq
  rcases (eq_56_5_iff a₁ a₂ e h c₁ c₂ p₁ p₂ u hc hc₁ hc₂ hp₁ hp₂ hu hexh hind).mp heq.symm
    with k | k | k
  · exact n1 k
  · exact n2 k
  · exact n3 k

/-! ## § 5 数値例: c₁ = c₂ = 4/5、p₁ = p₂ = 9/10 (KeynesI 担体の上で) -/

/-- (56.1) 18/25 ⩽ u ⩽ 23/25、(56.2) の狭い限界 u ⩽ 18/19、独立のもとで 4/5 ⩽ u ⩽ 22/25。 -/
theorem numeric_i (a₁ a₂ e h : IProp) (hc : Cons h)
    (hc₁ : PrI a₁ h = 4/5) (hc₂ : PrI a₂ h = 4/5)
    (hp₁ : PrI e (iand a₁ h) = 9/10) (hp₂ : PrI e (iand a₂ h) = 9/10)
    (hexh : PrI e (iand (iand (inot a₁) (inot a₂)) h) = 0) :
    (18/25 ≤ PrI e h ∧ PrI e h ≤ 23/25) ∧ PrI e h ≤ 18/19
      ∧ (PrI a₁ (iand a₂ h) = PrI a₁ h → (4/5 ≤ PrI e h ∧ PrI e h ≤ 22/25)) := by
  refine ⟨(five_numeric _).mp
      (five_from_rows a₁ a₂ e h _ _ _ _ _ hc hc₁ hc₂ hp₁ hp₂ rfl hexh), ?_, ?_⟩
  · have k := narrow_56_2_from_55 a₁ a₂ e h _ _ _ hc hp₁ hp₂ rfl hexh
    linarith
  · intro hind
    exact (lim5_numeric _).mp
      (narrow_56_5_from_55 a₁ a₂ e h _ _ _ _ _ hc hc₁ hc₂ hp₁ hp₂ rfl hexh hind)

end TP15x17.From55.Var

/-! ## § 6 検査 (外れればコンパイルが落ちる) -/

open Lean Elab Command in
run_cmd liftCoreM do
  let all : List Name := [``TP15x17.From55.Var.five_from_rows,
    ``TP15x17.From55.Var.lim_56_2_from_55, ``TP15x17.From55.Var.narrow_56_2_from_55,
    ``TP15x17.From55.Var.eq_56_2_iff, ``TP15x17.From55.Var.strict_56_2_of_pos,
    ``TP15x17.From55.Var.lim_56_3_from_55, ``TP15x17.From55.Var.lim_56_3_without_exh,
    ``TP15x17.From55.Var.narrow_56_3_from_55, ``TP15x17.From55.Var.lim_56_4_from_55,
    ``TP15x17.From55.Var.eq_vii, ``TP15x17.From55.Var.lim_56_5_from_55,
    ``TP15x17.From55.Var.narrow_56_5_from_55, ``TP15x17.From55.Var.eq_56_5_iff_mu,
    ``TP15x17.From55.Var.mu_eq_indep, ``TP15x17.From55.Var.eq_56_5_iff,
    ``TP15x17.From55.Var.strict_56_5_of_ne, ``TP15x17.From55.Var.numeric_i]
  -- (a) 依存公理は Lean 標準の 3 本と KeynesI の公理だけ
  for n in all do
    unless ← TP15x17.Variants.onlyStdAnd `KeynesI n do
      throwError "{n} が Lean 標準と KeynesI 以外の公理に依存している"
  -- (b) 公理 (iii.) の恒真式の図式 ax_iii_taut を使う定理の一覧 (どれも Cons h を仮定に取る)
  let mut usesTaut : List Name := []
  for n in all do
    if ← TP15x17.Variants.usesAxiom ``KeynesI.ax_iii_taut n then
      usesTaut := usesTaut ++ [n]
  logInfo m!"ax_iii_taut を使う定理: {usesTaut}"
  unless usesTaut == all do
    throwError "ax_iii_taut を使う定理の一覧が想定 (全部) と違う: {usesTaut}"
  -- (c) 公理 (vii.)・Def. XI・Def. VIII はどの定理にも出ない
  for n in all do
    for ax in [``KeynesI.ax_vii_i, ``KeynesI.def_XI_i, ``KeynesI.def_VIII_i,
        ``KeynesI.def_VIII_i_src] do
      if ← TP15x17.Variants.usesAxiom ax n then
        throwError "{n} が {ax} に依存している"
  -- (d) 印刷の限界の定理の証明に現れる KeynesI の定理は、(55) の行と B68 が申告した段だけ
  let rows55 : List Name := [``KeynesI.th_15_55_r056, ``KeynesI.th_15_55_r057,
    ``KeynesI.th_15_55_r058, ``KeynesI.th_15_55_r059, ``KeynesI.th_15_55_r060,
    ``KeynesI.th_15_55_r061, ``KeynesI.th_15_55_r062, ``KeynesI.th_15_55_r063,
    ``KeynesI.th_15_55_r064, ``KeynesI.th_15_55_r065, ``KeynesI.th_15_55_r066]
  let declared : List Name := [``KeynesI.subst_taut, ``KeynesI.conj_comm_i, ``KeynesI.th_13_1_i]
  for n in [``TP15x17.From55.Var.lim_56_2_from_55, ``TP15x17.From55.Var.lim_56_3_from_55,
      ``TP15x17.From55.Var.lim_56_4_from_55, ``TP15x17.From55.Var.lim_56_5_from_55,
      ``TP15x17.From55.Var.narrow_56_2_from_55, ``TP15x17.From55.Var.narrow_56_3_from_55,
      ``TP15x17.From55.Var.narrow_56_5_from_55] do
    let used ← TP15x17.From55.thmsUsed n
    for m in used.toList do
      unless (rows55.contains m || declared.contains m) do
        throwError "{n} が許されていない定理 {m} を使っている"
    unless used.contains ``KeynesI.th_15_55_r060 || used.contains ``KeynesI.th_15_55_r059 do
      throwError "{n} が (55) の行 r059・r060 のどちらも使っていない"
  -- (e) lim_56_3_without_exh は (55) の行を一つも使わない
  let used3 ← TP15x17.From55.thmsUsed ``TP15x17.From55.Var.lim_56_3_without_exh
  for m in rows55 do
    if used3.contains m then
      throwError "lim_56_3_without_exh が (55) の行 {m} を使っている"

/-! # 監査クエリ (判定数には数えない) -/

#print axioms TP15x17.From55.Var.five_from_rows
-- (56.2)
#print axioms TP15x17.From55.Var.lim_56_2_from_55
#print axioms TP15x17.From55.Var.narrow_56_2_from_55
#print axioms TP15x17.From55.Var.eq_56_2_iff
#print axioms TP15x17.From55.Var.strict_56_2_of_pos
-- (56.3)
#print axioms TP15x17.From55.Var.lim_56_3_from_55
#print axioms TP15x17.From55.Var.lim_56_3_without_exh
#print axioms TP15x17.From55.Var.narrow_56_3_from_55
-- (56.4)
#print axioms TP15x17.From55.Var.lim_56_4_from_55
-- (56.5)
#print axioms TP15x17.From55.Var.eq_vii
#print axioms TP15x17.From55.Var.lim_56_5_from_55
#print axioms TP15x17.From55.Var.narrow_56_5_from_55
#print axioms TP15x17.From55.Var.eq_56_5_iff_mu
#print axioms TP15x17.From55.Var.mu_eq_indep
#print axioms TP15x17.From55.Var.eq_56_5_iff
#print axioms TP15x17.From55.Var.strict_56_5_of_ne
-- 数値例
#print axioms TP15x17.From55.Var.numeric_i
