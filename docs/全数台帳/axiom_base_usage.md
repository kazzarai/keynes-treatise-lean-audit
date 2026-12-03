# 公理の組の点検 — 定理が乗っている公理の組の型と、矛盾する組への依存 (全 phases・others)

**結論**

1. 第 II 部の式の行 825 行のうち (iii) (内容を持たない定理だけで支えられる行) は **0** 行。
2. 第 III 部以外で (iii) に当たる行は **無い** (第 III 部は 11 行)。
3. 型 D (命題の担体) の定理だけで支えられる行 (ii): 第 I 部 9・第 II 部 172・第 III 部 0・第 IV 部 1・第 V 部 0 行。
4. 矛盾する組をもつファイルは 4 本: 型 B の `keynes_part_ii_phase6c_inconsistency`・`keynes_part_iii_phase9a`・`keynes_part_iii_phase9c` と、phase4 の `Naive.ax_mae_prop` (1 本で矛盾)。これら以外に型 B は無い (9b は型 B′ で 2 値の模型 T2 がある)。
5. 型 A+・E+ の追加公理 (data・解析の命題・`ax_vii_i`) を足した組の無矛盾性は Lean で確かめていない (下の「未検査」の列)。

- 作った元の記録: `check_20261203T140900Z.log`、`check_20261203T141320Z.log`、`check_20261203T141435Z.log`、`check_20261203T141637Z.log`、`check_20261203T142103Z.log`、`作業dir/dump1.log`、`作業dir/dump2.log` (phases/ 58 本は check_all を 4 群に分けた記録、others/ 3 本は別の 1 回; `dump1.log`・`dump2.log` は末尾に `#print axioms` の無い宣言を写しで問い合わせた記録。どれも git には入らない)。手順は末尾の「数える手順」。
- 読み取りだけ: Lean ファイル・台帳・図鑑・summary.csv・README・tools/ は変えていない。試した断片 (T1〜T8) はリポジトリに置いていない。

## 型の定義

| 型 | 公理の組 | 無矛盾か |
|---|---|---|
| A | 内包の枠 (IProp, PrI)。`Cons` の前提つきの `ax_iii_taut`・`def_VIII_i` (修復版) を含み、文の公理はすべて phase6c と同文 | 無矛盾 (6c_model/finSys・12b/wSys) |
| A+ | A に、phase6c に無い文の公理 (追加公理) を足したもの | 追加公理ごとに表の「根拠」 |
| B | 内包の枠で、`ax_iii_taut` と `def_VIII_i` を両方とも但し書きなしで宣言 (修復前) | **矛盾**: `ax_iii_taut`・`def_VIII_i`・`def_IX_i` の 3 本 (と担体) から False (T1)。3 本の全部に依存する定理は内容を持たない。どの 1 本を除いても模型がある (T2・T6・T7) |
| B′ | 内包の枠で、`def_VIII_i` を但し書きなしで宣言し、`ax_iii_taut` は無く、量化子の確実性の公理 (`ax_iii_all`・`ax_all_iand`、但し書きなし) を置く | 無矛盾 (T2: 命題 = Bool、a/h = [a]、iiff := 連言)。ただし模型は 2 値 |
| C | 内包の枠で、`ax_iii_taut` も `def_VIII_i` も無い (Def. IX・Def. X・値域、または記号だけ) | 無矛盾 (6c_model/finSys の部分集合) |
| C′ | C に、但し書きなしの確実性の公理 (`ax_cert_i`、または `ax_iii_pedantic` と公理としての `th_12_i`) を足したもの (`def_VIII_i` は無い) | 無矛盾 (T3・T5・8dp の 2 値の模型) |
| C+ | C に、順序・頻度・統計の前提などの追加公理を足したもの | 表の「根拠」 |
| D | `Pr : Prop → Prop → ℝ` の枠 (`ax_iii_op`・`ax_iii_true` など) | 無矛盾 (7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合))。ただし propext と古典論理で a/h ∈ {0, 1} (7i_model/ext_forced、4/th_15_degeneracy) |
| D★ | D の名前空間に「中間の値をとる命題がある」公理 (`Naive.ax_mae_prop`) | **矛盾**: `ax_mae_prop` **1 本だけ**で False (T4; Prop が 2 値なので a/h は高々 4 値)。`th_15_degeneracy` の公理 (`ax_iii_true`・`def_IX`) は要らない |
| E | 確率の公理を置かない (実解析・有限模型・記号の計算だけ) | 公理なし |
| E+ | 確率の担体を置かず、解析の命題 (de Moivre–Laplace など) を公理に置く | 未検査 (Mathlib に証明が無い) |

「D・X」は、命題の担体 (型 D) の名前空間と、別の名前空間の内包の担体 (型 X) を同じファイルに置くもの (phase4・7g の `Keynes.Intensional`: `PrI` に値の存在の公理 1 本だけ; 根拠 T8 (IProp := ℚ、PrI a e := a; この名前空間に他の公理なし))。

## 1 ファイルごとの公理の組

「文の公理」は axiom 宣言のうち型の終域が命題のもの (担体・演算・述語の名前の宣言を除く)。「phase6c と同文でない文の公理」は内包の枠の文の公理のうち、phase6c に同じ名前・同じ型の公理が無いもの (型 B の但し書きなしの 2 本もここに出る)。#print axioms の行数は関門 [3] と同じ数え方 (「depends on axioms」の行; 「does not depend on any axioms」は数えない)。「無」「無?」はそのうち下の 2 の判定で内容を持たないとした行の数。

| ファイル | 型 | axiom 宣言 | 文の公理 | phase6c と同文でない文の公理 | #print axioms の行数 | 無 | 無? | 無矛盾の根拠 |
|---|---|---|---|---|---|---|---|---|
| `phases/keynes_misc_numerics.lean` | E | 0 | 0 | — | 9 | 0 | 0 | 公理なし |
| `phases/keynes_part_i_phase12a_order.lean` | C+ | 28 | 17 | `ax_3_17_add_num`、`ax_3_17_mul_num`、`ax_3_20_incomp`、`ax_3_21_iii_AI`、`ax_3_21_iii_OA`、`ax_3_numD_ends`、`ax_3_numD_range`、`ax_3_num_I`、`ax_3_num_O`、`ax_3_num_order`、`ax_ivb_add_eq`、`ax_ivb_add_gt`、`ax_ivb_mul_eq`、`ax_ivb_mul_lt`、`ax_ivc_add`、`ax_ivc_mul`、`instPartialOrderDeg` | 48 | 0 | 0 | 12a/diagram_full (9 点の模型) |
| `phases/keynes_part_i_phase13a_irrelevance.lean` | A | 21 | 13 | — | 42 | 0 | 0 | 13a/wSys (重み付き有限模型) |
| `phases/keynes_part_i_phase13b_weight_lines.lean` | C′ | 16 | 9 | `ax_cert_i`、`ax_vi_compl_i`、`ax_vi_equiv_i`、`ax_vi_mono_i` | 12 | 0 | 0 | T5 (8dp/th_8dp_axiom_layer_model と同じ 2 値の模型) |
| `phases/keynes_part_i_phase15a_ch05_ch08.lean` | A+ | 21 | 7 | `ax_truth_frequency`、`instPartialOrderDeg` | 25 | 0 | 0 | 読み: 6c の公理の部分集合 (6c_model/finSys) + KPr := FreqProb … (ax_truth_frequency の右辺) + Deg := Unit |
| `phases/keynes_part_i_phase17_closing.lean` | C | 3 | 0 | — | 16 | 0 | 0 | 読み: 記号だけ (文の公理なし) |
| `phases/keynes_part_i_phase8dp.lean` | C′ | 16 | 9 | `ax_cert_i`、`ax_vi_compl_i`、`ax_vi_equiv_i`、`ax_vi_mono_i` | 27 | 0 | 0 | 8dp/th_8dp_axiom_layer_model (2 値の模型) |
| `phases/keynes_part_ii_phase10a.lean` | A | 21 | 13 | — | 36 | 0 | 0 | 6c_model/finSys・12b/wSys (同文) |
| `phases/keynes_part_ii_phase10b.lean` | A | 21 | 13 | — | 101 | 0 | 0 | 6c_model/finSys・12b/wSys (同文) |
| `phases/keynes_part_ii_phase10c.lean` | A | 21 | 13 | — | 121 | 0 | 0 | 6c_model/finSys・12b/wSys (同文) |
| `phases/keynes_part_ii_phase10d.lean` | A | 21 | 13 | — | 119 | 0 | 0 | 6c_model/finSys・12b/wSys (同文) |
| `phases/keynes_part_ii_phase10e.lean` | A+ | 22 | 14 | `ax_vii_i` | 47 | 0 | 0 | 未検査: ax_vii_i (すべての q < r で q/r を値にとる関係) を足した組の模型はまだ作っていない（未検査） (ファイル冒頭の注も同じ) |
| `phases/keynes_part_ii_phase10f.lean` | A | 16 | 8 | — | 35 | 0 | 0 | 6c_model/finSys (部分集合) |
| `phases/keynes_part_ii_phase10g.lean` | A | 21 | 13 | — | 19 | 0 | 0 | 6c_model/finSys・12b/wSys (同文) |
| `phases/keynes_part_ii_phase10h.lean` | A | 21 | 13 | — | 60 | 0 | 0 | 6c_model/finSys・12b/wSys (同文) |
| `phases/keynes_part_ii_phase12b_underdetermination.lean` | E | 0 | 0 | — | 22 | 0 | 0 | 公理なし |
| `phases/keynes_part_ii_phase16a_boole_challenge.lean` | A | 21 | 13 | — | 48 | 0 | 0 | 6c_model/finSys・12b/wSys (同文) |
| `phases/keynes_part_ii_phase2.lean` | D | 15 | 14 | — | 7 | 0 | 0 | 7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合) |
| `phases/keynes_part_ii_phase3a.lean` | D | 15 | 14 | — | 7 | 0 | 0 | 7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合) |
| `phases/keynes_part_ii_phase3b.lean` | D | 15 | 14 | — | 7 | 0 | 0 | 7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合) |
| `phases/keynes_part_ii_phase3c.lean` | D | 15 | 14 | — | 7 | 0 | 0 | 7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合) |
| `phases/keynes_part_ii_phase3d.lean` | D | 7 | 6 | — | 4 | 0 | 0 | 7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合) |
| `phases/keynes_part_ii_phase4.lean` | D★・C+ | 10 | 7 | `ax_mae` | 13 | 1 | 0 | 7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合); `Keynes.Intensional` は T8 (IProp := ℚ、PrI a e := a; この名前空間に他の公理なし); `Naive.ax_mae_prop` は矛盾 (T4) |
| `phases/keynes_part_ii_phase5.lean` | D | 9 | 8 | — | 22 | 0 | 0 | 7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合) |
| `phases/keynes_part_ii_phase6a.lean` | D | 10 | 9 | — | 14 | 0 | 0 | 7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合) |
| `phases/keynes_part_ii_phase6b.lean` | D | 10 | 9 | — | 37 | 0 | 0 | 7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合) |
| `phases/keynes_part_ii_phase6c.lean` | A | 21 | 13 | — | 12 | 0 | 0 | 6c_model/finSys・12b/wSys |
| `phases/keynes_part_ii_phase6c_inconsistency.lean` | B | 12 | 5 | `ax_iii_taut`、`def_VIII_i` | 2 | 1 | 0 | 矛盾 (T1; ファイル自身の th_6c_old_inconsistent も) |
| `phases/keynes_part_ii_phase6c_model.lean` | E | 0 | 0 | — | 19 | 0 | 0 | 公理なし |
| `phases/keynes_part_ii_phase6c_necessity.lean` | E | 0 | 0 | — | 29 | 0 | 0 | 公理なし |
| `phases/keynes_part_ii_phase6c_skeleton.lean` | C′ | 22 | 14 | `ax_iii_pedantic`、`ktaut_and_assoc`、`ktaut_and_comm`、`ktaut_and_idem`、`ktaut_and_true`、`ktaut_dneg`、`ktaut_subst`、`ktaut_true`、`th_12_i` | 3 | 0 | 0 | T3 (2 値の模型) |
| `phases/keynes_part_ii_phase7a.lean` | D | 5 | 4 | — | 3 | 0 | 0 | 7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合) |
| `phases/keynes_part_ii_phase7b.lean` | D | 7 | 6 | — | 8 | 0 | 0 | 7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合) |
| `phases/keynes_part_ii_phase7c.lean` | D | 6 | 5 | — | 8 | 0 | 0 | 7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合) |
| `phases/keynes_part_ii_phase7d.lean` | D | 4 | 3 | — | 7 | 0 | 0 | 7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合) |
| `phases/keynes_part_ii_phase7e.lean` | D | 2 | 1 | — | 4 | 0 | 0 | 7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合) |
| `phases/keynes_part_ii_phase7g.lean` | D・C+ | 11 | 8 | `ax_vii` | 14 | 0 | 0 | 7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合); `Keynes.Intensional` は T8 (IProp := ℚ、PrI a e := a; この名前空間に他の公理なし) |
| `phases/keynes_part_ii_phase7h.lean` | D | 6 | 5 | — | 15 | 0 | 0 | 7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合) |
| `phases/keynes_part_ii_phase7i.lean` | D | 8 | 7 | — | 25 | 0 | 0 | 7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合) |
| `phases/keynes_part_ii_phase7i_model.lean` | E | 0 | 0 | — | 36 | 0 | 0 | 公理なし |
| `phases/keynes_part_ii_phase8a.lean` | E | 0 | 0 | — | 13 | 0 | 0 | 公理なし |
| `phases/keynes_part_ii_phase8b.lean` | E | 0 | 0 | — | 16 | 0 | 0 | 公理なし |
| `phases/keynes_part_ii_phase8c.lean` | E | 0 | 0 | — | 9 | 0 | 0 | 公理なし |
| `phases/keynes_part_ii_phase8d.lean` | D | 5 | 3 | — | 9 | 0 | 0 | 7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合) |
| `phases/keynes_part_ii_phase9x.lean` | C | 10 | 5 | — | 71 | 0 | 0 | 6c_model/finSys (部分集合) |
| `phases/keynes_part_ii_pilot.lean` | D | 7 | 6 | — | 2 | 0 | 0 | 7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合) |
| `phases/keynes_part_iii_phase18_notation.lean` | C | 7 | 0 | — | 1 | 0 | 0 | 読み: 記号だけ (文の公理なし) |
| `phases/keynes_part_iii_phase9a.lean` | B | 14 | 7 | `ax_iii_taut`、`def_VIII_i` | 60 | 27 | 0 | 矛盾 (T1) |
| `phases/keynes_part_iii_phase9b.lean` | B′ | 17 | 8 | `ax_all_iand`、`ax_iii_all`、`def_VIII_i` | 28 | 0 | 0 | T2 (2 値の模型、iiff := 連言) |
| `phases/keynes_part_iii_phase9c.lean` | B | 30 | 12 | `ax_22_10_instances_certain`、`ax_22_11_eps_finite`、`ax_22_17_CH_finite`、`ax_22_19_HH'_finite`、`ax_22_limited_independent_variety`、`ax_iii_taut`、`def_VIII_i` | 36 | 8 | 0 | 矛盾 (T1) |
| `phases/keynes_part_iv_phase8a2.lean` | E | 0 | 0 | — | 36 | 0 | 0 | 公理なし |
| `phases/keynes_part_iv_phase8a3_endpoints.lean` | E | 0 | 0 | — | 19 | 0 | 0 | 公理なし |
| `phases/keynes_part_v_phase14a_bernoulli_premises.lean` | A+ | 27 | 17 | `ax_bernoulli_independence`、`ax_data_cons29`、`ax_equal_chance`、`ax_independence_ii` | 57 | 0 | 0 | 未検査: data の公理 4 本 (ax_data_cons29 ほか) を足した組の模型はまだ作っていない（未検査） (14a/wSys は公理 13 本だけの模型) |
| `phases/keynes_part_v_phase14b_bernoulli_analytic.lean` | E+ | 2 | 2 | `ax_normal_approx`、`ax_stirling_approx` | 70 | 0 | 0 | 未検査: 解析の命題 2 本 (局所・積分形の de Moivre–Laplace) を公理に置く |
| `phases/keynes_part_v_phase15b_laplace.lean` | E+ | 1 | 1 | `ax_normal_approx` | 59 | 0 | 0 | 未検査: 解析の命題 1 本 (積分形の de Moivre–Laplace) を公理に置く |
| `phases/keynes_part_v_phase15c_lexis_constructive.lean` | C+ | 10 | 1 | `ax_statistical_generalisation` | 95 | 0 | 0 | T8 (KnowsFreq := 偽 で ax_statistical_generalisation は空に成り立つ) |
| `phases/keynes_part_v_phase16b_poisson_succession.lean` | A+ | 30 | 18 | `ax_data_consP`、`ax_data_consS`、`ax_poisson_approx`、`ax_poisson_independence`、`ax_succession_rule` | 145 | 0 | 0 | 未検査: data の公理と解析の命題 (ax_poisson_approx) を足した組の模型はまだ作っていない（未検査） |
| `phases/keynes_part_v_phase16c_tchebycheff.lean` | A+ | 26 | 16 | `ax_data_consG`、`ax_gen_succ`、`ax_normal_approx` | 133 | 0 | 0 | 未検査: data の公理と解析の命題 (ax_normal_approx) を足した組の模型はまだ作っていない（未検査） |
| `others/boole/boole_1854.lean` | E | 0 | 0 | — | 12 | 0 | 0 | 公理なし |
| `others/boole/compare_keynes_56.lean` | A+ | 8 | 4 | `ax_data_cons`、`ax_exh`、`ax_ideal_ebar`、`ax_ideal_cross` | 35 | 0 | 0 | compare_keynes_56/boole_model (Boole の前提と Keynes の公理 13 本の模型) |
| `others/gt12/interval_decision.lean` | A+ | 0 | 0 | — | 51 | 0 | 0 | 公理なし (import した phase16a・compare_keynes_56 の公理に乗る) |
| **phases/ 計** (58 本) | | **686** | **430** | | **1,949** | **37** | **0** | |
| **others/ 計** (3 本) | | **8** | **4** | | **98** | **0** | **0** | |

## 2 矛盾する組と、その全部に依存する定理

「依存する核」は #print axioms の列のうち `ax_iii_taut`・`def_VIII_i`・`def_IX_i` (phase4 は `ax_mae_prop`)。内容 **無** = 矛盾する組の全部に依存 (内容を持たない)、**無?** = 組の一部と追加公理に依存し、模型をまだ作っていないので決まらない (強い側に倒した)、**有** = 組の一部にしか依存しない (どの 1 本を除いても模型がある (T2・T6・T7) ので内容を持つ)。

### `phases/keynes_part_iii_phase9a.lean` — 矛盾する組: {`ax_iii_taut`, `def_IX_i`, `def_VIII_i`} (T1)

定理 78 本 (末尾の #print axioms 60 行と、末尾に無く写しで問い合わせた 18 本 (表の ‡)) のうち、無 28・無? 0・有 50。

| 定理 | 内容 | 依存する核 | 依存する追加公理 |
|---|---|---|---|
| `KeynesI.th_13_10_i` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_13_9_i` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.pr_iand_itrue_evidence` | 有 | ax_iii_taut, def_VIII_i | — |
| `KeynesI.pr_evidence_assoc` | 有 | ax_iii_taut, def_VIII_i | — |
| `KeynesI.pr_evidence_comm` | 有 | ax_iii_taut, def_VIII_i | — |
| `KeynesI.p_zero` | 有 | ax_iii_taut, def_VIII_i | — |
| `KeynesI.J_succ` | 有 | — | — |
| `KeynesI.Q_succ` | 有 | — | — |
| `KeynesI.conj_certain` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_20_10_src` | 有 | ax_iii_taut | — |
| `KeynesI.th_20_11_first` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_20_7_src` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_20_6` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_20_6_lines134` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.joint_eq` | 有 | ax_iii_taut, def_VIII_i | — |
| `KeynesI.th_20_6_cor` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_20_6_src` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_20_9_src` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_20_9_iff` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_20_9_needs_p_pos` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_20_9_J_zero` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_20_13_src` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_S_III_1` | 有 | — | — |
| `KeynesI.th_S_III_1_vacuous` | 有 | — | — |
| `KeynesI.th_20_11_denom` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_20_11_src` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_20_11_den_zero` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.limit_of_Q` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_20_12_src` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_20_12_p0_zero` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_20_14` | 有 | — | — |
| `KeynesI.th_20_16_le` | 有 | ax_iii_taut | — |
| `KeynesI.th_20_16_src` | 有 | ax_iii_taut | — |
| `KeynesI.Q_le_of_tail` | 有 | — | — |
| `KeynesI.th_20_17_pow` | 有 | — | — |
| `KeynesI.th_20_17_src` | 有 | — | — |
| `KeynesI.th_20_17_bound` | 有 | ax_iii_taut | — |
| `KeynesI.th_20_15` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_20_15_src` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_20_19_src` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_20_18_src` | 有 | — | — |
| `KeynesI.th_20_20_src` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_20_20_Js_zero` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_E_III_2_not_lt` | 有 | — | — |
| `KeynesI.th_22_254_eq_exact` | 有 | ax_iii_taut | — |
| `KeynesI.th_E_III_2_refutes_F20_16` | 有 | ax_iii_taut | — |
| `KeynesI.th_22_254_eq_src` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_E_III_2_eq_imp_le` | 有 | — | — |
| `KeynesI.pr_self_evidence` | 有 | ax_iii_taut, def_VIII_i | — |
| `KeynesI.th_6c_axioms_inconsistent` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `ErratumE_III_1.relations` | 有 | — | — |
| `ErratumE_III_1.printed_line2_false` | 有 | — | — |
| `ErratumE_III_1.corrected_line2_holds` | 有 | — | — |
| `Witness_F20_9_J.relations` | 有 | — | — |
| `Witness_F20_9_J.hypotheses_hold_conclusion_fails` | 有 | — | — |
| `Witness_F20_11_den.relations` | 有 | — | — |
| `Witness_F20_11_den.denominator_zero_formula_fails` | 有 | — | — |
| `Witness_F20_20_Js.relations` | 有 | — | — |
| `Witness_F20_20_Js.hypotheses_hold` | 有 | — | — |
| `Witness_F20_20_Js.conclusion_fails` | 有 | — | — |
| `KeynesI.Instances` ‡ | 有 | — | — |
| `KeynesI.J_nonneg` ‡ | 有 | — | — |
| `KeynesI.J_zero` ‡ | 有 | ax_iii_taut | — |
| `KeynesI.Q_nonneg` ‡ | 有 | — | — |
| `KeynesI.Q_zero` ‡ | 有 | ax_iii_taut | — |
| `KeynesI.denom_ge_p0` ‡ | 有 | — | — |
| `KeynesI.itrue_certain` ‡ | 有 | ax_iii_taut | — |
| `KeynesI.p` ‡ | 有 | — | — |
| `KeynesI.p_nonneg` ‡ | 有 | — | — |
| `KeynesI.q_nonneg` ‡ | 有 | — | — |
| `KeynesI.subst_taut` ‡ | 有 | ax_iii_taut, def_VIII_i | — |
| `KeynesI.th_12_i` ‡ | 有 | def_VIII_i | — |
| `KeynesI.th_13_1_i` ‡ | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.y` ‡ | 有 | — | — |
| `KeynesI.y_le_one` ‡ | 有 | — | — |
| `KeynesI.y_nonneg` ‡ | 有 | — | — |
| `Witness_F20_20_Js.p` ‡ | 有 | — | — |
| `Witness_F20_20_Js.y` ‡ | 有 | — | — |

### `phases/keynes_part_iii_phase9c.lean` — 矛盾する組: {`ax_iii_taut`, `def_IX_i`, `def_VIII_i`} (T1)

定理 96 本 (末尾の #print axioms 36 行と、末尾に無く写しで問い合わせた 60 本 (表の ‡)) のうち、無 17・無? 0・有 79。

| 定理 | 内容 | 依存する核 | 依存する追加公理 |
|---|---|---|---|
| `KeynesI.th_22_1` | 有 | ax_iii_taut, def_VIII_i | — |
| `KeynesI.th_22_2` | 有 | — | — |
| `KeynesI.th_22_4` | 有 | — | — |
| `KeynesI.th_22_9_src` | 有 | — | ax_22_limited_independent_variety |
| `KeynesI.th_22_9` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | ax_22_10_instances_certain, ax_22_limited_independent_variety |
| `KeynesI.th_22_10` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | ax_22_10_instances_certain |
| `KeynesI.th_22_11_src` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | ax_22_10_instances_certain, ax_22_11_eps_finite, ax_22_limited_independent_variety |
| `KeynesI.cor_22_11_chXX` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_22_12` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | ax_22_10_instances_certain, ax_22_limited_independent_variety |
| `KeynesI.th_22_12_analogy` | 有 | — | — |
| `KeynesI.th_22_17` | 有 | — | — |
| `KeynesI.th_22_18` | 有 | — | ax_22_17_CH_finite |
| `KeynesI.th_22_19` | 有 | — | ax_22_19_HH'_finite |
| `KeynesI.notes_viii_certain_add_l` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.def_viii_l_imp_src` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.def_viii_l_dep` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.def_ix_dep` | 有 | def_IX_i | — |
| `KeynesI.def_x_src_symm` | 有 | — | — |
| `KeynesI.E_III_4_countermodel` | 有 | — | — |
| `KeynesI.E_III_4_corrected_imp_printed` | 有 | — | — |
| `KeynesI.E_III_4_old_hyp_false` | 有 | — | — |
| `KeynesI.E_III_4_corrected_holds_example` | 有 | — | — |
| `KeynesI.finPr_range` | 有 | — | — |
| `KeynesI.finPr_VIII` | 有 | — | — |
| `KeynesI.finPr_IX` | 有 | — | — |
| `KeynesI.finPr_X_left` | 有 | — | — |
| `KeynesI.finPr_X_right` | 有 | — | — |
| `KeynesI.finPr_taut` | 有 | — | — |
| `KeynesI.finSys_partII` | 有 | — | — |
| `KeynesI.F22_18_needs_premisses` | 有 | — | — |
| `KeynesI.indep_ax_22_liv` | 有 | — | — |
| `KeynesI.indep_ax_22_9` | 有 | — | — |
| `KeynesI.indep_ax_22_10` | 有 | — | — |
| `KeynesI.indep_ax_22_11` | 有 | — | — |
| `KeynesI.indep_ax_22_17` | 有 | — | — |
| `KeynesI.indep_ax_22_19` | 有 | — | — |
| `KeynesI.E_III_4_corrected_fails` ‡ | 有 | — | — |
| `KeynesI.E_III_4_printed_holds` ‡ | 有 | — | — |
| `KeynesI.Notes_ii.Def_iii` ‡ | 有 | — | — |
| `KeynesI.Notes_ii.DepForProb` ‡ | 有 | — | — |
| `KeynesI.Notes_ii.LawOfCausation` ‡ | 有 | — | — |
| `KeynesI.Notes_ii.NecCause` ‡ | 有 | — | — |
| `KeynesI.Notes_ii.NecCauseUnder` ‡ | 有 | — | — |
| `KeynesI.Notes_ii.PossNecCause` ‡ | 有 | — | — |
| `KeynesI.Notes_ii.PossNecCauseUnder` ‡ | 有 | — | — |
| `KeynesI.Notes_ii.PossSuffCause` ‡ | 有 | — | — |
| `KeynesI.Notes_ii.PossSuffCauseUnder_src` ‡ | 有 | — | — |
| `KeynesI.Notes_ii.SuffCause` ‡ | 有 | — | — |
| `KeynesI.Notes_ii.SuffCauseUnder` ‡ | 有 | — | — |
| `KeynesI.Y_le_pow` ‡ | 有 | ax_iii_taut | — |
| `KeynesI.Y_pow` ‡ | 有 | ax_iii_taut | — |
| `KeynesI.Y_succ` ‡ | 有 | — | — |
| `KeynesI.Y_zero` ‡ | 有 | ax_iii_taut | — |
| `KeynesI.certain_add_premiss` ‡ | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.certain_iand` ‡ | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.conjFin_component_certain` ‡ | 有 | ax_iii_taut, def_VIII_i | — |
| `KeynesI.conjInst_certain` ‡ | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.def_ix` ‡ | 有 | — | — |
| `KeynesI.def_viii_src` ‡ | 有 | — | — |
| `KeynesI.dep_for_prob` ‡ | 有 | — | — |
| `KeynesI.envOf_val` ‡ | 有 | — | — |
| `KeynesI.evalB_conjVars` ‡ | 有 | — | — |
| `KeynesI.finPr_empty` ‡ | 有 | — | — |
| `KeynesI.finPr_empty_concl` ‡ | 有 | — | — |
| `KeynesI.finPr_eq_one_iff` ‡ | 有 | — | — |
| `KeynesI.finPr_eq_one_iff'` ‡ | 有 | — | — |
| `KeynesI.finPr_eq_one_mono` ‡ | 有 | — | — |
| `KeynesI.finPr_one_zero` ‡ | 有 | — | — |
| `KeynesI.finPr_singleton_self` ‡ | 有 | — | — |
| `KeynesI.finPr_zero_one` ‡ | 有 | — | — |
| `KeynesI.finPr_zero_univ_card` ‡ | 有 | — | — |
| `KeynesI.gen_le_instance` ‡ | 有 | — | — |
| `KeynesI.inductive_method` ‡ | 有 | — | — |
| `KeynesI.interp_conjVars` ‡ | 有 | — | — |
| `KeynesI.itrue_certain` ‡ | 有 | ax_iii_taut | — |
| `KeynesI.lower_bound_tendsto` ‡ | 有 | — | — |
| `KeynesI.mem_finInterp` ‡ | 有 | — | — |
| `KeynesI.p_0` ‡ | 有 | — | — |
| `KeynesI.p_zero` ‡ | 有 | ax_iii_taut, def_VIII_i | — |
| `KeynesI.pn_den_pos` ‡ | 有 | — | — |
| `KeynesI.pn_eq` ‡ | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.pn_formula` ‡ | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.pr_decompose` ‡ | 有 | def_IX_i | — |
| `KeynesI.pr_iand_certain` ‡ | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.pr_iand_comm` ‡ | 有 | ax_iii_taut, def_VIII_i | — |
| `KeynesI.pr_iand_itrue` ‡ | 有 | ax_iii_taut, def_VIII_i | — |
| `KeynesI.pr_iand_le_left` ‡ | 有 | — | — |
| `KeynesI.pr_iand_le_right` ‡ | 有 | — | — |
| `KeynesI.pr_premiss_itrue` ‡ | 有 | ax_iii_taut, def_VIII_i | — |
| `KeynesI.subst_taut` ‡ | 有 | ax_iii_taut, def_VIII_i | — |
| `KeynesI.taut_conj_component` ‡ | 有 | — | — |
| `KeynesI.th_12_i` ‡ | 有 | def_VIII_i | — |
| `KeynesI.th_13_1_i` ‡ | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_22_11_limit` ‡ | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.th_22_12_instances` ‡ | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI.y_zero` ‡ | 有 | ax_iii_taut, def_VIII_i | — |

### `phases/keynes_part_ii_phase6c_inconsistency.lean` — 矛盾する組: {`ax_iii_taut`, `def_IX_i`, `def_VIII_i`} (T1)

定理 6 本 (末尾の #print axioms 2 行と、末尾に無く写しで問い合わせた 4 本 (表の ‡)) のうち、無 2・無? 0・有 4。

| 定理 | 内容 | 依存する核 | 依存する追加公理 |
|---|---|---|---|
| `KeynesI_old.pr_self_evidence_old` | 有 | ax_iii_taut, def_VIII_i | — |
| `KeynesI_old.th_6c_old_inconsistent` | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |
| `KeynesI_old.itrue_certain` ‡ | 有 | ax_iii_taut | — |
| `KeynesI_old.subst_taut` ‡ | 有 | ax_iii_taut, def_VIII_i | — |
| `KeynesI_old.th_12_i` ‡ | 有 | def_VIII_i | — |
| `KeynesI_old.th_13_1_i` ‡ | 無 | ax_iii_taut, def_IX_i, def_VIII_i | — |

### `phases/keynes_part_ii_phase4.lean` — 矛盾する組: {`Naive.ax_mae_prop`} (T4)

定理 13 本 (末尾の #print axioms 13 行と、末尾に無く写しで問い合わせた 0 本 (表の ‡)) のうち、無 1・無? 0・有 12。

| 定理 | 内容 | 依存する核 | 依存する追加公理 |
|---|---|---|---|
| `Keynes.th_15_degeneracy` | 有 | — | — |
| `Keynes.Naive.collapse` | 無 | ax_mae_prop | — |
| `Keynes.th_ax_xviii_absorbed` | 有 | — | — |
| `Keynes.th_ax_xix_absorbed` | 有 | — | — |
| `Keynes.Intensional.th_15_50` | 有 | — | ax_mae |
| `Keynes.th_15_51` | 有 | — | — |
| `Keynes.th_15_52` | 有 | — | — |
| `Keynes.th_15_53` | 有 | — | — |
| `Keynes.th_15_54` | 有 | — | — |
| `Keynes.th_15_55` | 有 | — | — |
| `Keynes.th_13_1` | 有 | — | — |
| `Keynes.th_24` | 有 | — | — |
| `Keynes.pr_false` | 有 | — | — |

## 3 台帳の行の支え (部・判定ごと)

式の行で判定が ✓ ≈ ✎ 外 (外部公理依存) のものについて、Lean 欄が指す宣言 (check_ledger_refs.py と同じ抽出; 略号 `P2` は phase2、`全 phase` は全ファイル) を引き、(i) 内容を持つ型 A・A+・B′・C・C′・C+・E・E+ の宣言 (型 B のファイルで組の一部にしか依存しないものを含む) が一つでもある行、(ii) 内容を持つ宣言が型 D だけの行、(iii) 引いた宣言がすべて内容を持たない (無・無?) 行、に分けた。「名前なし」は Lean 欄から宣言を一つも引けない行。「(i) のうち型 B・B′ のファイルだけ」は (i) の内訳、「未検査の追加公理」は内容を持つ宣言のすべてが未検査の追加公理 (表 1 の根拠が「未検査」のもの) に依存する行で、(i)(ii) の内訳。「(ii) ファイルの型で」は比べの列で、宣言の型を依存 (#print axioms) でなくその宣言のあるファイルの型 (表 1; D・X のファイルは宣言の名前空間の側、D★ は D) で当てはめたときの (ii) の行数 (内容を持つ宣言がすべて型 D のファイルにある行)。上の (ii) の数はこれと別に、定理ごとの依存で当てはめた数のままである。定・未 の行は判定の対象外で、行数だけ示す。

| 部 | 判定 | 行数 | (i) | (ii) 型 D だけ | (ii) ファイルの型で | (iii) 内容なしだけ | 名前なし | (i) のうち型 B・B′ のファイルだけ | 未検査の追加公理 |
|---|---|---|---|---|---|---|---|---|---|
| I | ✓ | 35 | 28 | 7 | 7 | 0 | 0 | 0 | 0 |
| I | ≈ | 16 | 14 | 2 | 2 | 0 | 0 | 0 | 0 |
| I | ✎ | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| I | 外 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| I | **計** | **53** | **44** | **9** | **9** | **0** | **0** | **0** | **0** |
| I | (定・未) | 定 32 ・ 未 17 | | | | | | | |
| II | ✓ | 475 | 383 | 92 | 98 | 0 | 0 | 0 | 1 |
| II | ≈ | 271 | 194 | 77 | 80 | 0 | 0 | 0 | 0 |
| II | ✎ | 28 | 25 | 3 | 6 | 0 | 0 | 0 | 0 |
| II | **計** | **774** | **602** | **172** | **184** | **0** | **0** | **0** | **1** |
| II | (定・未) | 定 42 ・ 未 9 | | | | | | | |
| III | ✓ | 42 | 36 | 0 | 0 | 6 | 0 | 35 | 2 |
| III | ≈ | 12 | 7 | 0 | 0 | 5 | 0 | 4 | 0 |
| III | ✎ | 4 | 4 | 0 | 0 | 0 | 0 | 4 | 0 |
| III | **計** | **58** | **47** | **0** | **0** | **11** | **0** | **43** | **2** |
| III | (定・未) | 定 4 ・ 未 10 | | | | | | | |
| IV | ✓ | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 0 |
| IV | ≈ | 12 | 11 | 1 | 1 | 0 | 0 | 0 | 0 |
| IV | ✎ | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| IV | **計** | **20** | **19** | **1** | **1** | **0** | **0** | **0** | **0** |
| IV | (定・未) | 定 10 ・ 未 5 | | | | | | | |
| V | ✓ | 32 | 32 | 0 | 0 | 0 | 0 | 0 | 0 |
| V | ≈ | 11 | 11 | 0 | 0 | 0 | 0 | 0 | 0 |
| V | ✎ | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0 |
| V | 外 | 14 | 14 | 0 | 0 | 0 | 0 | 0 | 6 |
| V | **計** | **64** | **64** | **0** | **0** | **0** | **0** | **0** | **6** |
| V | (定・未) | 定 76 ・ 未 1 | | | | | | | |

### (iii) に当たる行 (11 行)

| 部 | 台帳の行 | 判定 | 引いた宣言 (内容) |
|---|---|---|---|
| III | ch20-011 | ≈ | `9a/th_20_6_cor` (無) |
| III | ch20-012 | ✓ | `9a/th_20_6_lines134` (無) |
| III | ch20-013 | ≈ | `9a/th_20_7_src` (無) |
| III | ch20-018 | ✓ | `9a/th_20_9_src` (無) |
| III | ch20-019 | ✓ | `9a/th_20_9_src` (無) |
| III | ch20-023 | ≈ | `9a/th_20_11_first` (無)、`9a/th_20_7_src` (無) |
| III | ch20-026 | ≈ | `9a/th_20_11_src` (無) |
| III | ch20-028 | ✓ | `9a/th_20_13_src` (無) |
| III | ch20-029 | ✓ | `9a/th_20_13_src` (無) |
| III | ch20-031 | ✓ | `9a/th_20_15_src` (無) |
| III | ch20-032 | ≈ | `9a/th_20_15_src` (無) |

### (ii) に当たる行 (182 行)

- 第 I 部 (9): ch04-052、ch04-053、ch04-055、ch04-056、ch04-058、ch06-003、ch08-006、ch08-025、ch08-027
- 第 II 部 (172): ch10-018、ch10-019、ch10-024、ch10-025、ch10-026、ch10-027、ch10-028、ch10-029、ch10-035、ch10-036、ch10-037、ch10-038、ch10-039、ch10-040、ch10-041、ch12-008、ch12-009、ch12-016、ch12-017、ch12-030、ch12-031、ch12-034、ch12-036、ch12-070、ch12-071、ch13-021、ch13-022、ch13-023、ch13-024、ch13-025、ch13-026、ch13-033、ch13-034、ch13-035、ch13-040、ch13-041、ch13-042、ch13-049、ch13-050、ch13-051、ch13-056、ch13-057、ch13-061、ch13-062、ch13-070、ch13-071、ch13-079、ch13-080、ch13-092、ch13-093、ch13-094、ch13-095、ch13-102、ch13-103、ch13-111、ch13-112、ch13-113、ch13-114、ch13-119、ch13-120、ch13-122、ch13-123、ch13-127、ch13-128、ch13-130、ch13-131、ch13-132、ch13-133、ch13-138、ch13-142、ch13-146、ch13-147、ch13-148、ch13-158、ch13-159、ch13-160、ch13-164、ch13-165、ch13-166、ch14-009、ch14-010、ch14-011、ch14-014、ch14-016、ch14-017、ch14-018、ch14-019、ch14-020、ch14-021、ch14-022、ch14-023、ch14-024、ch14-026、ch14-035、ch14-036、ch14-039、ch14-040、ch14-041、ch14-044、ch14-045、ch14-046、ch14-047、ch14-048、ch14-051、ch14-052、ch14-053、ch14-054、ch14-068、ch14-069、ch14-076、ch14-077、ch14-080、ch14-081、ch14-097、ch14-099、ch14-100、ch14-102、ch14-106、ch14-107、ch14-108、ch14-109、ch14-110、ch14-111、ch14-112、ch14-121、ch14-123、ch14-126、ch14-127、ch14-129、ch14-132、ch14-133、ch14-137、ch14-140、ch14-141、ch14-143、ch14-145、ch14-146、ch14-147、ch14-151、ch14-155、ch14-157、ch14-176、ch14-181、ch14-187、ch14-188、ch15-031、ch15-032、ch15-041、ch15-044、ch15-045、ch15-049、ch16-002、ch17-052、ch17-053、ch17-055、ch17-056、ch17-061、ch17-062、ch17-063、ch17-064、ch17-065、ch17-066、ch17-071、ch17-073、ch17-074、ch17-076、ch17-078、ch17-086、ch17-087、ch17-088、ch17-090、ch17-092
- 第 IV 部 (1): ch25-004

### (i) のうち型 B・B′ のファイルの宣言 (組の一部だけに依存) だけで支えられる行 (43 行)

ch19-008、ch19-014、ch19-021、ch19-022、ch19-024、ch19-025、ch19-026、ch20-002、ch20-003、ch20-004、ch20-007、ch20-008、ch20-009、ch20-010、ch20-014、ch20-020、ch20-021、ch20-022、ch20-033、ch20-034、ch22-019、ch22-020、ch22-021、notes-001、notes-002、notes-003、notes-004、notes-005、notes-006、notes-007、notes-008、notes-009、notes-010、notes-011、notes-012、notes-013、notes-014、notes-015、notes-016、notes-017、notes-018、notes-019、notes-020

### 名前なしの行 (0 行)

なし。

### 略号の扱い

Lean 欄の略号の短い形 (接尾辞の最初の成分; 例 `phase13b` = `phase13b_weight_lines`) は、他の略号と重ならないときだけ一つのファイルに結んだ。短い形で引いた参照は 5 件: ch06-019 (`phase13b`)、ch06-020 (`phase13b`)、ch06-024 (`phase13b`)、ch06-027 (`phase13b`)、ch06-030 (`phase13b`)。tools/check_ledger_refs.py (関門 [4]) はこの形を知らず、その参照を名前として拾わない (MISSING にもならない) ので、これらの行の名前の実在は関門 [4] で確かめられていない (所見)。

短い形でも結べない略号 (0 件): なし。

## 4 手元で試した断片 (T1〜T8)

断片はリポジトリに置いていない。T1・T4 は該当ファイルの写しの末尾に定理を足し、T2・T3・T5〜T7 は `import Mathlib` だけの
単独のファイルで、どれも `lake env lean` で通した (error 0、`sorryAx` なし)。T8 は読みだけで決まるので Lean の断片を作っていない。

- **T1 (型 B は矛盾する)**: 9a・9c・6c_inconsistency の写しの末尾 (名前空間 `KeynesI` / `KeynesI_old`) に `b58_T1_false : False` を足した。
  ⊥ := `inot itrue` (= `interp _ Form.fls`)、k := `iand ⊥ itrue`。`ax_iii_taut` を恒真式 `fls ↔ (fls ∧ var 0)` (env 0 := q)・`fls ↔ fls` と前提 `itrue` に当て、
  `def_VIII_i` の → で `PrI (iand ⊥ q) k = 1` (すべての q) と `PrI ⊥ k = 1` を得る。`def_IX_i ⊥ itrue k` に q := `inot itrue`・`itrue` を入れると 1 + 1 = 1。
  3 本とも #print axioms は `[propext, Classical.choice, IProp, PrI, ax_iii_taut, def_IX_i, def_VIII_i, iand, iiff, inot, ior, itrue, Quot.sound]`
  (`ior` は `interp` の定義から)。Def. X・値域は要らない (ファイル自身の `th_6c_old_inconsistent`・`th_6c_axioms_inconsistent` は Def. X も通る長い経路)。
- **T2 (9b は無矛盾; 9a から `ax_iii_taut` を除いた組も)**: 命題 = Bool、a/h = [a] (前提によらない)、`iand` = 連言、`inot` = 否定、**`iiff` := 連言**、`iall` := 定数 true。
  Def. IX・Def. X 両形・値域・双条件の `def_VIII_i` (但し書きなし)・`ax_iii_all` (Taut の仮定なしでも)・`ax_all_iand` を `cases` と `simp` で確かめた
  (#print axioms は Lean の 3 公理だけ)。`iiff` が公理の記号なので、同値でなく連言と読んでも Def. VIII の両辺が一致する。
- **T3 (6c_skeleton は無矛盾)**: 命題 = Bool、a/h = [a]、`iiff` := 同値、`KTaut t` := t = true。Def. IX・X・値域・`ktaut_*` 6 本・`ktaut_subst`・
  但し書きなしの `ax_iii_pedantic`・公理としての `th_12_i` を確かめた。
- **T4 (phase4 の素朴形は 1 本で矛盾する)**: phase4 の写しの `Keynes.Naive` に `b58_T4_false : False` を足した。`ax_mae_prop 1 (i+2)` (i < 5) で
  Pr α_i h_i = 1/(i+2) を選び、`g i := (decide α_i, decide h_i) : Bool × Bool` が単射 (`propext` で α_i = α_j、h_i = h_j なら値が等しい) なので
  `Fintype.card_le_of_injective` で 5 ≤ 4。#print axioms は `[propext, Classical.choice, Keynes.Pr, Quot.sound, Keynes.Naive.ax_mae_prop]` で、
  `ax_iii_true`・`def_IX` (縮退定理 `th_15_degeneracy` の公理) は要らない。
- **T5 (8dp・13b の公理層は無矛盾)**: 命題 = Bool、a/h = [a]、`itrue` := true、V ≡ 0。Def. IX・X・値域・但し書きなしの `ax_cert_i`・重みの公理 3 本 (13b の `V (arg a h)` の形)。
- **T6 (9a から `def_VIII_i` を除いた組は無矛盾)**: 命題 = Bool、a/h = [a]、`interp` を真理値で計算 (`iiff` := 同値)。`interp env f = evalB env f` を
  `induction f` で示し、但し書きなしの `ax_iii_taut` が成り立つ。
- **T7 (9a から `def_IX_i` を除いた組は無矛盾)**: a/h ≡ 1。Def. X・値域・双条件の Def. VIII・`ax_iii_taut` がすべて 1 = 1 で成り立つ (Def. IX だけが 1 + 1 ≠ 1 で破れる)。
- **T8 (内包の担体に値の存在だけを置く組・統計の前提)**: `Keynes.Intensional` (phase4 の `ax_mae`、7g の `ax_vii`) は `PrI` に他の公理が無いので、
  IProp := ℚ、`PrI a e := a` で満たされる (a := p/n)。15c の `ax_statistical_generalisation` は前提 `KnowsFreq h S φ` を持つので、
  `KnowsFreq` := 偽 で空に成り立つ (この 2 つは読みで決まるので Lean の断片は作っていない)。

T2・T6・T7 により、9a の組 {`ax_iii_taut`, `def_VIII_i`, `def_IX_i`} はどの 1 本を除いても模型がある。したがって 9a で 3 本の一部にしか依存しない定理は、
その依存の組に模型があり、内容を持つ。9c は追加公理 (§3 の `ax_22_*`) を持ち、T2・T6・T7 の模型はそれを満たさない (T2・T6 は前提によらない 2 値なので、
`ax_22_10` (x_r/gh = 1) と `ax_22_11` (x_r/…ḡh = 1 − ε、ε > 0) を同時には満たさない; T7 は ε > 0 を満たさない)。

## 5 迷って強い側 (内容を持たない側) に倒した箇所

1. 型 B のファイルで、但し書きなしの `ax_iii_taut` か `def_VIII_i` の一方と、追加公理 (9c の `ax_22_*`) の両方に依存する定理: 矛盾する組の全部には依存しないが、
   その組に模型が見つかっていない (前提によらない 2 値の模型 T2・T6 は `ax_22_10` と `ax_22_11` を同時に満たせず、前提で値の変わる有限の頻度模型は
   但し書きなしの双条件 Def. VIII を満たさない: a = b = 空で h が空でないとき左辺は 1、右辺は空の前提の約定値)。内容 **無?** として (iii) の側に数えた。
2. 矛盾する組には、ファイル自身の矛盾の定理 (`th_6c_axioms_inconsistent` など、Def. X を通る) の依存ではなく、T1 の最小の組 (3 本) を使った。
   Def. X に依存しない定理も「無」になりうる側である。
3. phase4 の矛盾する組には、縮退定理の公理を含む `collapse` の依存ではなく、T4 の `ax_mae_prop` 1 本を使った。

集計: 1 に当たる定理 (内容 無?) は 0 本。2 で、ファイル自身の矛盾の定理の依存 (Def. X を含む) なら「有」になるが最小の組で「無」とした定理 (Def. X に依存しない) は 0 本。3 で変わる定理は `collapse` だけ (もともと「無」) で、差は 0 本。

## 数える手順 (この文書を作ったスクリプトの全文)

下の本文を `axiom_base_usage.py` として保存し、冒頭の docstring の 1〜3 を打つ。

```python
#!/usr/bin/env python3
"""axiom_base_usage — phases/ と others/ のすべての定理が乗っている公理の組の型と、矛盾する組への依存、
台帳の行の支えを、ソースの axiom 宣言・#print axioms の出力・台帳から数える (B58)。

使い方 (リポジトリの根で。この本文は docs/全数台帳/axiom_base_usage.md の末尾に写してある):
  1. bash tools/check_all.sh            (または phases/ を何群かに分けて回す) → logs/check_<日時>.log
       各群が logs/progress.json を上書きするので、作業前の内容に戻す。
  2. python3 -I -B axiom_base_usage.py dump <作業dir> 1 logs/check_<日時>.log ...   (続けて 1 を 2 に替えてもう 1 回)
       末尾に #print axioms の無い宣言 (台帳の式行が引く定理・def と、矛盾する組をもつファイルの全定理) に
       ついて、ファイルの写しを <作業dir> に置いて末尾に #print axioms を足し、lake env lean にかけた出力を
       check_all の記録と同じ形で <作業dir>/dump1.log・dump2.log に書く (phases/ は変えない; 前景の打ち切りを避けて 2 回に分ける)。
  3. python3 -I -B axiom_base_usage.py render <out.md> logs/check_<日時>.log ... <作業dir>/dump1.log <作業dir>/dump2.log
       同じ宣言が複数の記録に現れたら先に挙げた記録を使う (check_all の記録を先に、dump*.log を後に)。
  作業dir は使い終えたら消す (check_all の段階 [8] は作業ツリー全体を見る)。
判定の規則は render() の docstring と文書の「規則」節を参照。
"""
import glob
import importlib.util
import os
import re
import subprocess
import sys

spec = importlib.util.spec_from_file_location("clr", "tools/check_ledger_refs.py")
clr = importlib.util.module_from_spec(spec)
# tools/__pycache__/ に .pyc (作業ツリーの絶対パス入り) を書かない (-B と同じ)
sys.dont_write_bytecode = True
spec.loader.exec_module(clr)

DEP = re.compile(r"^'(.+?)' depends on axioms: \[(.*?)\]", re.S | re.M)
NODEP = re.compile(r"^'(.+?)' does not depend on any axioms", re.M)
STAGE = re.compile(r"^\[1o?\] (?:ok|RED compile:) ((?:phases|others)/\S+\.lean)")
AXDECL = re.compile(r"^\s*(?:private |protected )?axiom\s+(\S+)(.*)$")
STD = {"propext", "Classical.choice", "Quot.sound"}
PARTS = [("I", range(1, 10)), ("II", range(10, 18)), ("III", range(18, 24)), ("IV", range(24, 27)),
         ("V", range(27, 34))]
MARKS = [("✓", "✓"), ("≈", "≈"), ("✎", "✎"), ("外部公理依存", "外")]
# 記号 (担体・演算・述語の名前) の宣言: 型の終域がこれらの型のもの。それ以外の axiom は文 (命題) の公理
SYMBOL_CODOMAIN = {"Type", "Prop", "ℝ", "ℚ", "IProp", "Deg", "FProp", "Option Deg", "Set ℚ", "RefCls ℕ"}

# ---- 手で決める表 (根拠は文書の各節。表の各項は render が実在を確かめる) -------------------------
# 矛盾する組: ファイル → [(組の短い名前の集合, 根拠)]。宣言の完全名は「そのファイルの名前空間 + 短い名前」で引く
CONTRA = {
    "phases/keynes_part_iii_phase9a.lean": [({"ax_iii_taut", "def_VIII_i", "def_IX_i"}, "T1")],
    "phases/keynes_part_iii_phase9c.lean": [({"ax_iii_taut", "def_VIII_i", "def_IX_i"}, "T1")],
    "phases/keynes_part_ii_phase6c_inconsistency.lean": [({"ax_iii_taut", "def_VIII_i", "def_IX_i"}, "T1")],
    "phases/keynes_part_ii_phase4.lean": [({"Naive.ax_mae_prop"}, "T4")],
}
# 型 B のファイルで、矛盾する組の一部 + 追加公理に依存する定理の内容は、模型 (T2・T6・T7) が追加公理を
# 含まないので決まっていない。迷ったら強い側に倒す: 内容を持たない側に数える (文書の「迷った箇所」)
B_EXTRA_UNDECIDED = True
# 公理の組が無矛盾である根拠 (型 → ファイルごとの根拠の表は TYPE_EVIDENCE)
TYPE_EVIDENCE = {
    "phases/keynes_part_i_phase12a_order.lean": "12a/diagram_full (9 点の模型)",
    "phases/keynes_part_i_phase13a_irrelevance.lean": "13a/wSys (重み付き有限模型)",
    "phases/keynes_part_i_phase13b_weight_lines.lean": "T5 (8dp/th_8dp_axiom_layer_model と同じ 2 値の模型)",
    "phases/keynes_part_i_phase15a_ch05_ch08.lean": "読み: 6c の公理の部分集合 (6c_model/finSys) + KPr := FreqProb … (ax_truth_frequency の右辺) + Deg := Unit",
    "phases/keynes_part_i_phase17_closing.lean": "読み: 記号だけ (文の公理なし)",
    "phases/keynes_part_i_phase8dp.lean": "8dp/th_8dp_axiom_layer_model (2 値の模型)",
    "phases/keynes_part_ii_phase10a.lean": "6c_model/finSys・12b/wSys (同文)",
    "phases/keynes_part_ii_phase10b.lean": "6c_model/finSys・12b/wSys (同文)",
    "phases/keynes_part_ii_phase10c.lean": "6c_model/finSys・12b/wSys (同文)",
    "phases/keynes_part_ii_phase10d.lean": "6c_model/finSys・12b/wSys (同文)",
    "phases/keynes_part_ii_phase10e.lean": "未検査: ax_vii_i (すべての q < r で q/r を値にとる関係) を足した組の模型はまだ作っていない（未検査） (ファイル冒頭の注も同じ)",
    "phases/keynes_part_ii_phase10f.lean": "6c_model/finSys (部分集合)",
    "phases/keynes_part_ii_phase10g.lean": "6c_model/finSys・12b/wSys (同文)",
    "phases/keynes_part_ii_phase10h.lean": "6c_model/finSys・12b/wSys (同文)",
    "phases/keynes_part_ii_phase16a_boole_challenge.lean": "6c_model/finSys・12b/wSys (同文)",
    "phases/keynes_part_ii_phase6c.lean": "6c_model/finSys・12b/wSys",
    "phases/keynes_part_ii_phase6c_skeleton.lean": "T3 (2 値の模型)",
    "phases/keynes_part_ii_phase9x.lean": "6c_model/finSys (部分集合)",
    "phases/keynes_part_iii_phase18_notation.lean": "読み: 記号だけ (文の公理なし)",
    "phases/keynes_part_iii_phase9b.lean": "T2 (2 値の模型、iiff := 連言)",
    "phases/keynes_part_iii_phase9a.lean": "矛盾 (T1)",
    "phases/keynes_part_iii_phase9c.lean": "矛盾 (T1)",
    "phases/keynes_part_ii_phase6c_inconsistency.lean": "矛盾 (T1; ファイル自身の th_6c_old_inconsistent も)",
    "phases/keynes_part_v_phase14a_bernoulli_premises.lean": "未検査: data の公理 4 本 (ax_data_cons29 ほか) を足した組の模型はまだ作っていない（未検査） (14a/wSys は公理 13 本だけの模型)",
    "phases/keynes_part_v_phase14b_bernoulli_analytic.lean": "未検査: 解析の命題 2 本 (局所・積分形の de Moivre–Laplace) を公理に置く",
    "phases/keynes_part_v_phase15b_laplace.lean": "未検査: 解析の命題 1 本 (積分形の de Moivre–Laplace) を公理に置く",
    "phases/keynes_part_v_phase15c_lexis_constructive.lean": "T8 (KnowsFreq := 偽 で ax_statistical_generalisation は空に成り立つ)",
    "phases/keynes_part_v_phase16b_poisson_succession.lean": "未検査: data の公理と解析の命題 (ax_poisson_approx) を足した組の模型はまだ作っていない（未検査）",
    "phases/keynes_part_v_phase16c_tchebycheff.lean": "未検査: data の公理と解析の命題 (ax_normal_approx) を足した組の模型はまだ作っていない（未検査）",
    "others/boole/compare_keynes_56.lean": "compare_keynes_56/boole_model (Boole の前提と Keynes の公理 13 本の模型)",
    "others/gt12/interval_decision.lean": "自分の公理なし (import した phase16a・compare_keynes_56 の公理に乗る)",
    # 型 D (命題の担体) の公理はすべて 7i_model/ext_all_consistent が一つの模型で満たす (a/h = [a])
}
D_EVIDENCE = "7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合)"
INTENSIONAL_SUB_EVIDENCE = "T8 (IProp := ℚ、PrI a e := a; この名前空間に他の公理なし)"
# 無矛盾性を Lean で確かめていない追加公理 (短い名前)。これだけに乗る行を別に数える
UNVERIFIED_EXTRA = {
    "phases/keynes_part_ii_phase10e.lean": {"ax_vii_i"},
    "phases/keynes_part_v_phase14a_bernoulli_premises.lean": {"ax_data_cons29", "ax_bernoulli_independence",
                                                               "ax_equal_chance", "ax_independence_ii"},
    "phases/keynes_part_v_phase14b_bernoulli_analytic.lean": {"ax_stirling_approx", "ax_normal_approx"},
    "phases/keynes_part_v_phase15b_laplace.lean": {"ax_normal_approx"},
    "phases/keynes_part_v_phase16b_poisson_succession.lean": {"ax_data_consP", "ax_poisson_independence",
                                                               "ax_poisson_approx", "ax_data_consS", "ax_succession_rule"},
    "phases/keynes_part_v_phase16c_tchebycheff.lean": {"ax_data_consG", "ax_gen_succ", "ax_normal_approx"},
    "phases/keynes_part_iii_phase9c.lean": {"ax_22_limited_independent_variety", "ax_22_10_instances_certain",
                                            "ax_22_11_eps_finite", "ax_22_17_CH_finite", "ax_22_19_HH'_finite"},
}

# 手元で試した断片 (リポジトリに置いていない)。文書に手順として写す
TRIALS_MD = r"""
## 4 手元で試した断片 (T1〜T8)

断片はリポジトリに置いていない。T1・T4 は該当ファイルの写しの末尾に定理を足し、T2・T3・T5〜T7 は `import Mathlib` だけの
単独のファイルで、どれも `lake env lean` で通した (error 0、`sorryAx` なし)。T8 は読みだけで決まるので Lean の断片を作っていない。

- **T1 (型 B は矛盾する)**: 9a・9c・6c_inconsistency の写しの末尾 (名前空間 `KeynesI` / `KeynesI_old`) に `b58_T1_false : False` を足した。
  ⊥ := `inot itrue` (= `interp _ Form.fls`)、k := `iand ⊥ itrue`。`ax_iii_taut` を恒真式 `fls ↔ (fls ∧ var 0)` (env 0 := q)・`fls ↔ fls` と前提 `itrue` に当て、
  `def_VIII_i` の → で `PrI (iand ⊥ q) k = 1` (すべての q) と `PrI ⊥ k = 1` を得る。`def_IX_i ⊥ itrue k` に q := `inot itrue`・`itrue` を入れると 1 + 1 = 1。
  3 本とも #print axioms は `[propext, Classical.choice, IProp, PrI, ax_iii_taut, def_IX_i, def_VIII_i, iand, iiff, inot, ior, itrue, Quot.sound]`
  (`ior` は `interp` の定義から)。Def. X・値域は要らない (ファイル自身の `th_6c_old_inconsistent`・`th_6c_axioms_inconsistent` は Def. X も通る長い経路)。
- **T2 (9b は無矛盾; 9a から `ax_iii_taut` を除いた組も)**: 命題 = Bool、a/h = [a] (前提によらない)、`iand` = 連言、`inot` = 否定、**`iiff` := 連言**、`iall` := 定数 true。
  Def. IX・Def. X 両形・値域・双条件の `def_VIII_i` (但し書きなし)・`ax_iii_all` (Taut の仮定なしでも)・`ax_all_iand` を `cases` と `simp` で確かめた
  (#print axioms は Lean の 3 公理だけ)。`iiff` が公理の記号なので、同値でなく連言と読んでも Def. VIII の両辺が一致する。
- **T3 (6c_skeleton は無矛盾)**: 命題 = Bool、a/h = [a]、`iiff` := 同値、`KTaut t` := t = true。Def. IX・X・値域・`ktaut_*` 6 本・`ktaut_subst`・
  但し書きなしの `ax_iii_pedantic`・公理としての `th_12_i` を確かめた。
- **T4 (phase4 の素朴形は 1 本で矛盾する)**: phase4 の写しの `Keynes.Naive` に `b58_T4_false : False` を足した。`ax_mae_prop 1 (i+2)` (i < 5) で
  Pr α_i h_i = 1/(i+2) を選び、`g i := (decide α_i, decide h_i) : Bool × Bool` が単射 (`propext` で α_i = α_j、h_i = h_j なら値が等しい) なので
  `Fintype.card_le_of_injective` で 5 ≤ 4。#print axioms は `[propext, Classical.choice, Keynes.Pr, Quot.sound, Keynes.Naive.ax_mae_prop]` で、
  `ax_iii_true`・`def_IX` (縮退定理 `th_15_degeneracy` の公理) は要らない。
- **T5 (8dp・13b の公理層は無矛盾)**: 命題 = Bool、a/h = [a]、`itrue` := true、V ≡ 0。Def. IX・X・値域・但し書きなしの `ax_cert_i`・重みの公理 3 本 (13b の `V (arg a h)` の形)。
- **T6 (9a から `def_VIII_i` を除いた組は無矛盾)**: 命題 = Bool、a/h = [a]、`interp` を真理値で計算 (`iiff` := 同値)。`interp env f = evalB env f` を
  `induction f` で示し、但し書きなしの `ax_iii_taut` が成り立つ。
- **T7 (9a から `def_IX_i` を除いた組は無矛盾)**: a/h ≡ 1。Def. X・値域・双条件の Def. VIII・`ax_iii_taut` がすべて 1 = 1 で成り立つ (Def. IX だけが 1 + 1 ≠ 1 で破れる)。
- **T8 (内包の担体に値の存在だけを置く組・統計の前提)**: `Keynes.Intensional` (phase4 の `ax_mae`、7g の `ax_vii`) は `PrI` に他の公理が無いので、
  IProp := ℚ、`PrI a e := a` で満たされる (a := p/n)。15c の `ax_statistical_generalisation` は前提 `KnowsFreq h S φ` を持つので、
  `KnowsFreq` := 偽 で空に成り立つ (この 2 つは読みで決まるので Lean の断片は作っていない)。

T2・T6・T7 により、9a の組 {`ax_iii_taut`, `def_VIII_i`, `def_IX_i`} はどの 1 本を除いても模型がある。したがって 9a で 3 本の一部にしか依存しない定理は、
その依存の組に模型があり、内容を持つ。9c は追加公理 (§3 の `ax_22_*`) を持ち、T2・T6・T7 の模型はそれを満たさない (T2・T6 は前提によらない 2 値なので、
`ax_22_10` (x_r/gh = 1) と `ax_22_11` (x_r/…ḡh = 1 − ε、ε > 0) を同時には満たさない; T7 は ε > 0 を満たさない)。

## 5 迷って強い側 (内容を持たない側) に倒した箇所

1. 型 B のファイルで、但し書きなしの `ax_iii_taut` か `def_VIII_i` の一方と、追加公理 (9c の `ax_22_*`) の両方に依存する定理: 矛盾する組の全部には依存しないが、
   その組に模型が見つかっていない (前提によらない 2 値の模型 T2・T6 は `ax_22_10` と `ax_22_11` を同時に満たせず、前提で値の変わる有限の頻度模型は
   但し書きなしの双条件 Def. VIII を満たさない: a = b = 空で h が空でないとき左辺は 1、右辺は空の前提の約定値)。内容 **無?** として (iii) の側に数えた。
2. 矛盾する組には、ファイル自身の矛盾の定理 (`th_6c_axioms_inconsistent` など、Def. X を通る) の依存ではなく、T1 の最小の組 (3 本) を使った。
   Def. X に依存しない定理も「無」になりうる側である。
3. phase4 の矛盾する組には、縮退定理の公理を含む `collapse` の依存ではなく、T4 の `ax_mae_prop` 1 本を使った。
"""
REF6C = "phases/keynes_part_ii_phase6c.lean"


def short(full):
    return full.rsplit(".", 1)[-1]


def lean_files():
    return sorted(glob.glob("phases/*.lean")) + sorted(glob.glob("others/**/*.lean", recursive=True))


def scan_axioms(path):
    """[(完全名, 型の文字列)]。名前空間は namespace/end を追う。"""
    lines = open(path, encoding="utf-8").read().split("\n")
    ns, out, incom = [], [], False
    for i, line in enumerate(lines):
        # 注釈 /- … -/ の中は読まない (注釈の行頭の「axiom 宣言…」を宣言と取り違えない)
        if incom:
            incom = "-/" not in line
            continue
        if line.lstrip().startswith("/-") and "-/" not in line:
            incom = True
            continue
        m = clr.NS_OPEN.match(line)
        if m:
            ns.append(m.group(1))
            continue
        m = re.match(r"^\s*end\s+(\S+)\s*$", line)
        if m and ns and ns[-1] == m.group(1):
            ns.pop()
            continue
        m = AXDECL.match(line)
        if m and not line.lstrip().startswith(("--", "/-")) and re.match(r"^\s*(?:private |protected )?axiom\s", line):
            body, j = [m.group(2)], i + 1
            while (j < len(lines) and lines[j].startswith((" ", "\t")) and lines[j].strip()
                   and not re.match(r"^\s*(axiom|theorem|lemma|def|/--|--)", lines[j])):
                body.append(lines[j])
                j += 1
            out.append((".".join(ns + [m.group(1)]), " ".join(" ".join(body).split())))
    return out


def is_symbol(ty):
    """型の終域が型 (担体・演算・述語の名前) なら記号、命題なら文の公理。"""
    if any(c in ty for c in "=≤<≠↔∃∀"):
        return False
    t = ty.split(":", 1)[-1] if ty.lstrip().startswith(":") else ty.rsplit(":", 1)[-1]
    return t.split("→")[-1].strip() in SYMBOL_CODOMAIN


def decls(path):
    """完全名 → 種類 (theorem・lemma・def・axiom・…)。check_ledger_refs.py と同じ namespace/section の追い方。"""
    out, stack = {}, []
    for line in open(path, encoding="utf-8"):
        ns = [n for is_ns, n in stack if is_ns for n in n.split(".")]
        m = clr.NS_OPEN.match(line)
        if m:
            stack.append((True, m.group(1)))
            continue
        m = clr.SECTION.match(line)
        if m:
            stack.append((False, m.group(1) or ""))
            continue
        if clr.END.match(line):
            if stack:
                stack.pop()
            continue
        m = clr.DECL.match(line)
        if m:
            kind = re.search(r"\b(" + clr.KINDS + r")\b", line).group(1)
            out[".".join(ns + m.group(1).split("."))] = kind
    return out


def read_logs(paths):
    """ファイル → {宣言の完全名: [公理の完全名]}。先に挙げた記録を優先する。"""
    per = {}
    for p in paths:
        buf = []
        for line in open(p, encoding="utf-8", errors="replace"):
            m = STAGE.match(line)
            if m:
                text = "".join(buf)
                d = per.setdefault(m.group(1), {})
                for n, axs in DEP.findall(text):
                    d.setdefault(n, [a.strip() for a in axs.split(",") if a.strip()])
                for n in NODEP.findall(text):
                    d.setdefault(n, [])
                    NODEP_NAMES.add((m.group(1), n))
                buf = []
            elif re.match(r"^\[\w+\] ", line) or line.startswith("=== "):
                continue
            else:
                buf.append(line)
    return per


def abbrev_map(files):
    ab = {}
    for f in files:
        stem = os.path.basename(f)[:-5]
        suf = "pilot" if stem.endswith("_pilot") else stem.split("phase", 1)[-1]
        ab.setdefault(suf, []).append(f)
        ab.setdefault("phase" + suf, []).append(f)
    ab["P2"] = ["phases/keynes_part_ii_phase2.lean"]
    ab["全 phase"] = list(files)
    # 短い形 (`phase13b` = phase13b_weight_lines): 接尾辞の最初の成分が他の略号と重ならないときだけ足す。
    # check_ledger_refs.py はこの形を知らず、その参照を黙って飛ばす (文書の所見)
    short_ab = {}
    for f in files:
        stem = os.path.basename(f)[:-5]
        suf = stem.split("phase", 1)[-1]
        head = suf.split("_")[0]
        if head != suf and head not in ab:
            short_ab.setdefault(head, []).append(f)
    for head, fs in short_ab.items():
        if len(fs) == 1:
            ab[head] = fs
            ab["phase" + head] = fs
            SHORT_AB.add("phase" + head)
            SHORT_AB.add(head)
    return ab


SHORT_AB = set()
SHORT_USED = []
UNKNOWN_AB = []
NOX = []
UNDECIDED = []
NODEP_NAMES = set()


def refs_in(text, ab):
    """check_ledger_refs.names_in と同じ規則で、(ファイルの列, 名前) を返す (2 本目以降は直前の略号を継ぐ)。"""
    found = []
    for m in clr.REF.finditer(text):
        toks = m.group(1).split(",")
        if not all(t in ab for t in toks):
            continue
        fs = [f for t in toks for f in ab[t]]
        found.append((fs, m.group(2)))
        found.extend((fs, n) for n in m.group(3).split("・") if n)
        pos = m.end()
        while True:
            t = clr.TAIL.match(text, pos)
            if not t or t.end() == pos or "/" in t.group(0):
                break
            pos = t.end()
            if t.group("bare"):
                found.append((fs, t.group("bare")))
    return found


def ledger_rows():
    """(部, 章ファイル, 行ID, 判定 (✓ ≈ ✎ 外 定 未), Lean 欄) — 式行だけ。"""
    rows = []
    for path in sorted(glob.glob("docs/全数台帳/ch*.md")) + ["docs/全数台帳/notes_III.md"]:
        base = os.path.basename(path)
        ch = 18 if base.startswith("notes_III") else int(base[2:4])
        part = next(p for p, r in PARTS if ch in r)
        hdr = None
        for line in open(path, encoding="utf-8"):
            if not line.startswith("|"):
                if not line.strip():
                    hdr = None
                continue
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            if cells[0] == "行ID":
                hdr = cells
                continue
            if not hdr or len(cells) != len(hdr):
                continue
            d = dict(zip(hdr, cells))
            col = next((h for h in hdr if h == "Lean" or h.startswith("既存の Lean")), None)
            if col is None or d.get("式/記法") != "式":
                continue
            cell = d[col]
            mark = next((s for k, s in MARKS + [("定", "定"), ("未", "未")] if cell.startswith(k)), "?")
            rows.append((part, base, d["行ID"], mark, cell))
    return rows


def cited(rows, files, D):
    """行ID → [(ファイル, 完全名, 種類)] (✓ ≈ ✎ 外 の行だけ)。"""
    ab = abbrev_map([f for f in files if f.startswith("phases/")])
    out = {}
    for part, base, rid, mark, cell in rows:
        if mark not in {s for _, s in MARKS}:
            continue
        hits = []
        for m in clr.REF.finditer(clr.strip_parens(cell)):
            toks = m.group(1).split(",")
            if any(t in SHORT_AB for t in toks):
                SHORT_USED.append((rid, m.group(1)))
            if not all(t in ab for t in toks) and any(re.match(r"^(phase)?\d|^pilot", t) for t in toks):
                UNKNOWN_AB.append((rid, m.group(1)))
        for fs, n in refs_in(clr.strip_parens(cell), ab):
            for f in fs:
                for full, k in D[f].items():
                    if full == n or full.endswith("." + n):
                        if (f, full, k) not in hits:
                            hits.append((f, full, k))
        out[rid] = hits
    return out


def do_dump(workdir, half, logs):
    files = lean_files()
    D = {f: decls(f) for f in files}
    per = read_logs(logs)
    need = {}
    for hits in cited(ledger_rows(), files, D).values():
        for f, full, k in hits:
            if k != "axiom" and full not in per.get(f, {}):
                need.setdefault(f, set()).add(full)
    for f in CONTRA:
        for full, k in D[f].items():
            if k in ("theorem", "lemma") and full not in per.get(f, {}):
                need.setdefault(f, set()).add(full)
    os.makedirs(workdir, exist_ok=True)
    todo = sorted(need)
    # 前景の打ち切り (10 分) を避けるため、2 回に分けて打てる (dump1 / dump2 は前半・後半)
    if half in ("1", "2"):
        k = (len(todo) + 1) // 2
        todo = todo[:k] if half == "1" else todo[k:]
    with open(os.path.join(workdir, f"dump{half}.log"), "w", encoding="utf-8") as log:
        for f in todo:
            dst = os.path.join(workdir, os.path.basename(f))
            body = open(f, encoding="utf-8").read().rstrip("\n")
            with open(dst, "w", encoding="utf-8") as o:
                o.write(body + "\n\n-- B58: 末尾に #print axioms の無い宣言\n")
                o.writelines(f"#print axioms {n}\n" for n in sorted(need[f]))
            r = subprocess.run(["lake", "env", "lean", dst], capture_output=True, text=True)
            out = r.stdout + r.stderr
            bad = r.returncode != 0 or "error" in out
            log.write(out + "\n" + f"[1] {'RED compile:' if bad else 'ok'} {f} (dump {len(need[f])})\n")
            print(f"dump {f}: {len(need[f])} {'RED' if bad else 'ok'}", flush=True)


# ---- 型の当てはめ --------------------------------------------------------------------------------
def file_frames(files):
    """ファイルごとに、公理の完全名 → 枠 ('D' 命題の担体 / 'I' 内包・その他)、型、追加公理を返す。"""
    ref = {short(n): t for n, t in scan_axioms(REF6C)}
    info = {}
    for f in files:
        axs = scan_axioms(f)
        prop_ns = {n.rsplit(".", 1)[0] for n, t in axs if t.replace(" ", "") == ":Prop→Prop→ℝ"}
        iprop_ns = {n.rsplit(".", 1)[0] for n, t in axs if short(n) == "IProp"}
        frame = {}
        for n, t in axs:
            ns = n.rsplit(".", 1)[0]
            best = max([p for p in prop_ns | iprop_ns if ns == p or ns.startswith(p + ".")], key=len, default=None)
            frame[n] = "D" if best in prop_ns else "I"
        stmts_i = [(n, t) for n, t in axs if frame[n] == "I" and not is_symbol(t)]
        sub_i = {n.rsplit(".", 1)[0] for n, _ in axs if frame[n] == "I"}
        main_ns = {n.rsplit(".", 1)[0] for n, t in axs if frame[n] == "I" and short(n) == "IProp"}
        has_d = any(v == "D" for v in frame.values())
        s = {short(n): t for n, t in stmts_i}
        cons = lambda k: k in s and "Cons" in s[k]
        extras = sorted(n for n, t in stmts_i if ref.get(short(n)) != t)
        imports = re.findall(r"^import\s+(?:phases|others)\.", open(f, encoding="utf-8").read(), re.M)
        if imports:
            # others/ の比較ファイル: import した phase16a (型 A) の公理に、自分の追加公理を足す
            ty = "A+" if stmts_i or any("compare" in x for x in re.findall(r"^import\s+(\S+)", open(f, encoding="utf-8").read(), re.M)) else "A"
            extras = [n for n, _ in stmts_i]
        elif not axs:
            ty = "E"
        elif "ax_iii_taut" in s and "def_VIII_i" in s and not cons("ax_iii_taut") and not cons("def_VIII_i"):
            ty = "B"
        elif "def_VIII_i" in s and not cons("def_VIII_i"):
            ty = "B′"
        elif cons("ax_iii_taut") or cons("def_VIII_i"):
            ty = "A+" if extras else "A"
        elif not [1 for n, _ in axs if frame[n] == "I"]:
            ty = "D"
        elif not extras:
            ty = "C"
        elif any(short(n) in ("ax_cert_i", "ax_iii_pedantic") for n in extras):
            ty = "C′"
        elif not [1 for n, _ in axs if frame[n] == "I" and short(n) == "PrI"] or \
                all(short(n).startswith(("ax_stirling", "ax_normal")) for n in extras):
            ty = "E+" if not has_d else "D"
        else:
            ty = "C+"
        if has_d and ty not in ("D",):
            ty = "D・" + ty
        if f in CONTRA and has_d:
            ty = ty.replace("D", "D★", 1)
        info[f] = {"axs": axs, "frame": frame, "type": ty, "extras": extras, "stmts": len(stmts_i)
                   + sum(1 for n, t in axs if frame[n] == "D" and not is_symbol(t)),
                   "prop_ns": prop_ns, "iprop_ns": iprop_ns}
    return info


def file_type(f, full, info):
    """宣言の型を、依存でなくファイルの型で当てはめる (§3 の比べの列)。D・X のファイルは宣言の名前空間が
    命題の担体の名前空間なら D、内包の担体の名前空間なら X (長い方で照合)。D★ は D。"""
    ty = info[f]["type"]
    if "・" not in ty:
        return "D" if ty.startswith("D") else ty
    ns = full.rsplit(".", 1)[0]
    pn, ipn = info[f]["prop_ns"], info[f]["iprop_ns"]
    best = max([p for p in pn | ipn if ns == p or ns.startswith(p + ".")], key=len, default=None)
    return ty.split("・")[-1] if best in ipn else "D"


def classify(f, full, kind, deps, info, D):
    """(内容, 型)。内容: '有' / '無' (矛盾する組の全部に依存) / '無?' (迷って強い側)。型: D・E・ファイルの型。"""
    if kind == "axiom":
        deps = [full]
    fr = info[f]["frame"]
    own = {a for a in deps if a not in STD and a in fr}
    content = "有"
    for names, _ in CONTRA.get(f, []):
        # 組の名前は「名前空間を除いた末尾」で照合する (Naive.ax_mae_prop は末尾 2 成分)
        if all(any(a == n or a.endswith("." + n) for a in own) for n in names):
            content = "無"
    if content == "有" and f in CONTRA and B_EXTRA_UNDECIDED and info[f]["type"].endswith("B"):
        base = {"ax_iii_taut", "def_VIII_i", "def_IX_i", "def_X_left_i", "def_X_right_i",
                "ax_range_lo_i", "ax_range_hi_i"}
        used_extra = [a for a in own if not is_symbol(dict(info[f]["axs"])[a]) and short(a) not in base]
        # 但し書きなしの 2 本 (どちらも前提の整合性を問わずに確率 1 を与える) と追加公理の組
        used_core = [a for a in own if short(a) in ("ax_iii_taut", "def_VIII_i")]
        if used_extra and used_core:
            content = "無?"
    if any(fr.get(a) == "D" for a in own):
        ty = "D"
    elif not own:
        ty = "E"
    else:
        ty = info[f]["type"].split("・")[-1]
    return content, ty


def render(out, logs):
    """規則: (1) 宣言の依存 = #print axioms の公理の列 (axiom を直に引くときはその公理 1 本)。
    (2) 内容: そのファイルの矛盾する組 (CONTRA) の全部が依存に入っていれば「無」。型 B のファイルで、
        矛盾する組の一部 (ax_iii_taut・def_VIII_i・def_IX_i のどれか) と表 base の外の文の公理 (追加公理) の
        両方に依存するものは、模型 (T2・T6・T7) が追加公理を含まないので決まらない — 強い側に倒して「無?」。
    (3) 型: 依存に命題の担体 (Pr : Prop → Prop → ℝ と同じ名前空間) の公理があれば D、Lean の 3 公理のほかに
        依存が無ければ E、それ以外はファイルの (内包の枠の) 型。
    (4) 台帳の行 (式行で判定が ✓ ≈ ✎ 外): Lean 欄の名前 (check_ledger_refs.py と同じ抽出) の宣言のうち、
        内容「有」で型が D 以外のものが一つでもあれば (i)、内容「有」が D だけなら (ii)、
        すべて「無」「無?」なら (iii)。名前が一つも引けない行は「名前なし」。"""
    files = lean_files()
    D = {f: decls(f) for f in files}
    per = read_logs(logs)
    global per_main
    per_main = read_logs([p for p in logs if not os.path.basename(p).startswith("dump")])
    info = file_frames(files)
    missing = [f for f in files if f not in per_main]
    if missing:
        sys.exit("記録に現れないファイル: " + ", ".join(missing))
    for f, sets in CONTRA.items():
        for names, _ in sets:
            for n in names:
                if not any(a == n or a.endswith("." + n) for a, _ in info[f]["axs"]):
                    sys.exit(f"CONTRA の {n} が {f} に axiom として無い")
    for f in files:
        if info[f]["type"] not in ("E", "D") and f not in TYPE_EVIDENCE and not info[f]["type"].startswith(("D・", "D★・")):
            sys.exit(f"TYPE_EVIDENCE に {f} ({info[f]['type']}) が無い")
    for f, names in UNVERIFIED_EXTRA.items():
        for n in names:
            if n not in {short(a) for a, _ in info[f]["axs"]}:
                sys.exit(f"UNVERIFIED_EXTRA の {n} が {f} に無い")
    rows = ledger_rows()
    cites = cited(rows, files, D)
    nodep = sorted({(f, full) for hs in cites.values() for f, full, k in hs
                    if k != "axiom" and full not in per.get(f, {})})
    if nodep:
        sys.exit("依存の分からない宣言 (dump を先に打つ): " + ", ".join(f"{f}:{n}" for f, n in nodep))
    # 宣言ごとの (内容, 型, 未検査の追加公理への依存)
    memo = {}

    def judge(f, full, k):
        key = (f, full)
        if key not in memo:
            deps = per.get(f, {}).get(full)
            if deps is None and k != "axiom":
                memo[key] = None
            else:
                c, t = classify(f, full, k, deps or [], info, D)
                un = UNVERIFIED_EXTRA.get(f, set())
                dd = [full] if k == "axiom" else deps
                memo[key] = (c, t, any(short(a) in un for a in dd), file_type(f, full, info))
        return memo[key]

    # ---- 1. ファイルの表
    ftab = []
    for f in files:
        # 末尾の #print axioms の行 (check_all の記録) だけを数える; dump*.log で足した宣言は数えない
        ent = per_main.get(f, {})
        n_print = sum(1 for n in ent if (f, n) not in NODEP_NAMES)
        cnt = {"無": 0, "無?": 0}
        for full, deps in ent.items():
            k = D[f].get(full, "theorem")
            c, _ = classify(f, full, k, deps, info, D)
            if c in cnt:
                cnt[c] += 1
        ftab.append((f, info[f], n_print, cnt))
    # ---- 2. 矛盾する組をもつファイルの定理ごとの一覧
    contra_lists = {}
    for f in CONTRA:
        ent = dict(per[f])
        lst = []
        for full, deps in ent.items():
            k = D[f].get(full, "theorem")
            c, t = classify(f, full, k, deps, info, D)
            core = sorted(short(a) for a in deps if short(a) in ("ax_iii_taut", "def_VIII_i", "def_IX_i", "ax_mae_prop"))
            ext = sorted(short(a) for a in deps if a in info[f]["frame"] and short(a) not in
                         ("ax_iii_taut", "def_VIII_i", "def_IX_i", "def_X_left_i", "def_X_right_i",
                          "ax_range_lo_i", "ax_range_hi_i") and not is_symbol(dict(info[f]["axs"])[a])
                         and info[f]["frame"][a] == "I")
            lst.append((full, c, core, ext, full not in per_main.get(f, {})))
            if c == "無" and not any(short(a) in ("def_X_left_i", "def_X_right_i") for a in deps) and f.endswith(("9a.lean", "9c.lean", "inconsistency.lean")):
                NOX.append((f, full))
            if c == "無?":
                UNDECIDED.append((f, full))
        contra_lists[f] = lst
    # ---- 3. 台帳の行
    tab = {}
    lists = {"iii": [], "none": [], "unv": [], "Bpart": []}
    for part, base, rid, mark, cell in rows:
        key = (part, mark)
        t = tab.setdefault(key, {"n": 0, "i": 0, "ii": 0, "iii": 0, "none": 0, "unv": 0, "Bpart": 0})
        t["n"] += 1
        if mark not in {s for _, s in MARKS}:
            continue
        js = [(h, judge(*h)) for h in cites.get(rid, [])]
        js = [(h, j) for h, j in js if j is not None]
        if not js:
            t["none"] += 1
            lists["none"].append((part, rid, mark))
            continue
        good = [(h, j) for h, j in js if j[0] == "有"]
        if any(j[1] != "D" for _, j in good):
            t["i"] += 1
            if all(info[h[0]]["type"].endswith(("B", "B′")) for h, j in good if j[1] != "D"):
                t["Bpart"] += 1
                lists["Bpart"].append((part, rid, mark, [h[1] for h, _ in good]))
        elif good:
            t["ii"] += 1
            lists.setdefault("ii", []).append((part, rid, mark))
        else:
            t["iii"] += 1
            lists["iii"].append((part, rid, mark, [(h[0], h[1], j[0]) for h, j in js]))
        if good and all(j[2] for _, j in good):
            t["unv"] += 1
            lists["unv"].append((part, rid, mark))
        # 比べ: 型をファイルの型で当てはめたときの (ii) (内容を持つ宣言がすべて型 D のファイルにある行)
        if good and all(j[3] == "D" for _, j in good):
            t["ii_file"] = t.get("ii_file", 0) + 1
    return ftab, contra_lists, tab, lists, rows, info, per, files


def write_md(out, logs, res):
    ftab, contra_lists, tab, lists, rows, info, per, files = res
    o = []
    P = lambda s: o.append(s)
    marks = [s for _, s in MARKS]
    parts = [p for p, _ in PARTS]
    tot = lambda part, k, ms=marks: sum(tab.get((part, m), {}).get(k, 0) for m in ms)
    allm = marks + ["定", "未"]
    n2 = tot("II", "n", allm)
    iii = {p: tot(p, "iii") for p in parts}
    dd = {p: tot(p, "ii") for p in parts}
    nonIII = [p for p in parts if p != "III" and iii[p]]
    P("# 公理の組の点検 — 定理が乗っている公理の組の型と、矛盾する組への依存 (全 phases・others)")
    P("")
    P("**結論**")
    P("")
    P(f"1. 第 II 部の式の行 {n2:,} 行のうち (iii) (内容を持たない定理だけで支えられる行) は **{iii['II']}** 行。")
    P("2. 第 III 部以外で (iii) に当たる行は" + (" **ある**: " + "・".join(f"第 {p} 部 {iii[p]} 行" for p in nonIII)
                                          if nonIII else " **無い**") + f" (第 III 部は {iii['III']} 行)。")
    P("3. 型 D (命題の担体) の定理だけで支えられる行 (ii): " + "・".join(f"第 {p} 部 {dd[p]}" for p in parts) + " 行。")
    nB = [f for f in files if info[f]["type"] == "B"]
    P(f"4. 矛盾する組をもつファイルは {len(CONTRA)} 本: 型 B の " + "・".join(f"`{os.path.basename(f)[:-5]}`" for f in nB)
      + " と、phase4 の `Naive.ax_mae_prop` (1 本で矛盾)。これら以外に型 B は無い (9b は型 B′ で 2 値の模型 T2 がある)。")
    P("5. 型 A+・E+ の追加公理 (data・解析の命題・`ax_vii_i`) を足した組の無矛盾性は Lean で確かめていない (下の「未検査」の列)。")
    P("")
    logs_s = "、".join(f"`{x}`" for x in sorted({os.path.basename(p) if p.startswith('logs/') else '作業dir/' + os.path.basename(p) for p in logs}))
    P(f"- 作った元の記録: {logs_s} (phases/ 58 本は check_all を 4 群に分けた記録、others/ 3 本は別の 1 回; "
      "`dump1.log`・`dump2.log` は末尾に `#print axioms` の無い宣言を写しで問い合わせた記録。どれも git には入らない)。手順は末尾の「数える手順」。")
    P("- 読み取りだけ: Lean ファイル・台帳・図鑑・summary.csv・README・tools/ は変えていない。試した断片 (T1〜T8) はリポジトリに置いていない。")
    P("")
    # ---- 型の定義
    P("## 型の定義")
    P("")
    P("| 型 | 公理の組 | 無矛盾か |")
    P("|---|---|---|")
    P("| A | 内包の枠 (IProp, PrI)。`Cons` の前提つきの `ax_iii_taut`・`def_VIII_i` (修復版) を含み、文の公理はすべて phase6c と同文 | 無矛盾 (6c_model/finSys・12b/wSys) |")
    P("| A+ | A に、phase6c に無い文の公理 (追加公理) を足したもの | 追加公理ごとに表の「根拠」 |")
    P("| B | 内包の枠で、`ax_iii_taut` と `def_VIII_i` を両方とも但し書きなしで宣言 (修復前) | **矛盾**: `ax_iii_taut`・`def_VIII_i`・`def_IX_i` の 3 本 (と担体) から False (T1)。3 本の全部に依存する定理は内容を持たない。どの 1 本を除いても模型がある (T2・T6・T7) |")
    P("| B′ | 内包の枠で、`def_VIII_i` を但し書きなしで宣言し、`ax_iii_taut` は無く、量化子の確実性の公理 (`ax_iii_all`・`ax_all_iand`、但し書きなし) を置く | 無矛盾 (T2: 命題 = Bool、a/h = [a]、iiff := 連言)。ただし模型は 2 値 |")
    P("| C | 内包の枠で、`ax_iii_taut` も `def_VIII_i` も無い (Def. IX・Def. X・値域、または記号だけ) | 無矛盾 (6c_model/finSys の部分集合) |")
    P("| C′ | C に、但し書きなしの確実性の公理 (`ax_cert_i`、または `ax_iii_pedantic` と公理としての `th_12_i`) を足したもの (`def_VIII_i` は無い) | 無矛盾 (T3・T5・8dp の 2 値の模型) |")
    P("| C+ | C に、順序・頻度・統計の前提などの追加公理を足したもの | 表の「根拠」 |")
    P("| D | `Pr : Prop → Prop → ℝ` の枠 (`ax_iii_op`・`ax_iii_true` など) | 無矛盾 (" + D_EVIDENCE + ")。ただし propext と古典論理で a/h ∈ {0, 1} (7i_model/ext_forced、4/th_15_degeneracy) |")
    P("| D★ | D の名前空間に「中間の値をとる命題がある」公理 (`Naive.ax_mae_prop`) | **矛盾**: `ax_mae_prop` **1 本だけ**で False (T4; Prop が 2 値なので a/h は高々 4 値)。`th_15_degeneracy` の公理 (`ax_iii_true`・`def_IX`) は要らない |")
    P("| E | 確率の公理を置かない (実解析・有限模型・記号の計算だけ) | 公理なし |")
    P("| E+ | 確率の担体を置かず、解析の命題 (de Moivre–Laplace など) を公理に置く | 未検査 (Mathlib に証明が無い) |")
    P("")
    P("「D・X」は、命題の担体 (型 D) の名前空間と、別の名前空間の内包の担体 (型 X) を同じファイルに置くもの "
      "(phase4・7g の `Keynes.Intensional`: `PrI` に値の存在の公理 1 本だけ; 根拠 " + INTENSIONAL_SUB_EVIDENCE + ")。")
    P("")
    # ---- 1. ファイルの表
    P("## 1 ファイルごとの公理の組")
    P("")
    P("「文の公理」は axiom 宣言のうち型の終域が命題のもの (担体・演算・述語の名前の宣言を除く)。"
      "「phase6c と同文でない文の公理」は内包の枠の文の公理のうち、phase6c に同じ名前・同じ型の公理が無いもの (型 B の但し書きなしの 2 本もここに出る)。#print axioms の行数は関門 [3] と同じ数え方 (「depends on axioms」の行; 「does not depend on any axioms」は数えない)。「無」「無?」はそのうち下の 2 の判定で内容を持たないとした行の数。")
    P("")
    P("| ファイル | 型 | axiom 宣言 | 文の公理 | phase6c と同文でない文の公理 | #print axioms の行数 | 無 | 無? | 無矛盾の根拠 |")
    P("|---|---|---|---|---|---|---|---|---|")
    for f, inf, n_print, cnt in ftab:
        ty = inf["type"]
        ev = TYPE_EVIDENCE.get(f, "")
        if ty in ("D", "D★"):
            ev = D_EVIDENCE + ("; `Naive.ax_mae_prop` は矛盾 (T4)" if f in CONTRA else "")
        elif ty.startswith(("D・", "D★・")):
            ev = D_EVIDENCE + "; `Keynes.Intensional` は " + INTENSIONAL_SUB_EVIDENCE + ("; `Naive.ax_mae_prop` は矛盾 (T4)" if f in CONTRA else "")
        elif ty == "E":
            ev = "公理なし" + ("; " + TYPE_EVIDENCE[f] if f in TYPE_EVIDENCE else "")
        if f.startswith("others/") and not inf["axs"]:
            ev = "公理なし (import した phase16a・compare_keynes_56 の公理に乗る)" if "import phases" in open(f, encoding="utf-8").read() else ev
        ex = "、".join(f"`{short(n)}`" for n in inf["extras"]) or "—"
        P(f"| `{f}` | {ty} | {len(inf['axs'])} | {inf['stmts']} | {ex} | {n_print} | {cnt['無']} | {cnt['無?']} | {ev} |")
    sp = [x for x in ftab if x[0].startswith("phases/")]
    so = [x for x in ftab if x[0].startswith("others/")]
    for lab, grp in (("phases/ 計", sp), ("others/ 計", so)):
        P(f"| **{lab}** ({len(grp)} 本) | | **{sum(len(x[1]['axs']) for x in grp)}** | **{sum(x[1]['stmts'] for x in grp)}** | | "
          f"**{sum(x[2] for x in grp):,}** | **{sum(x[3]['無'] for x in grp)}** | **{sum(x[3]['無?'] for x in grp)}** | |")
    P("")
    # ---- 2. 矛盾する組と定理ごとの一覧
    P("## 2 矛盾する組と、その全部に依存する定理")
    P("")
    P("「依存する核」は #print axioms の列のうち `ax_iii_taut`・`def_VIII_i`・`def_IX_i` (phase4 は `ax_mae_prop`)。"
      "内容 **無** = 矛盾する組の全部に依存 (内容を持たない)、**無?** = 組の一部と追加公理に依存し、模型をまだ作っていないので決まらない (強い側に倒した)、"
      "**有** = 組の一部にしか依存しない (どの 1 本を除いても模型がある (T2・T6・T7) ので内容を持つ)。")
    for f in CONTRA:
        lst = contra_lists[f]
        sets = "; ".join("{" + ", ".join(f"`{n}`" for n in sorted(names)) + "} (" + ev + ")" for names, ev in CONTRA[f])
        nn = {c: sum(1 for x in lst if x[1] == c) for c in ("無", "無?", "有")}
        P("")
        P(f"### `{f}` — 矛盾する組: {sets}")
        P("")
        nd = sum(1 for x in lst if x[4])
        P(f"定理 {len(lst)} 本 (末尾の #print axioms {len(lst) - nd} 行と、末尾に無く写しで問い合わせた {nd} 本 (表の ‡)) のうち、"
          f"無 {nn['無']}・無? {nn['無?']}・有 {nn['有']}。")
        P("")
        P("| 定理 | 内容 | 依存する核 | 依存する追加公理 |")
        P("|---|---|---|---|")
        for full, c, core, ext, dumped in lst:
            P(f"| `{full}`{' ‡' if dumped else ''} | {c} | {', '.join(core) or '—'} | {', '.join(ext) or '—'} |")
    P("")
    # ---- 3. 台帳
    P("## 3 台帳の行の支え (部・判定ごと)")
    P("")
    P("式の行で判定が ✓ ≈ ✎ 外 (外部公理依存) のものについて、Lean 欄が指す宣言 (check_ledger_refs.py と同じ抽出; "
      "略号 `P2` は phase2、`全 phase` は全ファイル) を引き、"
      "(i) 内容を持つ型 A・A+・B′・C・C′・C+・E・E+ の宣言 (型 B のファイルで組の一部にしか依存しないものを含む) が一つでもある行、"
      "(ii) 内容を持つ宣言が型 D だけの行、(iii) 引いた宣言がすべて内容を持たない (無・無?) 行、に分けた。"
      "「名前なし」は Lean 欄から宣言を一つも引けない行。「(i) のうち型 B・B′ のファイルだけ」は (i) の内訳、"
      "「未検査の追加公理」は内容を持つ宣言のすべてが未検査の追加公理 (表 1 の根拠が「未検査」のもの) に依存する行で、(i)(ii) の内訳。"
      "「(ii) ファイルの型で」は比べの列で、宣言の型を依存 (#print axioms) でなくその宣言のあるファイルの型 (表 1; D・X のファイルは宣言の名前空間の側、D★ は D) で当てはめたときの (ii) の行数 "
      "(内容を持つ宣言がすべて型 D のファイルにある行)。上の (ii) の数はこれと別に、定理ごとの依存で当てはめた数のままである。"
      "定・未 の行は判定の対象外で、行数だけ示す。")
    P("")
    P("| 部 | 判定 | 行数 | (i) | (ii) 型 D だけ | (ii) ファイルの型で | (iii) 内容なしだけ | 名前なし | (i) のうち型 B・B′ のファイルだけ | 未検査の追加公理 |")
    P("|---|---|---|---|---|---|---|---|---|---|")
    for p in parts:
        for m in marks:
            t = tab.get((p, m))
            if not t:
                continue
            P(f"| {p} | {m} | {t['n']} | {t['i']} | {t['ii']} | {t.get('ii_file', 0)} | {t['iii']} | {t['none']} | {t['Bpart']} | {t['unv']} |")
        g = lambda k: tot(p, k)
        P(f"| {p} | **計** | **{g('n')}** | **{g('i')}** | **{g('ii')}** | **{g('ii_file')}** | **{g('iii')}** | **{g('none')}** | **{g('Bpart')}** | **{g('unv')}** |")
        rest = " ・ ".join(f"{m} {tab[(p, m)]['n']}" for m in ("定", "未") if (p, m) in tab)
        P(f"| {p} | (定・未) | {rest or '0'} | | | | | | | |")
    P("")
    P(f"### (iii) に当たる行 ({len(lists['iii'])} 行)")
    P("")
    if lists["iii"]:
        P("| 部 | 台帳の行 | 判定 | 引いた宣言 (内容) |")
        P("|---|---|---|---|")
        for part, rid, mark, hs in lists["iii"]:
            P(f"| {part} | {rid} | {mark} | " + "、".join(f"`{os.path.basename(f)[:-5].split('phase')[-1]}/{short(n)}` ({c})" for f, n, c in hs) + " |")
    else:
        P("なし。")
    P("")
    P(f"### (ii) に当たる行 ({len(lists.get('ii', []))} 行)")
    P("")
    for p in parts:
        ids = [rid for q, rid, _ in lists.get("ii", []) if q == p]
        if ids:
            P(f"- 第 {p} 部 ({len(ids)}): " + "、".join(ids))
    P("")
    P(f"### (i) のうち型 B・B′ のファイルの宣言 (組の一部だけに依存) だけで支えられる行 ({len(lists['Bpart'])} 行)")
    P("")
    P("、".join(f"{rid}" for _, rid, _, _ in lists["Bpart"]) or "なし。")
    P("")
    P(f"### 名前なしの行 ({len(lists['none'])} 行)")
    P("")
    P("、".join(f"{rid} ({m})" for _, rid, m in lists["none"]) or "なし。")
    P("")
    P("### 略号の扱い")
    P("")
    su = sorted(set(SHORT_USED))
    P(f"Lean 欄の略号の短い形 (接尾辞の最初の成分; 例 `phase13b` = `phase13b_weight_lines`) は、他の略号と重ならないときだけ一つのファイルに結んだ。"
      f"短い形で引いた参照は {len(su)} 件: " + ("、".join(f"{r} (`{a}`)" for r, a in su) or "なし") + "。"
      "tools/check_ledger_refs.py (関門 [4]) はこの形を知らず、その参照を名前として拾わない (MISSING にもならない) ので、"
      "これらの行の名前の実在は関門 [4] で確かめられていない (所見)。")
    uk = sorted(set(UNKNOWN_AB))
    P("")
    P(f"短い形でも結べない略号 ({len(uk)} 件): " + ("、".join(f"{r} (`{a}`)" for r, a in uk) or "なし") + "。")
    P("")
    return o


def main():
    a = sys.argv[1:]
    if a and a[0] == "dump":
        do_dump(a[1], a[2], a[3:])
        return
    if a and a[0] == "render":
        out, logs = a[1], a[2:]
        res = render(out, logs)
        o = write_md(out, logs, res)
        tail = TRIALS_MD + (
            f"\n集計: 1 に当たる定理 (内容 無?) は {len(UNDECIDED)} 本"
            + (" (" + "、".join(f"`{n}`" for _, n in UNDECIDED) + ")" if UNDECIDED else "")
            + f"。2 で、ファイル自身の矛盾の定理の依存 (Def. X を含む) なら「有」になるが最小の組で「無」とした定理 (Def. X に依存しない) は {len(NOX)} 本"
            + (" (" + "、".join(f"`{os.path.basename(f)[:-5].split('phase')[-1]}/{short(n)}`" for f, n in NOX) + ")" if NOX else "")
            + "。3 で変わる定理は `collapse` だけ (もともと「無」) で、差は 0 本。\n")
        src = open(os.path.abspath(__file__), encoding="utf-8").read()
        with open(out, "w", encoding="utf-8", newline="") as fh:
            fh.write("\n".join(o) + tail + "\n## 数える手順 (この文書を作ったスクリプトの全文)\n\n"
                     "下の本文を `axiom_base_usage.py` として保存し、冒頭の docstring の 1〜3 を打つ。\n\n"
                     "```python\n" + src + "```\n")
        print("written", out)
        return
    sys.exit(__doc__)


if __name__ == "__main__":
    main()
```
