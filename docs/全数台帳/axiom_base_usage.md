# 公理の組の点検 — 定理が乗っている公理の組の型と、矛盾する組への依存 (全 phases・others)

**結論**

1. 第 II 部の式の行 825 行のうち (iii) (内容を持たない定理だけで支えられる行) は **0** 行。
2. 第 III 部以外で (iii) に当たる行は **無い** (第 III 部は 0 行)。
3. 型 D (命題の担体) の定理だけで支えられる行 (ii): 第 I 部 0・第 II 部 0・第 III 部 0・第 IV 部 0・第 V 部 0 行。
4. 矛盾する組をもつファイルは 2 本: 型 B の `keynes_part_ii_phase6c_inconsistency` と、phase4 の `Naive.ax_mae_prop` (1 本で矛盾)。これら以外に型 B は無い (型 B′ のファイルも今は無い)。
5. 型 A+・E+ の追加公理 (data・解析の命題・`ax_vii_i`) を足した組の無矛盾性は Lean で確かめていない (下の「未検査」の列)。

- 作った元の記録: `check_20261227T173004Z.log`、`check_20261227T173403Z.log`、`check_20261227T173634Z.log`、`check_20261227T174014Z.log`、`check_20261227T174515Z.log`、`check_20261227T174931Z.log`、`check_20261227T175514Z.log`、`check_20261227T180001Z.log`、`作業dir/dump1.log`、`作業dir/dump2.log` (phases/ 65 本・others/ 28 本を check_all にかけた記録; `dump1.log`・`dump2.log` は末尾に `#print axioms` の無い宣言を写しで問い合わせた記録で、読んだ依存は §6 に写してある。どれも git には入らない)。手順は末尾の「数える手順」。
- 道具 (`tools/axiom_base_usage.py`) は読み取りだけで、書くのはこの文書だけである (Lean ファイル・台帳・図鑑・summary.csv・README は変えない)。試した断片 (T1〜T8) はリポジトリに置いていない。関門 [9] は `check` で、この文書が今のファイル・台帳と合っているかを確かめる (比べる範囲は末尾の本文の冒頭)。

## 型の定義

| 型 | 公理の組 | 無矛盾か |
|---|---|---|
| A | 内包の枠 (IProp, PrI)。`Cons` の前提つきの `ax_iii_taut`・`def_VIII_i` (修復版) を含み、文の公理はすべて phase6c と同文 | 無矛盾 (6c_model/finSys・12b/wSys) |
| A+ | A に、phase6c に無い文の公理 (追加公理) を足したもの | 追加公理ごとに表の「根拠」 |
| B | 内包の枠で、`ax_iii_taut` と `def_VIII_i` を両方とも但し書きなしで宣言 (修復前) | **矛盾**: `ax_iii_taut`・`def_VIII_i`・`def_IX_i` の 3 本 (と担体) から False (T1)。3 本の全部に依存する定理は内容を持たない。どの 1 本を除いてもモデルがある (T2・T6・T7) |
| B′ | 内包の枠で、`def_VIII_i` を但し書きなしで宣言し、`ax_iii_taut` は無く、量化子の確実性の公理 (`ax_iii_all`・`ax_all_iand`、但し書きなし) を置く | 無矛盾 (T2: 命題 = Bool、a/h = [a]、iiff := 連言)。ただしモデルは 2 値 |
| C | 内包の枠で、`ax_iii_taut` も `def_VIII_i` も無い (Def. IX・Def. X・値域、または記号だけ) | 無矛盾 (6c_model/finSys の部分集合) |
| C′ | C に、但し書きなしの確実性の公理 (`ax_cert_i`、または `ax_iii_pedantic` と公理としての `th_12_i`) を足したもの (`def_VIII_i` は無い) | 無矛盾 (T3・T5・8dp の 2 値のモデル) |
| C+ | C に、順序・頻度・統計の前提などの追加公理を足したもの | 表の「根拠」 |
| D | `Pr : Prop → Prop → ℝ` の枠 (`ax_iii_op`・`ax_iii_true` など) | 無矛盾 (7i_model/ext_all_consistent (a/h = [a]、V ≡ 0; 型 D の公理の和集合))。ただし propext と古典論理で a/h ∈ {0, 1} (7i_model/ext_forced、4/th_15_degeneracy) |
| D★ | D の名前空間に「中間の値をとる命題がある」公理 (`Naive.ax_mae_prop`) | **矛盾**: `ax_mae_prop` **1 本だけ**で False (T4; Prop が 2 値なので a/h は高々 4 値)。`th_15_degeneracy` の公理 (`ax_iii_true`・`def_IX`) は要らない |
| E | 確率の公理を置かない (実解析・有限モデル・記号の計算だけ) | 公理なし |
| E+ | 確率の担体を置かず、解析の命題 (de Moivre–Laplace など) を公理に置く | 未検査 (Mathlib に証明が無い) |

「D・X」は、命題の担体 (型 D) の名前空間と、別の名前空間の内包の担体 (型 X) を同じファイルに置くもの (phase4・7g の `Keynes.Intensional`: `PrI` に値の存在の公理 1 本だけ; 根拠 T8 (IProp := ℚ、PrI a e := a; この名前空間に他の公理なし))。

others/ の import つきのファイルの公理の組は、import したファイル (推移的に辿る) の組に自分の公理を足したもので、型は import したファイルの型の成分を合わせて書く (型 E は除く。自分の文の公理があれば内包の枠の成分に + を付け、A は A+ があればそれに含める。例: 「D・C+・A+」は型 D・C+ のファイルと型 A+ のファイルの両方を import する)。

## 1 ファイルごとの公理の組

「文の公理」は axiom 宣言のうち型の終域が命題のもの (担体・演算・述語の名前の宣言を除く)。「phase6c と同文でない文の公理」は内包の枠の文の公理のうち、phase6c に同じ名前・同じ型の公理が無いもの (型 B の但し書きなしの 2 本もここに出る)。#print axioms の行数は関門 [3] と同じ数え方 (「depends on axioms」の行; 「does not depend on any axioms」は数えない)。「無」「無?」はそのうち下の 2 の判定で内容を持たないとした行の数。

| ファイル | 型 | axiom 宣言 | 文の公理 | phase6c と同文でない文の公理 | #print axioms の行数 | 無 | 無? | 無矛盾の根拠 |
|---|---|---|---|---|---|---|---|---|
| `phases/keynes_misc_numerics.lean` | E | 0 | 0 | — | 9 | 0 | 0 | 公理なし |
| `phases/keynes_part_i_phase12a_order.lean` | C+ | 28 | 17 | `ax_3_17_add_num`、`ax_3_17_mul_num`、`ax_3_20_incomp`、`ax_3_21_iii_AI`、`ax_3_21_iii_OA`、`ax_3_numD_ends`、`ax_3_numD_range`、`ax_3_num_I`、`ax_3_num_O`、`ax_3_num_order`、`ax_ivb_add_eq`、`ax_ivb_add_gt`、`ax_ivb_mul_eq`、`ax_ivb_mul_lt`、`ax_ivc_add`、`ax_ivc_mul`、`instPartialOrderDeg` | 48 | 0 | 0 | 12a/diagram_full (9 点のモデル) |
| `phases/keynes_part_i_phase13a_irrelevance.lean` | A | 21 | 13 | — | 42 | 0 | 0 | 13a/wSys (重み付き有限モデル) |
| `phases/keynes_part_i_phase13b_weight_lines.lean` | C′ | 16 | 9 | `ax_cert_i`、`ax_vi_compl_i`、`ax_vi_equiv_i`、`ax_vi_mono_i` | 12 | 0 | 0 | T5 (8dp/th_8dp_axiom_layer_model と同じ 2 値のモデル) |
| `phases/keynes_part_i_phase15a_ch05_ch08.lean` | A+ | 21 | 7 | `ax_truth_frequency`、`instPartialOrderDeg` | 25 | 0 | 0 | 読み: 6c の公理の部分集合 (6c_model/finSys) + KPr := FreqProb … (ax_truth_frequency の右辺) + Deg := Unit |
| `phases/keynes_part_i_phase17_closing.lean` | C | 3 | 0 | — | 16 | 0 | 0 | 読み: 記号だけ (文の公理なし) |
| `phases/keynes_part_i_phase19a.lean` | A | 16 | 8 | — | 14 | 0 | 0 | 6c_model/finSys (部分集合) |
| `phases/keynes_part_i_phase8dp.lean` | C′ | 16 | 9 | `ax_cert_i`、`ax_vi_compl_i`、`ax_vi_equiv_i`、`ax_vi_mono_i` | 27 | 0 | 0 | 8dp/th_8dp_axiom_layer_model (2 値のモデル) |
| `phases/keynes_part_ii_phase10a.lean` | A | 21 | 13 | — | 36 | 0 | 0 | 6c_model/finSys・12b/wSys (同文) |
| `phases/keynes_part_ii_phase10b.lean` | A | 21 | 13 | — | 101 | 0 | 0 | 6c_model/finSys・12b/wSys (同文) |
| `phases/keynes_part_ii_phase10c.lean` | A | 21 | 13 | — | 121 | 0 | 0 | 6c_model/finSys・12b/wSys (同文) |
| `phases/keynes_part_ii_phase10d.lean` | A | 21 | 13 | — | 159 | 0 | 0 | 6c_model/finSys・12b/wSys (同文) |
| `phases/keynes_part_ii_phase10e.lean` | A+ | 22 | 14 | `ax_vii_i` | 47 | 0 | 0 | 未検査: ax_vii_i (すべての q < r で q/r を値にとる関係) を足した組のモデルはまだ作っていない（未検査） (ファイル冒頭の注も同じ) |
| `phases/keynes_part_ii_phase10f.lean` | A | 16 | 8 | — | 35 | 0 | 0 | 6c_model/finSys (部分集合) |
| `phases/keynes_part_ii_phase10g.lean` | A | 21 | 13 | — | 19 | 0 | 0 | 6c_model/finSys・12b/wSys (同文) |
| `phases/keynes_part_ii_phase10h.lean` | A | 21 | 13 | — | 60 | 0 | 0 | 6c_model/finSys・12b/wSys (同文) |
| `phases/keynes_part_ii_phase10i.lean` | A | 16 | 8 | — | 44 | 0 | 0 | 6c_model/finSys (部分集合) |
| `phases/keynes_part_ii_phase10j.lean` | A | 16 | 8 | — | 30 | 0 | 0 | 6c_model/finSys (部分集合) |
| `phases/keynes_part_ii_phase10k.lean` | A | 17 | 9 | — | 46 | 0 | 0 | 6c_model/finSys (部分集合) |
| `phases/keynes_part_ii_phase10l.lean` | A | 16 | 8 | — | 48 | 0 | 0 | 6c_model/finSys (部分集合) |
| `phases/keynes_part_ii_phase10m.lean` | A | 21 | 13 | — | 11 | 0 | 0 | 6c_model/finSys・12b/wSys (同文) |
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
| `phases/keynes_part_ii_phase6c_skeleton.lean` | C′ | 22 | 14 | `ax_iii_pedantic`、`ktaut_and_assoc`、`ktaut_and_comm`、`ktaut_and_idem`、`ktaut_and_true`、`ktaut_dneg`、`ktaut_subst`、`ktaut_true`、`th_12_i` | 3 | 0 | 0 | T3 (2 値のモデル) |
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
| `phases/keynes_part_iii_phase9a.lean` | A | 16 | 8 | — | 61 | 0 | 0 | 6c_model/finSys (部分集合) |
| `phases/keynes_part_iii_phase9b.lean` | A+ | 19 | 9 | `ax_all_iand`、`ax_iii_all` | 85 | 0 | 0 | 9b/finSys (有限の世界の集合と事例の集合の上のモデル; 構造 Sys は ax_iii_all・ax_all_iand を含む文の公理 9 本の写し) |
| `phases/keynes_part_iii_phase9c.lean` | A+ | 31 | 12 | `ax_22_10_instances_certain`、`ax_22_11_eps_finite`、`ax_22_17_CH_finite`、`ax_22_19_HH'_finite`、`ax_22_limited_independent_variety` | 94 | 0 | 0 | 未検査: 追加公理 5 本 (ax_22_*) を足した組のモデルはまだ作っていない（未検査） (9c/finSys_partII は §0 の公理 7 本だけのモデル) |
| `phases/keynes_part_iv_phase19b.lean` | C | 8 | 4 | — | 1 | 0 | 0 | 6c_model/finSys (部分集合) |
| `phases/keynes_part_iv_phase8a2.lean` | E | 0 | 0 | — | 36 | 0 | 0 | 公理なし |
| `phases/keynes_part_iv_phase8a3_endpoints.lean` | E | 0 | 0 | — | 19 | 0 | 0 | 公理なし |
| `phases/keynes_part_v_phase14a_bernoulli_premises.lean` | A+ | 27 | 17 | `ax_bernoulli_independence`、`ax_data_cons29`、`ax_equal_chance`、`ax_independence_ii` | 57 | 0 | 0 | 未検査: data の公理 4 本 (ax_data_cons29 ほか) を足した組のモデルはまだ作っていない（未検査） (14a/wSys は公理 13 本だけのモデル) |
| `phases/keynes_part_v_phase14b_bernoulli_analytic.lean` | E+ | 2 | 2 | `ax_normal_approx`、`ax_stirling_approx` | 70 | 0 | 0 | 未検査: 解析の命題 2 本 (局所・積分形の de Moivre–Laplace) を公理に置く |
| `phases/keynes_part_v_phase15b_laplace.lean` | E+ | 1 | 1 | `ax_normal_approx` | 59 | 0 | 0 | 未検査: 解析の命題 1 本 (積分形の de Moivre–Laplace) を公理に置く |
| `phases/keynes_part_v_phase15c_lexis_constructive.lean` | C+ | 10 | 1 | `ax_statistical_generalisation` | 95 | 0 | 0 | T8 (KnowsFreq := 偽 で ax_statistical_generalisation は空に成り立つ) |
| `phases/keynes_part_v_phase16b_poisson_succession.lean` | A+ | 30 | 18 | `ax_data_consP`、`ax_data_consS`、`ax_poisson_approx`、`ax_poisson_independence`、`ax_succession_rule` | 145 | 0 | 0 | 未検査: data の公理と解析の命題 (ax_poisson_approx) を足した組のモデルはまだ作っていない（未検査） |
| `phases/keynes_part_v_phase16c_tchebycheff.lean` | A+ | 26 | 16 | `ax_data_consG`、`ax_gen_succ`、`ax_normal_approx` | 133 | 0 | 0 | 未検査: data の公理と解析の命題 (ax_normal_approx) を足した組のモデルはまだ作っていない（未検査） |
| `others/boole/boole_1854.lean` | E | 0 | 0 | — | 12 | 0 | 0 | 公理なし |
| `others/boole/compare_keynes_56.lean` | A+ | 8 | 4 | `ax_data_cons`、`ax_exh`、`ax_ideal_ebar`、`ax_ideal_cross` | 35 | 0 | 0 | compare_keynes_56/boole_model (Boole の前提と Keynes の公理 13 本のモデル) |
| `others/gt12/interval_decision.lean` | A+ | 0 | 0 | — | 51 | 0 | 0 | 公理なし (import した phase16a・compare_keynes_56 の公理に乗る) |
| `others/tp03/diagram_lattice.lean` | C+ | 0 | 0 | — | 32 | 0 | 0 | 公理なし (import した phase12a の公理に乗る) |
| `others/tp12/axiom_iii_comm_assoc.lean` | E | 0 | 0 | — | 120 | 0 | 0 | 公理なし |
| `others/tp12/axiom_iii_defs_bridge.lean` | E | 0 | 0 | — | 9 | 0 | 0 | 公理なし (import したファイルも公理を置かない) |
| `others/tp12/axiom_iii_equiv_sources.lean` | A | 0 | 0 | — | 35 | 0 | 0 | 公理なし (import した phase6c の公理に乗る) |
| `others/tp12/axiom_iii_printed_four.lean` | E | 0 | 0 | — | 62 | 0 | 0 | 公理なし |
| `others/tp12/statement_check_6c.lean` | A | 0 | 0 | — | 4 | 0 | 0 | 公理なし (import した phase6c の公理に乗る) |
| `others/tp14x17/inverse_probability.lean` | A+ | 0 | 0 | — | 72 | 0 | 0 | 公理なし (import した phase16a・compare_keynes_56 の公理に乗る) |
| `others/tp14x17/statement_check_10d.lean` | A | 0 | 0 | — | 4 | 0 | 0 | 公理なし (import した phase10d の公理に乗る) |
| `others/tp14x17/statement_check_10k.lean` | A | 0 | 0 | — | 4 | 0 | 0 | 公理なし (import した phase10k の公理に乗る) |
| `others/tp15x17/interval_from_ch15.lean` | A+ | 0 | 0 | — | 22 | 0 | 0 | 公理なし (import した phase10e の公理に乗る) |
| `others/tp15x17/interval_from_ch15_55.lean` | A+ | 0 | 0 | — | 22 | 0 | 0 | 公理なし (import した phase10e の公理に乗る) |
| `others/tp15x17/limits_55_sharp.lean` | A+ | 0 | 0 | — | 65 | 0 | 0 | 公理なし (import した phase16a・compare_keynes_56 の公理に乗る) |
| `others/tp15x17/limits_57_2_addenda.lean` | A+ | 0 | 0 | — | 17 | 0 | 0 | 公理なし (import した phase16a・compare_keynes_56 の公理に乗る) |
| `others/tp15x17/limits_57_2_arith.lean` | E | 0 | 0 | — | 20 | 0 | 0 | 公理なし |
| `others/tp15x17/limits_57_2_from_55.lean` | A | 0 | 0 | — | 22 | 0 | 0 | 公理なし (import した phase10l の公理に乗る) |
| `others/tp15x17/limits_57_2_sharp.lean` | A+ | 0 | 0 | — | 30 | 0 | 0 | 公理なし (import した phase16a・compare_keynes_56 の公理に乗る) |
| `others/tp15x17/sharp_check_7g.lean` | D・C+・A+ | 0 | 0 | — | 4 | 0 | 0 | 公理なし (import した phase16a・phase7g・compare_keynes_56 の公理に乗る) |
| `others/tp15x17/statement_check_16a.lean` | A | 0 | 0 | — | 2 | 0 | 0 | 公理なし (import した phase16a の公理に乗る) |
| `others/tp15x17/statement_check_16a_from55.lean` | A | 0 | 0 | — | 2 | 0 | 0 | 公理なし (import した phase16a の公理に乗る) |
| `others/tp15x17/statement_check_16a_from57_2.lean` | A | 0 | 0 | — | 2 | 0 | 0 | 公理なし (import した phase16a の公理に乗る) |
| `others/tp15x17/variants_56_2_to_56_5.lean` | A+ | 0 | 0 | — | 17 | 0 | 0 | 公理なし (import した phase10e の公理に乗る) |
| `others/tp15x17/variants_56_arith.lean` | E | 0 | 0 | — | 26 | 0 | 0 | 公理なし |
| `others/tp15x17/variants_56_sharp.lean` | A+ | 0 | 0 | — | 35 | 0 | 0 | 公理なし (import した phase16a・compare_keynes_56 の公理に乗る) |
| `others/tp15x17/worked_check_7g.lean` | D・C+・A+ | 0 | 0 | — | 6 | 0 | 0 | 公理なし (import した phase10e・phase7g の公理に乗る) |
| `others/tp17x20/problemX_pure_induction.lean` | D・A | 0 | 0 | — | 44 | 0 | 0 | 公理なし (import した phase6c・phase7h の公理に乗る) |
| **phases/ 計** (65 本) | | **801** | **490** | | **2,299** | **2** | **0** | |
| **others/ 計** (28 本) | | **8** | **4** | | **776** | **0** | **0** | |

## 2 矛盾する組と、その全部に依存する定理

「依存する核」は #print axioms の列のうち `ax_iii_taut`・`def_VIII_i`・`def_IX_i` (phase4 は `ax_mae_prop`)。内容 **無** = 矛盾する組の全部に依存 (内容を持たない)、**無?** = 組の一部と追加公理に依存し、モデルをまだ作っていないので決まらない (強い側に倒した)、**有** = 組の一部にしか依存しない (どの 1 本を除いてもモデルがある (T2・T6・T7) ので内容を持つ)。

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
| I | ✓ | 37 | 37 | 0 | 0 | 0 | 0 | 0 | 0 |
| I | ≈ | 14 | 14 | 0 | 0 | 0 | 0 | 0 | 0 |
| I | ✎ | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| I | 外 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| I | **計** | **53** | **53** | **0** | **0** | **0** | **0** | **0** | **0** |
| I | (定・未) | 定 32 ・ 未 17 | | | | | | | |
| II | ✓ | 501 | 501 | 0 | 6 | 0 | 0 | 0 | 1 |
| II | ≈ | 241 | 241 | 0 | 3 | 0 | 0 | 0 | 0 |
| II | ✎ | 32 | 32 | 0 | 3 | 0 | 0 | 0 | 0 |
| II | **計** | **774** | **774** | **0** | **12** | **0** | **0** | **0** | **1** |
| II | (定・未) | 定 42 ・ 未 9 | | | | | | | |
| III | ✓ | 42 | 42 | 0 | 0 | 0 | 0 | 0 | 2 |
| III | ≈ | 12 | 12 | 0 | 0 | 0 | 0 | 0 | 0 |
| III | ✎ | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| III | **計** | **58** | **58** | **0** | **0** | **0** | **0** | **0** | **2** |
| III | (定・未) | 定 4 ・ 未 10 | | | | | | | |
| IV | ✓ | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0 |
| IV | ≈ | 11 | 11 | 0 | 0 | 0 | 0 | 0 | 0 |
| IV | ✎ | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| IV | **計** | **20** | **20** | **0** | **0** | **0** | **0** | **0** | **0** |
| IV | (定・未) | 定 10 ・ 未 5 | | | | | | | |
| V | ✓ | 32 | 32 | 0 | 0 | 0 | 0 | 0 | 0 |
| V | ≈ | 11 | 11 | 0 | 0 | 0 | 0 | 0 | 0 |
| V | ✎ | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0 |
| V | 外 | 14 | 14 | 0 | 0 | 0 | 0 | 0 | 6 |
| V | **計** | **64** | **64** | **0** | **0** | **0** | **0** | **0** | **6** |
| V | (定・未) | 定 76 ・ 未 1 | | | | | | | |

### (iii) に当たる行 (0 行)

なし。

### (ii) に当たる行 (0 行)

なし。

### (i) のうち型 B・B′ のファイルの宣言 (組の一部だけに依存) だけで支えられる行 (0 行)

なし。

### 名前なしの行 (0 行)

なし。

### 略号の扱い

Lean 欄の略号の短い形 (接尾辞の最初の成分; 例 `phase13b` = `phase13b_weight_lines`) は、他の略号と重ならないときだけ一つのファイルに結んだ。短い形で引いた参照は 5 件: ch06-019 (`phase13b`)、ch06-020 (`phase13b`)、ch06-024 (`phase13b`)、ch06-027 (`phase13b`)、ch06-030 (`phase13b`)。tools/check_ledger_refs.py (関門 [4]) はこの形を知らず、その参照を名前として拾わない (MISSING にもならない) ので、これらの行の名前の実在は関門 [4] で確かめられていない (所見)。

短い形でも結べない略号 (0 件): なし。

## 4 手元で試した断片 (T1〜T8)

断片はリポジトリに置いていない。T1・T4 は該当ファイルの写しの末尾に定理を足し、T2・T3・T5〜T7 は `import Mathlib` だけの
単独のファイルで、どれも `lake env lean` で通した (error 0、`sorryAx` なし)。T8 は読みだけで決まるので Lean の断片を作っていない。

T1〜T8 は B58 (2026-12-03) の時点のファイルで試した記録で、そのあと試し直していない。9a・9b・9c はそのあと修復版 (`Cons` の前提つき)
の公理に載せ直したので、下の「9a」「9b」「9c」は当時のファイルを指す。今のファイルの型は表 1 のとおりで、型 B のファイルは §2 に挙げたものだけである。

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

T2・T6・T7 により、9a の組 {`ax_iii_taut`, `def_VIII_i`, `def_IX_i`} はどの 1 本を除いてもモデルがある。したがって 9a で 3 本の一部にしか依存しない定理は、
その依存の組にモデルがあり、内容を持つ。9c は追加公理 (§3 の `ax_22_*`) を持ち、T2・T6・T7 のモデルはそれを満たさない (T2・T6 は前提によらない 2 値なので、
`ax_22_10` (x_r/gh = 1) と `ax_22_11` (x_r/…ḡh = 1 − ε、ε > 0) を同時には満たさない; T7 は ε > 0 を満たさない)。

## 5 迷って強い側 (内容を持たない側) に倒した箇所

1 の「9c」と 2 の `th_6c_axioms_inconsistent` は B58 の時点のファイルを指す (上の §4 の注; 今のファイルに宣言として残る矛盾の定理は
6c_inconsistency の `th_6c_old_inconsistent` だけである)。規則そのものは今も同じで、当たる定理の数は下の「集計」に出る。

1. 型 B のファイルで、但し書きなしの `ax_iii_taut` か `def_VIII_i` の一方と、追加公理 (9c の `ax_22_*`) の両方に依存する定理: 矛盾する組の全部には依存しないが、
   その組にモデルが見つかっていない (前提によらない 2 値のモデル T2・T6 は `ax_22_10` と `ax_22_11` を同時に満たせず、前提で値の変わる有限の頻度モデルは
   但し書きなしの双条件 Def. VIII を満たさない: a = b = 空で h が空でないとき左辺は 1、右辺は空の前提の約定値)。内容 **無?** として (iii) の側に数えた。
2. 矛盾する組には、ファイル自身の矛盾の定理 (`th_6c_axioms_inconsistent` など、Def. X を通る) の依存ではなく、T1 の最小の組 (3 本) を使った。
   Def. X に依存しない定理も「無」になりうる側である。
3. phase4 の矛盾する組には、縮退定理の公理を含む `collapse` の依存ではなく、T4 の `ax_mae_prop` 1 本を使った。

集計: 1 に当たる定理 (内容 無?) は 0 本。2 で、ファイル自身の矛盾の定理の依存 (Def. X を含む) なら「有」になるが最小の組で「無」とした定理 (Def. X に依存しない) は 0 本。3 で変わる定理は `collapse` だけ (もともと「無」) で、差は 0 本。

## 6 末尾に #print axioms の無い宣言の依存 (写しで問い合わせた記録)

台帳の式行が引く宣言と、矛盾する組をもつファイルの定理のうち、ファイルの末尾に `#print axioms` の無いもの 60 本 (21 ファイル) の依存。道具の `dump` が、ファイルの写しの末尾に `#print axioms` を足して `lake env lean` にかけた出力 (`dump1.log`・`dump2.log`) を写した。

関門 [9] の `check` (水準 logs) は、関門 [1] の記録 (各ファイルの末尾の `#print axioms` の出力) とこの表から文書の全文を作り直して比べる。この表の宣言の集合が、今のファイル・台帳から決まるものと同じであることは確かめるが、第 3 列 (公理の列) は関門 [1] の記録に無いので、確かめずにそのまま使う。第 3 列まで確かめるには、`dump` を打ち直して `check` に `dump1.log`・`dump2.log` も渡す (水準 full; 手で打つ)。

| ファイル | 宣言 | #print axioms の公理の列 |
|---|---|---|
| `phases/keynes_part_i_phase12a_order.lean` | `KeynesOrderIII.th_3_21_iv_printed_refuted` | `KeynesOrderIII.Deg`, `KeynesOrderIII.dO`, `KeynesOrderIII.instPartialOrderDeg` |
| `phases/keynes_part_ii_phase10c.lean` | `KeynesI.Printed46Line2` | `propext`, `Classical.choice`, `KeynesI.IProp`, `KeynesI.PrI`, `KeynesI.iand`, `Quot.sound` |
| `phases/keynes_part_ii_phase10f.lean` | `KeynesXI.AbsCertain` | `propext`, `Classical.choice`, `KeynesXI.Cons`, `KeynesXI.IProp`, `KeynesXI.PrI`, `Quot.sound` |
| `phases/keynes_part_ii_phase10f.lean` | `KeynesXI.AbsImpossible` | `propext`, `Classical.choice`, `KeynesXI.Cons`, `KeynesXI.IProp`, `KeynesXI.PrI`, `Quot.sound` |
| `phases/keynes_part_ii_phase10f.lean` | `KeynesXI.AssInf` | `propext`, `Classical.choice`, `KeynesXI.Cons`, `KeynesXI.IProp`, `KeynesXI.PrI`, `KeynesXI.iand`, `Quot.sound` |
| `phases/keynes_part_ii_phase10f.lean` | `KeynesXI.GenNotRequiresWithin` | `propext`, `Classical.choice`, `KeynesXI.Cons`, `KeynesXI.IProp`, `KeynesXI.PrI`, `Quot.sound` |
| `phases/keynes_part_ii_phase10f.lean` | `KeynesXI.HypInf` | `propext`, `Classical.choice`, `KeynesXI.Cons`, `KeynesXI.IProp`, `KeynesXI.PrI`, `KeynesXI.iand`, `Quot.sound` |
| `phases/keynes_part_ii_phase10f.lean` | `KeynesXI.NotRequires` | `propext`, `Classical.choice`, `KeynesXI.Cons`, `KeynesXI.IProp`, `KeynesXI.PrI`, `Quot.sound` |
| `phases/keynes_part_ii_phase10f.lean` | `KeynesXI.NotRequiresWithin` | `propext`, `Classical.choice`, `KeynesXI.Cons`, `KeynesXI.IProp`, `KeynesXI.PrI`, `Quot.sound` |
| `phases/keynes_part_ii_phase10f.lean` | `KeynesXI.groupOf` | `propext`, `Classical.choice`, `KeynesXI.IProp`, `KeynesXI.PrI`, `Quot.sound` |
| `phases/keynes_part_ii_phase10i.lean` | `KeynesI.NonCertain` | `propext`, `Classical.choice`, `KeynesI.IProp`, `KeynesI.PrI`, `Quot.sound` |
| `phases/keynes_part_ii_phase10i.lean` | `KeynesI.NonImpossible` | `propext`, `Classical.choice`, `KeynesI.IProp`, `KeynesI.PrI`, `Quot.sound` |
| `phases/keynes_part_ii_phase10k.lean` | `KeynesI.Independent` | `propext`, `Classical.choice`, `KeynesI.IProp`, `KeynesI.PrI`, `KeynesI.iand`, `Quot.sound` |
| `phases/keynes_part_ii_phase10k.lean` | `KeynesI.coef2` | `propext`, `Classical.choice`, `KeynesI.IProp`, `KeynesI.PrI`, `KeynesI.iand`, `Quot.sound` |
| `phases/keynes_part_ii_phase10l.lean` | `KeynesI.Boole58` | `propext`, `Classical.choice`, `KeynesI.Cons`, `KeynesI.IProp`, `KeynesI.PrI`, `KeynesI.iand`, `KeynesI.inot`, `KeynesI.itrue`, `Quot.sound` |
| `phases/keynes_part_ii_phase10l.lean` | `KeynesI_model.Ops.Boole58` | `propext`, `Classical.choice`, `Quot.sound` |
| `phases/keynes_part_ii_phase2.lean` | `Keynes.Irrelevant` | `propext`, `Classical.choice`, `Keynes.Pr`, `Quot.sound` |
| `phases/keynes_part_ii_phase2.lean` | `Keynes.NonCertain` | `propext`, `Classical.choice`, `Keynes.Pr`, `Quot.sound` |
| `phases/keynes_part_ii_phase2.lean` | `Keynes.NonImpossible` | `propext`, `Classical.choice`, `Keynes.Pr`, `Quot.sound` |
| `phases/keynes_part_ii_phase3a.lean` | `Keynes.Independent` | `propext`, `Classical.choice`, `Keynes.Pr`, `Quot.sound` |
| `phases/keynes_part_ii_phase3a.lean` | `Keynes.th_24_1` | `propext`, `Classical.choice`, `Keynes.Pr`, `Keynes.ax_iii_op`, `Keynes.def_IX`, `Quot.sound` |
| `phases/keynes_part_ii_phase3b.lean` | `Keynes.Infl` | `propext`, `Classical.choice`, `Keynes.Pr`, `Quot.sound` |
| `phases/keynes_part_ii_phase6a.lean` | `Keynes.th_14_38_full` | `propext`, `Classical.choice`, `Keynes.Pr`, `Keynes.def_XI`, `Keynes.def_X_left`, `Keynes.def_X_right`, `Quot.sound` |
| `phases/keynes_part_ii_phase6a.lean` | `Keynes.th_24` | `propext`, `Classical.choice`, `Keynes.Pr`, `Keynes.ax_iii_op`, `Keynes.def_IX`, `Quot.sound` |
| `phases/keynes_part_ii_phase6b.lean` | `Keynes.th_13_8_conj` | `propext`, `Classical.choice`, `Keynes.Pr`, `Keynes.ax_range_lo`, `Keynes.def_IX`, `Quot.sound` |
| `phases/keynes_part_ii_phase6b.lean` | `Keynes.th_24` | `propext`, `Classical.choice`, `Keynes.Pr`, `Keynes.ax_iii_op`, `Keynes.def_IX`, `Quot.sound` |
| `phases/keynes_part_ii_phase6c_inconsistency.lean` | `KeynesI_old.itrue_certain` | `propext`, `Classical.choice`, `KeynesI_old.IProp`, `KeynesI_old.PrI`, `KeynesI_old.ax_iii_taut`, `KeynesI_old.iand`, `KeynesI_old.iiff`, `KeynesI_old.inot`, `KeynesI_old.ior`, `KeynesI_old.itrue`, `Quot.sound` |
| `phases/keynes_part_ii_phase6c_inconsistency.lean` | `KeynesI_old.subst_taut` | `propext`, `Classical.choice`, `KeynesI_old.IProp`, `KeynesI_old.PrI`, `KeynesI_old.ax_iii_taut`, `KeynesI_old.def_VIII_i`, `KeynesI_old.def_X_left_i`, `KeynesI_old.def_X_right_i`, `KeynesI_old.iand`, `KeynesI_old.iiff`, `KeynesI_old.inot`, `KeynesI_old.ior`, `KeynesI_old.itrue`, `Quot.sound` |
| `phases/keynes_part_ii_phase6c_inconsistency.lean` | `KeynesI_old.th_12_i` | `propext`, `Classical.choice`, `KeynesI_old.IProp`, `KeynesI_old.PrI`, `KeynesI_old.def_VIII_i`, `KeynesI_old.def_X_left_i`, `KeynesI_old.def_X_right_i`, `KeynesI_old.iand`, `KeynesI_old.iiff`, `Quot.sound` |
| `phases/keynes_part_ii_phase6c_inconsistency.lean` | `KeynesI_old.th_13_1_i` | `propext`, `Classical.choice`, `KeynesI_old.IProp`, `KeynesI_old.PrI`, `KeynesI_old.ax_iii_taut`, `KeynesI_old.def_IX_i`, `KeynesI_old.def_VIII_i`, `KeynesI_old.def_X_left_i`, `KeynesI_old.def_X_right_i`, `KeynesI_old.iand`, `KeynesI_old.iiff`, `KeynesI_old.inot`, `KeynesI_old.ior`, `KeynesI_old.itrue`, `Quot.sound` |
| `phases/keynes_part_ii_phase7g.lean` | `Keynes.th_24` | `propext`, `Classical.choice`, `Keynes.Pr`, `Keynes.ax_iii_op`, `Keynes.def_IX`, `Quot.sound` |
| `phases/keynes_part_ii_phase7i.lean` | `Keynes.coef2` | `propext`, `Classical.choice`, `Keynes.Pr`, `Quot.sound` |
| `phases/keynes_part_ii_phase7i.lean` | `Keynes.th_24` | `propext`, `Classical.choice`, `Keynes.Pr`, `Keynes.ax_iii_op`, `Keynes.def_IX`, `Quot.sound` |
| `phases/keynes_part_ii_phase8a.lean` | `KeynesWeight.c` | `propext`, `Classical.choice`, `Quot.sound` |
| `phases/keynes_part_ii_phase9x.lean` | `KeynesI.IndepGiven` | `propext`, `choice`, `KeynesI.IProp`, `KeynesI.PrI`, `KeynesI.iand`, `KeynesI.itrue`, `Quot.sound` |
| `phases/keynes_part_ii_phase9x.lean` | `KeynesLawOfError.amean` | `propext`, `choice`, `Quot.sound` |
| `phases/keynes_part_iii_phase9a.lean` | `KeynesI.Instances` | `propext`, `Classical.choice`, `KeynesI.IProp`, `KeynesI.PrI`, `KeynesI.iand`, `Quot.sound` |
| `phases/keynes_part_iii_phase9a.lean` | `KeynesI.p` | `propext`, `Classical.choice`, `KeynesI.IProp`, `KeynesI.PrI`, `KeynesI.iand`, `KeynesI.itrue`, `Quot.sound` |
| `phases/keynes_part_iii_phase9a.lean` | `KeynesI.y` | `propext`, `Classical.choice`, `KeynesI.IProp`, `KeynesI.PrI`, `KeynesI.iand`, `KeynesI.itrue`, `Quot.sound` |
| `phases/keynes_part_iii_phase9a.lean` | `Witness_F20_20_Js.p` | `propext`, `Classical.choice`, `Quot.sound` |
| `phases/keynes_part_iii_phase9a.lean` | `Witness_F20_20_Js.y` | `propext`, `Classical.choice`, `Quot.sound` |
| `phases/keynes_part_iii_phase9b.lean` | `KeynesIII.A` | `propext`, `KeynesIII.IProp`, `KeynesIII.Inst`, `KeynesIII.iand`, `KeynesIII.itrue` |
| `phases/keynes_part_iii_phase9b.lean` | `KeynesIII.Abar` | `propext`, `KeynesIII.IProp`, `KeynesIII.Inst`, `KeynesIII.iand`, `KeynesIII.inot`, `KeynesIII.ior`, `KeynesIII.itrue` |
| `phases/keynes_part_iii_phase9c.lean` | `KeynesI.Notes_ii.Def_iii` | `propext`, `Classical.choice`, `Quot.sound` |
| `phases/keynes_part_iii_phase9c.lean` | `KeynesI.Notes_ii.DepForProb` | `propext`, `Classical.choice`, `Quot.sound` |
| `phases/keynes_part_iii_phase9c.lean` | `KeynesI.Notes_ii.LawOfCausation` | `propext`, `Classical.choice`, `Quot.sound` |
| `phases/keynes_part_iii_phase9c.lean` | `KeynesI.Notes_ii.NecCause` | `propext`, `Classical.choice`, `Quot.sound` |
| `phases/keynes_part_iii_phase9c.lean` | `KeynesI.Notes_ii.NecCauseUnder` | `propext`, `Classical.choice`, `Quot.sound` |
| `phases/keynes_part_iii_phase9c.lean` | `KeynesI.Notes_ii.PossNecCause` | `propext`, `Classical.choice`, `Quot.sound` |
| `phases/keynes_part_iii_phase9c.lean` | `KeynesI.Notes_ii.PossNecCauseUnder` | `propext`, `Classical.choice`, `Quot.sound` |
| `phases/keynes_part_iii_phase9c.lean` | `KeynesI.Notes_ii.PossSuffCause` | `propext`, `Classical.choice`, `Quot.sound` |
| `phases/keynes_part_iii_phase9c.lean` | `KeynesI.Notes_ii.PossSuffCauseUnder_src` | `propext`, `Classical.choice`, `Quot.sound` |
| `phases/keynes_part_iii_phase9c.lean` | `KeynesI.Notes_ii.SuffCause` | `propext`, `Classical.choice`, `Quot.sound` |
| `phases/keynes_part_iii_phase9c.lean` | `KeynesI.Notes_ii.SuffCauseUnder` | `propext`, `Classical.choice`, `Quot.sound` |
| `phases/keynes_part_iii_phase9c.lean` | `KeynesI.def_ix` | `propext`, `Classical.choice`, `KeynesI.IProp`, `KeynesI.PrI`, `KeynesI.iand`, `KeynesI.inot`, `Quot.sound` |
| `phases/keynes_part_iii_phase9c.lean` | `KeynesI.def_viii_src` | `propext`, `Classical.choice`, `KeynesI.IProp`, `KeynesI.PrI`, `KeynesI.iand`, `KeynesI.inot`, `Quot.sound` |
| `phases/keynes_part_iii_phase9c.lean` | `KeynesI.dep_for_prob` | `propext`, `Classical.choice`, `KeynesI.IProp`, `KeynesI.PrI`, `KeynesI.iand`, `KeynesI.inot`, `Quot.sound` |
| `phases/keynes_part_iii_phase9c.lean` | `KeynesI.p_0` | `propext`, `Classical.choice`, `KeynesI.IProp`, `KeynesI.Obj_`, `KeynesI.PrI`, `KeynesI.f_`, `KeynesI.gen`, `KeynesI.h_`, `KeynesI.φ_`, `Quot.sound` |
| `phases/keynes_part_iv_phase8a2.lean` | `KeynesCh26.czuberRisk_one` | `propext`, `Classical.choice`, `Quot.sound` |
| `phases/keynes_part_v_phase16c_tchebycheff.lean` | `KeynesXXIXd.th_29_091` | `propext` |

## 数える手順 (この文書を作ったスクリプトの全文)

下は道具の本体 `tools/axiom_base_usage.py` の写しである (同じであることは `check` が確かめる)。冒頭の docstring の 1〜3 を打つ。

```python
#!/usr/bin/env python3
"""axiom_base_usage — phases/ と others/ のすべての定理が乗っている公理の組の型と、矛盾する組への依存、
台帳の行の支えを、ソースの axiom 宣言・#print axioms の出力・台帳から数える (B58; B75 で tools/ に出した)。

使い方 (リポジトリの根で。本体は tools/axiom_base_usage.py。同じ本文を docs/全数台帳/axiom_base_usage.md の
末尾に写してあり、写しが本体と同じであることは下の check が確かめる):
  1. bash tools/check_all.sh            (または phases/・others/ を何群かに分けて回す) → logs/check_<日時>.log
       各群が logs/progress.json を上書きするので、作業前の内容に戻す。
  2. python3 -I -B tools/axiom_base_usage.py dump <作業dir> 1 logs/check_<日時>.log ...   (続けて 1 を 2 に替えてもう 1 回)
       末尾に #print axioms の無い宣言 (台帳の式行が引く定理・def と、矛盾する組をもつファイルの全定理) に
       ついて、ファイルの写しを <作業dir> に置いて末尾に #print axioms を足し、lake env lean にかけた出力を
       check_all の記録と同じ形で <作業dir>/dump1.log・dump2.log に書く (phases/ は変えない; 前景の打ち切りを避けて 2 回に分ける)。
  3. python3 -I -B tools/axiom_base_usage.py render <out.md> logs/check_<日時>.log ... <作業dir>/dump1.log <作業dir>/dump2.log
       同じ宣言が複数の記録に現れたら先に挙げた記録を使う (check_all の記録を先に、dump*.log を後に)。
       dump*.log から読んだ依存は、文書の §6 の表に写す (下の check の水準 logs が使う)。
  作業dir は使い終えたら消す (check_all の段階 [8] は作業ツリー全体を見る)。
検査 (何も書かない。違えば STALE の行を出して終了コード 1。関門 tools/check_all.sh の [9] が呼ぶ):
  python3 -I -B tools/axiom_base_usage.py check <out.md> [logs/check_<日時>.log ...] [<作業dir>/dump1.log <作業dir>/dump2.log]
       渡した記録で決まる範囲を、今の phases/・others/・台帳から作り直した内容と比べる (どの水準でも、末尾の写しが
       本体と同じであることを確かめる):
       static (記録なし、または記録が全ファイルに届かない): 型の定義、表 1 の型・axiom 宣言・文の公理・追加公理・根拠の列、
              矛盾する組をもつファイルの見出し、§3 の部・判定ごとの行数、名前なしの行、略号の扱い、§4・§5 の文。
       logs   (全ファイルの check_all の記録; dump*.log は渡さない): **全文** (「作った元の記録」の行の記録の名前を除く)。
              結論の数、表 1、§2、§3 の集計の列と行の一覧、§5 の「集計」も、渡した記録から作り直して 1 字ずつ比べる。
              ただし、末尾に #print axioms の無い宣言 (§6 の表) の依存は check_all の記録に出ないので、文書の §6 の表の
              第 3 列をそのまま使う。§6 の宣言の集合が、今のファイル・台帳・記録から決まる「写しで問い合わせる宣言」と
              同じであることは確かめる (足りなければ STALE; 余れば全文が合わない)。
       full   (dump*.log も渡し、依存の分からない宣言が無い): 全文。§6 の第 3 列も dump*.log から作り直して比べる。
       関門は引数なしで全体を回したとき logs (その回の記録 1 本)、ファイルを指定して回したとき static で呼ぶ。
       **logs の水準で確かめない部分** (B75 r1 の裁定 5): §6 の表の第 3 列 (末尾に #print axioms の無い宣言の公理の列) だけ。
       これは関門 [1] が取る記録 (各ファイルの末尾の #print axioms の出力) に無く、確かめるには dump がファイルの写しを
       lake env lean にもう一度かける (同じ Lean ファイルを二度回す) ので、関門には入れていない (full は手で打つ)。
       したがって、§6 の宣言の証明を書き換えて依存が変わったのに dump・render をし直さなかった場合、その宣言を引く
       §2 の ‡ の行・§3 の行の別と、それを数えた集計は、関門では古いまま通る。それ以外の食い違いは logs の水準で RED になる。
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
# (B75: 9a・9c は修復版 (Cons の前提つきの ax_iii_taut; def_VIII_i は置かない) に載せ直してあり、型 B でないので外した。
#  render は、T1 の組を挙げたファイルが型 B であること、型 B のファイルがこの表にあることを確かめる)
CONTRA = {
    "phases/keynes_part_ii_phase6c_inconsistency.lean": [({"ax_iii_taut", "def_VIII_i", "def_IX_i"}, "T1")],
    "phases/keynes_part_ii_phase4.lean": [({"Naive.ax_mae_prop"}, "T4")],
}
# 型 B のファイルで、矛盾する組の一部 + 追加公理に依存する定理の内容は、モデル (T2・T6・T7) が追加公理を
# 含まないので決まっていない。迷ったら強い側に倒す: 内容を持たない側に数える (文書の「迷った箇所」)
B_EXTRA_UNDECIDED = True
# 公理の組が無矛盾である根拠 (型 → ファイルごとの根拠の表は TYPE_EVIDENCE)
TYPE_EVIDENCE = {
    "phases/keynes_part_i_phase12a_order.lean": "12a/diagram_full (9 点のモデル)",
    "phases/keynes_part_i_phase13a_irrelevance.lean": "13a/wSys (重み付き有限モデル)",
    "phases/keynes_part_i_phase13b_weight_lines.lean": "T5 (8dp/th_8dp_axiom_layer_model と同じ 2 値のモデル)",
    "phases/keynes_part_i_phase15a_ch05_ch08.lean": "読み: 6c の公理の部分集合 (6c_model/finSys) + KPr := FreqProb … (ax_truth_frequency の右辺) + Deg := Unit",
    "phases/keynes_part_i_phase17_closing.lean": "読み: 記号だけ (文の公理なし)",
    "phases/keynes_part_i_phase19a.lean": "6c_model/finSys (部分集合)",
    "phases/keynes_part_i_phase8dp.lean": "8dp/th_8dp_axiom_layer_model (2 値のモデル)",
    "phases/keynes_part_ii_phase10a.lean": "6c_model/finSys・12b/wSys (同文)",
    "phases/keynes_part_ii_phase10b.lean": "6c_model/finSys・12b/wSys (同文)",
    "phases/keynes_part_ii_phase10c.lean": "6c_model/finSys・12b/wSys (同文)",
    "phases/keynes_part_ii_phase10d.lean": "6c_model/finSys・12b/wSys (同文)",
    "phases/keynes_part_ii_phase10e.lean": "未検査: ax_vii_i (すべての q < r で q/r を値にとる関係) を足した組のモデルはまだ作っていない（未検査） (ファイル冒頭の注も同じ)",
    "phases/keynes_part_ii_phase10f.lean": "6c_model/finSys (部分集合)",
    "phases/keynes_part_ii_phase10g.lean": "6c_model/finSys・12b/wSys (同文)",
    "phases/keynes_part_ii_phase10h.lean": "6c_model/finSys・12b/wSys (同文)",
    "phases/keynes_part_ii_phase10i.lean": "6c_model/finSys (部分集合)",
    "phases/keynes_part_ii_phase10j.lean": "6c_model/finSys (部分集合)",
    "phases/keynes_part_ii_phase10k.lean": "6c_model/finSys (部分集合)",
    "phases/keynes_part_ii_phase10l.lean": "6c_model/finSys (部分集合)",
    "phases/keynes_part_ii_phase10m.lean": "6c_model/finSys・12b/wSys (同文)",
    "phases/keynes_part_ii_phase16a_boole_challenge.lean": "6c_model/finSys・12b/wSys (同文)",
    "phases/keynes_part_ii_phase6c.lean": "6c_model/finSys・12b/wSys",
    "phases/keynes_part_ii_phase6c_skeleton.lean": "T3 (2 値のモデル)",
    "phases/keynes_part_ii_phase9x.lean": "6c_model/finSys (部分集合)",
    "phases/keynes_part_iii_phase18_notation.lean": "読み: 記号だけ (文の公理なし)",
    "phases/keynes_part_iii_phase9a.lean": "6c_model/finSys (部分集合)",
    "phases/keynes_part_iii_phase9b.lean": "9b/finSys (有限の世界の集合と事例の集合の上のモデル; 構造 Sys は ax_iii_all・ax_all_iand を含む文の公理 9 本の写し)",
    "phases/keynes_part_iii_phase9c.lean": "未検査: 追加公理 5 本 (ax_22_*) を足した組のモデルはまだ作っていない（未検査） (9c/finSys_partII は §0 の公理 7 本だけのモデル)",
    "phases/keynes_part_iv_phase19b.lean": "6c_model/finSys (部分集合)",
    "phases/keynes_part_ii_phase6c_inconsistency.lean": "矛盾 (T1; ファイル自身の th_6c_old_inconsistent も)",
    "phases/keynes_part_v_phase14a_bernoulli_premises.lean": "未検査: data の公理 4 本 (ax_data_cons29 ほか) を足した組のモデルはまだ作っていない（未検査） (14a/wSys は公理 13 本だけのモデル)",
    "phases/keynes_part_v_phase14b_bernoulli_analytic.lean": "未検査: 解析の命題 2 本 (局所・積分形の de Moivre–Laplace) を公理に置く",
    "phases/keynes_part_v_phase15b_laplace.lean": "未検査: 解析の命題 1 本 (積分形の de Moivre–Laplace) を公理に置く",
    "phases/keynes_part_v_phase15c_lexis_constructive.lean": "T8 (KnowsFreq := 偽 で ax_statistical_generalisation は空に成り立つ)",
    "phases/keynes_part_v_phase16b_poisson_succession.lean": "未検査: data の公理と解析の命題 (ax_poisson_approx) を足した組のモデルはまだ作っていない（未検査）",
    "phases/keynes_part_v_phase16c_tchebycheff.lean": "未検査: data の公理と解析の命題 (ax_normal_approx) を足した組のモデルはまだ作っていない（未検査）",
    "others/boole/compare_keynes_56.lean": "compare_keynes_56/boole_model (Boole の前提と Keynes の公理 13 本のモデル)",
    # others/ の import つきで自分の公理を置かないファイルの根拠の文は、import したファイルから作る (import_evidence)
    # 型 D (命題の担体) の公理はすべて 7i_model/ext_all_consistent が一つのモデルで満たす (a/h = [a])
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

T1〜T8 は B58 (2026-12-03) の時点のファイルで試した記録で、そのあと試し直していない。9a・9b・9c はそのあと修復版 (`Cons` の前提つき)
の公理に載せ直したので、下の「9a」「9b」「9c」は当時のファイルを指す。今のファイルの型は表 1 のとおりで、型 B のファイルは §2 に挙げたものだけである。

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

T2・T6・T7 により、9a の組 {`ax_iii_taut`, `def_VIII_i`, `def_IX_i`} はどの 1 本を除いてもモデルがある。したがって 9a で 3 本の一部にしか依存しない定理は、
その依存の組にモデルがあり、内容を持つ。9c は追加公理 (§3 の `ax_22_*`) を持ち、T2・T6・T7 のモデルはそれを満たさない (T2・T6 は前提によらない 2 値なので、
`ax_22_10` (x_r/gh = 1) と `ax_22_11` (x_r/…ḡh = 1 − ε、ε > 0) を同時には満たさない; T7 は ε > 0 を満たさない)。

## 5 迷って強い側 (内容を持たない側) に倒した箇所

1 の「9c」と 2 の `th_6c_axioms_inconsistent` は B58 の時点のファイルを指す (上の §4 の注; 今のファイルに宣言として残る矛盾の定理は
6c_inconsistency の `th_6c_old_inconsistent` だけである)。規則そのものは今も同じで、当たる定理の数は下の「集計」に出る。

1. 型 B のファイルで、但し書きなしの `ax_iii_taut` か `def_VIII_i` の一方と、追加公理 (9c の `ax_22_*`) の両方に依存する定理: 矛盾する組の全部には依存しないが、
   その組にモデルが見つかっていない (前提によらない 2 値のモデル T2・T6 は `ax_22_10` と `ax_22_11` を同時に満たせず、前提で値の変わる有限の頻度モデルは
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


def direct_imports(path):
    """path が import する phases/・others/ のファイル (書いてある順)。"""
    out = []
    for m in re.findall(r"^import\s+((?:phases|others)\.\S+)", open(path, encoding="utf-8").read(), re.M):
        out.append(m.replace(".", "/") + ".lean")
    return out


def all_imports(path, seen=None):
    """path が import するファイルを推移的に辿った列 (path 自身は含めない)。"""
    seen = [] if seen is None else seen
    for g in direct_imports(path):
        if g not in seen:
            seen.append(g)
            all_imports(g, seen)
    return seen


def file_label(f, files):
    """文の中でファイルを指す短い名前。phases/ は phase + 接尾辞の最初の成分 (他と重なるときは接尾辞の全部)、others/ は語幹。"""
    stem = os.path.basename(f)[:-5]
    if not f.startswith("phases/") or "phase" not in stem:
        return stem
    suf = stem.split("phase", 1)[-1]
    head = suf.split("_")[0]
    same = [g for g in files if g.startswith("phases/") and "phase" in os.path.basename(g)
            and os.path.basename(g)[:-5].split("phase", 1)[-1].split("_")[0] == head]
    return "phase" + (head if len(same) == 1 else suf)


def import_evidence(f, info, files):
    """others/ の import つきで自分の公理を置かないファイルの根拠の文: import した (推移的) ファイルのうち公理を置くものを挙げる。"""
    deps = [g for g in all_imports(f) if info[g]["axs"]]
    deps = sorted(g for g in deps if g.startswith("phases/")) + [g for g in deps if not g.startswith("phases/")]
    if not deps:
        # import したファイルがどれも公理を置かない (others/tp12/axiom_iii_defs_bridge.lean)
        return "公理なし (import したファイルも公理を置かない)"
    return "公理なし (import した " + "・".join(file_label(g, files) for g in deps) + " の公理に乗る)"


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


# check 用: dump*.log を渡さないとき、末尾に #print axioms の無い宣言の依存を文書の §6 の表から取ったもの
# (ファイル → {宣言の完全名: [公理の完全名]})。render が check_all の記録の後ろに足す
EXTRA_DEPS = {}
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
    need = need_decls(files, D, per)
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
        imports = direct_imports(f)
        if imports:
            # others/ の比較ファイル: import したファイルの公理に、自分の追加公理を足す。型は下で import 先の型から決める
            ty = None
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
        if imports and has_d:
            sys.exit(f"{f} は import つきで、命題の担体の公理も置く (型を人の目で決める)")
        if has_d and ty not in ("D",):
            ty = "D・" + ty
        if f in CONTRA and has_d:
            ty = ty.replace("D", "D★", 1)
        info[f] = {"axs": axs, "frame": frame, "type": ty, "extras": extras, "stmts": len(stmts_i)
                   + sum(1 for n, t in axs if frame[n] == "D" and not is_symbol(t)),
                   "prop_ns": prop_ns, "iprop_ns": iprop_ns, "own_i": bool(stmts_i), "imports": imports}

    def import_type(f, stack=()):
        """import つきのファイルの型: import したファイル (推移的) の型の成分 (「・」で分けたもの; E は除く) を合わせる。
        自分の文の公理があれば、内包の枠の成分に + を付ける。A は A+ があれば A+ に含める。D の成分を先に置く。"""
        if info[f]["type"] is not None:
            return info[f]["type"]
        comps = []
        for g in info[f]["imports"]:
            if g in stack:
                continue
            if g not in info:
                sys.exit(f"{f} が import する {g} が無い")
            for c in import_type(g, stack + (f,)).split("・"):
                if c != "E" and c not in comps:
                    comps.append(c)
        if info[f]["own_i"]:
            if not [c for c in comps if not c.startswith("D")]:
                sys.exit(f"{f} は自分の文の公理を置くが、import 先に内包の枠の公理が無い (型を人の目で決める)")
            comps = [c if c.startswith("D") or c.endswith("+") else c + "+" for c in comps]
            comps = [c for i, c in enumerate(comps) if c not in comps[:i]]
        if "A+" in comps and "A" in comps:
            comps.remove("A")
        comps = [c for c in comps if c.startswith("D")] + [c for c in comps if not c.startswith("D")]
        info[f]["type"] = "・".join(comps) or "E"
        return info[f]["type"]

    for f in files:
        import_type(f)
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


def need_decls(files, D, per):
    """末尾に #print axioms の無い宣言 (dump が写しで問い合わせるもの): ファイル → 完全名の集合。
    台帳の式行が引く宣言 (axiom を除く) と、矛盾する組をもつファイルの全定理のうち、記録 per に無いもの。"""
    need = {}
    for hits in cited(ledger_rows(), files, D).values():
        for f, full, k in hits:
            if k != "axiom" and full not in per.get(f, {}):
                need.setdefault(f, set()).add(full)
    for f in CONTRA:
        for full, k in D[f].items():
            if k in ("theorem", "lemma") and full not in per.get(f, {}):
                need.setdefault(f, set()).add(full)
    return need


def render(out, logs, partial=False):
    """規則: (1) 宣言の依存 = #print axioms の公理の列 (axiom を直に引くときはその公理 1 本)。
    (2) 内容: そのファイルの矛盾する組 (CONTRA) の全部が依存に入っていれば「無」。型 B のファイルで、
        矛盾する組の一部 (ax_iii_taut・def_VIII_i・def_IX_i のどれか) と表 base の外の文の公理 (追加公理) の
        両方に依存するものは、モデル (T2・T6・T7) が追加公理を含まないので決まらない — 強い側に倒して「無?」。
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
    for f, d in EXTRA_DEPS.items():
        for n, deps in d.items():
            per.setdefault(f, {}).setdefault(n, deps)
    info = file_frames(files)
    missing = [f for f in files if f not in per_main]
    if missing and not partial:
        sys.exit("記録に現れないファイル: " + ", ".join(missing))
    for f, sets in CONTRA.items():
        for names, _ in sets:
            for n in names:
                if not any(a == n or a.endswith("." + n) for a, _ in info[f]["axs"]):
                    sys.exit(f"CONTRA の {n} が {f} に axiom として無い")
    # 表 CONTRA が今のファイルに合っているか: T1 の組 (ax_iii_taut を含む) を挙げたファイルは型 B (但し書きなし) で
    # あること、型 B のファイルは表にあること。修復版に載せ直したファイルを表に残すと、無矛盾な組を矛盾と数えてしまう
    for f, sets in CONTRA.items():
        if any("ax_iii_taut" in names for names, _ in sets) and info[f]["type"] != "B":
            sys.exit(f"CONTRA の {f} は型 {info[f]['type']} で、型 B でない (但し書きつきに載せ直したなら表から外す)")
    for f in files:
        if info[f]["type"] == "B" and f not in CONTRA:
            sys.exit(f"型 B の {f} が CONTRA に無い")
    for f in list(TYPE_EVIDENCE) + list(UNVERIFIED_EXTRA):
        if f not in info:
            sys.exit(f"手で決める表の {f} が無い")
    for f in files:
        if info[f]["imports"] and not info[f]["axs"]:
            continue  # 根拠の文は import したファイルから作る (import_evidence)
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
    if nodep and not partial:
        sys.exit("依存の分からない宣言 (dump を先に打つ): " + ", ".join(f"{f}:{n}" for f, n in nodep))
    # check 用 (partial): 記録が足りないとき、どこまで比べられるか (static / logs / full) と、依存の分からない宣言
    need = need_decls(files, D, per) if partial else {}
    global CHECK_STATE
    CHECK_STATE = {"missing": missing, "need": need, "unknown_rows": set(), "counted_rows": set()}
    # §6 の表: 写しで問い合わせる宣言 (check_all の記録だけでは依存の分からないもの) と、その依存 (記録に現れた順)
    need_main = need_decls(files, D, per_main)
    dumped = [(f, n, per[f][n]) for f in files for n in per.get(f, {}) if n in need_main.get(f, ())]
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
        ent = dict(per.get(f, {}))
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
        # check 用 (partial): 写しで問い合わせるはずの宣言は、名前だけを ‡ の行として置く
        lst += [(full, "?", [], [], True) for full in sorted(need.get(f, ()))]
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
        CHECK_STATE["counted_rows"].add(rid)
        if any(j is None for _, j in js):
            # check 用 (partial): 引いた宣言の依存が記録に無い行は、(i)(ii)(iii) の別を比べない
            CHECK_STATE["unknown_rows"].add(rid)
            continue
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
    return ftab, contra_lists, tab, lists, rows, info, per, files, dumped


def write_md(out, logs, res):
    ftab, contra_lists, tab, lists, rows, info, per, files, _ = res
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
    nB1 = [f for f in files if info[f]["type"] == "B′"]
    P(f"4. 矛盾する組をもつファイルは {len(CONTRA)} 本: 型 B の " + "・".join(f"`{os.path.basename(f)[:-5]}`" for f in nB)
      + " と、phase4 の `Naive.ax_mae_prop` (1 本で矛盾)。これら以外に型 B は無い"
      + (" (" + "・".join(f"`{os.path.basename(f)[:-5]}`" for f in nB1) + " は型 B′ で 2 値のモデル T2 がある)" if nB1
         else " (型 B′ のファイルも今は無い)") + "。")
    P("5. 型 A+・E+ の追加公理 (data・解析の命題・`ax_vii_i`) を足した組の無矛盾性は Lean で確かめていない (下の「未検査」の列)。")
    P("")
    logs_s = "、".join(f"`{x}`" for x in sorted({os.path.basename(p) if p.startswith('logs/') else '作業dir/' + os.path.basename(p) for p in logs}))
    n_ph = sum(1 for f in files if f.startswith("phases/"))
    P(f"- 作った元の記録: {logs_s} (phases/ {n_ph} 本・others/ {len(files) - n_ph} 本を check_all にかけた記録; "
      "`dump1.log`・`dump2.log` は末尾に `#print axioms` の無い宣言を写しで問い合わせた記録で、読んだ依存は §6 に写してある。どれも git には入らない)。手順は末尾の「数える手順」。")
    P("- 道具 (`tools/axiom_base_usage.py`) は読み取りだけで、書くのはこの文書だけである (Lean ファイル・台帳・図鑑・summary.csv・README は変えない)。"
      "試した断片 (T1〜T8) はリポジトリに置いていない。関門 [9] は `check` で、この文書が今のファイル・台帳と合っているかを確かめる (比べる範囲は末尾の本文の冒頭)。")
    P("")
    # ---- 型の定義
    P("## 型の定義")
    P("")
    P("| 型 | 公理の組 | 無矛盾か |")
    P("|---|---|---|")
    P("| A | 内包の枠 (IProp, PrI)。`Cons` の前提つきの `ax_iii_taut`・`def_VIII_i` (修復版) を含み、文の公理はすべて phase6c と同文 | 無矛盾 (6c_model/finSys・12b/wSys) |")
    P("| A+ | A に、phase6c に無い文の公理 (追加公理) を足したもの | 追加公理ごとに表の「根拠」 |")
    P("| B | 内包の枠で、`ax_iii_taut` と `def_VIII_i` を両方とも但し書きなしで宣言 (修復前) | **矛盾**: `ax_iii_taut`・`def_VIII_i`・`def_IX_i` の 3 本 (と担体) から False (T1)。3 本の全部に依存する定理は内容を持たない。どの 1 本を除いてもモデルがある (T2・T6・T7) |")
    P("| B′ | 内包の枠で、`def_VIII_i` を但し書きなしで宣言し、`ax_iii_taut` は無く、量化子の確実性の公理 (`ax_iii_all`・`ax_all_iand`、但し書きなし) を置く | 無矛盾 (T2: 命題 = Bool、a/h = [a]、iiff := 連言)。ただしモデルは 2 値 |")
    P("| C | 内包の枠で、`ax_iii_taut` も `def_VIII_i` も無い (Def. IX・Def. X・値域、または記号だけ) | 無矛盾 (6c_model/finSys の部分集合) |")
    P("| C′ | C に、但し書きなしの確実性の公理 (`ax_cert_i`、または `ax_iii_pedantic` と公理としての `th_12_i`) を足したもの (`def_VIII_i` は無い) | 無矛盾 (T3・T5・8dp の 2 値のモデル) |")
    P("| C+ | C に、順序・頻度・統計の前提などの追加公理を足したもの | 表の「根拠」 |")
    P("| D | `Pr : Prop → Prop → ℝ` の枠 (`ax_iii_op`・`ax_iii_true` など) | 無矛盾 (" + D_EVIDENCE + ")。ただし propext と古典論理で a/h ∈ {0, 1} (7i_model/ext_forced、4/th_15_degeneracy) |")
    P("| D★ | D の名前空間に「中間の値をとる命題がある」公理 (`Naive.ax_mae_prop`) | **矛盾**: `ax_mae_prop` **1 本だけ**で False (T4; Prop が 2 値なので a/h は高々 4 値)。`th_15_degeneracy` の公理 (`ax_iii_true`・`def_IX`) は要らない |")
    P("| E | 確率の公理を置かない (実解析・有限モデル・記号の計算だけ) | 公理なし |")
    P("| E+ | 確率の担体を置かず、解析の命題 (de Moivre–Laplace など) を公理に置く | 未検査 (Mathlib に証明が無い) |")
    P("")
    P("「D・X」は、命題の担体 (型 D) の名前空間と、別の名前空間の内包の担体 (型 X) を同じファイルに置くもの "
      "(phase4・7g の `Keynes.Intensional`: `PrI` に値の存在の公理 1 本だけ; 根拠 " + INTENSIONAL_SUB_EVIDENCE + ")。")
    P("")
    P("others/ の import つきのファイルの公理の組は、import したファイル (推移的に辿る) の組に自分の公理を足したもので、"
      "型は import したファイルの型の成分を合わせて書く (型 E は除く。自分の文の公理があれば内包の枠の成分に + を付け、A は A+ があればそれに含める。"
      "例: 「D・C+・A+」は型 D・C+ のファイルと型 A+ のファイルの両方を import する)。")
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
        if inf["imports"] and not inf["axs"]:
            ev = import_evidence(f, info, files)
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
      "内容 **無** = 矛盾する組の全部に依存 (内容を持たない)、**無?** = 組の一部と追加公理に依存し、モデルをまだ作っていないので決まらない (強い側に倒した)、"
      "**有** = 組の一部にしか依存しない (どの 1 本を除いてもモデルがある (T2・T6・T7) ので内容を持つ)。")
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
    if not lists.get("ii"):
        P("なし。")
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


CHECK_STATE = {}
SCRIPT_HEAD = "\n## 数える手順 (この文書を作ったスクリプトの全文)\n"
DUMP_HEAD = "\n## 6 末尾に #print axioms の無い宣言の依存 (写しで問い合わせた記録)\n"
NO_AXIOMS = "(公理に依存しない)"


def dump_table(dumped):
    """§6: 写しで問い合わせた宣言の依存の表 (dump*.log から読んだもの; check の水準 logs はこの表を読み戻して使う)。"""
    o = [DUMP_HEAD,
         f"台帳の式行が引く宣言と、矛盾する組をもつファイルの定理のうち、ファイルの末尾に `#print axioms` の無いもの {len(dumped)} 本 "
         f"({len({f for f, _, _ in dumped})} ファイル) の依存。道具の `dump` が、ファイルの写しの末尾に `#print axioms` を足して `lake env lean` に"
         "かけた出力 (`dump1.log`・`dump2.log`) を写した。",
         "",
         "関門 [9] の `check` (水準 logs) は、関門 [1] の記録 (各ファイルの末尾の `#print axioms` の出力) とこの表から文書の全文を作り直して比べる。"
         "この表の宣言の集合が、今のファイル・台帳から決まるものと同じであることは確かめるが、第 3 列 (公理の列) は関門 [1] の記録に無いので、"
         "確かめずにそのまま使う。第 3 列まで確かめるには、`dump` を打ち直して `check` に `dump1.log`・`dump2.log` も渡す (水準 full; 手で打つ)。",
         "",
         "| ファイル | 宣言 | #print axioms の公理の列 |",
         "|---|---|---|"]
    for f, n, deps in dumped:
        o.append(f"| `{f}` | `{n}` | " + (", ".join(f"`{a}`" for a in deps) if deps else NO_AXIOMS) + " |")
    return "\n".join(o) + "\n"


def parse_dump_table(text):
    """文書の §6 の表を読み戻す: ファイル → {宣言の完全名: [公理の完全名]} (表の順)。"""
    body = text.split(SCRIPT_HEAD, 1)[0]
    out = {}
    if DUMP_HEAD not in body:
        return out
    for ln in body.split(DUMP_HEAD, 1)[1].split("\n"):
        if ln.startswith("| `"):
            c = cells_of(ln)
            out.setdefault(c[0].strip("`"), {})[c[1].strip("`")] = re.findall(r"`([^`]+)`", c[2])
    return out


def full_text(out, logs, partial=False):
    """文書の全文 (書かない)。partial は check 用で、記録が足りなくても止まらない。"""
    res = render(out, logs, partial)
    o = write_md(out, logs, res)
    tail = TRIALS_MD + (
        f"\n集計: 1 に当たる定理 (内容 無?) は {len(UNDECIDED)} 本"
        + (" (" + "、".join(f"`{n}`" for _, n in UNDECIDED) + ")" if UNDECIDED else "")
        + f"。2 で、ファイル自身の矛盾の定理の依存 (Def. X を含む) なら「有」になるが最小の組で「無」とした定理 (Def. X に依存しない) は {len(NOX)} 本"
        + (" (" + "、".join(f"`{os.path.basename(f)[:-5].split('phase')[-1]}/{short(n)}`" for f, n in NOX) + ")" if NOX else "")
        + "。3 で変わる定理は `collapse` だけ (もともと「無」) で、差は 0 本。\n") + dump_table(res[-1])
    src = open(os.path.abspath(__file__), encoding="utf-8").read()
    return ("\n".join(o) + tail + SCRIPT_HEAD + "\n"
            "下は道具の本体 `tools/axiom_base_usage.py` の写しである (同じであることは `check` が確かめる)。冒頭の docstring の 1〜3 を打つ。\n\n"
            "```python\n" + src + "```\n")


def cells_of(line):
    return [c.strip() for c in line.strip().strip("|").split("|")]


def project(text, level):
    """check 用: 文書のうち、水準 level (static / logs) の記録で決まる部分だけを行の列にする。
    返り値: (行の列, 行ID → (ii)・(iii)・none の別; 載っていない行は (i))。"""
    body = text.split(SCRIPT_HEAD, 1)[0]
    out, cls, sec, sub, marked = [], {}, "head", "", []

    def flush():
        # §2 の ‡ の行 (写しで問い合わせた宣言) は、ファイルごとに名前の集合だけを比べる
        if marked:
            out.extend("‡ " + n for n in sorted(marked))
            del marked[:]

    for ln in body.split("\n"):
        if ln.startswith("## "):
            flush()
            sec, sub = ln, ""
            out.append(ln)
            continue
        if ln.startswith("### "):
            flush()
            sub = ln
        if sec == "head":
            if not re.match(r"^(1|2|3)\. |^- 作った元の記録: ", ln):
                out.append(ln)
        elif sec.startswith("## 1 "):
            if level == "static" and ln.startswith("| ") and not ln.startswith("| ファイル"):
                c = cells_of(ln)
                c[5:8] = ["*", "*", "*"]
                ln = " | ".join(c)
            out.append(ln)
        elif sec.startswith("## 2 "):
            if ln.startswith("定理 "):
                continue
            if ln.startswith("| `"):
                if "‡" in cells_of(ln)[0]:
                    marked.append(cells_of(ln)[0].replace(" ‡", ""))
                    continue
                if level == "static":
                    continue
            out.append(ln)  # 見出し (ファイルと矛盾する組) は static でも比べる
        elif sec.startswith("## 3 "):
            if sub.startswith("### (iii) "):
                if ln.startswith("| ") and not ln.startswith(("| 部", "|---")):
                    cls[cells_of(ln)[1]] = "iii"
            elif sub.startswith("### (ii) "):
                m = re.match(r"^- 第 \S+ 部 \(\d+\): (.*)$", ln)
                if m:
                    for rid in m.group(1).split("、"):
                        cls[rid] = "ii"
            elif sub.startswith("### (i) "):
                pass
            elif sub.startswith("### 名前なしの行"):
                if ln and not ln.startswith("###") and ln != "なし。":
                    for x in ln.split("、"):
                        cls[x.split(" ")[0]] = "none"
            elif sub.startswith("### 略号の扱い"):
                out.append(ln)
            elif ln.startswith("| ") and not ln.startswith("| 部"):
                c = cells_of(ln)
                out.append(" | ".join(c if c[1] == "(定・未)" else c[:3]))
            else:
                out.append(ln)
        elif sec.startswith("## 6 "):
            continue  # §6 の表 (写しで問い合わせた宣言) は、全ファイルの記録が無いと宣言の集合も決まらない
        else:
            if not ln.startswith("集計: "):
                out.append(ln)
    flush()
    if level == "static":
        # 記録なしでは ‡ の集合 (末尾に #print axioms の無い宣言) も決まらない
        out = [x for x in out if not x.startswith("‡ ")]
    return out, cls


def first_diff(a, b):
    """行の列 a・b の最初の違い (違う字の前後だけ)。"""
    k = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
    x, y = (a[k] if k < len(a) else "(行なし)"), (b[k] if k < len(b) else "(行なし)")
    c = next((i for i, (p, q) in enumerate(zip(x, y)) if p != q), min(len(x), len(y)))
    lo = max(0, c - 30)
    return f"文書「{x[lo:c + 40]}」 / 作り直し「{y[lo:c + 40]}」"


def do_check(out, logs):
    """書かずに比べる。違えば STALE の行を出して 1 を返す。"""
    old = open(out, encoding="utf-8", newline="").read() if os.path.exists(out) else ""
    has_dump = any(os.path.basename(p).startswith("dump") for p in logs)
    EXTRA_DEPS.clear()
    if logs and not has_dump:
        # 関門の呼び方: 末尾に #print axioms の無い宣言の依存は、文書の §6 の表から取る (冒頭の「logs」)
        EXTRA_DEPS.update(parse_dump_table(old))
    new = full_text(out, logs, partial=True)
    missing, need = CHECK_STATE["missing"], CHECK_STATE["need"]
    level = "static" if missing else ("full" if has_dump and not need else "logs")
    whole = not missing and not need  # 全文を作り直せた
    bad = []
    src = open(os.path.abspath(__file__), encoding="utf-8").read()
    emb = old.split(SCRIPT_HEAD, 1)[-1]
    emb = emb.split("```python\n", 1)[-1]
    if not emb.endswith("```\n") or emb[:-len("```\n")] != src:
        bad.append("末尾の写しが tools/axiom_base_usage.py の本文と違う")
    if whole:
        norm = lambda t: re.sub(r"(?m)^- 作った元の記録: .*? \(phases/", "- 作った元の記録: (phases/", t)
        if norm(old) != norm(new):
            bad.append("全文が違う (最初の違い: " + first_diff(norm(old).split("\n"), norm(new).split("\n")) + ")")
    else:
        if not missing:
            names = sorted(f"{os.path.basename(f)[:-5]}:{n}" for f, ns in need.items() for n in ns)
            bad.append(f"依存の分からない宣言が {len(names)} 本ある ("
                       + ("dump*.log に無い" if has_dump else "文書の §6 の表に無い; dump を打って render し直す") + "): "
                       + "、".join(names[:8]) + (f" ほか {len(names) - 8} 本" if len(names) > 8 else ""))
        (a, ca), (b, cb) = project(old, level), project(new, level)
        if a != b:
            bad.append(f"{level} の水準で比べる部分が違う (最初の違い: " + first_diff(a, b) + ")")
        counted, unknown = CHECK_STATE["counted_rows"], CHECK_STATE["unknown_rows"]
        gone = sorted(r for r in ca if r not in counted)
        if gone:
            bad.append("§3 の一覧に、今の台帳で判定が ✓ ≈ ✎ 外 の式行でない行がある: " + "、".join(gone[:8]))
        diff = sorted(r for r in counted - unknown if ca.get(r, "i") != cb.get(r, "i"))
        if diff:
            bad.append("§3 の行の (i)(ii)(iii) の別が違う: " + "、".join(f"{r} (文書 {ca.get(r, 'i')} / 作り直し {cb.get(r, 'i')})" for r in diff[:8])
                       + (f" ほか {len(diff) - 8} 行" if len(diff) > 8 else ""))
    for x in bad:
        print("STALE", out + ":", x, "(tools/axiom_base_usage.py の冒頭の手順で作り直す)")
    print(f"axiom_base_usage: check level={level}",
          "text=" + ("whole" if whole else "part"),
          "dump=" + ("logs" if has_dump else f"document({sum(len(d) for d in EXTRA_DEPS.values())})" if EXTRA_DEPS else "none"),
          f"rows={len(CHECK_STATE['counted_rows']) - len(CHECK_STATE['unknown_rows'])}/{len(CHECK_STATE['counted_rows'])}",
          f"STALE={len(bad)}" if bad else "match")
    return 1 if bad else 0


def main():
    a = sys.argv[1:]
    if a and a[0] == "dump":
        do_dump(a[1], a[2], a[3:])
        return
    if a and a[0] == "render":
        out, logs = a[1], a[2:]
        text = full_text(out, logs)
        with open(out, "w", encoding="utf-8", newline="") as fh:
            fh.write(text)
        print("written", out)
        return
    if a and a[0] == "check" and len(a) >= 2:
        sys.exit(do_check(a[1], a[2:]))
    sys.exit(__doc__)


if __name__ == "__main__":
    main()
```
