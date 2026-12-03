/-
# Keynes (1921) *A Treatise on Probability* Part III — Lean 4 Phase 9b
#
# 第 XIX 章「類推による議論の本性」(1921 年 Macmillan 初版 folio 222–232)
# §4 の不等式連鎖 (本章で唯一の "This proves") と、表示式として印刷された記法。
#
# ## 基準
#   1921 年初版の頁画像のみ。台帳 (docs/全数台帳/ch19.md) の既存行番号 #n を
#   定理名 th_19_<n> に用いる (原著の第 XIX 章には式番号がない)。
#
# ## キャリアと公理群 (2026-12、B60 で修復版へ載せ直し)
#   第III部は内包キャリア (IProp, PrI) に載せる。`Prop → Prop → ℝ` 型の確率関係は
#   用いない (CLAUDE.md 不変条件 3)。
#   冒頭の公理群は、phase6c の **修復版** (B09、2026-10-20: 公理 (i) の但し書き
#   「h is not an inconsistent conjunction」(folio 135) を整合性述語 `Cons` で写した
#   もの) の写しである。正本は phases/keynes_part_ii_phase10b.lean の冒頭。
#   本ファイルの初版 (2026-10) は修復前の写し (但し書きなしの `def_VIII_i`) を
#   置いていたが、2026-12 に修復版へ載せ直した。写したのは本ファイルが使う公理だけ:
#   Def. IX・X (左右)・範囲・Ax.(iii) の深い埋め込み (`ax_iii_taut`、但し書き付き)・
#   `cons_of_pos`。Def. VIII (但し書き付き双条件) は写していない: Th.(12) は phase6c の
#   短い経路 (th_12_i_short、Def. IX・X と Ax.(iii) だけ) で証明でき、phase9a の
#   載せ直し (B59) と同じ扱いにした。Def. XI、`cons_true`、`cons_of_pos_src`、
#   `cons_iff_taut` も使わないので写していない。
#
#   第 XIX 章の一般化 g(φ, f) は「φ(x) が真であるすべての x について f(x) が真」
#   (folio 222) なので、内包キャリアに全称量化子 iall を一本追加し、その上で
#   Ax.(iii) を量化子の内側へ拡張する (ax_iii_all) とともに、∀ が連言と可換である
#   こと (ax_all_iand) を置く。どちらも「(…)/h = 1」という、前提 h の下での確実性の
#   主張なので、公理 (i) により h が整合な範囲でしか述べられない。したがって
#   ax_iii_taut と同じく `Cons h →` の但し書きを付ける (判断の理由は各公理の注記)。
#   修復前の形 (但し書きなし) の ax_iii_all・ax_all_iand と、但し書きなしの
#   def_VIII_i を合わせても False は出ない (退化した項モデルが存在する: §D.1)。
#   但し書きは、矛盾を避けるためではなく、公理 (i) の文言に合わせるために付ける。
#
# ## 収録
#   A. 記法 (印刷された表示式を定義として写す)
#      folio 223     A_{a₁…aₙ}(φ)                    (台帳 #7, 脚注 #8)
#      folio 224     Ā_{a₁…aₙ}(φ′)                   (#9, 脚注 #10)
#      folio 222     g(φ, f)                          (#2)
#      folio 227     g(φ,f) / A(φφ₁f)                 (#26)
#      folio 228     g(φ,f) / A(φφ₁f) Ā(φ′)            (#29)
#      folio 229     g(φ,f) / A(φφ₁f) Ā(φ′) Π{A(ψ_k)}  (#32; folio 231 #42 と同形)
#      folio 229     A_{b}(_bφ _bφ₁ _bf) Ā_{b}(_bφ′) Π{A_{b}(_bψ_k)}   (#34)
#      folio 230     一般式 g(φ,f) / Π_{a,b…}{…} Π{…}  (#35; 誤植あり、下記)
#      folio 230     A_{a′}(_{a′}φ _{a′}f̄)            (#38)
#   B. §4 の連鎖 (folio 225)。但し書き `Cons h` を各定理の前提に置く。この但し書きは
#      公理 (i) の文言「h is not an inconsistent conjunction」(folio 135) から来る。
#      Cons h を外した形が修復版の公理から出ないことは示していない (反例モデル未構成)。
#      #16  g(φ₁,f)/h = g(φ₁φ₂,f).g(φ₁φ̄₂,f)/h ≤ g(φ,f)/h       印刷どおり証明
#      #17  g(φ,f)/h = g(φ,f₁f₂)/h = g(φf₁,f₂)/h . g(φ,f₁)/h ≤ g(φ,f₁)/h
#           第 2 行は印刷どおりでは導出不能 (反例モデル)。第 1 因子の条件に
#           g(φ,f₁) を補った形 g(φf₁,f₂)/g(φ,f₁)h . g(φ,f₁)/h で証明。
#      #18  g(φ,f₁)/h ≥ g(φ,f)/h ≥ g(φ₁,f)/h                   証明
#   C. 形式化の境界の記録 (§5–§11): 定理にしない主張と、要る原理をコメントで列挙。
#   D. 公理群の検査 (2026-12 追加)
#      D.1 修復前の公理群 (但し書きなし) から False は出ない: 退化した項モデル。
#      D.2 修復版の公理群の有限モデル (世界集合・事例集合は任意の有限型) と、
#          §B の反例モデル (16 世界・3 事例、2 世界・1 事例) がその事例であること。
#          印刷形 #17 第 2 行が修復版の公理群から導けないことを Lean 内部の定理
#          printed_17_not_derivable として残す。
#
# ## 印刷上の注記
#   folio 230 の一般式は負の類推の項を `Ā_{a₁…aₙ}(_aφ¹)` (上付き 1) と印刷している。
#   folio 227–229 の対応する項はすべて `φ′` (プライム) なので `_aφ′` の誤植とみる。
#   本ファイルの定義は φ′ の読みで書き、印刷形はコメントに残す (下記 §9)。
#
# ## phase18_notation との関係
#   phases/keynes_part_iii_phase18_notation.lean は本ファイルの結合子・量化子・
#   g(φ, f) を同一の宣言として再掲する。それらの宣言の形は本載せ直しで変えていない
#   (追加したのは `Cons`・`iiff`・`itrue` を使う公理と定理だけ)。
#
# ## 実行方法
#   lake env lean phases/keynes_part_iii_phase9b.lean
-/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace KeynesIII

/-! ## 内包的キャリアと結合子 (phase6c 修復版と同一) -/

axiom IProp : Type
axiom iand : IProp → IProp → IProp
axiom ior  : IProp → IProp → IProp
axiom inot : IProp → IProp
axiom iiff : IProp → IProp → IProp
axiom itrue : IProp

axiom PrI : IProp → IProp → ℝ

/-- 整合性述語 `Cons h`: 「h は矛盾する連言でない」(folio 135、公理 (i))。
確率関係 a/h は Cons h のときに存在する。PrI は全域関数なので、Cons h でない h に
対する PrI の値は公理群が拘束しない (phase6c 修復版と同一)。 -/
axiom Cons : IProp → Prop

/-! ## Keynes 操作公理群 (内包版、phase6c 修復版 = phase10b 冒頭の写し) -/

axiom def_IX_i (p q h : IProp) :
    PrI (iand p (inot q)) h + PrI (iand p q) h = PrI p h
axiom def_X_left_i (p q h : IProp) :
    PrI (iand p q) h = PrI p (iand q h) * PrI q h
axiom def_X_right_i (p q h : IProp) :
    PrI (iand p q) h = PrI q (iand p h) * PrI p h
axiom ax_range_lo_i (p h : IProp) : 0 ≤ PrI p h
axiom ax_range_hi_i (p h : IProp) : PrI p h ≤ 1

/-! ## 深い埋め込み: 構文・評価・トートロジー (phase6c と同一) -/

inductive Form : Type where
  | var  : ℕ → Form
  | tru  : Form
  | fls  : Form
  | conj : Form → Form → Form
  | disj : Form → Form → Form
  | neg  : Form → Form
  | iffF : Form → Form → Form

def evalB (v : ℕ → Bool) : Form → Bool
  | .var n    => v n
  | .tru      => true
  | .fls      => false
  | .conj f g => evalB v f && evalB v g
  | .disj f g => evalB v f || evalB v g
  | .neg f    => !(evalB v f)
  | .iffF f g => evalB v f == evalB v g

/-- 論証的トートロジー: すべての真理値割当で真。 -/
def Taut (f : Form) : Prop := ∀ v : ℕ → Bool, evalB v f = true

noncomputable def interp (env : ℕ → IProp) : Form → IProp
  | .var n    => env n
  | .tru      => itrue
  | .fls      => inot itrue
  | .conj f g => iand (interp env f) (interp env g)
  | .disj f g => ior (interp env f) (interp env g)
  | .neg f    => inot (interp env f)
  | .iffF f g => iiff (interp env f) (interp env g)

/-- **Ax.(iii) の本体、但し書き付き** (phase6c 修復版と同一): 論証的トートロジーの
任意の解釈は、**整合な**証拠の下で確実 (folio 135)。 -/
axiom ax_iii_taut (f : Form) (env : ℕ → IProp) (h : IProp) :
    Cons h → Taut f → PrI (interp env f) h = 1

/-- Def. VI の逆向き ((10) folio 140 の用法、phase6c 修復版と同一): a/h ≠ 0 かつ
h 整合ならば ah 整合。 -/
axiom cons_of_pos (a h : IProp) : PrI a h ≠ 0 → Cons h → Cons (iand a h)

/-! ## 第III部のための拡張: 事例の領域と全称量化子 -/

/-- 事例 (instances) の領域。第 XIX 章の a₁ … aₙ, b₁ … b_m はこの型の要素。 -/
axiom Inst : Type

/-- 命題関数 (propositional function) φ(x)。 -/
abbrev PFun : Type := Inst → IProp

/-- 内包的全称量化子: iall P は「すべての x について P(x)」。 -/
axiom iall : (Inst → IProp) → IProp

/-- **Ax.(iii) の量化子内側への拡張、但し書き付き**: 行列がトートロジー的に同値な
二つの全称命題は、**整合な**証拠の下で確実に同値。ax_iii_taut と同じ原理を、
各事例 x ごとの代入 env x に対して述べたもの。
但し書き `Cons h` の判断: 結論は「(…)/h = 1」という前提 h の下での確率の主張で
あり、公理 (i) (folio 135) により h が矛盾する連言でないときにしか存在しない。
ax_iii_taut が但し書きを持つ以上、その拡張も同じ範囲に限る。なお但し書きなしの形を
但し書きなしの def_VIII_i と合わせても False は導けない (§D.1 の項モデル) ので、
但し書きは矛盾の回避のためではなく公理 (i) の文言に合わせるためのものである。 -/
axiom ax_iii_all (F G : Form) (env : Inst → ℕ → IProp) (h : IProp) :
    Cons h → Taut (Form.iffF F G) →
    PrI (iiff (iall fun x => interp (env x) F) (iall fun x => interp (env x) G)) h = 1

/-- **∀ と連言の可換性、但し書き付き**: ∀x (P x . Q x) と (∀x P x) . (∀x Q x) は
**整合な**証拠の下で確実に同値。但し書き `Cons h` の判断は ax_iii_all と同じ
(前提 h の下での確実性の主張なので、公理 (i) の範囲に限る)。 -/
axiom ax_all_iand (P Q : Inst → IProp) (h : IProp) :
    Cons h →
    PrI (iiff (iall fun x => iand (P x) (Q x)) (iand (iall P) (iall Q))) h = 1

/-! ## 移植定理 (phase6c 修復版の再掲) -/

/-- True の確実性 (但し書き `Cons h`)。 -/
theorem itrue_certain (h : IProp) (hc : Cons h) : PrI itrue h = 1 :=
  ax_iii_taut Form.tru (fun _ => itrue) h hc (fun _ => rfl)

theorem true_conj (a h : IProp) (hc : Cons h) : PrI (iand itrue a) h = PrI a h := by
  have hr := def_X_left_i itrue a h
  by_cases ha : PrI a h = 0
  · rw [ha, mul_zero] at hr
    rw [hr, ha]
  · have hca : Cons (iand a h) := cons_of_pos a h ha hc
    rw [itrue_certain (iand a h) hca, one_mul] at hr
    exact hr

/-- (1) a/h + ā/h = 1 (folio 139、但し書き `Cons h`)。 -/
theorem th_13_1_i (a h : IProp) (hc : Cons h) : PrI a h + PrI (inot a) h = 1 := by
  have step := def_IX_i itrue a h
  rw [true_conj (inot a) h hc, true_conj a h hc, itrue_certain h hc] at step
  linarith

theorem taut_neg_zero (f : Form) (env : ℕ → IProp) (h : IProp) (hc : Cons h)
    (ht : Taut (Form.neg f)) : PrI (interp env f) h = 0 := by
  have h1 : PrI (inot (interp env f)) h = 1 := ax_iii_taut (Form.neg f) env h hc ht
  have h2 := th_13_1_i (interp env f) h hc
  linarith

theorem conj_neg_cert_zero (x E h : IProp) (hc : Cons h) (hE : PrI E h = 1) :
    PrI (iand x (inot E)) h = 0 := by
  have h1 := th_13_1_i E h hc
  have hnE : PrI (inot E) h = 0 := by linarith
  rw [def_X_left_i x (inot E) h, hnE, mul_zero]

/-- **Th.(12) 内包版** (folio 141: 「If (a≡b)/h = 1, a/h = b/h」)、phase6c 修復版の
短い経路 (th_12_i_short) の写し。但し書き `Cons h` は公理 (i) の姿。
(b ∧ ¬a)/h = 0 と (a ∧ ¬b)/h = 0 を (1) と Ax.(iii) から得たあと、Def. IX・X の 4 式で
ab/h = ba/h = a/(bh) · b/h となり a/h = b/h。Def. VIII (交差確実性) は使わない。
修復前の本ファイルは但し書きなしの Def. VIII だけで証明していた。 -/
theorem th_12_i (a b h : IProp) (hc : Cons h) (hcert : PrI (iiff a b) h = 1) :
    PrI a h = PrI b h := by
  -- (b ∧ ¬a)/h = 0: (b ∧ ¬a) ∧ (a≡b) は矛盾
  have hba : PrI (iand b (inot a)) h = 0 := by
    have s := def_IX_i (iand b (inot a)) (iiff a b) h
    have z1 := conj_neg_cert_zero (iand b (inot a)) (iiff a b) h hc hcert
    have z2 : PrI (iand (iand b (inot a)) (iiff a b)) h = 0 :=
      taut_neg_zero
        (Form.conj (Form.conj (Form.var 1) (Form.neg (Form.var 0)))
          (Form.iffF (Form.var 0) (Form.var 1)))
        (fun n => match n with | 0 => a | _ => b) h hc
        (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])
    linarith
  -- (a ∧ ¬b)/h = 0: 対称
  have hab : PrI (iand a (inot b)) h = 0 := by
    have s := def_IX_i (iand a (inot b)) (iiff a b) h
    have z1 := conj_neg_cert_zero (iand a (inot b)) (iiff a b) h hc hcert
    have z2 : PrI (iand (iand a (inot b)) (iiff a b)) h = 0 :=
      taut_neg_zero
        (Form.conj (Form.conj (Form.var 0) (Form.neg (Form.var 1)))
          (Form.iffF (Form.var 0) (Form.var 1)))
        (fun n => match n with | 0 => a | _ => b) h hc
        (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> simp [evalB, h0, h1])
    linarith
  -- Def. IX・X の 4 式で閉じる
  have e1 := def_IX_i a b h
  have e2 := def_IX_i b a h
  have e3 := def_X_left_i a b h
  have e4 := def_X_right_i b a h
  linarith

/-- 量化子の内側での認証代入: 行列がトートロジー的に同値なら、整合な証拠の下で
確率は等しい。 -/
theorem subst_all (F G : Form) (env : Inst → ℕ → IProp) (h : IProp) (hc : Cons h)
    (ht : Taut (Form.iffF F G)) :
    PrI (iall fun x => interp (env x) F) h = PrI (iall fun x => interp (env x) G) h :=
  th_12_i _ _ h hc (ax_iii_all F G env h hc ht)

/-- ∀ の連言分配 (確率等式の形、整合な証拠の下で)。 -/
theorem pr_all_iand (P Q : Inst → IProp) (h : IProp) (hc : Cons h) :
    PrI (iall fun x => iand (P x) (Q x)) h = PrI (iand (iall P) (iall Q)) h :=
  th_12_i _ _ h hc (ax_all_iand P Q h hc)

/-- 連言の確率は左の連言肢の確率を超えない: Def.X (右形) と範囲原理から。
「a が b を含意するならば a/h ≤ b/h」の、本章で要る形。但し書き不要。 -/
theorem pr_conj_le_left_i (p q h : IProp) : PrI (iand p q) h ≤ PrI p h := by
  have hx := def_X_right_i p q h
  have h1 := ax_range_hi_i q (iand p h)
  have h0 := ax_range_lo_i p h
  rw [hx]
  nlinarith

/-- 連言の確率は右の連言肢の確率を超えない: Def.X (左形) と範囲原理から。但し書き不要。 -/
theorem pr_conj_le_right_i (p q h : IProp) : PrI (iand p q) h ≤ PrI q h := by
  have hx := def_X_left_i p q h
  have h1 := ax_range_hi_i p (iand q h)
  have h0 := ax_range_lo_i q h
  rw [hx]
  nlinarith

/-! ## A. 記法 — 命題関数の結合 -/

/-- φψ : 命題関数の連言 (folio 225 の φ₁φ₂, f₁f₂, φf₁ など)。 -/
noncomputable def pand (φ ψ : PFun) : PFun := fun x => iand (φ x) (ψ x)

/-- φ̄ : 命題関数の否定 (folio 225 の φ̄₂、folio 230 の f̄)。 -/
noncomputable def pnot (φ : PFun) : PFun := fun x => inot (φ x)

infixr:35 " ∧ₚ " => pand
prefix:max "¬ₚ" => pnot

/-- **g(φ, f)** (folio 222, 台帳 #2): 「φ(x) が真であるすべての x の値について
f(x) が真」。本章の一般化 (generalisation)。 -/
noncomputable def g (φ f : PFun) : IProp := iall fun x => ior (inot (φ x)) (f x)

/-- **A_{a₁…aₙ}(φ)** (folio 223, 台帳 #7)。脚注 (#8) のとおり
`A_{a₁…aₙ}(φ) ≡ φ(a₁) . φ(a₂) … φ(aₙ)` と定める (事例の有限連言)。
空列は確実命題 itrue とする (原著は n ≥ 1 のみを扱う)。 -/
noncomputable def A : List Inst → PFun → IProp
  | [],        _ => itrue
  | [x],       φ => φ x
  | x :: rest, φ => iand (φ x) (A rest φ)

/-- 有限選言 Σ_{x=a_r}^{x=a_s} φ(x) (folio 224 脚注)。 -/
noncomputable def Sig : List Inst → PFun → IProp
  | [],        _ => inot itrue
  | [x],       φ => φ x
  | x :: rest, φ => ior (φ x) (Sig rest φ)

/-- **Ā_{a₁…aₙ}(φ′)** (folio 224, 台帳 #9)。脚注 (#10) のとおり
`Ā(φ′) ≡ Σ_{x=a_r}^{x=a_s} φ′(x) . Σ_{x=a_r′}^{x=a_s′} \overline{φ′(x)}`:
ある範囲 a_r…a_s のどれかで φ′ が真、かつ別の範囲 a_r′…a_s′ のどれかで φ′ が偽。
本文 (§2) の読み「少なくとも一つの事例で真、少なくとも一つで偽」は
両範囲を全事例列にとった特殊な場合。 -/
noncomputable def Abar (rs rs' : List Inst) (φ' : PFun) : IProp :=
  iand (Sig rs φ') (Sig rs' (¬ₚ φ'))

/-- 補助 (rfl)。脚注 (folio 223) の形が定義から直ちに出ること: 事例 3 個の場合。 -/
theorem A_three (a₁ a₂ a₃ : Inst) (φ : PFun) :
    A [a₁, a₂, a₃] φ = iand (φ a₁) (iand (φ a₂) (φ a₃)) := rfl

/-- 補助 (rfl)。脚注 (folio 224) の形: 範囲 a_r…a_s = [a₁, a₂], a_r′…a_s′ = [a₂, a₃] の場合。 -/
theorem Abar_example (a₁ a₂ a₃ : Inst) (φ' : PFun) :
    Abar [a₁, a₂] [a₂, a₃] φ'
      = iand (ior (φ' a₁) (φ' a₂)) (ior (inot (φ' a₂)) (inot (φ' a₃))) := rfl

/-! ## B. §4 の不等式連鎖 (folio 225)

各定理の前提 `hc : Cons h` は、公理 (i) の文言「h is not an inconsistent conjunction」
(folio 135) から来る但し書きである。Keynes が §4 で明示する条件は g(φ₁,φ₂)/h ≠ 1、
g(f₁,f₂)/h ≠ 1 (#13, #14) で、本ファイルの公理からはどちらも h 自身の整合性を
導かない (cons_of_pos は Cons h を前提にして Cons (ah) を出す向き) ので、但し書きを
そのまま各定理の前提に置く。Cons h を外した形が修復版の公理から出ないこと
(Cons h の必要性) は示していない: そのための反例モデルは未構成である。 -/

/-- 変数 0 := φ₁, 1 := φ₂, 2 := f。 -/
noncomputable def env3 (φ₁ φ₂ f : PFun) (x : Inst) : ℕ → IProp :=
  fun n => match n with
    | 0 => φ₁ x
    | 1 => φ₂ x
    | _ => f x

/-- **folio 225 第 1 ブロック (台帳 #16) 印刷形**:
`g(φ₁, f)/h = g(φ₁φ₂, f) . g(φ₁φ̄₂, f)/h ≤ g(φ, f)/h`  (φ ≡ φ₁φ₂)。
等式: 行列 (φ₁ ⊃ f) と (φ₁φ₂ ⊃ f).(φ₁φ̄₂ ⊃ f) のトートロジー的同値を
量化子の内側で代入し (ax_iii_all)、∀ を連言に分配する (ax_all_iand)。
不等式: 連言 ≤ 連言肢 (Def.X + 範囲原理)。
前提について: 印刷は #13 g(φ₁,φ₂)/h ≠ 1、#14 g(f₁,f₂)/h ≠ 1、#15 φ ≡ φ₁φ₂ を
前提に置くが、本定理は #13, #14 を仮定に置かず落としている (#13, #14 なしで、
但し書き Cons h の下で成立するので、その点で印刷より強い)。#15 は φ を φ₁ ∧ₚ φ₂ と
書くことで定義的に展開した。但し書き `Cons h` (公理 (i) の文言、folio 135) は
2026-12 の載せ直しで足した。 -/
theorem th_19_16_src (φ₁ φ₂ f : PFun) (h : IProp) (hc : Cons h) :
    PrI (g φ₁ f) h = PrI (iand (g (φ₁ ∧ₚ φ₂) f) (g (φ₁ ∧ₚ ¬ₚ φ₂) f)) h ∧
    PrI (iand (g (φ₁ ∧ₚ φ₂) f) (g (φ₁ ∧ₚ ¬ₚ φ₂) f)) h ≤ PrI (g (φ₁ ∧ₚ φ₂) f) h := by
  -- 行列の同値: (¬φ₁ ∨ f) ↔ ((¬(φ₁∧φ₂) ∨ f) ∧ (¬(φ₁∧¬φ₂) ∨ f))
  have e1 : PrI (g φ₁ f) h
      = PrI (iall fun x => iand (ior (inot (iand (φ₁ x) (φ₂ x))) (f x))
                                 (ior (inot (iand (φ₁ x) (inot (φ₂ x)))) (f x))) h :=
    subst_all
      (Form.disj (Form.neg (Form.var 0)) (Form.var 2))
      (Form.conj (Form.disj (Form.neg (Form.conj (Form.var 0) (Form.var 1))) (Form.var 2))
                 (Form.disj (Form.neg (Form.conj (Form.var 0) (Form.neg (Form.var 1)))) (Form.var 2)))
      (env3 φ₁ φ₂ f) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
            simp [evalB, h0, h1, h2])
  have e2 := pr_all_iand
      (fun x => ior (inot (iand (φ₁ x) (φ₂ x))) (f x))
      (fun x => ior (inot (iand (φ₁ x) (inot (φ₂ x)))) (f x)) h hc
  refine ⟨?_, ?_⟩
  · rw [e1]; exact e2
  · exact pr_conj_le_left_i _ _ h

/-- 変数 0 := φ, 1 := f₁, 2 := f₂。 -/
noncomputable def env3' (φ f₁ f₂ : PFun) (x : Inst) : ℕ → IProp :=
  fun n => match n with
    | 0 => φ x
    | 1 => f₁ x
    | _ => f₂ x

/-- 補題: g(φ, f₁f₂) ≡ g(φf₁, f₂) . g(φ, f₁) の確率等式 (§5 冒頭で Keynes が
「積として表せる」と述べる根拠)。但し書き `Cons h`。 -/
theorem pr_g_concl_split (φ f₁ f₂ : PFun) (h : IProp) (hc : Cons h) :
    PrI (g φ (f₁ ∧ₚ f₂)) h = PrI (iand (g (φ ∧ₚ f₁) f₂) (g φ f₁)) h := by
  have e1 : PrI (g φ (f₁ ∧ₚ f₂)) h
      = PrI (iall fun x => iand (ior (inot (iand (φ x) (f₁ x))) (f₂ x))
                                 (ior (inot (φ x)) (f₁ x))) h :=
    subst_all
      (Form.disj (Form.neg (Form.var 0)) (Form.conj (Form.var 1) (Form.var 2)))
      (Form.conj (Form.disj (Form.neg (Form.conj (Form.var 0) (Form.var 1))) (Form.var 2))
                 (Form.disj (Form.neg (Form.var 0)) (Form.var 1)))
      (env3' φ f₁ f₂) h hc
      (by intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
            simp [evalB, h0, h1, h2])
  rw [e1]
  exact pr_all_iand
    (fun x => ior (inot (iand (φ x) (f₁ x))) (f₂ x))
    (fun x => ior (inot (φ x)) (f₁ x)) h hc

/-- **folio 225 第 2 ブロック (台帳 #17)、第 1 因子の条件を補った形**:
`g(φ, f)/h = g(φ, f₁f₂)/h = g(φf₁, f₂)/g(φ,f₁)h . g(φ, f₁)/h ≤ g(φ, f₁)/h`  (f ≡ f₁f₂)。
第 1 の等式は f ≡ f₁f₂ (定義)。第 2 の等式は上の補題と乗法定理 Def.X (左形)。
不等式は第 1 因子 ≤ 1 と第 2 因子 ≥ 0 (範囲原理)。但し書き `Cons h` (公理 (i))。
第 1 因子の前提 g(φ,f₁)h の整合性は要らない (Def.X 左形に但し書きはない)。 -/
theorem th_19_17 (φ f₁ f₂ : PFun) (h : IProp) (hc : Cons h) :
    PrI (g φ (f₁ ∧ₚ f₂)) h
        = PrI (g (φ ∧ₚ f₁) f₂) (iand (g φ f₁) h) * PrI (g φ f₁) h ∧
    PrI (g (φ ∧ₚ f₁) f₂) (iand (g φ f₁) h) * PrI (g φ f₁) h ≤ PrI (g φ f₁) h := by
  have e := pr_g_concl_split φ f₁ f₂ h hc
  have hx := def_X_left_i (g (φ ∧ₚ f₁) f₂) (g φ f₁) h
  have h1 := ax_range_hi_i (g (φ ∧ₚ f₁) f₂) (iand (g φ f₁) h)
  have h0 := ax_range_lo_i (g φ f₁) h
  refine ⟨by rw [e, hx], ?_⟩
  nlinarith

/-- **folio 225 第 2 ブロック第 2 行、印刷どおりの形** `g(φ,f)/h = g(φf₁,f₂)/h . g(φ,f₁)/h`
が成り立つための必要十分条件: g(φ,f₁)/h = 0 であるか、または g(φf₁,f₂) が
h に相対して g(φ,f₁) から無関連 (独立) であること。すなわち印刷形は、省かれた
条件 g(φ,f₁) が第 1 因子に影響しない場合にしか成り立たない。但し書き `Cons h`。 -/
theorem th_19_17_src_iff (φ f₁ f₂ : PFun) (h : IProp) (hc : Cons h) :
    PrI (g φ (f₁ ∧ₚ f₂)) h = PrI (g (φ ∧ₚ f₁) f₂) h * PrI (g φ f₁) h ↔
    (PrI (g φ f₁) h = 0 ∨
     PrI (g (φ ∧ₚ f₁) f₂) (iand (g φ f₁) h) = PrI (g (φ ∧ₚ f₁) f₂) h) := by
  have e := (th_19_17 φ f₁ f₂ h hc).1
  rw [e]
  constructor
  · intro heq
    by_cases hz : PrI (g φ f₁) h = 0
    · exact Or.inl hz
    · right
      exact mul_right_cancel₀ hz heq
  · rintro (hz | hind)
    · rw [hz]; ring
    · rw [hind]

/-- **folio 225 結論行 (台帳 #18)**: `g(φ, f₁)/h ≥ g(φ, f)/h ≥ g(φ₁, f)/h`
(φ ≡ φ₁φ₂, f ≡ f₁f₂)。#16 と #17 の連結。"This proves the statement made above."
前提について: 印刷の前提 #13 g(φ₁,φ₂)/h ≠ 1、#14 g(f₁,f₂)/h ≠ 1 は仮定に置かず
落としている (#13, #14 なしで、但し書き Cons h の下で成立する)。#15 φ ≡ φ₁φ₂,
f ≡ f₁f₂ は φ₁ ∧ₚ φ₂, f₁ ∧ₚ f₂ と書くことで定義的に展開した。#13, #14 を加えても ≥ は
狭義にならない (StrictnessCountermodel)。但し書き `Cons h` (公理 (i) の文言、folio 135)。 -/
theorem th_19_18_src (φ₁ φ₂ f₁ f₂ : PFun) (h : IProp) (hc : Cons h) :
    PrI (g (φ₁ ∧ₚ φ₂) f₁) h ≥ PrI (g (φ₁ ∧ₚ φ₂) (f₁ ∧ₚ f₂)) h ∧
    PrI (g (φ₁ ∧ₚ φ₂) (f₁ ∧ₚ f₂)) h ≥ PrI (g φ₁ (f₁ ∧ₚ f₂)) h := by
  obtain ⟨e17, le17⟩ := th_19_17 (φ₁ ∧ₚ φ₂) f₁ f₂ h hc
  obtain ⟨e16, le16⟩ := th_19_16_src φ₁ φ₂ (f₁ ∧ₚ f₂) h hc
  constructor
  · rw [e17]; exact le17
  · rw [e16]; exact le16

/-! ## B (続) — 印刷形 #17 第 2 行の反例モデル

`g(φ,f)/h = g(φf₁,f₂)/h . g(φ,f₁)/h` (条件 g(φ,f₁) を落とした印刷形) は公理から
導けない。th_19_17_src_iff により、印刷形は「g(φ,f₁)/h = 0 または無関連」と
同値なので、どちらも成り立たない確率分布が一つあれば足りる。

モデル: 事例 3 個 a, b, c。φ ≡ φ₁φ₂, f ≡ f₁f₂ (印刷の前提 #15 を定義として置く)。
  a, b : φ₁, φ₂ とも確実に真 (h に含まれる)。f₁, f₂ は各事例で独立な等確率の二値。
  c    : φ₁ 確実に真・φ₂ 確実に偽 (ゆえに φ(c) 偽)。f₁(c), f₂(c) は確実に偽。
世界は (f₁(a), f₂(a), f₁(b), f₂(b)) の 16 組、各質量 1。
  g(φ, f₁)   = f₁(a) . f₁(b)                       質量 4
  g(φf₁, f₂) = (f₁(a) ⊃ f₂(a)) . (f₁(b) ⊃ f₂(b))   質量 3 × 3 = 9
  g(φ, f₁f₂) = f₁(a) f₂(a) f₁(b) f₂(b)              質量 1
  g(φf₁,f₂) . g(φ,f₁)                               質量 1 (= g(φ, f₁f₂))
事例 c では φ(c) が偽なので、g(φ, ·) の各項の c の因子 (¬φ(c) ∨ ·) は真であり、
上の質量は a, b だけで数えた値と一致する (instance_c_inert)。一方、印刷の前提
  #13  g(φ₁, φ₂)/h ≠ 1 : c で φ₁ 真・φ₂ 偽なので g(φ₁,φ₂) は全世界で偽、質量 0
  #14  g(f₁, f₂)/h ≠ 1 : (f₁ ⊃ f₂) は a, b で各 3/4、c で真、質量 9
はともに成立する (hypotheses_of_17_hold; 7i の hypotheses_of_35_hold と同じ型)。
質量は世界の列挙で機械的に数える (masses_by_enumeration)。条件付き確率は質量比
(Def.X の標準モデル)。7i の反例モデルと同じ流儀。
前提の整合性: 背景 h は全 16 世界 (質量 16 ≠ 0)、修正形の第 1 因子の前提 g(φ,f₁)h は
質量 4 ≠ 0 で、どちらも矛盾する連言ではない (世界集合の上での確認は §D.2 の
Erratum19_17InModel.premises_consistent; §B の premises_consistent は直書きの値の記録)。このモデルが
修復版の公理群 (Cons を含む) を満たすことは §D.2 (Erratum19_17InModel) で、
世界集合の上の有限モデルとして確かめる。 -/

namespace Erratum19_17Countermodel

/-- 世界: (f₁(a), f₂(a), f₁(b), f₂(b))。 -/
abbrev World := Bool × Bool × Bool × Bool

/-- 事例 a, b, c はそれぞれ 0, 1, 2。 -/
abbrev I := Fin 3

/-- 16 世界の列挙。 -/
def worlds : List World := do
  let p ← [false, true]
  let q ← [false, true]
  let r ← [false, true]
  let s ← [false, true]
  pure (p, q, r, s)

/-- 項を満たす世界の数 (各世界の質量 1)。 -/
def mass (p : World → Bool) : ℕ := (worlds.filter p).length

/-- φ₁: すべての事例で確実に真。 -/
def φ₁B : I → World → Bool := fun _ _ => true
/-- φ₂: a, b で確実に真、c で確実に偽。 -/
def φ₂B : I → World → Bool := fun i _ => decide (i.val < 2)
/-- f₁: a, b では世界の第 1, 第 3 成分、c では確実に偽。 -/
def f₁B : I → World → Bool := fun i w =>
  match i.val with
  | 0 => w.1
  | 1 => w.2.2.1
  | _ => false
/-- f₂: a, b では世界の第 2, 第 4 成分、c では確実に偽。 -/
def f₂B : I → World → Bool := fun i w =>
  match i.val with
  | 0 => w.2.1
  | 1 => w.2.2.2
  | _ => false

/-- 命題関数の連言 (Bool 版の pand)。 -/
def andB (φ ψ : I → World → Bool) : I → World → Bool := fun i w => φ i w && ψ i w

/-- g(φ, f) の Bool 版: 事例列 is のすべての x で (¬φ(x) ∨ f(x))。 -/
def gB (is : List I) (φ f : I → World → Bool) (w : World) : Bool :=
  is.all fun i => (!(φ i w)) || f i w

/-- φ ≡ φ₁φ₂ (前提 #15)。 -/
def φB : I → World → Bool := andB φ₁B φ₂B

def total : ℚ := 16
def mF1   : ℚ := 4     -- g(φ, f₁)
def mImp  : ℚ := 9     -- g(φf₁, f₂)
def mBoth : ℚ := 1     -- g(φ, f₁f₂) = g(φf₁,f₂) . g(φ,f₁)
def mIndφ : ℚ := 0     -- g(φ₁, φ₂)  (前提 #13 の項)
def mIndf : ℚ := 9     -- g(f₁, f₂)  (前提 #14 の項)

def P_g_f    : ℚ := mBoth / total    -- g(φ, f)/h          = 1/16
def P_g_f1   : ℚ := mF1 / total      -- g(φ, f₁)/h         = 1/4
def P_imp    : ℚ := mImp / total     -- g(φf₁, f₂)/h       = 9/16
def P_imp_c  : ℚ := mBoth / mF1      -- g(φf₁, f₂)/g(φ,f₁)h = 1/4
def P_ind_φ  : ℚ := mIndφ / total    -- g(φ₁, φ₂)/h        = 0
def P_ind_f  : ℚ := mIndf / total    -- g(f₁, f₂)/h        = 9/16

/-- 世界の数え上げ: f₁(a), f₂(a), f₁(b), f₂(b) の 16 組のうち、各項を満たす数。
含意 f₁ ⊃ f₂ は 4 組中 3 組で真。 -/
theorem masses_consistent :
    (2 : ℚ) ^ 4 = total ∧ (2 : ℚ) ^ 2 = mF1 ∧ (3 : ℚ) ^ 2 = mImp ∧ (1 : ℚ) = mBoth := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [total, mF1, mImp, mBoth]

/-- 質量を 3 事例 a, b, c の上で列挙して確認: g(φ,f₁), g(φf₁,f₂), g(φ,f₁f₂),
g(φf₁,f₂).g(φ,f₁), および前提の項 g(φ₁,φ₂), g(f₁,f₂)。 -/
theorem masses_by_enumeration :
    worlds.length = 16 ∧
    mass (gB [0, 1, 2] φB f₁B) = 4 ∧
    mass (gB [0, 1, 2] (andB φB f₁B) f₂B) = 9 ∧
    mass (gB [0, 1, 2] φB (andB f₁B f₂B)) = 1 ∧
    mass (fun w => gB [0, 1, 2] (andB φB f₁B) f₂B w && gB [0, 1, 2] φB f₁B w) = 1 ∧
    mass (gB [0, 1, 2] φ₁B φ₂B) = 0 ∧
    mass (gB [0, 1, 2] f₁B f₂B) = 9 := by
  decide

/-- 事例 c は g(φ, ·) に対して不活性: φ(c) が偽なので、3 事例で数えた質量は
a, b の 2 事例で数えた質量と一致する。 -/
theorem instance_c_inert :
    mass (gB [0, 1, 2] φB f₁B) = mass (gB [0, 1] φB f₁B) ∧
    mass (gB [0, 1, 2] (andB φB f₁B) f₂B) = mass (gB [0, 1] (andB φB f₁B) f₂B) ∧
    mass (gB [0, 1, 2] φB (andB f₁B f₂B)) = mass (gB [0, 1] φB (andB f₁B f₂B)) := by
  decide

/-- 列挙した質量と有理数の定義の一致。 -/
theorem masses_match_enumeration :
    (mass (gB [0, 1, 2] φB f₁B) : ℚ) = mF1 ∧
    (mass (gB [0, 1, 2] (andB φB f₁B) f₂B) : ℚ) = mImp ∧
    (mass (gB [0, 1, 2] φB (andB f₁B f₂B)) : ℚ) = mBoth ∧
    (mass (gB [0, 1, 2] φ₁B φ₂B) : ℚ) = mIndφ ∧
    (mass (gB [0, 1, 2] f₁B f₂B) : ℚ) = mIndf := by
  obtain ⟨_, h1, h2, h3, _, h5, h6⟩ := masses_by_enumeration
  rw [h1, h2, h3, h5, h6]
  norm_num [mF1, mImp, mBoth, mIndφ, mIndf]

/-- **印刷の前提 #13, #14 は成立**: g(φ₁,φ₂)/h = 0 ≠ 1、g(f₁,f₂)/h = 9/16 ≠ 1。
(#15 φ ≡ φ₁φ₂, f ≡ f₁f₂ は定義 φB, andB f₁B f₂B として置かれている。) -/
theorem hypotheses_of_17_hold : P_ind_φ ≠ 1 ∧ P_ind_f ≠ 1 := by
  constructor <;> norm_num [P_ind_φ, P_ind_f, mIndφ, mIndf, total]

/-- 直書きした有理数 total = 16, mF1 = 4 が 0 でないことだけを述べる自明な定理
(norm_num で閉じる)。前提の整合性 (公理 (i) の但し書き) を世界の数え上げで確かめた
版は §D.2 の `AxiomCheck.Erratum19_17InModel.premises_consistent` (背景 h と
g(φ,f₁)h が空でないこと、`cards` の decide による) であり、そちらが正本である。
本定理を残す理由: (1) Lean は後方の宣言を参照できないので、§B から §D.2 の版を
呼べない。(2) §B の有理数計算 P_imp_c = mBoth / mF1、P_g_f = mBoth / total は ℚ の
0 除算の約定 (x / 0 = 0) に落ちていないことを、§B の中で閉じた形で記録しておく。
値 16, 4 が数え上げと一致することは masses_by_enumeration (worlds.length = 16) と
masses_match_enumeration (mF1 = g(φ,f₁) の質量) が示す。 -/
theorem premises_consistent : total ≠ 0 ∧ mF1 ≠ 0 := by
  constructor <;> norm_num [total, mF1]

/-- Def.X の該当インスタンス: g(φf₁,f₂)/g(φ,f₁)h · g(φ,f₁)/h = (g(φf₁,f₂).g(φ,f₁))/h。
条件を補った形 (th_19_17) はモデルで成立。 -/
theorem corrected_form_holds : P_g_f = P_imp_c * P_g_f1 := by
  norm_num [P_g_f, P_imp_c, P_g_f1, total, mF1, mBoth]

/-- **印刷形は破れる**: 1/16 ≠ 9/16 · 1/4 = 9/64。 -/
theorem printed_form_fails : ¬ (P_g_f = P_imp * P_g_f1) := by
  norm_num [P_g_f, P_imp, P_g_f1, total, mF1, mImp, mBoth]

/-- 不等式 ≤ g(φ,f₁)/h 自体はモデルで成立 (結論行 #18 には影響しない)。 -/
theorem inequality_holds : P_g_f ≤ P_g_f1 := by
  norm_num [P_g_f, P_g_f1, total, mF1, mBoth]

end Erratum19_17Countermodel

/-! ## B (続) — 独立性の前提 (#13–15) は狭義化を与えない

folio 224 末尾の主張 (#12) は「φ が増せば確率は**増し** (increases)、f が増せば
**減る** (diminish)」と狭義に読める語で述べられ、folio 225 の φ₁, φ₂ および
f₁, f₂ の独立性 (g(φ₁,φ₂)/h ≠ 1, g(f₁,f₂)/h ≠ 1) がその条件として置かれている。
しかし印刷の連鎖 (#18) は ≥ であり、独立性の前提を加えても狭義にはならない:

モデル: 事例 1 個。2 世界、各質量 1。
  w₁ : φ₁ 真, φ₂ 偽, f₁ 真, f₂ 真
  w₂ : φ₁ 偽, φ₂ 偽, f₁ 真, f₂ 偽
  g(φ₁,φ₂)/h = P(¬φ₁ ∨ φ₂) = {w₂} = 1/2 ≠ 1,  g(f₁,f₂)/h = P(¬f₁ ∨ f₂) = {w₁} = 1/2 ≠ 1,
  g(φ,f₁)/h = g(φ,f)/h = g(φ₁,f)/h = 1  (φ = φ₁φ₂ はどの世界でも偽; ¬φ₁ ∨ f₁f₂ は両世界で真)。
質量は Erratum19_17Countermodel と同じ型で、世界を列挙して decide で数える。
背景 h は 2 世界 (質量 2 ≠ 0) で整合 (世界集合の上での確認は §D.2 の
StrictnessInModel.premise_consistent)。修復版の公理群を満たす
ことは §D.2 (StrictnessInModel) で確かめる。 -/

namespace StrictnessCountermodel

/-- 世界: w₁ := true, w₂ := false。 -/
abbrev World := Bool
/-- 事例は 1 個 (0)。 -/
abbrev I := Fin 1

/-- 2 世界の列挙。 -/
def worlds : List World := [true, false]

/-- 項を満たす世界の数 (各世界の質量 1)。 -/
def mass (p : World → Bool) : ℕ := (worlds.filter p).length

/-- φ₁: w₁ で真, w₂ で偽。 -/
def φ₁B : I → World → Bool := fun _ w => w
/-- φ₂: 両世界で偽。 -/
def φ₂B : I → World → Bool := fun _ _ => false
/-- f₁: 両世界で真。 -/
def f₁B : I → World → Bool := fun _ _ => true
/-- f₂: w₁ で真, w₂ で偽。 -/
def f₂B : I → World → Bool := fun _ w => w

/-- 命題関数の連言 (Bool 版の pand)。 -/
def andB (φ ψ : I → World → Bool) : I → World → Bool := fun i w => φ i w && ψ i w

/-- g(φ, f) の Bool 版: 事例列 is のすべての x で (¬φ(x) ∨ f(x))。 -/
def gB (is : List I) (φ f : I → World → Bool) (w : World) : Bool :=
  is.all fun i => (!(φ i w)) || f i w

/-- φ ≡ φ₁φ₂, f ≡ f₁f₂ (前提 #15)。 -/
def φB : I → World → Bool := andB φ₁B φ₂B
def fB : I → World → Bool := andB f₁B f₂B

def total : ℚ := 2
def mIndφ : ℚ := 1     -- g(φ₁, φ₂)  (前提 #13 の項)
def mIndf : ℚ := 1     -- g(f₁, f₂)  (前提 #14 の項)
def mF1   : ℚ := 2     -- g(φ, f₁)
def mF    : ℚ := 2     -- g(φ, f)
def m1F   : ℚ := 2     -- g(φ₁, f)

def P_ind_phi : ℚ := mIndφ / total   -- g(φ₁, φ₂)/h = 1/2
def P_ind_f   : ℚ := mIndf / total   -- g(f₁, f₂)/h = 1/2
def P_g_f1    : ℚ := mF1 / total     -- g(φ, f₁)/h  = 1
def P_g_f     : ℚ := mF / total      -- g(φ, f)/h   = 1
def P_g1_f    : ℚ := m1F / total     -- g(φ₁, f)/h  = 1

/-- 質量を 1 事例・2 世界の上で列挙して確認: 前提の項 g(φ₁,φ₂), g(f₁,f₂) と
連鎖の三項 g(φ,f₁), g(φ,f), g(φ₁,f)。 -/
theorem masses_by_enumeration :
    worlds.length = 2 ∧
    mass (gB [0] φ₁B φ₂B) = 1 ∧
    mass (gB [0] f₁B f₂B) = 1 ∧
    mass (gB [0] φB f₁B) = 2 ∧
    mass (gB [0] φB fB) = 2 ∧
    mass (gB [0] φ₁B fB) = 2 := by
  decide

/-- 列挙した質量と有理数の定義の一致。 -/
theorem masses_match_enumeration :
    (mass (gB [0] φ₁B φ₂B) : ℚ) = mIndφ ∧
    (mass (gB [0] f₁B f₂B) : ℚ) = mIndf ∧
    (mass (gB [0] φB f₁B) : ℚ) = mF1 ∧
    (mass (gB [0] φB fB) : ℚ) = mF ∧
    (mass (gB [0] φ₁B fB) : ℚ) = m1F := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := masses_by_enumeration
  rw [h1, h2, h3, h4, h5]
  norm_num [mIndφ, mIndf, mF1, mF, m1F]

/-- 独立性の前提 (#13, #14) は成立: 1/2 ≠ 1。 -/
theorem independence_premises_hold : P_ind_phi ≠ 1 ∧ P_ind_f ≠ 1 := by
  constructor <;> norm_num [P_ind_phi, P_ind_f, mIndφ, mIndf, total]

/-- 直書きした有理数 total = 2 が 0 でないことだけを述べる自明な定理。前提の整合性を
世界集合の上で確かめた版は §D.2 の `AxiomCheck.StrictnessInModel.premise_consistent`
(背景 h が空でないこと) であり、そちらが正本である。本定理を残す理由は
Erratum19_17Countermodel.premises_consistent と同じ (§B から後方の §D.2 を参照できない
こと、§B の P_* = m* / total が 0 除算の約定に落ちていないことの記録)。値 2 が
世界の数と一致することは masses_by_enumeration (worlds.length = 2) が示す。 -/
theorem premises_consistent : total ≠ 0 := by
  norm_num [total]

/-- 連鎖は等号で成立し、狭義不等式はどちらも破れる。 -/
theorem chain_is_equality :
    P_g_f1 = P_g_f ∧ P_g_f = P_g1_f ∧ ¬ (P_g_f1 > P_g_f) ∧ ¬ (P_g_f > P_g1_f) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [P_g_f1, P_g_f, P_g1_f, mF1, mF, m1F, total]

end StrictnessCountermodel

/-! ## B (続) — 量化子原理の必要性: ax_all_iand / ax_iii_all を破る読みでの th_19_16_src の破れ

th_19_16_src の等式 g(φ₁,f)/h = g(φ₁φ₂,f).g(φ₁φ̄₂,f)/h は第 II 部の公理だけでは
出ず、量化子原理 ax_iii_all (行列の同値の量化子内側への代入) と ax_all_iand
(∀ の連言分配) を要する。証明からどちらを落としても赤になることは確認した上で、
ここではそれぞれを破る iall の読み替えの下で等式が破れることを定理として残す。
どちらも 1 世界の Bool 評価 (確率は 0/1、PrI p h := [h ⊃ p]) で、iand, ior, inot, iiff
は標準の真理値計算である。この評価が Def.IX, Def.X, 範囲原理, Ax.(iii) を満たすのは
h が整合な場合に限る: 不整合な h では [h ⊃ p] = 1 がすべての p で成り立ち、Def.IX
(PrI (p¬q) h + PrI (pq) h = PrI p h) が 1 + 1 = 1 で破れる。したがって以下は
**公理群全体のモデルではなく**、量化子原理の一方を破る読みの下で th_19_16_src の
等式の両辺の値が食い違うことを示す**数値例**である。必要性そのものは、証明から
各公理を落として赤になることで確認した (上記)。
変数は本文の env3 と同じ 0 := φ₁, 1 := φ₂, 2 := f。

(i) 存在読み (ax_all_iand が破れる): iall P を「ある事例で P」と読む。行列の同値は
    事例ごとの代入で保たれるので ax_iii_all は成立する (exists_respects_taut)。
    事例 a, b で φ₁ 真; φ₂ は a で真・b で偽; f は両方で偽。
    g(φ₁,f) = ∃x(¬φ₁ ∨ f) は偽、g(φ₁φ₂,f) = ∃x(¬(φ₁φ₂) ∨ f) は b で真、
    g(φ₁φ̄₂,f) = ∃x(¬(φ₁φ̄₂) ∨ f) は a で真。等式は 0 = 1 となり破れる。
(ii) 捩れ読み (ax_iii_all が破れる): iall P を「すべての事例で twist(P)」と読む。
    twist は ¬(u . v) を ¬u . ¬v に書き換える構文変換 (誤ったド・モルガン則) で、
    連言と可換なので ax_all_iand は成立する (twist_conj)。iall が行列の
    トートロジー的同値を保たないので ax_iii_all は破れる (iii_all_fails_twist)。
    事例 1 個で φ₁ 偽・φ₂ 真・f 偽とすると、g(φ₁,f) = ¬φ₁ ∨ f は真、
    右辺は (¬φ₁ . ¬φ₂ ∨ f) . (¬φ₁ . ¬¬φ₂ ∨ f) で偽。等式は 1 = 0 となり破れる。
    真理関数的な iall の読みはすべて ax_iii_all を満たすので、これを破るには
    内包キャリアの上でのみ可能な、構文に反応する読みが要る。 -/

namespace QuantifierNecessity

/-- th_19_16_src の行列: 左辺 F16 = (¬φ₁ ∨ f)、右辺 G16a . G16b
= (¬(φ₁φ₂) ∨ f) . (¬(φ₁φ̄₂) ∨ f)。 -/
def F16 : Form := .disj (.neg (.var 0)) (.var 2)
def G16a : Form := .disj (.neg (.conj (.var 0) (.var 1))) (.var 2)
def G16b : Form := .disj (.neg (.conj (.var 0) (.neg (.var 1)))) (.var 2)

/-- 行列の同値 (th_19_16_src の証明内で用いたものと同じ)。 -/
theorem taut_16 : Taut (Form.iffF F16 (Form.conj G16a G16b)) := by
  intro v; cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
    simp [F16, G16a, G16b, evalB, h0, h1, h2]

/-- (i) 事例 a の割当: φ₁ 真, φ₂ 真, f 偽。 -/
def va : ℕ → Bool := fun n => match n with | 0 => true | 1 => true | _ => false
/-- (i) 事例 b の割当: φ₁ 真, φ₂ 偽, f 偽。 -/
def vb : ℕ → Bool := fun n => match n with | 0 => true | 1 => false | _ => false

/-- iall の存在読み (事例 a, b): ある事例で真。 -/
def ex (F : Form) : Bool := evalB va F || evalB vb F

/-- 存在読みでも ax_iii_all は成立: 行列がトートロジー的に同値なら値は等しい。 -/
theorem exists_respects_taut (F G : Form) (ht : Taut (Form.iffF F G)) : ex F = ex G := by
  have ha := ht va
  have hb := ht vb
  simp only [evalB, beq_iff_eq] at ha hb
  simp [ex, ha, hb]

/-- 存在読みで ax_all_iand は破れる: ∃x(P . Q) と (∃x P) . (∃x Q) の値が異なる。 -/
theorem all_iand_fails_exists : ex (.conj G16a G16b) ≠ (ex G16a && ex G16b) := by
  decide

/-- **存在読みで th_19_16_src の等式は破れる**: 左辺 g(φ₁,f)/h = 0、
右辺 g(φ₁φ₂,f).g(φ₁φ̄₂,f)/h = 1。 -/
theorem th_19_16_eq_fails_exists : ex F16 = false ∧ (ex G16a && ex G16b) = true := by
  decide

/-- (ii) 捩れ: ¬(u . v) を ¬u . ¬v に書き換える (それ以外は構造を保つ)。 -/
def twist : Form → Form
  | .neg (.conj u v) => .conj (.neg (twist u)) (.neg (twist v))
  | .neg u           => .neg (twist u)
  | .conj u v        => .conj (twist u) (twist v)
  | .disj u v        => .disj (twist u) (twist v)
  | .iffF u v        => .iffF (twist u) (twist v)
  | .var n           => .var n
  | .tru             => .tru
  | .fls             => .fls

/-- 捩れ読みでも ax_all_iand は成立: twist は連言と可換。 -/
theorem twist_conj (u v : Form) : twist (.conj u v) = .conj (twist u) (twist v) := by
  simp [twist]

/-- (ii) 事例 1 個の割当: φ₁ 偽, φ₂ 真, f 偽。 -/
def v1 : ℕ → Bool := fun n => match n with | 0 => false | 1 => true | _ => false

/-- iall の捩れ読み (1 事例): twist した行列の値。 -/
def tw (F : Form) : Bool := evalB v1 (twist F)

/-- 捩れ読みで ax_iii_all は破れる: 行列は同値 (taut_16) だが ∀ の値が異なる。 -/
theorem iii_all_fails_twist : tw F16 ≠ tw (.conj G16a G16b) := by
  decide

/-- **捩れ読みで th_19_16_src の等式は破れる**: 左辺 g(φ₁,f)/h = 1、
右辺 g(φ₁φ₂,f).g(φ₁φ̄₂,f)/h = 0。 -/
theorem th_19_16_eq_fails_twist : tw F16 = true ∧ (tw G16a && tw G16b) = false := by
  decide

end QuantifierNecessity

/-! ## A (続) — §6–§11 の記法 (folio 227–231)

以下はすべて**定義** (印刷された表示式を確率の記法として写したもの) であり、
その値について原著が述べる比較 (φ₁ が小さいほど良い、等) は定理にしない (下記 C)。 -/

/-- Π{ A_{a_r…a_s}(ψ_k) } (folio 229): 部分類推の総乗。各項は (事例の部分列, ψ_k)。 -/
noncomputable def PiA : List (List Inst × PFun) → IProp
  | []             => itrue
  | [(l, ψ)]       => A l ψ
  | (l, ψ) :: rest => iand (A l ψ) (PiA rest)

/-- **folio 227 (台帳 #26)** `g(φ, f) / A_{a₁…aₙ}(φφ₁f)`: 第二の型 (知識は完全だが
正の類推 φ₁ が一般化に覆われない) の類推論証の確率。 -/
noncomputable def p_sec6 (l : List Inst) (φ φ₁ f : PFun) : ℝ :=
  PrI (g φ f) (A l (φ ∧ₚ φ₁ ∧ₚ f))

/-- **folio 228 (台帳 #29)** `g(φ, f) / A_{a₁…aₙ}(φφ₁f) Ā_{a₁…aₙ}(φ′)`: 第三の型
(知識が不完全)。既知の負の類推 φ′ を明示する。
添字について: 印刷では Ā の添字は A と同じ事例列 a₁…aₙ であり、脚注 (folio 224)
の範囲 a_r…a_s, a_r′…a_s′ はその部分列。本定義は rs, rs' を l と独立な引数にとる
ので印刷より一般であり、印刷形は rs, rs' ⊆ l の特殊な場合。 -/
noncomputable def p_sec7 (l rs rs' : List Inst) (φ φ₁ f φ' : PFun) : ℝ :=
  PrI (g φ f) (iand (A l (φ ∧ₚ φ₁ ∧ₚ f)) (Abar rs rs' φ'))

/-- **folio 229 (台帳 #32) = folio 231 (台帳 #42)**
`g(φ, f) / A_{a₁…aₙ}(φφ₁f) Ā_{a₁…aₙ}(φ′) Π{ A_{a_r…a_s}(ψ_k) }`:
部分類推を加えた式。§11 で以後の「第三段階の一般性」の作業式とされる。
添字について: 印刷では Ā の添字は a₁…aₙ (A と同じ事例列)、Π の各項の添字
a_r…a_s はその部分列。本定義は rs, rs' と subs の各事例列を l と独立な引数に
とるので印刷より一般であり、印刷形はそれらが l の部分列である特殊な場合。 -/
noncomputable def p_sec8 (l rs rs' : List Inst) (subs : List (List Inst × PFun))
    (φ φ₁ f φ' : PFun) : ℝ :=
  PrI (g φ f) (iand (A l (φ ∧ₚ φ₁ ∧ₚ f)) (iand (Abar rs rs' φ') (PiA subs)))

/-- **folio 229 (台帳 #34)** `A_{b₁…b_m}(_bφ _bφ₁ _bf) Ā_{b₁…b_m}(_bφ′) Π{ A_{b_r…b_s}(_bψ_k) }`:
部分的事例 b₁…b_m が示す類推 (証拠側の命題)。_bφ, _bf は φ, f の部分。
「部分」の関係 (_bφ は φ の一部) は原著では非形式的に置かれており、ここでは
別個の命題関数として引数にとる。 -/
noncomputable def ev_partial (lb rb rb' : List Inst) (subsb : List (List Inst × PFun))
    (bφ bφ₁ bf bφ' : PFun) : IProp :=
  iand (A lb (bφ ∧ₚ bφ₁ ∧ₚ bf)) (iand (Abar rb rb' bφ') (PiA subsb))

/-- 一つの事例集合 (a₁…aₙ, b₁…b_m, …) とその正・負の類推。folio 230 の Π_{a,b…} の一項。 -/
structure InstSet where
  l   : List Inst
  rs  : List Inst
  rs' : List Inst
  φa  : PFun     -- _aφ  (φ の全体または部分)
  φ₁a : PFun     -- _aφ₁
  fa  : PFun     -- _af  (f の全体または部分)
  φ'a : PFun     -- _aφ′ (印刷は _aφ¹、下記)

/-- Π_{a,b…}{ A_{a₁…aₙ}(_aφ _aφ₁ _af) Ā_{a₁…aₙ}(_aφ′) } (folio 230)。 -/
noncomputable def PiSets : List InstSet → IProp
  | []        => itrue
  | [s]       => iand (A s.l (s.φa ∧ₚ s.φ₁a ∧ₚ s.fa)) (Abar s.rs s.rs' s.φ'a)
  | s :: rest => iand (iand (A s.l (s.φa ∧ₚ s.φ₁a ∧ₚ s.fa)) (Abar s.rs s.rs' s.φ'a))
                      (PiSets rest)

/-- **folio 230 (台帳 #35) 一般式**
`g(φ, f) / Π_{a,b…}{ A_{a₁…aₙ}(_aφ _aφ₁ _af) Ā_{a₁…aₙ}(_aφ¹) } Π{ A_{a_r b_s…}(ψ_k) }`。

**印刷上の注記 (folio 230)**: 負の類推の項は印刷では `Ā_{a₁…aₙ}(_aφ¹)` と上付き
「1」で組まれている。folio 227, 228, 229, 231 の同じ項はすべて `φ′` (プライム)
であり、§7 の本文も「φ′ は異なると知られる特性」と述べるので、`_aφ′` の誤植と
みる。本定義は φ′ の読み (InstSet.φ'a) で書く。印刷形を機械反駁する対象ではない
(記号の取り違えであり、命題の真偽に関わらない)。 -/
noncomputable def p_sec9 (sets : List InstSet) (subs : List (List Inst × PFun))
    (φ f : PFun) : ℝ :=
  PrI (g φ f) (iand (PiSets sets) (PiA subs))

/-- **folio 230 (台帳 #38)** `A_{a₁′…a′_{n′}}(_{a′}φ _{a′}f̄)`: 負の証拠。_{a′}φ (φ の一部) が
集合全体に真で、_{a′}f (f の一部) が集合全体に偽である類推。 -/
noncomputable def ev_negative (l' : List Inst) (φa' fa' : PFun) : IProp :=
  A l' (φa' ∧ₚ ¬ₚ fa')

/-- 補助 (rfl)。部分類推のない場合 (subs = [])、§8 の式の証拠は PiA [] = itrue により
`A(φφ₁f) . (Ā(φ′) . itrue)` に展開される。これは §7 の式 p_sec7 の証拠
`A(φφ₁f) . Ā(φ′)` に確実命題 itrue を連言した形であり、両者の確率の一致
(itrue の連言肢の除去) は本ファイルの公理からは証明しない (定理にしない)。 -/
theorem p_sec8_nil (l rs rs' : List Inst) (φ φ₁ f φ' : PFun) :
    p_sec8 l rs rs' [] φ φ₁ f φ'
      = PrI (g φ f) (iand (A l (φ ∧ₚ φ₁ ∧ₚ f)) (iand (Abar rs rs' φ') itrue)) := rfl

/-- 補助 (rfl)。事例集合 1 個・部分類推なしの場合、§9 の一般式の証拠は
PiSets [s] と PiA [] = itrue の連言に展開される。p_sec8_nil と同じく、itrue の
連言肢の除去は証明しない。 -/
theorem p_sec9_single (s : InstSet) (φ f : PFun) :
    p_sec9 [s] [] φ f
      = PrI (g φ f) (iand (iand (A s.l (s.φa ∧ₚ s.φ₁a ∧ₚ s.fa)) (Abar s.rs s.rs' s.φ'a))
                          itrue) := rfl

/-! ## C. 形式化の境界の記録 (§5–§11)

以下の主張は第 II 部の公理 (Def.IX, Def.X, 範囲原理, Ax.(iii), cons_of_pos) と本ファイルの
量化子原理 (ax_iii_all, ax_all_iand) からの導出が未構成である (導けないことの
反例モデルも未構成)。それぞれ、どの原理を追加すれば定理になり得るかを記す。
定理にはしない (他の機会に譲る)。
量化子原理そのものの必要性 (th_19_16_src に対する) は、証明から落とすと赤になる
ことで確認した。公理群全体 (第 II 部の公理 + 量化子原理の一方) を満たしつつ
th_19_16_src の等式を破る反例モデルは未構成であり、QuantifierNecessity に置いた
のは Bool 評価での数値例 (読み替えの下で両辺の値が食い違う) のみである。

  (§5, #21–25)  完全類推 (perfect analogy) と「無関係 (irrelevant) な区別」。
      要る原理: 「a についての言明」という関係 (脚注 ψ(a) = h . θ(a))、および
      同一者不可識別の原理。確率公理の外。

  (§6, #27–28)  「φ₁ が小さいほど g(φ,f)/A(φφ₁f) は大きい」、「φ₁ を大きく減らす
      1 事例は φ₁ にあまり影響しない多数の事例より確率を高める」。
      要る原理: 証拠 A(φφ₁f) の φ₁ 部分の包括性 (命題関数の包含順序) を確率の
      順序に写す単調性原理。Def.X からは、φ₁ ⊃ φ₁′ のとき
      g(φ,f)/A(φφ₁f) と g(φ,f)/A(φφ₁′f) の大小は決まらない (条件が変わる)。
      Keynes 自身、正当化は第 XX–XXII 章に委ねる (§12, #47)。

  (§7, #30)  事例の数 n が多いほど総負の類推が既知負の類推を超える機会が大きい。
      要る原理: 純粋帰納の原理 (第 XX 章)。本章では述べるのみ。

  (§8, #31)  部分類推 ψ_k の存在は「明らかに (evidently)」弱点。
      要る原理: §6 と同じ単調性原理 (ψ_k を φ₁ の一部とみなす読み)。

  (§10, #37 後半, #39–40)  φ の一部が真で f が偽の事例は「ある程度」弱める;
      φ, f がともに偽の事例は有利に関連する。
      要る原理: 「有利 (favourable)」の判断を与える関連性原理 (第 XVI 章の
      favourable evidence の定義では、A(_{a′}φ _{a′}f̄) が g(φ,f) に対して
      unfavourable であることは φ, f の内容を固定しない限り決まらない)。
      #40 は原著自身が「問題はやや困惑的」として未決。
      #37 前半 (φ 真・f 偽の事例があれば一般化は覆される) は iall の導入則
      ∀x P(x) ⊃ P(a) を加えれば定理になる (本ファイルには未収録)。

  (§11, #44–46)  論証を強める三手段 (φ₁ を減らす・φ′ を増やす・ψ_k を減らす) が
      「かなり明白 (fairly obvious)」に確率を高める。
      要る原理: 「φ₁ が φ とともに f の必要条件である可能性」を確率の減少に
      結ぶ原理 — §6 と同じ単調性原理の言い換え。

  (§4, #19)  二つの一般化の à priori 確率を大小比較できるのは条件と結論の包含が
      交差する場合に限る。これは「比較できない場合がある」という第 I 部第 III 章
      の主張の適用であり、本公理系 (PrI : … → ℝ) は全順序を前提にするので
      「比較不能」を述べる語彙がない。th_19_18_src が示すのは「包含があれば
      比較できる」の側のみ。
-/

/-! ## D. 公理群の検査 (2026-12)

axiom 宣言そのものはモデル化できないので、phase6c_model と同じく公理の文を
構造 `Ops`・`OldSys`・`Sys` に写し、具体的な構造がそれを満たすことを証明する。
  D.1  修復前 (2026-10 版) の本ファイルの公理群 `OldSys` (但し書きなしの
       def_VIII_i・ax_iii_all・ax_all_iand) は False を導かない: 退化した項モデル
       (全称命題はすべて確実、同値 a ≡ b を連言 ab と読み、確率は前提によらない)
       が OldSys を満たす (OldTermModel.old_sys)。phase6c の修復前の経路
       (th_6c_old_inconsistent) は ax_iii_taut (任意の恒真式の確実性) を要し、
       本ファイルにはそれがなかった (量化子の内側の同値 ax_iii_all だけ) ので、
       同じ経路は通らない。但し書きを付けた理由は矛盾の回避ではなく、公理 (i)
       の文言 (冒頭の注記) である。
  D.2  修復版の公理群 `Sys` は、任意の有限な世界集合 W と事例集合 Inst の上の
       質量比モデル (phase6c_model の有限モデルに全称量化子 mall を足したもの) で
       成立する (FinModel.finSys)。§B の二つの反例モデルはその事例であり、
       印刷形 #17 第 2 行はそこで破れる (Erratum19_17InModel)。したがって印刷形は
       修復版の公理群から導けない (printed_17_not_derivable)。 -/

namespace AxiomCheck

/-- 結合子・量化子・確率関係・整合性述語の組。 -/
structure Ops where
  IProp : Type
  Inst : Type
  iand : IProp → IProp → IProp
  ior  : IProp → IProp → IProp
  inot : IProp → IProp
  iiff : IProp → IProp → IProp
  itrue : IProp
  PrI : IProp → IProp → ℝ
  Cons : IProp → Prop
  iall : (Inst → IProp) → IProp

/-- 構文の解釈 (本文の interp と同じ形)。 -/
def Ops.interp (S : Ops) (env : ℕ → S.IProp) : Form → S.IProp
  | .var n    => env n
  | .tru      => S.itrue
  | .fls      => S.inot S.itrue
  | .conj f g => S.iand (S.interp env f) (S.interp env g)
  | .disj f g => S.ior (S.interp env f) (S.interp env g)
  | .neg f    => S.inot (S.interp env f)
  | .iffF f g => S.iiff (S.interp env f) (S.interp env g)

/-- 命題関数の連言 (本文の pand と同じ形)。 -/
def Ops.pand (S : Ops) (φ ψ : S.Inst → S.IProp) : S.Inst → S.IProp :=
  fun x => S.iand (φ x) (ψ x)

/-- g(φ, f) (本文の g と同じ形)。 -/
def Ops.g (S : Ops) (φ f : S.Inst → S.IProp) : S.IProp :=
  S.iall fun x => S.ior (S.inot (φ x)) (f x)

/-- **修復前 (2026-10 版) の本ファイルの公理群**: def_VIII_i・ax_iii_all・ax_all_iand に
但し書きがない。Cons は現れない。 -/
structure OldSys (S : Ops) : Prop where
  def_IX_i : ∀ p q h, S.PrI (S.iand p (S.inot q)) h + S.PrI (S.iand p q) h = S.PrI p h
  def_X_left_i : ∀ p q h, S.PrI (S.iand p q) h = S.PrI p (S.iand q h) * S.PrI q h
  def_X_right_i : ∀ p q h, S.PrI (S.iand p q) h = S.PrI q (S.iand p h) * S.PrI p h
  ax_range_lo_i : ∀ p h, 0 ≤ S.PrI p h
  ax_range_hi_i : ∀ p h, S.PrI p h ≤ 1
  def_VIII_i : ∀ a b h,
    (S.PrI (S.iiff a b) h = 1 ↔ (S.PrI b (S.iand a h) = 1 ∧ S.PrI a (S.iand b h) = 1))
  ax_iii_all : ∀ (F G : Form) (env : S.Inst → ℕ → S.IProp) (h : S.IProp),
    Taut (Form.iffF F G) →
    S.PrI (S.iiff (S.iall fun x => S.interp (env x) F)
                  (S.iall fun x => S.interp (env x) G)) h = 1
  ax_all_iand : ∀ (P Q : S.Inst → S.IProp) (h : S.IProp),
    S.PrI (S.iiff (S.iall fun x => S.iand (P x) (Q x)) (S.iand (S.iall P) (S.iall Q))) h = 1

/-- **修復版 (本ファイルの現行) の公理群** (冒頭の axiom の文をそのまま写したもの)。 -/
structure Sys (S : Ops) : Prop where
  def_IX_i : ∀ p q h, S.PrI (S.iand p (S.inot q)) h + S.PrI (S.iand p q) h = S.PrI p h
  def_X_left_i : ∀ p q h, S.PrI (S.iand p q) h = S.PrI p (S.iand q h) * S.PrI q h
  def_X_right_i : ∀ p q h, S.PrI (S.iand p q) h = S.PrI q (S.iand p h) * S.PrI p h
  ax_range_lo_i : ∀ p h, 0 ≤ S.PrI p h
  ax_range_hi_i : ∀ p h, S.PrI p h ≤ 1
  ax_iii_taut : ∀ (f : Form) (env : ℕ → S.IProp) (h : S.IProp),
    S.Cons h → Taut f → S.PrI (S.interp env f) h = 1
  cons_of_pos : ∀ a h, S.PrI a h ≠ 0 → S.Cons h → S.Cons (S.iand a h)
  ax_iii_all : ∀ (F G : Form) (env : S.Inst → ℕ → S.IProp) (h : S.IProp),
    S.Cons h → Taut (Form.iffF F G) →
    S.PrI (S.iiff (S.iall fun x => S.interp (env x) F)
                  (S.iall fun x => S.interp (env x) G)) h = 1
  ax_all_iand : ∀ (P Q : S.Inst → S.IProp) (h : S.IProp),
    S.Cons h →
    S.PrI (S.iiff (S.iall fun x => S.iand (P x) (Q x)) (S.iand (S.iall P) (S.iall Q))) h = 1

/-! ### D.1 修復前の公理群は False を導かない: 退化した項モデル -/

namespace OldTermModel

/-- 自由な項。事例の領域は Unit。全称命題 all P は関数 P : Unit → T を引数にとる。 -/
inductive T : Type where
  | tru : T
  | and : T → T → T
  | or  : T → T → T
  | not : T → T
  | iff : T → T → T
  | all : (Unit → T) → T

/-- 退化した付値: 連言・選言・否定は真理値計算、全称命題はすべて真、
同値 a ≡ b は連言 ab と読む (Def. VIII の但し書きなし双条件が要求する形)。 -/
def val : T → Bool
  | .tru => true
  | .and a b => val a && val b
  | .or a b => val a || val b
  | .not a => !(val a)
  | .iff a b => val a && val b
  | .all _ => true

/-- 確率: 前提 h によらず、結論の付値だけで 0/1。 -/
noncomputable def pr (p _h : T) : ℝ := if val p then 1 else 0

noncomputable def termOps : Ops where
  IProp := T
  Inst := Unit
  iand := T.and
  ior := T.or
  inot := T.not
  iiff := T.iff
  itrue := T.tru
  PrI := pr
  Cons := fun _ => True
  iall := T.all

theorem old_def_IX_i (p q h : T) : pr (T.and p (T.not q)) h + pr (T.and p q) h = pr p h := by
  cases hp : val p <;> cases hq : val q <;> simp [pr, val, hp, hq]

theorem old_def_X_left_i (p q h : T) : pr (T.and p q) h = pr p (T.and q h) * pr q h := by
  cases hp : val p <;> cases hq : val q <;> simp [pr, val, hp, hq]

theorem old_def_X_right_i (p q h : T) : pr (T.and p q) h = pr q (T.and p h) * pr p h := by
  cases hp : val p <;> cases hq : val q <;> simp [pr, val, hp, hq]

theorem old_ax_range_lo_i (p h : T) : 0 ≤ pr p h := by
  simp only [pr]; split_ifs <;> norm_num

theorem old_ax_range_hi_i (p h : T) : pr p h ≤ 1 := by
  simp only [pr]; split_ifs <;> norm_num

/-- 但し書きなしの Def. VIII 双条件: 同値を連言と読むので両辺が一致する。 -/
theorem old_def_VIII_i (a b h : T) :
    pr (T.iff a b) h = 1 ↔ (pr b (T.and a h) = 1 ∧ pr a (T.and b h) = 1) := by
  cases ha : val a <;> cases hb : val b <;> simp [pr, val, ha, hb]

/-- 但し書きなしの ax_iii_all: 全称命題はすべて真なので、その同値 (連言) も真。 -/
theorem old_ax_iii_all (F G : Form) (env : Unit → ℕ → T) (h : T)
    (_ht : Taut (Form.iffF F G)) :
    pr (T.iff (T.all fun x => termOps.interp (env x) F)
              (T.all fun x => termOps.interp (env x) G)) h = 1 := by
  simp [pr, val]

/-- 但し書きなしの ax_all_iand: 同様。 -/
theorem old_ax_all_iand (P Q : Unit → T) (h : T) :
    pr (T.iff (T.all fun x => T.and (P x) (Q x)) (T.and (T.all P) (T.all Q))) h = 1 := by
  simp [pr, val]

/-- **修復前の公理群は項モデルで成立する**。 -/
theorem old_sys : OldSys termOps where
  def_IX_i := old_def_IX_i
  def_X_left_i := old_def_X_left_i
  def_X_right_i := old_def_X_right_i
  ax_range_lo_i := old_ax_range_lo_i
  ax_range_hi_i := old_ax_range_hi_i
  def_VIII_i := old_def_VIII_i
  ax_iii_all := old_ax_iii_all
  ax_all_iand := old_ax_all_iand

/-- **修復前の公理群から False は導けない** (モデルが存在する)。 -/
theorem old_axioms_not_refutable : ¬ ∀ S : Ops, OldSys S → False :=
  fun H => H termOps old_sys

/-- ただし項モデルは退化している: 同値 (a ≡ a)/h が確実でない命題 a がある
(a := ¬⊤ で (a ≡ a) は連言 aa と読まれ、付値 0)。Keynes の公理 (iii) (aa ≡ a 等の
恒真式の確実性) を任意の h に対して加えると、このモデルは落ちる。 -/
theorem old_model_degenerate : pr (T.iff (T.not T.tru) (T.not T.tru)) T.tru = 0 := by
  simp [pr, val]

end OldTermModel

/-! ### D.2 修復版の公理群の有限モデル (世界集合 W・事例集合 Inst は任意の有限型) -/

namespace FinModel

variable {W : Type} [Fintype W] [DecidableEq W] {Inst : Type} [Fintype Inst]

/-- 命題 = 世界の集合。 -/
abbrev M (W : Type) := Finset W

def mand (p q : M W) : M W := p ∩ q
def mor  (p q : M W) : M W := p ∪ q
def mnot (p : M W) : M W := pᶜ
def miff (p q : M W) : M W := (p ∩ q) ∪ (pᶜ ∩ qᶜ)
def mtrue : M W := Finset.univ
/-- 全称量化子: すべての事例 x で P x に属する世界の集合。 -/
def mall (P : Inst → M W) : M W := Finset.univ.filter (fun w => ∀ x, w ∈ P x)

/-- 条件付き相対頻度 (質量比)。h.card = 0 のときは 0 と約定 (phase6c_model と同じ)。 -/
noncomputable def pr (p h : M W) : ℝ :=
  if h.card = 0 then 0 else ((p ∩ h).card : ℝ) / h.card

/-- 整合性 = 充足可能性 (質量 ≠ 0)。 -/
def mcons (h : M W) : Prop := h.Nonempty

omit [Fintype W] in
theorem pr_of_card_zero {p h : M W} (hh : h.card = 0) : pr p h = 0 := by
  simp [pr, hh]

omit [Fintype W] in
theorem pr_of_card_ne_zero {p h : M W} (hh : h.card ≠ 0) :
    pr p h = ((p ∩ h).card : ℝ) / h.card := by
  simp [pr, hh]

omit [Fintype W] [DecidableEq W] in
theorem mcons_iff_card {h : M W} : mcons h ↔ h.card ≠ 0 :=
  Finset.card_ne_zero.symm

omit [Fintype W] in
/-- 前提が整合なとき、確実 ⟺ 前提が結論を含む。 -/
theorem pr_eq_one_iff {p h : M W} (hh : h.card ≠ 0) : pr p h = 1 ↔ h ⊆ p := by
  have hpos : (0 : ℝ) < h.card := by exact_mod_cast Nat.pos_of_ne_zero hh
  rw [pr_of_card_ne_zero hh, div_eq_one_iff_eq hpos.ne']
  constructor
  · intro H
    have hc : (p ∩ h).card = h.card := by exact_mod_cast H
    have e : p ∩ h = h := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hc.ge
    exact Finset.inter_eq_right.mp e
  · intro H
    rw [Finset.inter_eq_right.mpr H]

omit [Fintype W] in
theorem card_ne_zero_of_inter {a h : M W} (hc : (a ∩ h).card ≠ 0) : h.card ≠ 0 := by
  intro hh
  apply hc
  exact Nat.eq_zero_of_le_zero (hh ▸ Finset.card_le_card Finset.inter_subset_right)

/-- Def. VIII の集合論的中身: h ⊆ (a ≡ b) ⟺ (a ∩ h ⊆ b ∧ b ∩ h ⊆ a)。 -/
theorem subset_miff_iff (a b h : M W) :
    h ⊆ miff a b ↔ (a ∩ h ⊆ b ∧ b ∩ h ⊆ a) := by
  simp only [miff, Finset.subset_iff, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
  constructor
  · intro H
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · rcases H hw.2 with ⟨_, hb⟩ | ⟨hna, _⟩
      · exact hb
      · exact absurd hw.1 hna
    · rcases H hw.2 with ⟨ha, _⟩ | ⟨_, hnb⟩
      · exact ha
      · exact absurd hw.1 hnb
  · rintro ⟨H1, H2⟩ w hw
    by_cases ha : w ∈ a
    · exact Or.inl ⟨ha, H1 ⟨ha, hw⟩⟩
    · exact Or.inr ⟨ha, fun hb => ha (H2 ⟨hb, hw⟩)⟩

/-- (a ≡ a) はどの前提にも含まれる。 -/
theorem subset_miff_self (a h : M W) : h ⊆ miff a a :=
  (subset_miff_iff a a h).mpr ⟨Finset.inter_subset_left, Finset.inter_subset_left⟩

theorem mem_mall (P : Inst → M W) (w : W) : w ∈ mall P ↔ ∀ x, w ∈ P x := by
  simp [mall]

/-- ∀ と連言の可換性は集合として成り立つ。 -/
theorem mall_mand (P Q : Inst → M W) :
    mall (fun x => mand (P x) (Q x)) = mand (mall P) (mall Q) := by
  ext w
  simp [mall, mand, forall_and]

/-! #### 各公理の成立 (公理の文をそのまま命題として証明) -/

theorem model_def_IX_i (p q h : M W) :
    pr (mand p (mnot q)) h + pr (mand p q) h = pr p h := by
  by_cases hh : h.card = 0
  · simp [pr, hh]
  · have key : (mand (mand p (mnot q)) h).card + (mand (mand p q) h).card
        = (mand p h).card := by
      have e1 : mand (mand p q) h = (mand p h).filter (fun w => w ∈ q) := by
        ext w; simp [mand, Finset.mem_filter]; tauto
      have e2 : mand (mand p (mnot q)) h = (mand p h).filter (fun w => ¬ w ∈ q) := by
        ext w; simp [mand, mnot, Finset.mem_filter]; tauto
      rw [e1, e2, add_comm]
      exact Finset.card_filter_add_card_filter_not _
    simp only [pr, if_neg hh]
    rw [← add_div]
    congr 1
    exact_mod_cast key

omit [Fintype W] in
theorem model_def_X_left_i (p q h : M W) :
    pr (mand p q) h = pr p (mand q h) * pr q h := by
  by_cases hh : h.card = 0
  · simp [pr, hh]
  by_cases hqh : (mand q h).card = 0
  · have hz : (mand (mand p q) h).card = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [← hqh]
      apply Finset.card_le_card
      intro w hw
      simp only [mand, Finset.mem_inter] at hw ⊢
      exact ⟨hw.1.2, hw.2⟩
    simp only [pr, if_neg hh, if_pos hqh]
    simp [mand] at hz
    simp [mand, hz]
  · simp only [mand] at hqh
    have hpos : (0 : ℝ) < h.card := by exact_mod_cast Nat.pos_of_ne_zero hh
    have hqpos : (0 : ℝ) < (q ∩ h).card := by exact_mod_cast Nat.pos_of_ne_zero hqh
    simp only [pr, mand, if_neg hh, if_neg hqh, Finset.inter_assoc]
    field_simp

omit [Fintype W] in
theorem model_def_X_right_i (p q h : M W) :
    pr (mand p q) h = pr q (mand p h) * pr p h := by
  have e : mand p q = mand q p := by simp [mand, Finset.inter_comm]
  rw [e]
  exact model_def_X_left_i q p h

omit [Fintype W] in
theorem model_ax_range_lo_i (p h : M W) : 0 ≤ pr p h := by
  unfold pr
  split_ifs
  · exact le_refl 0
  · positivity

omit [Fintype W] in
theorem model_ax_range_hi_i (p h : M W) : pr p h ≤ 1 := by
  by_cases hh : h.card = 0
  · simp [pr, hh]
  · have hpos : (0 : ℝ) < h.card := by exact_mod_cast Nat.pos_of_ne_zero hh
    rw [pr_of_card_ne_zero hh, div_le_one hpos]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right

/-- Def. VIII 双条件読み、但し書き付き (本ファイルの公理には含めないが、修復版の
Def. VIII もこのモデルで成り立つことの記録)。 -/
theorem model_def_VIII_i (a b h : M W) (hca : mcons (mand a h)) (hcb : mcons (mand b h)) :
    pr (miff a b) h = 1 ↔ (pr b (mand a h) = 1 ∧ pr a (mand b h) = 1) := by
  have hca' : (mand a h).card ≠ 0 := mcons_iff_card.mp hca
  have hcb' : (mand b h).card ≠ 0 := mcons_iff_card.mp hcb
  have hh : h.card ≠ 0 := card_ne_zero_of_inter hca'
  rw [pr_eq_one_iff hh, pr_eq_one_iff hca', pr_eq_one_iff hcb']
  exact subset_miff_iff a b h

/-- 有限モデルの結合子の組。 -/
noncomputable def finOps (W : Type) [Fintype W] [DecidableEq W] (Inst : Type) [Fintype Inst] :
    Ops where
  IProp := M W
  Inst := Inst
  iand := mand
  ior := mor
  inot := mnot
  iiff := miff
  itrue := mtrue
  PrI := pr
  Cons := mcons
  iall := mall

/-- 構文の有限モデル解釈。 -/
def finInterp (env : ℕ → M W) : Form → M W
  | .var n    => env n
  | .tru      => mtrue
  | .fls      => mnot mtrue
  | .conj f g => mand (finInterp env f) (finInterp env g)
  | .disj f g => mor (finInterp env f) (finInterp env g)
  | .neg f    => mnot (finInterp env f)
  | .iffF f g => miff (finInterp env f) (finInterp env g)

theorem finOps_interp (env : ℕ → M W) (f : Form) :
    (finOps W Inst).interp env f = finInterp env f := by
  induction f with
  | var n => rfl
  | tru => rfl
  | fls => rfl
  | conj f g ihf ihg => simp only [Ops.interp]; rw [ihf, ihg]; rfl
  | disj f g ihf ihg => simp only [Ops.interp]; rw [ihf, ihg]; rfl
  | neg f ihf => simp only [Ops.interp]; rw [ihf]; rfl
  | iffF f g ihf ihg => simp only [Ops.interp]; rw [ihf, ihg]; rfl

/-- 解釈の帰属 ⟺ 世界での真理値評価。 -/
theorem mem_finInterp (env : ℕ → M W) (f : Form) (w : W) :
    w ∈ finInterp env f ↔ evalB (fun n => decide (w ∈ env n)) f = true := by
  induction f with
  | var n => simp [finInterp, evalB]
  | tru => simp [finInterp, evalB, mtrue]
  | fls => simp [finInterp, evalB, mtrue, mnot]
  | conj f g ihf ihg => simp [finInterp, evalB, mand, ihf, ihg]
  | disj f g ihf ihg => simp [finInterp, evalB, mor, ihf, ihg]
  | neg f ihf => simp [finInterp, evalB, mnot, ihf]
  | iffF f g ihf ihg =>
    simp only [finInterp, evalB, miff, Finset.mem_union, Finset.mem_inter, Finset.mem_compl,
      ihf, ihg]
    cases evalB (fun n => decide (w ∈ env n)) f <;> cases evalB (fun n => decide (w ∈ env n)) g <;>
      simp

/-- Ax.(iii) 但し書き付き: 整合な h の下で恒真式は確実。 -/
theorem model_ax_iii_taut (f : Form) (env : ℕ → M W) (h : M W) (hc : mcons h) (ht : Taut f) :
    pr (finInterp env f) h = 1 := by
  rw [pr_eq_one_iff (mcons_iff_card.mp hc)]
  intro w _
  rw [mem_finInterp]
  exact ht _

omit [Fintype W] in
/-- cons_of_pos: a/h ≠ 0 かつ h 整合ならば ah 整合。 -/
theorem model_cons_of_pos (a h : M W) : pr a h ≠ 0 → mcons h → mcons (mand a h) := by
  intro hne _
  rw [mcons_iff_card]
  intro hz
  apply hne
  by_cases hh : h.card = 0
  · exact pr_of_card_zero hh
  · rw [pr_of_card_ne_zero hh]
    simp only [mand] at hz
    simp [hz]

/-- 行列が同値な全称命題は集合として一致する。 -/
theorem mall_eq_of_taut (F G : Form) (env : Inst → ℕ → M W) (ht : Taut (Form.iffF F G)) :
    (mall fun x => finInterp (env x) F) = (mall fun x => finInterp (env x) G) := by
  ext w
  simp only [mem_mall, mem_finInterp]
  apply forall_congr'
  intro x
  have H := ht (fun n => decide (w ∈ env x n))
  simp only [evalB, beq_iff_eq] at H
  rw [H]

/-- ax_iii_all 但し書き付き: 整合な h の下で、行列が同値な全称命題は確実に同値。 -/
theorem model_ax_iii_all (F G : Form) (env : Inst → ℕ → M W) (h : M W) (hc : mcons h)
    (ht : Taut (Form.iffF F G)) :
    pr (miff (mall fun x => finInterp (env x) F) (mall fun x => finInterp (env x) G)) h = 1 := by
  rw [mall_eq_of_taut F G env ht, pr_eq_one_iff (mcons_iff_card.mp hc)]
  exact subset_miff_self _ _

/-- ax_all_iand 但し書き付き。 -/
theorem model_ax_all_iand (P Q : Inst → M W) (h : M W) (hc : mcons h) :
    pr (miff (mall fun x => mand (P x) (Q x)) (mand (mall P) (mall Q))) h = 1 := by
  rw [mall_mand, pr_eq_one_iff (mcons_iff_card.mp hc)]
  exact subset_miff_self _ _

/-- **有限モデルは修復版の公理群をすべて満たす**。 -/
theorem finSys (W : Type) [Fintype W] [DecidableEq W] (Inst : Type) [Fintype Inst] :
    Sys (finOps W Inst) where
  def_IX_i := model_def_IX_i
  def_X_left_i := model_def_X_left_i
  def_X_right_i := model_def_X_right_i
  ax_range_lo_i := model_ax_range_lo_i
  ax_range_hi_i := model_ax_range_hi_i
  ax_iii_taut := fun f env h hc ht => by
    show pr ((finOps W Inst).interp env f) h = 1
    rw [finOps_interp]
    exact model_ax_iii_taut f env h hc ht
  cons_of_pos := model_cons_of_pos
  ax_iii_all := fun F G env h hc ht => by
    simp only [finOps_interp]
    exact model_ax_iii_all (Inst := Inst) F G env h hc ht
  ax_all_iand := fun P Q h hc => model_ax_all_iand (Inst := Inst) P Q h hc

/-- 但し書きなしの旧 Def. VIII はこのモデルで偽 (a = b = ∅、h = ⊤)。W は空でないとする。 -/
theorem model_old_def_VIII_fails [Nonempty W] :
    ∃ a b h : M W, ¬ (pr (miff a b) h = 1 ↔ (pr b (mand a h) = 1 ∧ pr a (mand b h) = 1)) := by
  refine ⟨∅, ∅, Finset.univ, ?_⟩
  have hu : (Finset.univ : M W).card ≠ 0 := by
    rw [Finset.card_univ]; exact Fintype.card_ne_zero
  have h1 : pr (miff (∅ : M W) ∅) (Finset.univ : M W) = 1 := by
    rw [pr_eq_one_iff hu]
    exact subset_miff_self _ _
  have h2 : pr (∅ : M W) (mand ∅ (Finset.univ : M W)) = 0 := by simp [pr, mand]
  rw [h1, h2]
  norm_num

/-- 但し書きなしの旧 ax_iii_all はこのモデルで偽: 矛盾する前提 ∅ の下で
(∀x ⊤ ≡ ∀x ⊤) の値は約定 0。 -/
theorem model_old_ax_iii_all_fails :
    ∃ (F G : Form) (env : Inst → ℕ → M W) (h : M W), Taut (Form.iffF F G) ∧
      pr (miff (mall fun x => finInterp (env x) F) (mall fun x => finInterp (env x) G)) h ≠ 1 :=
  ⟨Form.tru, Form.tru, fun _ _ => ∅, ∅, fun _ => rfl, by simp [pr]⟩

end FinModel

/-! ### D.2 (続) §B の反例モデルは修復版の公理群の事例である -/

namespace Erratum19_17InModel

open FinModel

/-- 世界 (f₁(a), f₂(a), f₁(b), f₂(b)) と事例 a, b, c (§B の反例モデルと同じ)。 -/
abbrev W := Erratum19_17Countermodel.World
abbrev I := Erratum19_17Countermodel.I

/-- Bool 版の命題関数を世界集合に写す。 -/
def lift (φ : I → W → Bool) : I → M W := fun i => Finset.univ.filter (fun w => φ i w = true)

/-- g(φ, f) の有限モデル版 (finOps の g と定義的に一致): ∀x(¬φ(x) ∨ f(x))。 -/
def gM (φ f : I → M W) : M W := mall fun x => mor (mnot (φ x)) (f x)

def Φ₁ : I → M W := lift Erratum19_17Countermodel.φ₁B
def Φ₂ : I → M W := lift Erratum19_17Countermodel.φ₂B
def F₁ : I → M W := lift Erratum19_17Countermodel.f₁B
def F₂ : I → M W := lift Erratum19_17Countermodel.f₂B
/-- φ ≡ φ₁φ₂ (前提 #15)。 -/
def Φ : I → M W := fun i => mand (Φ₁ i) (Φ₂ i)
/-- 背景 h: 全 16 世界。 -/
def hM : M W := Finset.univ

/-- 質量の数え上げ (§B の masses_by_enumeration と同じ値を世界集合の上で)。 -/
theorem cards :
    (gM Φ F₁).card = 4 ∧
    (gM (fun i => mand (Φ i) (F₁ i)) F₂).card = 9 ∧
    (gM Φ (fun i => mand (F₁ i) (F₂ i))).card = 1 ∧
    (gM Φ₁ Φ₂).card = 0 ∧
    (gM F₁ F₂).card = 9 ∧
    Fintype.card W = 16 := by
  decide

theorem pr_hM (p : M W) : pr p hM = (p.card : ℝ) / 16 := by
  obtain ⟨_, _, _, _, _, c16⟩ := cards
  have hu : (Finset.univ : M W).card = 16 := by rw [Finset.card_univ, c16]
  simp only [pr, hM, Finset.inter_univ, hu]
  norm_num

/-- **前提は整合** (公理 (i) の但し書きが満たされる): 背景 h と、修正形の第 1 因子の
前提 g(φ,f₁)h はどちらも空でない。 -/
theorem premises_consistent : mcons hM ∧ mcons (mand (gM Φ F₁) hM) := by
  obtain ⟨c4, _, _, _, _, _⟩ := cards
  constructor
  · exact Finset.univ_nonempty
  · rw [mcons_iff_card]
    simp only [mand, hM, Finset.inter_univ, c4]
    norm_num

/-- **印刷の前提 #13, #14 は成立**: g(φ₁,φ₂)/h = 0 ≠ 1、g(f₁,f₂)/h = 9/16 ≠ 1。 -/
theorem hypotheses_of_17_hold : pr (gM Φ₁ Φ₂) hM ≠ 1 ∧ pr (gM F₁ F₂) hM ≠ 1 := by
  obtain ⟨_, _, _, c0, c9, _⟩ := cards
  rw [pr_hM, pr_hM, c0, c9]
  norm_num

/-- **印刷形 #17 第 2 行はモデルで破れる**: 1/16 ≠ 9/16 · 1/4。 -/
theorem printed_form_fails :
    pr (gM Φ (fun i => mand (F₁ i) (F₂ i))) hM
      ≠ pr (gM (fun i => mand (Φ i) (F₁ i)) F₂) hM * pr (gM Φ F₁) hM := by
  obtain ⟨c4, c9, c1, _, _, _⟩ := cards
  rw [pr_hM, pr_hM, pr_hM, c4, c9, c1]
  norm_num

/-- **印刷形は修復版の公理群から導けない**: 修復版の公理群 (構造 Sys) を満たす任意の
構造で、整合な h の下に g(φ,f₁f₂)/h = g(φf₁,f₂)/h · g(φ,f₁)/h が成り立つ、という
主張は偽 (有限モデルで破れる)。 -/
theorem printed_17_not_derivable :
    ¬ ∀ (S : Ops), Sys S → ∀ (φ f₁ f₂ : S.Inst → S.IProp) (h : S.IProp), S.Cons h →
      S.PrI (S.g φ (S.pand f₁ f₂)) h = S.PrI (S.g (S.pand φ f₁) f₂) h * S.PrI (S.g φ f₁) h := by
  intro H
  have := H (finOps W I) (finSys W I) Φ F₁ F₂ hM premises_consistent.1
  exact printed_form_fails this

end Erratum19_17InModel

namespace StrictnessInModel

open FinModel

/-- 世界 w₁ := true, w₂ := false と事例 1 個 (§B の StrictnessCountermodel と同じ)。 -/
abbrev W := StrictnessCountermodel.World
abbrev I := StrictnessCountermodel.I

def lift (φ : I → W → Bool) : I → M W := fun i => Finset.univ.filter (fun w => φ i w = true)
def gM (φ f : I → M W) : M W := mall fun x => mor (mnot (φ x)) (f x)

def Φ₁ : I → M W := lift StrictnessCountermodel.φ₁B
def Φ₂ : I → M W := lift StrictnessCountermodel.φ₂B
def F₁ : I → M W := lift StrictnessCountermodel.f₁B
def F₂ : I → M W := lift StrictnessCountermodel.f₂B
def Φ : I → M W := fun i => mand (Φ₁ i) (Φ₂ i)
def F : I → M W := fun i => mand (F₁ i) (F₂ i)
def hM : M W := Finset.univ

theorem cards :
    (gM Φ₁ Φ₂).card = 1 ∧ (gM F₁ F₂).card = 1 ∧
    (gM Φ F₁).card = 2 ∧ (gM Φ F).card = 2 ∧ (gM Φ₁ F).card = 2 ∧
    Fintype.card W = 2 := by
  decide

theorem pr_hM (p : M W) : pr p hM = (p.card : ℝ) / 2 := by
  obtain ⟨_, _, _, _, _, c2⟩ := cards
  have hu : (Finset.univ : M W).card = 2 := by rw [Finset.card_univ, c2]
  simp only [pr, hM, Finset.inter_univ, hu]
  norm_num

/-- 背景 h は整合。 -/
theorem premise_consistent : mcons hM := Finset.univ_nonempty

/-- 独立性の前提 (#13, #14) は成立: 1/2 ≠ 1。 -/
theorem independence_premises_hold : pr (gM Φ₁ Φ₂) hM ≠ 1 ∧ pr (gM F₁ F₂) hM ≠ 1 := by
  obtain ⟨c1, c1', _, _, _, _⟩ := cards
  rw [pr_hM, pr_hM, c1, c1']
  norm_num

/-- 連鎖は等号で成立し、狭義不等式はどちらも破れる (修復版の公理群のモデルの上で)。 -/
theorem chain_is_equality :
    pr (gM Φ F₁) hM = pr (gM Φ F) hM ∧ pr (gM Φ F) hM = pr (gM Φ₁ F) hM := by
  obtain ⟨_, _, c2, c2', c2'', _⟩ := cards
  rw [pr_hM, pr_hM, pr_hM, c2, c2', c2'']
  norm_num

end StrictnessInModel

end AxiomCheck

end KeynesIII

/-! ## 監査クエリ (Phase 9b) -/

#check @KeynesIII.th_19_16_src
#check @KeynesIII.th_19_17
#check @KeynesIII.th_19_17_src_iff
#check @KeynesIII.th_19_18_src
#check @KeynesIII.Erratum19_17Countermodel.printed_form_fails
#check @KeynesIII.Erratum19_17Countermodel.hypotheses_of_17_hold
#check @KeynesIII.StrictnessCountermodel.chain_is_equality
#check @KeynesIII.QuantifierNecessity.th_19_16_eq_fails_exists
#check @KeynesIII.QuantifierNecessity.th_19_16_eq_fails_twist
#check @KeynesIII.AxiomCheck.OldTermModel.old_axioms_not_refutable
#check @KeynesIII.AxiomCheck.FinModel.finSys
#check @KeynesIII.AxiomCheck.Erratum19_17InModel.printed_17_not_derivable

-- 移植定理 (phase6c 修復版の再掲) — 全 10 本
#print axioms KeynesIII.itrue_certain
#print axioms KeynesIII.true_conj
#print axioms KeynesIII.th_13_1_i
#print axioms KeynesIII.taut_neg_zero
#print axioms KeynesIII.conj_neg_cert_zero
#print axioms KeynesIII.th_12_i
#print axioms KeynesIII.subst_all
#print axioms KeynesIII.pr_all_iand
#print axioms KeynesIII.pr_conj_le_left_i
#print axioms KeynesIII.pr_conj_le_right_i
-- A・B・A (続)
#print axioms KeynesIII.A_three
#print axioms KeynesIII.Abar_example
#print axioms KeynesIII.th_19_16_src
#print axioms KeynesIII.pr_g_concl_split
#print axioms KeynesIII.th_19_17
#print axioms KeynesIII.th_19_17_src_iff
#print axioms KeynesIII.th_19_18_src
#print axioms KeynesIII.Erratum19_17Countermodel.masses_consistent
#print axioms KeynesIII.Erratum19_17Countermodel.corrected_form_holds
#print axioms KeynesIII.Erratum19_17Countermodel.printed_form_fails
#print axioms KeynesIII.Erratum19_17Countermodel.inequality_holds
#print axioms KeynesIII.Erratum19_17Countermodel.masses_by_enumeration
#print axioms KeynesIII.Erratum19_17Countermodel.instance_c_inert
#print axioms KeynesIII.Erratum19_17Countermodel.masses_match_enumeration
#print axioms KeynesIII.Erratum19_17Countermodel.hypotheses_of_17_hold
#print axioms KeynesIII.Erratum19_17Countermodel.premises_consistent
#print axioms KeynesIII.StrictnessCountermodel.masses_by_enumeration
#print axioms KeynesIII.StrictnessCountermodel.masses_match_enumeration
#print axioms KeynesIII.StrictnessCountermodel.independence_premises_hold
#print axioms KeynesIII.StrictnessCountermodel.premises_consistent
#print axioms KeynesIII.StrictnessCountermodel.chain_is_equality
#print axioms KeynesIII.QuantifierNecessity.taut_16
#print axioms KeynesIII.QuantifierNecessity.exists_respects_taut
#print axioms KeynesIII.QuantifierNecessity.all_iand_fails_exists
#print axioms KeynesIII.QuantifierNecessity.th_19_16_eq_fails_exists
#print axioms KeynesIII.QuantifierNecessity.twist_conj
#print axioms KeynesIII.QuantifierNecessity.iii_all_fails_twist
#print axioms KeynesIII.QuantifierNecessity.th_19_16_eq_fails_twist
#print axioms KeynesIII.p_sec8_nil
#print axioms KeynesIII.p_sec9_single
-- D. 公理群の検査 (axiom 宣言を含まないこと = propext, Classical.choice, Quot.sound のみ)
-- 補助定理を含む全 47 本
-- D.1 OldTermModel
#print axioms KeynesIII.AxiomCheck.OldTermModel.old_def_IX_i
#print axioms KeynesIII.AxiomCheck.OldTermModel.old_def_X_left_i
#print axioms KeynesIII.AxiomCheck.OldTermModel.old_def_X_right_i
#print axioms KeynesIII.AxiomCheck.OldTermModel.old_ax_range_lo_i
#print axioms KeynesIII.AxiomCheck.OldTermModel.old_ax_range_hi_i
#print axioms KeynesIII.AxiomCheck.OldTermModel.old_def_VIII_i
#print axioms KeynesIII.AxiomCheck.OldTermModel.old_ax_iii_all
#print axioms KeynesIII.AxiomCheck.OldTermModel.old_ax_all_iand
#print axioms KeynesIII.AxiomCheck.OldTermModel.old_sys
#print axioms KeynesIII.AxiomCheck.OldTermModel.old_axioms_not_refutable
#print axioms KeynesIII.AxiomCheck.OldTermModel.old_model_degenerate
-- D.2 FinModel
#print axioms KeynesIII.AxiomCheck.FinModel.pr_of_card_zero
#print axioms KeynesIII.AxiomCheck.FinModel.pr_of_card_ne_zero
#print axioms KeynesIII.AxiomCheck.FinModel.mcons_iff_card
#print axioms KeynesIII.AxiomCheck.FinModel.pr_eq_one_iff
#print axioms KeynesIII.AxiomCheck.FinModel.card_ne_zero_of_inter
#print axioms KeynesIII.AxiomCheck.FinModel.subset_miff_iff
#print axioms KeynesIII.AxiomCheck.FinModel.subset_miff_self
#print axioms KeynesIII.AxiomCheck.FinModel.mem_mall
#print axioms KeynesIII.AxiomCheck.FinModel.mall_mand
#print axioms KeynesIII.AxiomCheck.FinModel.model_def_IX_i
#print axioms KeynesIII.AxiomCheck.FinModel.model_def_X_left_i
#print axioms KeynesIII.AxiomCheck.FinModel.model_def_X_right_i
#print axioms KeynesIII.AxiomCheck.FinModel.model_ax_range_lo_i
#print axioms KeynesIII.AxiomCheck.FinModel.model_ax_range_hi_i
#print axioms KeynesIII.AxiomCheck.FinModel.model_def_VIII_i
#print axioms KeynesIII.AxiomCheck.FinModel.finOps_interp
#print axioms KeynesIII.AxiomCheck.FinModel.mem_finInterp
#print axioms KeynesIII.AxiomCheck.FinModel.model_ax_iii_taut
#print axioms KeynesIII.AxiomCheck.FinModel.model_cons_of_pos
#print axioms KeynesIII.AxiomCheck.FinModel.mall_eq_of_taut
#print axioms KeynesIII.AxiomCheck.FinModel.model_ax_iii_all
#print axioms KeynesIII.AxiomCheck.FinModel.model_ax_all_iand
#print axioms KeynesIII.AxiomCheck.FinModel.finSys
#print axioms KeynesIII.AxiomCheck.FinModel.model_old_def_VIII_fails
#print axioms KeynesIII.AxiomCheck.FinModel.model_old_ax_iii_all_fails
-- D.2 (続) Erratum19_17InModel
#print axioms KeynesIII.AxiomCheck.Erratum19_17InModel.cards
#print axioms KeynesIII.AxiomCheck.Erratum19_17InModel.pr_hM
#print axioms KeynesIII.AxiomCheck.Erratum19_17InModel.premises_consistent
#print axioms KeynesIII.AxiomCheck.Erratum19_17InModel.hypotheses_of_17_hold
#print axioms KeynesIII.AxiomCheck.Erratum19_17InModel.printed_form_fails
#print axioms KeynesIII.AxiomCheck.Erratum19_17InModel.printed_17_not_derivable
-- D.2 (続) StrictnessInModel
#print axioms KeynesIII.AxiomCheck.StrictnessInModel.cards
#print axioms KeynesIII.AxiomCheck.StrictnessInModel.pr_hM
#print axioms KeynesIII.AxiomCheck.StrictnessInModel.premise_consistent
#print axioms KeynesIII.AxiomCheck.StrictnessInModel.independence_premises_hold
#print axioms KeynesIII.AxiomCheck.StrictnessInModel.chain_is_equality
