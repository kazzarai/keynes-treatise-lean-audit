/-
# others/tp15x17/worked_check_7g.lean — 消去の連鎖 (elimination_rows) と phase7g の th_15_55_worked

**比較用 (interval_from_ch15_55.lean の付属、B68)。台帳の行は無く、判定数にも数えない。**
phase7g (名前空間 Keynes、外延担体 Pr : Prop → Prop → ℝ と Keynes.Intensional) と phase10e
(名前空間 KeynesI) は宣言する名前が重ならないので同時に import できる。ここでは両方を
import し、本体 interval_from_ch15_55 の消去の連鎖 elimination_rows ((55) の行 r057〜r066 を
順に呼ぶ) の結論から、phase7g の th_15_55_worked (単一 linarith の showcase) の結論
(a ⩽ c ∧ b ⩽ c) ∧ (c ⩽ a + b ∧ c ⩽ a + 1 − d ∧ c ⩽ b + 1 − e) が線形算術だけで出ることを
確かめる (逆向きも)。th_15_55_worked の前提 0 ⩽ μ は elimination_rows には要らない。
-/

import phases.keynes_part_ii_phase7g
import others.tp15x17.interval_from_ch15_55

namespace TP15x17.From55.Check7g

/-- elimination_rows の結論 (r060 の三つと r066 の二つ) から th_15_55_worked の結論の形へ。 -/
theorem worked_form_of_rows (a b c d e : ℝ)
    (r060 : c - a ≥ 0 ∧ c - b ≥ 0 ∧ a + b - c ≥ 0)
    (r066 : d - a ≥ c + d + e - a - b - 1 ∧ e - b ≥ c + d + e - a - b - 1) :
    (a ≤ c ∧ b ≤ c) ∧ (c ≤ a + b ∧ c ≤ a + 1 - d ∧ c ≤ b + 1 - e) := by
  obtain ⟨r1, r2, r3⟩ := r060
  obtain ⟨r4, r5⟩ := r066
  exact ⟨⟨by linarith only [r1], by linarith only [r2]⟩,
    by linarith only [r3], by linarith only [r5], by linarith only [r4]⟩

/-- th_15_55_worked の前提 (0 ⩽ μ を含む) から、本体の elimination_rows を経て th_15_55_worked と
同じ結論。0 ⩽ μ は使わない。 -/
theorem worked_via_rows (lam mu nu rho sig tau ups a b c d e : ℝ)
    (h1 : lam + nu = a) (h2 : lam + sig = b) (h3 : lam + nu + sig = c)
    (h4 : lam + mu + nu + rho = d) (h5 : lam + mu + sig + tau = e)
    (h6 : lam + mu + nu + rho + sig + tau + ups = 1)
    (hlam : 0 ≤ lam) (_hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (hrho : 0 ≤ rho)
    (hsig : 0 ≤ sig) (htau : 0 ≤ tau) (hups : 0 ≤ ups) :
    (a ≤ c ∧ b ≤ c) ∧ (c ≤ a + b ∧ c ≤ a + 1 - d ∧ c ≤ b + 1 - e) :=
  let r := TP15x17.From55.elimination_rows lam mu nu rho sig tau ups a b c d e
    h1 h2 h3 h4 h5 h6 hlam hnu hrho hsig htau hups
  worked_form_of_rows a b c d e r.1 r.2.2

/-- 逆向き: th_15_55_worked (phase7g) の結論から r060 の三つと r066 の二つの形へ。 -/
theorem rows_form_of_worked (a b c d e : ℝ)
    (w : (a ≤ c ∧ b ≤ c) ∧ (c ≤ a + b ∧ c ≤ a + 1 - d ∧ c ≤ b + 1 - e)) :
    (c - a ≥ 0 ∧ c - b ≥ 0 ∧ a + b - c ≥ 0) ∧
    (d - a ≥ c + d + e - a - b - 1 ∧ e - b ≥ c + d + e - a - b - 1) := by
  obtain ⟨⟨w1, w2⟩, w3, w4, w5⟩ := w
  exact ⟨⟨by linarith only [w1], by linarith only [w2], by linarith only [w3]⟩,
    by linarith only [w5], by linarith only [w4]⟩

/-- phase7g の th_15_55_worked がそのまま使えること (同時 import の確認)。 -/
theorem worked_7g_usable (lam mu nu rho sig tau ups a b c d e : ℝ)
    (h1 : lam + nu = a) (h2 : lam + sig = b) (h3 : lam + nu + sig = c)
    (h4 : lam + mu + nu + rho = d) (h5 : lam + mu + sig + tau = e)
    (h6 : lam + mu + nu + rho + sig + tau + ups = 1)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (hrho : 0 ≤ rho)
    (hsig : 0 ≤ sig) (htau : 0 ≤ tau) (hups : 0 ≤ ups) :
    (c - a ≥ 0 ∧ c - b ≥ 0 ∧ a + b - c ≥ 0) ∧
    (d - a ≥ c + d + e - a - b - 1 ∧ e - b ≥ c + d + e - a - b - 1) :=
  rows_form_of_worked a b c d e
    (Keynes.th_15_55_worked lam mu nu rho sig tau ups a b c d e
      h1 h2 h3 h4 h5 h6 hlam hmu hnu hrho hsig htau hups)

end TP15x17.From55.Check7g

/-! # 監査クエリ (判定数には数えない) -/

#print axioms Keynes.th_15_55_worked
#print axioms TP15x17.From55.elimination_rows
#print axioms TP15x17.From55.Check7g.worked_form_of_rows
#print axioms TP15x17.From55.Check7g.worked_via_rows
#print axioms TP15x17.From55.Check7g.rows_form_of_worked
#print axioms TP15x17.From55.Check7g.worked_7g_usable
