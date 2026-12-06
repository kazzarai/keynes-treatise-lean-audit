/-
# others/tp15x17/sharp_check_7g.lean — Limits55 と phase7g の th_15_55_worked

**比較用 (limits_55_sharp.lean の付属、B69)。台帳の行は無く、判定数にも数えない。**
phase7g (名前空間 Keynes) は外延担体の公理 `Keynes.Pr` を宣言するので、本体
limits_55_sharp.lean には import しない。ここでは phase7g と本体を両方 import し、
  (1) 本体の `Limits55` が th_15_55_worked の結論と同じ文であること (定義の展開だけ)、
  (2) 本体の A2 (limits_of_seven) の限界の部分が th_15_55_worked そのものから出ること、
  (3) th_15_55_worked に無い向き: その結論に a ⩽ d、b ⩽ e を足すと、th_15_55_worked の前提
      (0 以上の七つの文字と (i.)–(vi.)) を満たす文字があること (本体の exists_seven)
を確かめる。どれも Keynes の公理を使わない (末尾の #print axioms)。
-/

import phases.keynes_part_ii_phase7g
import others.tp15x17.limits_55_sharp

namespace TP15x17.Sharp.Check7g

/-- (1) `Limits55` は th_15_55_worked の結論と同じ文。 -/
theorem limits55_is_worked (a b c d e : ℝ) :
    Limits55 a b c d e
      ↔ ((a ≤ c ∧ b ≤ c) ∧ (c ≤ a + b ∧ c ≤ a + 1 - d ∧ c ≤ b + 1 - e)) :=
  Iff.rfl

/-- (2) 0 以上の七つの文字が (i.)–(vi.) を満たせば c は限界のなかにある: phase7g の
th_15_55_worked をそのまま呼ぶ。 -/
theorem limits_of_seven_via_7g {a b c d e : ℝ} (hs : Solvable a b c d e) :
    Limits55 a b c d e := by
  obtain ⟨lam, mu, nu, rho, sig, tau, ups, hlam, hmu, hnu, hrho, hsig, htau, hups,
    h1, h2, h3, h4, h5, h6⟩ := hs
  exact Keynes.th_15_55_worked lam mu nu rho sig tau ups a b c d e h1 h2 h3 h4 h5 h6
    hlam hmu hnu hrho hsig htau hups

/-- (3) th_15_55_worked の逆向き: その結論と a ⩽ d、b ⩽ e から、th_15_55_worked の前提を満たす
七つの文字がある。 -/
theorem worked_converse {a b c d e : ℝ} (had : a ≤ d) (hbe : b ≤ e)
    (w : (a ≤ c ∧ b ≤ c) ∧ (c ≤ a + b ∧ c ≤ a + 1 - d ∧ c ≤ b + 1 - e)) :
    ∃ lam mu nu rho sig tau ups : ℝ,
      lam + nu = a ∧ lam + sig = b ∧ lam + nu + sig = c ∧ lam + mu + nu + rho = d
        ∧ lam + mu + sig + tau = e ∧ lam + mu + nu + rho + sig + tau + ups = 1
        ∧ 0 ≤ lam ∧ 0 ≤ mu ∧ 0 ≤ nu ∧ 0 ≤ rho ∧ 0 ≤ sig ∧ 0 ≤ tau ∧ 0 ≤ ups := by
  obtain ⟨lam, mu, nu, rho, sig, tau, ups, hlam, hmu, hnu, hrho, hsig, htau, hups,
    h1, h2, h3, h4, h5, h6⟩ := exists_seven had hbe w
  exact ⟨lam, mu, nu, rho, sig, tau, ups, h1, h2, h3, h4, h5, h6,
    hlam, hmu, hnu, hrho, hsig, htau, hups⟩

end TP15x17.Sharp.Check7g

/-! # 監査クエリ (判定数には数えない) -/

#print axioms Keynes.th_15_55_worked
#print axioms TP15x17.Sharp.Check7g.limits55_is_worked
#print axioms TP15x17.Sharp.Check7g.limits_of_seven_via_7g
#print axioms TP15x17.Sharp.Check7g.worked_converse
