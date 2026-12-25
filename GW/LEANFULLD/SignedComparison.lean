import GW.LEANFULLD.Statement

/-! Two deterministic inequalities for the one-sided switch of S10.6. -/

namespace GW.LEANFULLD

/-- A remainder proportional to the starting moment can be absorbed
into its signed contribution. An upper bound on its absolute size
is unnecessary for this implication. -/
theorem signed_tilt_le_of_negative_start {T Y m β β₀ E e : ℝ}
    (hm : 0 ≤ m) (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β)
    (hT : T ≤ -m) (he : e ≤ β₀/2) (hE : E ≤ β₀/4*m)
    (hR4 : |Y-β*T| ≤ E+e*|T|) :
    Y ≤ -(β₀/4*m) := by
  have hT₀ : T ≤ 0 := hT.trans (neg_nonpos.mpr hm)
  rw [abs_of_nonpos hT₀] at hR4
  have hY := (le_abs_self (Y-β*T)).trans hR4
  have hβe : β₀/2 ≤ β-e := by linarith
  have hprod := mul_le_mul_of_nonpos_right hβe hT₀
  have hprod' := mul_le_mul_of_nonneg_left hT (half_pos hβ₀).le
  linarith only [hY, hprod, hprod', hE]

/-- A right-hand oracle witness excludes any left-hand minimizing cut
when the fitted slope is at most the slope used in the oracle gap. -/
theorem left_cut_excluded_by_oracle_gap {oracle fitted : ℝ → ℝ}
    {R δ actual allowed x y : ℝ} (hxy : x ≤ y) (hslope : actual ≤ allowed)
    (hleft : |fitted x-(oracle x+actual*(x+R))| ≤ δ)
    (hright : |fitted y-(oracle y+actual*(y+R))| ≤ δ)
    (hgap : oracle y+allowed*(y+R)+2*δ < oracle x+allowed*(x+R)) :
    fitted y < fitted x := by
  have hs := mul_nonneg (sub_nonneg.mpr hslope) (sub_nonneg.mpr hxy)
  have hl := (abs_le.mp hleft).1
  have hr := (abs_le.mp hright).2
  nlinarith only [hs,hl,hr,hgap]

#print axioms signed_tilt_le_of_negative_start
#print axioms left_cut_excluded_by_oracle_gap

end GW.LEANFULLD
