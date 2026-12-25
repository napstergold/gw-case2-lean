import GW.LEANFULLC.TiltBudget
import GW.LEANANCH.Scales
import GW.LEANI1.Window

/-! The rate in (R4) on the final fitting ball and on the oracle scale. -/

open Filter
open scoped Topology

namespace GW.LEANFULLC

open LEANANCH LEANI1

/-- The preliminary cube-root radius is the cutoff with log exponent `1/3`. -/
theorem cutoff_one_third_eq_fitScale {n : ℕ} (hn : 1 < (n : ℝ)) :
    cutoff (1/3) n = fitScale n := by
  have hL : 0 < Real.log n := Real.log_pos hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn
  rw [cutoff,scale,Real.mul_rpow hn₀.le hL.le,mul_inv,mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hL _).ne',mul_one,fitScale,
    show (-1/3 : ℝ) = -(1/3) by ring,Real.rpow_neg hn₀.le]

/-- At the trial radius `Q * h`, (R4) is small even after dividing by
`r * log n`, the denominator in the final window tilt. -/
theorem eventual_rough_window_tilt_budget {ξ B C Q : ℝ}
    (hξ : 0 < ξ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hQ : 1 ≤ Q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ T Y u : ℝ,
      let L := Real.log n
      let h := fitScale n
      let Δ := Q*h
      |T| ≤ h → Δ/L ≤ u → u ≤ 1 →
      |Y-Real.log (1/u)*(T/(ξ*L))| ≤ C*(B*h*L^(1/6 : ℝ)+Δ*(1+Real.log L)+|T| * Real.log L/L) →
      |Y| ≤ ε*(scale n*L) := by
  let majorant (L : ℝ) :=
    Q*((2/ξ)*L^(-2/3:ℝ)+C*(B*L^(-1/2:ℝ)+L^(-2/3:ℝ)+
      L^(-2/3:ℝ)*Real.log L+(L^(-5/3:ℝ)*Real.log L)))
  have h₁ : Tendsto (fun L : ℝ => L^(-2/3:ℝ)) atTop (𝓝 0) :=
    by simpa only [neg_div] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/3))
  have h₂ : Tendsto (fun L : ℝ => L^(-1/2:ℝ)) atTop (𝓝 0) :=
    by simpa only [neg_div] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2))
  have h₃ := LeanHalv.power_log_vanishes (by norm_num : (-2/3:ℝ) < 0) 1
  have h₄ := LeanHalv.power_log_vanishes (by norm_num : (-5/3:ℝ) < 0) 1
  have hmajor : Tendsto majorant atTop (𝓝 0) := by
    simpa only [majorant,Real.rpow_one,mul_zero,add_zero] using
      (((h₁.const_mul (2/ξ)).add (((((h₂.const_mul B).add h₁).add h₃).add h₄).const_mul C)).const_mul Q)
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hn.eventually_ge_atTop (Real.exp 1),hn.eventually_gt_atTop 1,
    ((hmajor.comp Real.tendsto_log_atTop).comp hn).eventually_le_const hε] with n hnexp hn₁ hmajor
  intro T Y u L h Δ hT hu hu₁ hR4
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn₁
  have hL : 0 < L := Real.log_pos hn₁
  have hh : 0 < h := Real.rpow_pos_of_pos hn₀ _
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hd : 0 < Δ := mul_pos hQ₀ hh
  have hr : 0 < scale n := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos hn₀ hL) _)
  have hbound := signed_tilt_halving_budget hnexp hξ hB hC (A := 1) zero_le_one
    (le_mul_of_one_le_left hh.le hQ : h ≤ Δ) (by simpa only [one_mul] using hT) hu hu₁ hR4
  simp only [mul_one] at hbound
  change |Y|/(Δ*L) ≤ (2/ξ)/L+C*((B*L^(1/6:ℝ)+(1+Real.log L)+1*Real.log L/L)/L) at hbound
  have hh' : h = scale n * L^(1/3:ℝ) := (cutoff_one_third_eq_fitScale hn₁).symm
  have hcalc :
      ((2/ξ)/L+C*((B*L^(1/6:ℝ)+(1+Real.log L)+1*Real.log L/L)/L))*(Δ*L) =
        majorant L*(scale n*L) := by
    have pow_mul (a : ℝ) : L^a*L = L^(a+1) := by
      simpa only [Real.rpow_one] using (Real.rpow_add hL a 1).symm
    have e₁ : L^(-2/3:ℝ)*L = L^(1/3:ℝ) := by
      rw [pow_mul]; norm_num
    have e₂ : L^(-1/2:ℝ)*L = L^(1/6:ℝ)*L^(1/3:ℝ) := by
      rw [pow_mul,← Real.rpow_add hL]; norm_num
    have e₃ : L^(-5/3:ℝ)*L = L^(-2/3:ℝ) := by
      rw [pow_mul]; norm_num
    rw [show Δ = Q*h from rfl,hh']
    have f₁ := (eq_div_iff hL.ne').2 e₁
    have f₂ := (eq_div_iff hL.ne').2 e₂
    have f₃ := (eq_div_iff hL.ne').2 e₃
    dsimp only [majorant]
    rw [f₃,f₂,f₁]
    field_simp [hL.ne']
    ring
  exact ((div_le_iff₀ (mul_pos hd hL)).mp hbound).trans (hcalc.le.trans
    (mul_le_mul_of_nonneg_right hmajor (mul_pos hr hL).le))

#print axioms cutoff_one_third_eq_fitScale
#print axioms eventual_rough_window_tilt_budget

end GW.LEANFULLC
