import GW.LEANHALV.Scales

/-! The deterministic rate from (R4) used in the halving prefix bound. -/

open Filter
open scoped Topology

namespace GW.LEANFULLC

/-- A bound of order (h) on the starting moment already makes the
right side of (R4) negligible compared with the trial size times `log n`. -/
theorem signed_tilt_halving_budget {n ξ B C A Δ T u Y : ℝ}
    (hn : Real.exp 1 ≤ n) (hξ : 0 < ξ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    let L := Real.log n
    let h := n^(-1/3 : ℝ)
    h ≤ Δ → |T| ≤ A*h → Δ/L ≤ u → u ≤ 1 →
    |Y-Real.log (1/u)*(T/(ξ*L))| ≤ C*(B*h*L^(1/6 : ℝ)+Δ*(1+Real.log L)+|T| *Real.log L/L) →
    |Y| /(Δ*L) ≤ (2*A/ξ)/L+C*((B*L^(1/6 : ℝ)+(1+Real.log L)+A*Real.log L/L)/L) := by
  intro L h hΔ hT hu hu₁ hY
  have hn₀ : 0 < n := (Real.exp_pos _).trans_le hn
  have hL : 1 ≤ L := by
    change 1 ≤ Real.log n
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hn
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hh : 0 < h := Real.rpow_pos_of_pos hn₀ _
  have hΔ₀ : 0 < Δ := hh.trans_le hΔ
  have hu₀ := (div_pos hΔ₀ hL₀).trans_le hu
  have hℓ₀ : 0 ≤ Real.log L := Real.log_nonneg hL
  have ht₀ : 0 ≤ Real.log (1/u) := Real.log_nonneg ((le_div_iff₀ hu₀).mpr (by simpa using hu₁))
  have ht₂ : Real.log (1/u) ≤ 2*L := by
    have hlu : Real.log (h/L) ≤ Real.log u :=
      Real.log_le_log (div_pos hh hL₀) ((div_le_div_of_nonneg_right hΔ hL₀.le).trans hu)
    rw [Real.log_div hh.ne' hL₀.ne'] at hlu
    have hlh : Real.log h = (-1/3 : ℝ)*L := Real.log_rpow hn₀ _
    rw [hlh] at hlu
    rw [Real.log_div one_ne_zero hu₀.ne', Real.log_one, zero_sub]
    linarith only [hlu, Real.log_le_self hL₀.le, hL]
  have hT' : |T| ≤ A*Δ := hT.trans (mul_le_mul_of_nonneg_left hΔ hA)
  have hterm : |Real.log (1/u)*(T/(ξ*L))| ≤ (2*A/ξ)*Δ := calc
    _ = Real.log (1/u)*(|T| /(ξ*L)) := by
      rw [abs_mul, abs_div, abs_of_nonneg ht₀, abs_of_pos (mul_pos hξ hL₀)]
    _ ≤ (2*L)*((A*Δ)/(ξ*L)) :=
      mul_le_mul ht₂ (div_le_div_of_nonneg_right hT' (mul_pos hξ hL₀).le) (by positivity) (by positivity)
    _ = _ := by field_simp [hξ.ne', hL₀.ne']; ring
  have hrest : B*h*L^(1/6 : ℝ)+Δ*(1+Real.log L)+|T| *Real.log L/L ≤
      Δ*(B*L^(1/6 : ℝ)+(1+Real.log L)+A*Real.log L/L) := calc
    _ ≤ B*Δ*L^(1/6 : ℝ)+Δ*(1+Real.log L)+(A*Δ)*Real.log L/L :=
      add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ hB)
        (Real.rpow_nonneg hL₀.le _)) _) (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hT' hℓ₀) hL₀.le)
    _ = _ := by ring
  have hbound : |Y| ≤ _ := calc
    _ ≤ |Y-Real.log (1/u)*(T/(ξ*L))|+|Real.log (1/u)*(T/(ξ*L))| := by
      have heq : Y-Real.log (1/u)*(T/(ξ*L))+Real.log (1/u)*(T/(ξ*L)) = Y := sub_add_cancel _ _
      simpa only [heq] using abs_add_le (Y-Real.log (1/u)*(T/(ξ*L))) (Real.log (1/u)*(T/(ξ*L)))
    _ ≤ C*(Δ*(B*L^(1/6 : ℝ)+(1+Real.log L)+A*Real.log L/L))+(2*A/ξ)*Δ :=
      add_le_add (hY.trans (mul_le_mul_of_nonneg_left hrest hC)) hterm
  refine (div_le_div_of_nonneg_right hbound (mul_pos hΔ₀ hL₀).le).trans_eq ?_
  field_simp [hΔ₀.ne',hL₀.ne']
  ring

theorem signed_tilt_halving_budget_tendsto (ξ B C A : ℝ) :
    Tendsto (fun n : ℝ =>
      let L := Real.log n
      (2*A/ξ)/L+C*((B*L^(1/6 : ℝ)+(1+Real.log L)+A*Real.log L/L)/L)) atTop (𝓝 0) := by
  have h₁ := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).const_mul (2*A/ξ)
  have h₂ := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5/6)).const_mul B
  have h₃ := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)
  have h₄ := LeanHalv.power_log_vanishes (by norm_num : (-1 : ℝ) < 0) 1
  have h₅ := (LeanHalv.power_log_vanishes (by norm_num : (-2 : ℝ) < 0) 1).const_mul A
  have h := h₁.add ((((h₂.add h₃).add h₄).add h₅).const_mul C)
  simp only [Real.rpow_one, mul_zero, add_zero] at h
  have hlim : Tendsto (fun L : ℝ =>
      (2*A/ξ)/L+C*((B*L^(1/6 : ℝ)+(1+Real.log L)+A*Real.log L/L)/L)) atTop (𝓝 0) := by
    refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun L hL => ?_)
    have hp : L^(1/6 : ℝ)/L = L^(-(5/6) : ℝ) := calc
      _ = L^(1/6 : ℝ)/L^(1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hL]; norm_num
    have htwo : L^(2 : ℝ) = L^(2 : ℕ) := by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast L 2
    dsimp only
    rw [add_div, add_div, add_div, mul_div_assoc B, hp, Real.rpow_neg hL.le 1, Real.rpow_one,
      Real.rpow_neg hL.le 2, htwo]
    field_simp [hL.ne']
    ring
  exact hlim.comp Real.tendsto_log_atTop

#print axioms signed_tilt_halving_budget
#print axioms signed_tilt_halving_budget_tendsto

end GW.LEANFULLC
