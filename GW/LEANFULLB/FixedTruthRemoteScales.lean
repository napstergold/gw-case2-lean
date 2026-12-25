import GW.LEANFULLB.FixedTruthCutEvent

/-! The block width and the coarse fitting error are small against the local window. -/

open Filter
open scoped Topology

namespace GW.LEANFULLB

/-- The widths in the penalized-cut event give the distance and fitted-gap
conditions used in the remote score estimate. -/
theorem eventual_fixed_truth_remote_cut_widths (B η C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let ρ := (n : ℝ) ^ (-(1/5) : ℝ)
      let E := C * (n : ℝ) ^ (-(2/9) : ℝ) * Real.log n ^ (1/9 : ℝ)
      let ℓ := η*B*slowerRate n
      ℓ ≤ ρ/20 ∧ 4*E ≤ ρ/5 := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hℓO := isLittleO_log_rpow_rpow_atTop (s := (2/15 : ℝ)) (1/3) (by positivity)
  have hEO := isLittleO_log_rpow_rpow_atTop (s := (1/45 : ℝ)) (1/9) (by positivity)
  have hℓ := (hℓO.tendsto_div_nhds_zero.comp hN).const_mul (η*B)
  have hE := (hEO.tendsto_div_nhds_zero.comp hN).const_mul (4*C)
  simp only [Function.comp_apply, mul_zero] at hℓ hE
  filter_upwards [hN.eventually_gt_atTop 1,
    hℓ.eventually_le_const (show (0 : ℝ) < 1/20 by norm_num),
    hE.eventually_le_const (show (0 : ℝ) < 1/5 by norm_num)] with n hn hℓ hE
  change (1 : ℝ) < n at hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  let ρ := (n : ℝ) ^ (-(1/5) : ℝ)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hn₀ _
  change η*B*slowerRate n ≤ ρ/20 ∧
    4*(C*(n : ℝ)^(-(2/9) : ℝ)*Real.log n^(1/9 : ℝ)) ≤ ρ/5
  constructor
  · rw [show ρ/20 = (1/20 : ℝ)*ρ by ring]
    apply (div_le_iff₀ hρ).mp
    dsimp only [slowerRate, cubeRate, ρ]
    rw [show η*B*((n : ℝ)^(-(1/3) : ℝ)*Real.log n^(1/3 : ℝ)) /
        (n : ℝ)^(-(1/5) : ℝ) =
      (η*B)*(((n : ℝ)^(-(1/3) : ℝ) / (n : ℝ)^(-(1/5) : ℝ))*Real.log n^(1/3 : ℝ)) by ring]
    rw [← Real.rpow_sub hn₀, show (-(1/3) : ℝ) - -(1/5) = -(2/15) by norm_num,
      Real.rpow_neg hn₀.le, ← div_eq_inv_mul]
    exact hℓ
  · rw [show ρ/5 = (1/5 : ℝ)*ρ by ring]
    apply (div_le_iff₀ hρ).mp
    dsimp only [ρ]
    rw [show 4*(C*(n : ℝ)^(-(2/9) : ℝ)*Real.log n^(1/9 : ℝ)) /
        (n : ℝ)^(-(1/5) : ℝ) =
      (4*C)*(((n : ℝ)^(-(2/9) : ℝ) / (n : ℝ)^(-(1/5) : ℝ))*Real.log n^(1/9 : ℝ)) by ring]
    rw [← Real.rpow_sub hn₀, show (-(2/9) : ℝ) - -(1/5) = -(1/45) by norm_num,
      Real.rpow_neg hn₀.le, ← div_eq_inv_mul]
    exact hE

#print axioms eventual_fixed_truth_remote_cut_widths

end GW.LEANFULLB
