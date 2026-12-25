import GW.LEANFULLB.FixedTruthFittedScales

/-! The leading remote fluctuation and the first-half count scale. -/

open Filter
open scoped Topology

namespace GW.LEANFULLB

open private fixed_truth_comparison_units from GW.LEANFULLB.FixedTruthFittedScales

private theorem eventual_fixed_truth_remote_remainder (K B η C : ℝ) :
    ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n : ℕ in atTop,
      let ρ := (n : ℝ)^(-(1/5) : ℝ)
      24000*(slowerRate n/ρ) +
        48*K*(η*B)*C*(cubeRate n*Real.log n^(1/6 : ℝ)/slowerRate n) ≤ ε := by
  intro ε hε
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp hN
  have hρO := isLittleO_log_rpow_rpow_atTop (s := (2/15 : ℝ)) (1/3) (by positivity)
  have hρ := (hρO.tendsto_div_nhds_zero.comp hN).const_mul (24000 : ℝ)
  have hl := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/6 by norm_num)).comp hL).const_mul (48*K*(η*B)*C)
  have hsum := hρ.add hl
  simp only [Function.comp_apply, mul_zero, add_zero] at hsum
  filter_upwards [hN.eventually_gt_atTop 1, hsum.eventually_le_const hε] with n hn hsum
  change (1 : ℝ) < n at hn
  have hn₀ := zero_lt_one.trans hn
  have hL₀ := Real.log_pos hn
  dsimp only [slowerRate, cubeRate]
  rw [show (n : ℝ)^(-(1/3) : ℝ)*Real.log n^(1/3 : ℝ)/(n : ℝ)^(-(1/5) : ℝ) =
      (((n : ℝ)^(-(1/3) : ℝ)/(n : ℝ)^(-(1/5) : ℝ))*Real.log n^(1/3 : ℝ)) by ring,
    ← Real.rpow_sub hn₀, show (-(1/3) : ℝ) - -(1/5) = -(2/15) by norm_num,
    Real.rpow_neg hn₀.le, ← div_eq_inv_mul,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hn₀ _).ne',
    ← Real.rpow_sub hL₀, show (1/6 : ℝ)-1/3 = -(1/6) by norm_num]
  exact hsum

/-- The remote empirical deviation is of order `sqrt (η*B) * U`.
The log term and the population integral cost can be made at most
`ε*U` even when the coarse fitting constant depends on the event. -/
theorem eventual_fixed_truth_remote_envelope_scale {K B η C ε : ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hη : 0 ≤ η) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let h := slowerRate n
      let ρ := (n : ℝ)^(-(1/5) : ℝ)
      let ℓ := η*(B*h)
      let u := 20*Real.log ((n : ℝ)+1)
      144*Real.sqrt (24*K*ℓ*n*u)+120*u/(ρ/5)+
        (n : ℝ)*(48*K*ℓ*(C*cubeRate n*Real.log n^(1/6 : ℝ))) ≤
          (144*Real.sqrt (960*K)*Real.sqrt (η*B)+ε)*((n : ℝ)*h^2) := by
  have hn₂ := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 2
  filter_upwards [hn₂, eventual_fixed_truth_remote_remainder K B η C hε] with n hn hrem
  change (2 : ℝ) ≤ n at hn
  let h := slowerRate n
  let ρ := (n : ℝ)^(-(1/5) : ℝ)
  let ℓ := η*(B*h)
  let u := 20*Real.log ((n : ℝ)+1)
  let U := (n : ℝ)*h^2
  let p := cubeRate n*Real.log n^(1/6 : ℝ)
  obtain ⟨hh,hLU,hu⟩ := fixed_truth_comparison_units hn
  have hn₀ : (0 : ℝ) < n := by linarith only [hn]
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hn₀ _
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hℓ : 0 ≤ ℓ := by dsimp only [ℓ]; positivity
  have hroot : Real.sqrt (24*K*ℓ*n*u) ≤ Real.sqrt (960*K)*Real.sqrt (η*B)*U := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 960*K), ← Real.sqrt_sq hU,
      ← Real.sqrt_mul (by positivity : 0 ≤ 960*K*(η*B))]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ (24*K*ℓ*n)*(40*Real.log n) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by rw [show Real.log n = h*U from hLU]; dsimp only [ℓ,U]; ring
  have hlog : 120*u/(ρ/5) ≤ (24000*(h/ρ))*U := calc
    _ ≤ 120*(40*Real.log n)/(ρ/5) := by gcongr
    _ = _ := by rw [show Real.log n = h*U from hLU]; ring
  have hpop : (n : ℝ)*(48*K*ℓ*(C*cubeRate n*Real.log n^(1/6 : ℝ))) =
      (48*K*(η*B)*C*(p/h))*U := by
    dsimp only [ℓ,U,p]
    field_simp
    ring
  change 24000*(h/ρ)+48*K*(η*B)*C*(p/h) ≤ ε at hrem
  have hremU := mul_le_mul_of_nonneg_right hrem hU
  change 144*Real.sqrt (24*K*ℓ*n*u)+120*u/(ρ/5)+
    (n : ℝ)*(48*K*ℓ*(C*cubeRate n*Real.log n^(1/6 : ℝ))) ≤
      (144*Real.sqrt (960*K)*Real.sqrt (η*B)+ε)*U
  linarith only [hroot,hlog,hpop,hremU]

/-- The first half of the cut block is long enough for the local tail count. -/
theorem eventual_fixed_truth_half_block_mesh {B η : ℝ} (hB : 0 < B) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      Real.log n^2 ≤ (n : ℝ)*(η*(B*slowerRate n)/2) := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hmeshO := isLittleO_log_rpow_rpow_atTop (s := (2/3 : ℝ)) (5/3) (by positivity)
  have hmesh := hmeshO.tendsto_div_nhds_zero.comp hN
  filter_upwards [hN.eventually_gt_atTop 1,
    hmesh.eventually_le_const (show 0 < η*B/2 by positivity)] with n hn hm
  change (1 : ℝ) < n at hn
  have hn₀ := zero_lt_one.trans hn
  have hL₀ := Real.log_pos hn
  have hnexp : 0 < (n : ℝ)^(2/3 : ℝ) := Real.rpow_pos_of_pos hn₀ _
  have hLexp : 0 < Real.log n^(1/3 : ℝ) := Real.rpow_pos_of_pos hL₀ _
  change Real.log n^(5/3 : ℝ)/(n : ℝ)^(2/3 : ℝ) ≤ η*B/2 at hm
  have hm' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hnexp).mp hm) hLexp.le
  rw [← Real.rpow_add hL₀, show (5/3 : ℝ) + 1/3 = 2 by norm_num, Real.rpow_two] at hm'
  refine hm'.trans_eq ?_
  rw [show (n : ℝ)^(2/3 : ℝ) = (n : ℝ)*(n : ℝ)^(-(1/3) : ℝ) by
    conv_rhs => enter [1]; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn₀]; norm_num]
  dsimp only [slowerRate,cubeRate]
  ring

#print axioms eventual_fixed_truth_remote_envelope_scale
#print axioms eventual_fixed_truth_half_block_mesh

end GW.LEANFULLB
