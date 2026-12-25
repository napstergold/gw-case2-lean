import GW.LEANFULLB.Statement

/-! The asymptotic score budgets for the singular visit marginal in ESM S9. -/

open Filter
open scoped Topology

namespace GW.LEANFULLB

private theorem tendsto_log_power_div_sample_power (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => Real.log n ^ a / (n : ℝ) ^ b) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_rpow_atTop a hb).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop

/-- Summing the stripe replacement, base replacement and discarded-mark
budgets over logarithmically many blocks still gives vanishing ratios. -/
theorem stripe_prefix_cost_ratios :
    Tendsto (fun n : ℕ =>
      let N : ℝ := n
      let L := Real.log N
      let r := (logScale n)⁻¹
      let b := N ^ (-(19 / 100) : ℝ)
      let ρ := r / L ^ 2
      L * (N ^ (-(1 / 2) : ℝ) / r +
        N ^ (-(1 / 5) : ℝ) * L / r ^ (1 / 10 : ℝ) +
        b ^ 2 / (ρ * r ^ (1 / 10 : ℝ)))) atTop (𝓝 0) := by
  have h₁ := tendsto_log_power_div_sample_power (4 / 3) (by norm_num : (0 : ℝ) < 1 / 6)
  have h₂ := tendsto_log_power_div_sample_power (61 / 30) (by norm_num : (0 : ℝ) < 1 / 6)
  have h₃ := tendsto_log_power_div_sample_power (101 / 30) (by norm_num : (0 : ℝ) < 1 / 75)
  have h := (h₁.add h₂).add h₃
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1] with n hn
  let N : ℝ := n
  let L := Real.log N
  have hN : 0 < N := zero_lt_one.trans hn
  have hL : 0 < L := Real.log_pos hn
  have hNp (a : ℝ) : N ^ a ≠ 0 := (Real.rpow_pos_of_pos hN a).ne'
  have hLp (a : ℝ) : L ^ a ≠ 0 := (Real.rpow_pos_of_pos hL a).ne'
  let r := (logScale n)⁻¹
  have hr : r = N ^ (-(1 / 3) : ℝ) * L ^ (-(1 / 3) : ℝ) := by
    change ((N * L) ^ (1 / 3 : ℝ))⁻¹ = _
    rw [← Real.rpow_neg (mul_pos hN hL).le, Real.mul_rpow hN.le hL.le]
  have hr₁ : r ^ (1 / 10 : ℝ) = N ^ (-(1 / 30) : ℝ) * L ^ (-(1 / 30) : ℝ) := by
    rw [hr, Real.mul_rpow (Real.rpow_nonneg hN.le _) (Real.rpow_nonneg hL.le _),
      ← Real.rpow_mul hN.le, ← Real.rpow_mul hL.le]
    norm_num
  change L ^ (4 / 3 : ℝ) / N ^ (1 / 6 : ℝ) + L ^ (61 / 30 : ℝ) / N ^ (1 / 6 : ℝ) +
    L ^ (101 / 30 : ℝ) / N ^ (1 / 75 : ℝ) =
    L * (N ^ (-(1 / 2) : ℝ) / r + N ^ (-(1 / 5) : ℝ) * L / r ^ (1 / 10 : ℝ) +
      (N ^ (-(19 / 100) : ℝ)) ^ 2 / ((r / L ^ 2) * r ^ (1 / 10 : ℝ)))
  rw [mul_add, mul_add, hr₁, hr]
  have hb₂ : (N ^ (-(19 / 100) : ℝ)) ^ 2 = N ^ (-(19 / 50) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
  rw [hb₂]
  have hfirst : L * (N ^ (-(1 / 2) : ℝ) / (N ^ (-(1 / 3) : ℝ) * L ^ (-(1 / 3) : ℝ))) =
      L ^ (4 / 3 : ℝ) / N ^ (1 / 6 : ℝ) := calc
    _ = (L ^ (1 : ℝ) * L ^ (1 / 3 : ℝ)) * (N ^ (-(1 / 2) : ℝ) * N ^ (1 / 3 : ℝ)) := by
      rw [Real.rpow_one, Real.rpow_neg hN.le (1 / 3), Real.rpow_neg hL.le (1 / 3)]
      field_simp [hLp, hNp]; ring
    _ = _ := by
      rw [← Real.rpow_add hL, ← Real.rpow_add hN, div_eq_mul_inv _ (N ^ (1 / 6 : ℝ)),
        ← Real.rpow_neg hN.le]
      norm_num
  have hsecond : L * (N ^ (-(1 / 5) : ℝ) * L /
      (N ^ (-(1 / 30) : ℝ) * L ^ (-(1 / 30) : ℝ))) =
      L ^ (61 / 30 : ℝ) / N ^ (1 / 6 : ℝ) := calc
    _ = (L ^ (2 : ℝ) * L ^ (1 / 30 : ℝ)) * (N ^ (-(1 / 5) : ℝ) * N ^ (1 / 30 : ℝ)) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.rpow_neg hN.le (1 / 30), Real.rpow_neg hL.le (1 / 30)]
      field_simp [hLp, hNp]; ring
    _ = _ := by
      rw [← Real.rpow_add hL, ← Real.rpow_add hN, div_eq_mul_inv _ (N ^ (1 / 6 : ℝ)),
        ← Real.rpow_neg hN.le]
      norm_num
  have hthird : L * (N ^ (-(19 / 50) : ℝ) /
      ((N ^ (-(1 / 3) : ℝ) * L ^ (-(1 / 3) : ℝ) / L ^ 2) *
        (N ^ (-(1 / 30) : ℝ) * L ^ (-(1 / 30) : ℝ)))) =
      L ^ (101 / 30 : ℝ) / N ^ (1 / 75 : ℝ) := calc
    _ = ((L ^ (3 : ℝ) * L ^ (1 / 3 : ℝ)) * L ^ (1 / 30 : ℝ)) *
        ((N ^ (-(19 / 50) : ℝ) * N ^ (1 / 3 : ℝ)) * N ^ (1 / 30 : ℝ)) := by
      have hp : L ^ (3 : ℝ) = L ^ (3 : ℕ) := by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast L 3
      rw [hp, Real.rpow_neg hN.le (1 / 3), Real.rpow_neg hN.le (1 / 30),
        Real.rpow_neg hL.le (1 / 3), Real.rpow_neg hL.le (1 / 30)]
      field_simp [hL.ne', hLp, hNp]; ring
    _ = _ := by
      rw [← Real.rpow_add hL, ← Real.rpow_add hL, ← Real.rpow_add hN, ← Real.rpow_add hN,
        div_eq_mul_inv _ (N ^ (1 / 75 : ℝ)), ← Real.rpow_neg hN.le]
      norm_num
  rw [hfirst, hsecond, hthird]

#print axioms stripe_prefix_cost_ratios

end GW.LEANFULLB
