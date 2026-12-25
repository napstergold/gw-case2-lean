import GW.LEANFULLB.Statement

/-! Scales for the lower bound of Theorem 5 in ESM S8. -/

open Filter
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLB

theorem window_cube_normalization {ε : ℝ} {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * (ε * cubeRate n) ^ 3 = ε ^ 3 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc : cubeRate n ^ 3 = (n : ℝ)⁻¹ := by
    unfold cubeRate
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le,
      show -(1 / 3 : ℝ) * (↑(3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [mul_pow, hc, mul_left_comm, mul_inv_cancel₀ hn'.ne', mul_one]

/-- With `H = n h³ log n`, both probability cutoffs in the tilted prefix
argument are eventually at most one quarter. -/
theorem eventually_window_quarter_budgets {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ)
    (C₀ C₁ : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let h := ε * cubeRate n
      let L := Real.log n
      let H := (n : ℝ) * h ^ 3 * L
      0 < H ∧ 0 < κ * n * h ^ 2 * L ∧
        ENNReal.ofReal (24 * (C₀ * H) / H ^ 2) ≤ 1 / 4 ∧
        ENNReal.ofReal (C₁ * n * h * L) / ENNReal.ofReal (κ * n * h ^ 2 * L) ^ 2 ≤ 1 / 4 := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hH := Tendsto.const_mul_atTop (pow_pos hε 3) (Real.tendsto_log_atTop.comp hNat)
  filter_upwards [hNat.eventually_gt_atTop 1,
    hH.eventually_ge_atTop (96 * C₀), hH.eventually_ge_atTop (4 * C₁ / κ ^ 2)]
    with n hn hsize₀ hsize₁
  dsimp only [Function.comp_apply] at hn hsize₀ hsize₁
  let h := ε * cubeRate n
  let L := Real.log n
  let H := (n : ℝ) * h ^ 3 * L
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hh : 0 < h := mul_pos hε (Real.rpow_pos_of_pos hn' _)
  have hL : 0 < L := Real.log_pos hn
  have Hpos : 0 < H := by dsimp [H]; positivity
  have hcut : 0 < κ * n * h ^ 2 * L := by positivity
  have hHeq : H = ε ^ 3 * L := by
    change ((n : ℝ) * (ε * cubeRate n) ^ 3) * L = _
    rw [window_cube_normalization (Nat.cast_pos.mp hn')]
  have hquarter : ENNReal.ofReal (1 / 4 : ℝ) = (1 / 4 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  change 0 < H ∧ 0 < κ * n * h ^ 2 * L ∧
    ENNReal.ofReal (24 * (C₀ * H) / H ^ 2) ≤ _ ∧
    ENNReal.ofReal (C₁ * n * h * L) / ENNReal.ofReal (κ * n * h ^ 2 * L) ^ 2 ≤ _
  refine ⟨Hpos, hcut, ?_, ?_⟩
  · rw [← hquarter]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ (pow_pos Hpos 2)]
    have hsize : 96 * C₀ ≤ H := by
      rw [hHeq]
      exact hsize₀
    nlinarith [mul_le_mul_of_nonneg_right hsize Hpos.le]
  · rw [← hquarter, ← ENNReal.ofReal_pow hcut.le,
      ← ENNReal.ofReal_div_of_pos (pow_pos hcut 2)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ (pow_pos hcut 2)]
    have hsize : 4 * C₁ / κ ^ 2 ≤ H := by
      rw [hHeq]
      exact hsize₁
    have hsize' := (div_le_iff₀ (pow_pos hκ 2)).mp hsize
    have hscaled := mul_le_mul_of_nonneg_right hsize'
      (show 0 ≤ (n : ℝ) * h * L by positivity)
    dsimp only [H] at hscaled
    nlinarith only [hscaled]

/-- The exponent lost in the change of measure can be smaller than
the exponent `1/12` for the number of disjoint windows. -/
theorem exists_window_tilt_scale {C : ℝ} (hC : 0 ≤ C) :
    ∃ ε > (0 : ℝ), (4 * C + 1) * ε ^ 3 < 1 / 12 := by
  let A := 4 * C + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let ε := (24 * A + 1)⁻¹
  have hden : 0 < 24 * A + 1 := by positivity
  have hε : 0 < ε := inv_pos.mpr hden
  have hε₁ : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hcube : ε ^ 3 ≤ ε := by
    simpa using pow_le_pow_of_le_one hε.le hε₁ (show 1 ≤ (3 : ℕ) by decide)
  refine ⟨ε, hε, (mul_le_mul_of_nonneg_left hcube hA.le).trans_lt ?_⟩
  dsimp [ε]
  rw [← div_eq_mul_inv, div_lt_iff₀ hden]
  linarith

/-- The logarithm of the retained gap ratio is asymptotic to a quarter
of `log n` for the two cutoffs in S8. -/
theorem tendsto_window_gap_log {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => Real.log (((n : ℝ) ^ (-(1 / 12) : ℝ)) /
      ((ε * cubeRate n) * Real.log n ^ (1 / 4 : ℝ))) / Real.log n) atTop (𝓝 (1 / 4)) := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp hNat
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have hinv := tendsto_inv_atTop_zero.comp hL
  have hlimit := (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub
    ((hinv.const_mul (Real.log ε)).add (hlog.const_mul (1/4)))
  simp only [mul_zero, add_zero, sub_zero] at hlimit
  apply hlimit.congr'
  filter_upwards [hNat.eventually_gt_atTop 1] with n hn
  have hpos : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hLpos : 0 < Real.log n := Real.log_pos hn
  change 1/4 - (Real.log ε * (Real.log n)⁻¹ + (1/4) * (Real.log (Real.log n) / Real.log n)) = _
  unfold cubeRate
  rw [Real.log_div (Real.rpow_pos_of_pos hpos _).ne'
      (mul_pos (mul_pos hε (Real.rpow_pos_of_pos hpos _)) (Real.rpow_pos_of_pos hLpos _)).ne',
    Real.log_mul (mul_pos hε (Real.rpow_pos_of_pos hpos _)).ne'
      (Real.rpow_pos_of_pos hLpos _).ne',
    Real.log_mul hε.ne' (Real.rpow_pos_of_pos hpos _).ne',
    Real.log_rpow hpos, Real.log_rpow hpos, Real.log_rpow hLpos]
  field_simp [hLpos.ne']
  ring

#print axioms window_cube_normalization
#print axioms eventually_window_quarter_budgets
#print axioms exists_window_tilt_scale
#print axioms tendsto_window_gap_log

end GW.LEANFULLB
