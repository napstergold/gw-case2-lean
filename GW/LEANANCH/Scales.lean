import GW.LEANHALV.Scales

/-! The actual powers in the weighted anchor, with limits taken before any
choice of fit, cutoff center, or smoothing witness. -/

open Filter
open scoped Topology

namespace GW.LEANANCH

noncomputable def anchorScale (n : ℝ) : ℝ := n ^ (-(1 / 1200) : ℝ)

noncomputable def fitScale (n : ℝ) : ℝ := n ^ (-1 / 3 : ℝ)

theorem anchorScale_pow {n : ℝ} (hn : 0 ≤ n) (k : ℕ) :
    anchorScale n ^ k = n ^ ((-1 / 1200 : ℝ) * k) := by
  rw [anchorScale, ← Real.rpow_natCast, ← Real.rpow_mul hn, neg_div]

theorem anchorScale_tendsto_zero : Tendsto anchorScale atTop (𝓝 0) := by
  unfold anchorScale
  exact tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 1200 by norm_num)

theorem anchor_log {n : ℝ} (hn : 0 < n) :
    Real.log (2 / anchorScale n ^ 60) = Real.log 2 + (1 / 20) * Real.log n := by
  rw [anchorScale, Real.log_div (by norm_num) (pow_pos (Real.rpow_pos_of_pos hn _) _).ne',
    Real.log_pow, Real.log_rpow hn]
  ring

theorem anchor_ridge_powers {s : ℝ} (hs : 0 < s) :
    Real.sqrt (s ^ 24) = s ^ 12 ∧ (s ^ 24) ^ (1 / 6 : ℝ) = s ^ 4 := by
  constructor
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast s 24, ← Real.rpow_mul hs.le]
    rw [show ((24 : ℕ) : ℝ) * (1 / 2) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  · rw [← Real.rpow_natCast s 24, ← Real.rpow_mul hs.le]
    rw [show ((24 : ℕ) : ℝ) * (1 / 6) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private theorem anchor_power_log {k : ℕ} (hk : 0 < k) (p : ℝ) :
    Tendsto (fun n => anchorScale n ^ k * (Real.log n) ^ p) atTop (𝓝 0) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine (LeanHalv.power_log_vanishes (mul_neg_of_neg_of_pos (show (-1 / 1200 : ℝ) < 0 by norm_num) hk') p).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with n hn
  rw [anchorScale_pow hn]

theorem anchor_scale_log :
    Tendsto (fun n => anchorScale n * Real.log (2 / anchorScale n ^ 60)) atTop (𝓝 0) := by
  have h := (anchor_power_log (k := 1) (by decide) 1).const_mul (1 / 20)
  have hsum := (anchorScale_tendsto_zero.mul_const (Real.log 2)).add h
  simp only [mul_zero, zero_mul, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  rw [anchor_log hn, pow_one, Real.rpow_one]
  ring

/-- After division by the fit scale the residual loses a factor
`(log n) ^ (1/6)` from the energy ball. Keep that factor in the limit. -/
theorem anchor_residual_limit (F K B C : ℝ) :
    Tendsto (fun n =>
      (F * anchorScale n ^ 11 +
        4 * C * F * anchorScale n ^ 3 * Real.log (2 / anchorScale n ^ 60) +
        K * anchorScale n ^ 34 * (B + 6 * C * Real.log (2 / anchorScale n ^ 60))) *
      (Real.log n) ^ (1 / 6 : ℝ)) atTop (𝓝 0) := by
  have h₁ := (anchor_power_log (k := 11) (by decide) (1 / 6)).const_mul F
  have h₂ := (anchor_power_log (k := 3) (by decide) (1 / 6)).const_mul
    (4 * C * F * Real.log 2)
  have h₃ := (anchor_power_log (k := 3) (by decide) (7 / 6)).const_mul (4 * C * F / 20)
  have h₄ := (anchor_power_log (k := 34) (by decide) (1 / 6)).const_mul
    (K * (B + 6 * C * Real.log 2))
  have h₅ := (anchor_power_log (k := 34) (by decide) (7 / 6)).const_mul (K * (6 * C / 20))
  have h := h₁.add (h₂.add h₃) |>.add (h₄.add h₅)
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with n hn
  rw [anchor_log (zero_lt_one.trans hn), show (7 / 6 : ℝ) = 1 + 1 / 6 by norm_num,
    Real.rpow_add (Real.log_pos hn), Real.rpow_one]
  ring

/-- Weak score terms after division by `h = n^(-1/3)` and with the
derivative cost `s^(-181)`. -/
theorem anchor_weak_limit (A B C : ℝ) :
    Tendsto (fun n =>
      (A / anchorScale n ^ 181) *
        (B * (fitScale n * (Real.log n) ^ (1 / 6 : ℝ)) ^ 2 +
         C * n ^ (-1 / 2 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ)) /
      fitScale n) atTop (𝓝 0) := by
  have h₁ := (LeanHalv.power_log_vanishes (p := -219 / 1200) (by norm_num) (1 / 3)).const_mul (A * B)
  have h₂ := (LeanHalv.power_log_vanishes (p := -19 / 1200) (by norm_num) (1 / 2)).const_mul (A * C)
  have h := h₁.add h₂
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with n hn
  have hn₀ : 0 < n := zero_lt_one.trans hn
  have hlog : 0 < Real.log n := Real.log_pos hn
  rw [anchorScale_pow hn₀.le, fitScale, mul_pow, ← Real.rpow_natCast (Real.log n ^ _) 2,
    ← Real.rpow_mul hlog.le, ← Real.rpow_natCast (n ^ _) 2, ← Real.rpow_mul hn₀.le]
  simp only [div_eq_mul_inv, ← Real.rpow_neg hn₀.le]
  have h₁ : n ^ (-219 / 1200 : ℝ) =
      n ^ (-((-1 / 1200 : ℝ) * 181)) * n ^ ((-1 / 3 : ℝ) * 2) * n ^ (-(-1 / 3 : ℝ)) := by
    rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
    congr 1
    norm_num
  have h₂ : n ^ (-19 / 1200 : ℝ) =
      n ^ (-((-1 / 1200 : ℝ) * 181)) * n ^ (-1 / 2 : ℝ) * n ^ (-(-1 / 3 : ℝ)) := by
    rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
    congr 1
    norm_num
  have hlogPow : (1 / 6 : ℝ) * (2 : ℕ) = 1 / 3 := by norm_num
  simp only [div_eq_mul_inv] at h₁ h₂ hlogPow
  rw [h₁, h₂, hlogPow]
  ring

/-- The three adjoining-scale ratios after substituting the coarse, anchor,
and buffer radii and simplifying their real powers. -/
theorem anchor_buffer_limits (c : ℝ) :
    Tendsto (fun n : ℝ => 2 * (n ^ (-1 / 5 + 1 / 1200 : ℝ) * (Real.log n) ^ (6 : ℝ)))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℝ => c⁻¹ * (n ^ (-1 / 1200 : ℝ) * (Real.log n) ^ (1 : ℝ)))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℝ => c ^ (-3 / 2 : ℝ) * (n ^ (-1 / 1200 : ℝ) * (Real.log n) ^ (5 / 3 : ℝ)))
      atTop (𝓝 0) := by
  exact ⟨by simpa only [mul_zero] using
      (LeanHalv.power_log_vanishes (by norm_num : (-1 / 5 + 1 / 1200 : ℝ) < 0) 6).const_mul 2,
    by simpa only [mul_zero] using
      (LeanHalv.power_log_vanishes (by norm_num : (-1 / 1200 : ℝ) < 0) 1).const_mul c⁻¹,
    by simpa only [mul_zero] using
      (LeanHalv.power_log_vanishes (by norm_num : (-1 / 1200 : ℝ) < 0) (5 / 3)).const_mul
        (c ^ (-3 / 2 : ℝ))⟩

#print axioms anchorScale_pow
#print axioms anchor_ridge_powers
#print axioms anchor_log
#print axioms anchorScale_tendsto_zero
#print axioms anchor_scale_log
#print axioms anchor_residual_limit
#print axioms anchor_weak_limit
#print axioms anchor_buffer_limits

end GW.LEANANCH
