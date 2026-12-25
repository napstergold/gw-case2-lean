import GW.LEANFULLB.WindowScales
import GW.LEANJ4A.Fitting

/-! Normalize the S8 lower-bound errors by the selected score scale. -/

open Filter
open scoped Topology

namespace GW.LEANFULLB

/-- After normalization the discarded compensator has just a negative
power of the logarithm. -/
theorem tendsto_window_compensator_ratio {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      let h := ε * cubeRate n
      let L := Real.log n
      ((n : ℝ)*h^2*(h*L^(1/4 : ℝ))) / ((n : ℝ)*h^3*L)) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  apply ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3/4)).comp
    (Real.tendsto_log_atTop.comp hn)).congr'
  filter_upwards [hn.eventually_gt_atTop 1] with n hpos
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hpos
  have hh : 0 < ε * cubeRate n := mul_pos hε (Real.rpow_pos_of_pos hn₀ _)
  have hL : 0 < Real.log n := Real.log_pos hpos
  change Real.log n ^ (-(3/4) : ℝ) = _
  rw [show (-(3/4) : ℝ) = 1/4-1 by norm_num, Real.rpow_sub hL, Real.rpow_one]
  field_simp [hn₀.ne', hh.ne', hL.ne']
  ring

/-- The contribution of preliminary fitting at a distant partner is
smaller than the selected score by a power of the logarithm. -/
theorem tendsto_window_weighted_error_ratio {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    Tendsto (fun n : ℕ =>
      let h := ε * cubeRate n
      let L := Real.log n
      ((n : ℝ)*h^2*LEANJ4A.preliminaryRadius B n) / ((n : ℝ)*h^3*L)) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have H := (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5/6)).comp
    (Real.tendsto_log_atTop.comp hn)).const_mul (B/ε))
  rw [mul_zero] at H
  apply H.congr'
  filter_upwards [hn.eventually_gt_atTop 1] with n hpos
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hpos
  have hL : 0 < Real.log n := Real.log_pos hpos
  have hc : 0 < cubeRate n := Real.rpow_pos_of_pos hn₀ _
  change (B/ε) * Real.log n ^ (-(5/6) : ℝ) = _
  rw [show (-(5/6) : ℝ) = 1/6-1 by norm_num, Real.rpow_sub hL, Real.rpow_one]
  rw [show LEANJ4A.preliminaryRadius B n = B * cubeRate n * Real.log n ^ (1/6 : ℝ) by rfl]
  field_simp [hn₀.ne', hε.ne', hc.ne', hL.ne']
  ring

/-- Both terms in the rectangle discrepancy are negligible once they
are multiplied by the height of the tent. -/
theorem tendsto_window_rectangle_error_ratio {ε : ℝ} (hε : 0 < ε) {D : ℝ} (hD : 0 ≤ D)
    (C : ℝ) :
    Tendsto (fun n : ℕ =>
      let h := ε * cubeRate n
      let L := Real.log n
      h * (Real.sqrt (D*((n : ℝ)*h*L)) + C*L) / ((n : ℝ)*h^3*L)) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  let H (n : ℕ) := ε^3 * Real.log n
  have hH : Tendsto H atTop atTop :=
    Tendsto.const_mul_atTop (pow_pos hε 3) (Real.tendsto_log_atTop.comp hn)
  have hS : Tendsto (fun x : ℝ => Real.sqrt x) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow] using (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2))
  have hs := tendsto_inv_atTop_zero.comp (hS.comp hH)
  have hh := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/3)).comp hn).const_mul (C*ε/ε^3)
  have hlim := (hs.const_mul (Real.sqrt D)).add hh
  simp only [mul_zero, add_zero] at hlim
  apply hlim.congr'
  filter_upwards [hn.eventually_gt_atTop 1] with n hn₁
  let h := ε * cubeRate n
  let L := Real.log n
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn₁
  have hh₀ : 0 < h := mul_pos hε (Real.rpow_pos_of_pos hn₀ _)
  have hL : 0 < L := Real.log_pos hn₁
  have hH₀ : 0 < H n := mul_pos (pow_pos hε 3) hL
  have hs₀ : 0 < Real.sqrt (H n) := Real.sqrt_pos_of_pos hH₀
  have hHeq : (n : ℝ)*h^3*L = H n := by
    rw [window_cube_normalization (Nat.cast_pos.mp hn₀)]
  change Real.sqrt D * (Real.sqrt (H n))⁻¹ + (C*ε/ε^3)*cubeRate n =
    h * (Real.sqrt (D*((n : ℝ)*h*L)) + C*L) / ((n : ℝ)*h^3*L)
  have hsqrt : h * Real.sqrt ((n : ℝ)*h*L) = Real.sqrt (H n) := calc
    _ = Real.sqrt (h^2) * Real.sqrt ((n : ℝ)*h*L) := by rw [Real.sqrt_sq hh₀.le]
    _ = Real.sqrt (h^2*((n : ℝ)*h*L)) := (Real.sqrt_mul (sq_nonneg h) _).symm
    _ = Real.sqrt (H n) := congrArg Real.sqrt (by rw [← hHeq]; ring)
  have htail : h*(C*L)/H n = (C*ε/ε^3)*cubeRate n := by
    dsimp only [h, H]
    change (ε*cubeRate n)*(C*L)/(ε^3*L) = _
    field_simp [hε.ne', hL.ne']
    ring
  have hsquare : Real.sqrt D * Real.sqrt (H n) / H n =
      Real.sqrt D * (Real.sqrt (H n))⁻¹ := by
    apply (div_eq_iff hH₀.ne').2
    calc
      _ = Real.sqrt D * ((Real.sqrt (H n))⁻¹ * (Real.sqrt (H n) * Real.sqrt (H n))) := by
        rw [← mul_assoc (Real.sqrt (H n))⁻¹, inv_mul_cancel₀ hs₀.ne', one_mul]
      _ = _ := by rw [Real.mul_self_sqrt hH₀.le, mul_assoc]
  rw [hHeq, mul_add, Real.sqrt_mul hD, mul_left_comm h (Real.sqrt D), hsqrt,
    add_div, hsquare, htail]

/-- The shared rectangle event uses `20 log (n+1)`. This compares its
radius with the logarithm used in the lower-bound score. -/
theorem window_rectangle_radius_le {n : ℕ} (hn : 2 ≤ n) {h M : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M) :
    let u := 20*Real.log ((n : ℝ)+1)
    let L := Real.log n
    2*Real.sqrt (n*((3*M)*(4*h))*u) + 5*u ≤
      2*Real.sqrt ((480*M)*((n : ℝ)*h*L)) + 200*L := by
  dsimp only
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hlog : Real.log ((n : ℝ)+1) ≤ 2*Real.log n := calc
    _ ≤ Real.log ((n : ℝ)^2) := Real.log_le_log (by positivity) (by nlinarith)
    _ = _ := by rw [Real.log_pow]; norm_num
  have hscale := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog
    (by norm_num : (0 : ℝ) ≤ 20)) (by positivity : 0 ≤ (n : ℝ)*((3*M)*(4*h)))
  have hroot := Real.sqrt_le_sqrt hscale
  have hterm : (n : ℝ)*((3*M)*(4*h))*(20*(2*Real.log n)) =
      (480*M)*((n : ℝ)*h*Real.log n) := by ring
  rw [hterm] at hroot
  linarith only [hlog, hroot]

#print axioms tendsto_window_compensator_ratio
#print axioms tendsto_window_weighted_error_ratio
#print axioms tendsto_window_rectangle_error_ratio
#print axioms window_rectangle_radius_le

end GW.LEANFULLB
