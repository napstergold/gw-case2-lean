import GW.LEANHALV.Scales

/-! The weak score bound (R3), divided by the cube-root rate at the
starting radius used in (R6). -/

open Filter
open scoped Topology

namespace GW.LEANFULLC

/-- The derivative cost of the test in (R6) leaves a strictly negative
power of the sample size in each part of the weak score bound. -/
theorem rough_weak_score_normalized_majorant {P : ℝ} (hP : 0 < P) (B : ℝ) :
    Tendsto (fun n : ℝ =>
      let h := n^(-1/3 : ℝ)
      let b := B*h*(Real.log n)^(1/6 : ℝ)
      let S := n^(-(1/(12*P)))
      (b^2+n^(-1/2 : ℝ)*(Real.log n)^(1/2 : ℝ))*S^(-P)/h) atTop (𝓝 0) := by
  have h₁ := (LeanHalv.power_log_vanishes (by norm_num : (-1/4 : ℝ) < 0) (1/3)).const_mul (B^2)
  have h₂ := LeanHalv.power_log_vanishes (by norm_num : (-1/12 : ℝ) < 0) (1/2)
  simp only [mul_zero] at h₁
  have hlim := h₁.add h₂
  rw [zero_add] at hlim
  refine hlim.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun n hn => ?_)
  have hn₀ : 0 < n := zero_lt_one.trans hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn.le
  have hS : (n^(-(1/(12*P))))^(-P) = n^(1/12 : ℝ) := by
    rw [← Real.rpow_mul hn₀.le]
    congr 1
    field_simp [hP.ne']
    ring
  have hpow {x a b : ℝ} (hx : 0 ≤ x) (hab : a*2 = b) : (x^a)^2 = x^b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
    rw [hab]
  have hh := hpow (x := n) hn₀.le (by norm_num : (-1/3 : ℝ)*2 = -2/3)
  have hlog₂ := hpow (x := Real.log n) hlog (by norm_num : (1/6 : ℝ)*2 = 1/3)
  have hfirst : n^(-2/3 : ℝ)*n^(1/12 : ℝ)/n^(-1/3 : ℝ) = n^(-1/4 : ℝ) := by
    rw [← Real.rpow_add hn₀, ← Real.rpow_sub hn₀]
    norm_num
  have hsecond : n^(-1/2 : ℝ)*n^(1/12 : ℝ)/n^(-1/3 : ℝ) = n^(-1/12 : ℝ) := by
    rw [← Real.rpow_add hn₀, ← Real.rpow_sub hn₀]
    norm_num
  dsimp only
  symm
  rw [hS, mul_pow, mul_pow, hh, hlog₂]
  calc
    _ = B^2*(n^(-2/3 : ℝ)*n^(1/12 : ℝ)/n^(-1/3 : ℝ))*(Real.log n)^(1/3 : ℝ) +
        (n^(-1/2 : ℝ)*n^(1/12 : ℝ)/n^(-1/3 : ℝ))*(Real.log n)^(1/2 : ℝ) := by ring
    _ = _ := by rw [hfirst,hsecond]; ring

#print axioms rough_weak_score_normalized_majorant

end GW.LEANFULLC
