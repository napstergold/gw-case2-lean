import GW.LEANFULLC.WindowExterior
import GW.LEANUNIF.Scales

/-! The auxiliary dyadic split does not change the tilt on the window scale. -/

open Filter MeasureTheory Set
open scoped Interval Topology

namespace GW.LEANFULLC

open LEANI1 LEANUNIF LEANTILT
open private intervalIntegrable_quotient from GW.LEANTILT.Population
open private clock_tendsto from GW.LEANUNIF.Scales

/-- Moving a radial cutoff costs only the logarithmic length of the
band between the cutoffs, times the bound on its integrand numerator. -/
theorem radialTilt_cutoff_difference {q : ℝ → ℝ} {b d D K : ℝ} (hq : Measurable q)
    (hK : ∀ s ∈ Icc 0 D, |q s| ≤ K) (hb : 0 < b) (hbd : b ≤ d) (hdD : d ≤ D) :
    |radialTilt q D b - radialTilt q D d| ≤ K*Real.log (d/b) := by
  have hd := hb.trans_le hbd
  have h₁ := intervalIntegrable_quotient hq hK hb hbd hdD
  have h₂ := intervalIntegrable_quotient hq hK hd hdD le_rfl
  unfold radialTilt
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, add_sub_cancel_right,
    ← integral_inv_of_pos hb hd, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hbd).trans ?_
  have hi : ContinuousOn (fun s : ℝ => K*s⁻¹) (uIcc b d) := by
    rw [uIcc_of_le hbd]
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun s hs => (hb.trans_le hs.1).ne')
  refine intervalIntegral.integral_mono_on hbd h₁.abs hi.intervalIntegrable fun s hs => ?_
  have hs₀ := hb.trans_le hs.1
  rw [abs_div, abs_of_nonneg hs₀.le, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hK s ⟨hs₀.le, hs.2.trans hdD⟩) hs₀.le

/-- The log ratio of the auxiliary split radius and retained cutoff is
only of order log log n. A cube-root numerator absorbs this loss. -/
theorem rough_window_cutoff_rate (B : ℝ) :
    Tendsto (fun n : ℕ => B*(scale n*clock n^4) *
      Real.log ((scale n*clock n^24)/cutoff (5/12) n)/(scale n*Real.log n))
      atTop (𝓝 0) := by
  have h := ((LeanHalv.power_log_vanishes (by norm_num : (-8 : ℝ) < 0) 1).comp
    clock_tendsto).const_mul (19*B)
  simp only [Real.rpow_one, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  let t := clock n
  let r := scale n
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos
    (mul_pos (zero_lt_one.trans hn') (Real.log_pos hn')) _)
  have ht : 0 < t := Real.rpow_pos_of_pos (Real.log_pos hn') _
  obtain ⟨hlog, hb, _, _⟩ := fitting_radii_on_clock hn 0 0
  change t^12 = Real.log n at hlog
  change cutoff (5/12) n = r*t^5 at hb
  change (19*B)*(t^(-8 : ℝ)*Real.log t) =
    B*(r*t^4)*Real.log ((r*t^24)/cutoff (5/12) n)/(r*Real.log n)
  rw [hb, ← hlog, show r*t^24/(r*t^5) = t^19 by
    field_simp [hr.ne',ht.ne']; ring, Real.log_pow, Real.rpow_neg ht.le]
  rw [show (t^(8 : ℝ)) = t^(8 : ℕ) by exact_mod_cast Real.rpow_natCast t 8]
  norm_num
  field_simp [hr.ne',ht.ne']; ring

#print axioms radialTilt_cutoff_difference
#print axioms rough_window_cutoff_rate

end GW.LEANFULLC
