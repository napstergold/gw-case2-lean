import GW.LEANFULLA.OracleVariance

/-! Mean and second moment on growing prefixes of the strict window
comparison. The midpoint test level moves with the informative visit. -/

open MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANG1 (orderedTriangle)

private abbrev U := Ioo (0 : ℝ) 1
private abbrev T := orderedTriangle 0 1

/-- The same deterministic prefix has quadratic mean growth and a
second moment bounded by its length times the logarithmic information. -/
theorem mixed_retained_midpoint_prefix_moments
    {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {M κ q y b D x l u : ℝ}
    (hJM : ∀ p ∈ T, J p ≤ M)
    (hs₀ : ∀ t ∈ U, s₀ t ≤ M) (hs₁ : ∀ t ∈ U, s₁ t ≤ M)
    (hκ : 0 ≤ κ) (hq : 0 < q) (hy₀ : q ≤ y) (hy₁ : q ≤ 1-y)
    (hb : 0 < b) (hbq : b ≤ q) (hD : b ≤ D) (hD₁ : D < 1-y)
    (hxl : x ≤ l) (hlu : l ≤ u)
    (ht : ∀ t ∈ Ioc l u, |t-y| ≤ b/2) (hx : |x-y| ≤ b/2)
    (hpositive : ∀ t ∈ Ioc l u, ∀ d ∈ Icc b D, κ ≤ J (t,y+d))
    (hbias : 4*M*b ≤ (κ/6)*Real.log (D/b)*(l-x)) :
    let Y := mixedMovingOracle y b (Ioc l u) (fun t => (x+t)/2)
    (κ/6)*Real.log (D/b)*(u-l)*((l+u)/2-x) ≤ ∫ o, Y o ∂cellLaw μ ∧
      (∫ o, (Y o)^2 ∂cellLaw μ) ≤ 3*(4*M/q+4*M*Real.log (1/b))*(u-l) := by
  let S := Ioc l u
  let w (t : ℝ) := (x+t)/2
  let K := (κ/6)*Real.log (D/b)
  let B := 3*(4*M/q+4*M*Real.log (1/b))
  have hK : 0 ≤ K := mul_nonneg (by positivity) (Real.log_nonneg ((le_div_iff₀ hb).mpr (by simpa)))
  have hby := hbq.trans hy₀
  have hby' := hbq.trans hy₁
  have hS : MeasurableSet S := measurableSet_Ioc
  have hSU : S ⊆ U := fun t hh => by
    obtain ⟨hleft,hright⟩ := abs_le.mp (ht t hh)
    exact ⟨by linarith,by linarith⟩
  have hwS t (hh : t ∈ S) : |w t-y| ≤ b/2 := by
    obtain ⟨hleft,hright⟩ := abs_le.mp (ht t hh)
    obtain ⟨hxleft,hxright⟩ := abs_le.mp hx
    exact abs_le.mpr ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hcap p (hp : p ∈ T) : |J p| ≤ M := by
    have hpc : p ∈ closedTriangle 0 1 :=
      ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2.1,hp.2.2.le⟩
    rw [abs_of_nonneg (hμ.2.2.2.2.2.2.1 p hpc)]
    exact hJM p hp
  have hinfo t (hh : t ∈ S) :=
    mixed_oracle_information_of_design hμ hJM (hs₀ t (hSU hh)) (hs₁ t (hSU hh))
      hκ hq hy₀ hy₁ hb hbq hD hD₁ (hwS t hh) (ht t hh) (hpositive t hh)
  obtain ⟨hmean,hint⟩ := mixed_retained_moment hμ hb hby hby' hS hSU ht hw hwS 0
  obtain ⟨hsecond,hint₂⟩ := mixed_retained_moment hμ hb hby hby' hS hSU ht hw hwS 1
  simp only [zero_add, pow_one] at hmean
  have hpoint t (hh : t ∈ S) :
      K*(t-x) ≤ mixedOracleMomentDensity s₀ s₁ J y b w 0 t := by
    obtain ⟨htl,htr⟩ := abs_le.mp (ht t hh)
    have hclose : t ∈ Ioo (y-b) (y+b) := ⟨by linarith,by linarith⟩
    have hβ := (abs_le.mp (mixed_retained_true_level_bias hμ hb.le (hSU hh) hclose hcap)).1
    have hshift := mixed_retained_row_shift hμ hb hby hby' (ht t hh) (hwS t hh)
    have hctr : l ≤ t := hh.1.le
    have hwt : 0 ≤ t-w t := by dsimp [w]; linarith
    have hprod := mul_le_mul_of_nonneg_left (hinfo t hh).1 hwt
    have hcomp : K*(l-x) ≤ K*(t-x) := mul_le_mul_of_nonneg_left (sub_le_sub_right hctr x) hK
    change K*(t-x) ≤ mixedOracleMomentDensity s₀ s₁ J y b (fun _ => w t) 0 t
    rw [hshift]
    have hnum : (t-w t)*((2*κ/3)*Real.log (D/b)) = 2*(K*(t-x)) := by
      dsimp [w,K]
      ring
    rw [hnum] at hprod
    change 4*M*b ≤ K*(l-x) at hbias
    linarith only [hβ,hprod,hcomp,hbias]
  have hpoint₂ t (hh : t ∈ S) : mixedOracleMomentDensity s₀ s₁ J y b w 1 t ≤ B := by
    change mixedOracleMomentDensity s₀ s₁ J y b (fun _ => w t) 1 t ≤ B
    exact (mixed_retained_row_second_le hμ hb hby hby' (ht t hh) (hwS t hh)).trans
      (mul_le_mul_of_nonneg_left (hinfo t hh).2 (by norm_num))
  change K*(u-l)*((l+u)/2-x) ≤ ∫ o, mixedMovingOracle y b S w o ∂cellLaw μ ∧
    (∫ o, (mixedMovingOracle y b S w o)^2 ∂cellLaw μ) ≤ B*(u-l)
  rw [hmean,hsecond]
  constructor
  · have hcont : Continuous (fun t : ℝ => K*(t-x)) := by fun_prop
    have hmon := setIntegral_mono_on
      ((hcont.intervalIntegrable l u).1) hint hS hpoint
    refine le_trans ?_ hmon
    have hsub := intervalIntegral.integral_sub (μ := (volume : Measure ℝ))
      (f := fun t : ℝ => t) (g := fun _ => x)
      (continuous_id.intervalIntegrable l u) intervalIntegrable_const
    rw [← intervalIntegral.integral_of_le hlu, intervalIntegral.integral_const_mul, hsub,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    exact le_of_eq (by ring)
  · have hmon := setIntegral_mono_on hint₂
      (integrableOn_const.2 (Or.inr (measure_Ioc_lt_top : (volume : Measure ℝ) (Ioc l u) < ⊤)))
      hS hpoint₂
    refine hmon.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hlu), mul_comm]

#print axioms mixed_retained_midpoint_prefix_moments

end GW.LEANFULLA
