import GW.LEANQR.Population

/-! The Hölder part of the population prefix error retains one factor
of the partner distance. -/

open MeasureTheory Set
open scoped ENNReal Interval

namespace GW.LEANFULLC

/-- Freeze the marked density on one side of the radial prefix. The
error from moving the visit density uses the integral with weight `1/d`,
and the error from moving the mark probability uses `1/d²`. -/
theorem prefix_radial_density_freeze {l t b D A B : ℝ} (hlt : l ≤ t)
    (hb : 0 < b) (hD : b ≤ D)
    {k : ℝ × ℝ → ℝ} {row e : ℝ → ℝ} (hk : Measurable k)
    (hrow : Measurable row) (he : Measurable e)
    (hFrozen : IntegrableOn (fun d => row d * e d / d) (Icc b D))
    (hfirst : IntegrableOn (fun d => |e d| / d) (Icc b D))
    (hsecond : IntegrableOn (fun d => |e d| / d^2) (Icc b D))
    (hdefect : ∀ p ∈ Ioc l t ×ˢ Icc b D, |k p - row p.2*p.2| ≤ A*p.2+B) :
    |(∫ p in Ioc l t ×ˢ Icc b D, k p * (e p.2 / p.2^2)) -
      (t-l)*(∫ d in b..D, row d * e d / d)| ≤
        (t-l)*(A*(∫ d in Icc b D, |e d| / d)+B*(∫ d in Icc b D, |e d| / d^2)) := by
  let U := Ioc l t
  let V := Icc b D
  let μ := (volume : Measure ℝ).restrict U
  let ν := (volume : Measure ℝ).restrict V
  let f (p : ℝ × ℝ) := (k p-row p.2*p.2)*(e p.2/p.2^2)
  let g (d : ℝ) := row d*e d/d
  let q (d : ℝ) := A*(|e d|/d)+B*(|e d|/d^2)
  have hprod : (volume : Measure (ℝ × ℝ)).restrict (U ×ˢ V) = μ.prod ν := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hq : Integrable q ν := (hfirst.const_mul A).add (hsecond.const_mul B)
  have hG (v : ℝ → ℝ) (hv : Integrable v ν) :
      Integrable (fun p : ℝ × ℝ => v p.2) (μ.prod ν) := by
    have hfin : IsFiniteMeasure μ := (isFiniteMeasure_restrict).2 measure_Ioc_lt_top.ne
    simpa only [one_mul] using (integrable_const (μ := μ) (1 : ℝ)).mul_prod hv
  have hbound (p : ℝ × ℝ) (hp : p ∈ U ×ˢ V) : |f p| ≤ q p.2 := by
    have hd := hb.trans_le hp.2.1
    have hdef := hdefect p hp
    dsimp [f, q]
    rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg p.2)]
    refine (mul_le_mul_of_nonneg_right hdef (div_nonneg (abs_nonneg _) (sq_nonneg _))).trans_eq ?_
    field_simp [hd.ne']
    ring
  have hfi : Integrable f (μ.prod ν) := by
    have hf : Measurable f := (hk.sub ((hrow.comp measurable_snd).mul measurable_snd)).mul
      ((he.comp measurable_snd).div (measurable_snd.pow_const 2))
    refine (hG q hq).mono' hf.aestronglyMeasurable ?_
    rw [← hprod]
    exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)).mono fun p hp => by
      simpa only [Real.norm_eq_abs] using hbound p hp
  have hfg : EqOn (fun p => k p*(e p.2/p.2^2)) (fun p => f p+g p.2) (U ×ˢ V) := by
    intro p hp
    have hd := hb.trans_le hp.2.1
    dsimp [f, g]
    field_simp [hd.ne']
    ring
  have hcalc (v : ℝ → ℝ) : (∫ p : ℝ × ℝ, v p.2 ∂μ.prod ν) = (t-l)*∫ d, v d ∂ν := by
    rw [integral_fun_snd, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hlt), smul_eq_mul]
  rw [setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Icc) hfg, hprod,
    integral_add hfi (hG g hFrozen), hcalc g]
  have hI : (∫ d, g d ∂ν) = ∫ d in b..D, row d*e d/d := by
    rw [intervalIntegral.integral_of_le hD, ← integral_Icc_eq_integral_Ioc]
  rw [hI, add_sub_cancel_right]
  calc
    _ ≤ ∫ p : ℝ × ℝ, |f p| ∂μ.prod ν := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    _ ≤ ∫ p : ℝ × ℝ, q p.2 ∂μ.prod ν := by
      refine integral_mono_ae hfi.abs (hG q hq) ?_
      rw [← hprod]
      exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)).mono hbound
    _ = _ := by rw [hcalc, integral_add (hfirst.const_mul A) (hsecond.const_mul B),
      integral_const_mul, integral_const_mul]

#print axioms prefix_radial_density_freeze

end GW.LEANFULLC
