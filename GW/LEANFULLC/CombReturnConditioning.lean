import GW.LEANFULLC.CombReturnMarks
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Factor the non-left visit law into the tilted first-visit law
and the conditional middle or right probability. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

noncomputable section

def combNonLeftFirst (D : CombDesign) (i : Fin 3) : Measure ℝ :=
  (combCoreLaw i).withDensity
    (fun x => ENNReal.ofReal (D.peakAt i x*(1-x)/combNonLeftMass D i))

theorem comb_non_left_first_probability {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    IsProbabilityMeasure (combNonLeftFirst D i) := by
  have hZ : 0 < combNonLeftMass D i := by
    linarith only [(comb_non_left_mass h i).1]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc,_,hp,_⟩ := h
  have hqC : Continuous (D.peakAt i) := hc.continuous.comp (continuous_id.sub continuous_const)
  have hcont : Continuous (fun x => D.peakAt i x*(1-x)) :=
    hqC.mul (continuous_const.sub continuous_id)
  have hI : Integrable (fun x => D.peakAt i x*(1-x)/combNonLeftMass D i) (combCoreLaw i) :=
    (hcont.div_const _).continuousOn.integrableOn_Icc
  have hnon : 0 ≤ᵐ[combCoreLaw i] (fun x => D.peakAt i x*(1-x)/combNonLeftMass D i) :=
    (comb_core_ae i).mono fun x hx =>
      div_nonneg (mul_nonneg (hp (x-coreStart i)).1
        (by linarith only [(comb_core_range hx).2])) hZ.le
  constructor
  rw [combNonLeftFirst,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hI hnon,integral_div, ← combNonLeftMass,
    div_self hZ.ne',ENNReal.ofReal_one]

/-- Multiplying the normalized first density by the non-left mass
recovers the unnormalized density used in the product measure. -/
theorem comb_non_left_first_scale {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    ENNReal.ofReal (combNonLeftMass D i) • combNonLeftFirst D i =
      (combCoreLaw i).withDensity (fun x => ENNReal.ofReal (D.peakAt i x*(1-x))) := by
  have hZ : 0 < combNonLeftMass D i := by linarith only [(comb_non_left_mass h i).1]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc,_,_,_⟩ := h
  have hqC : Continuous (D.peakAt i) := hc.continuous.comp (continuous_id.sub continuous_const)
  have hf : Measurable (fun x => ENNReal.ofReal (D.peakAt i x*(1-x)/combNonLeftMass D i)) :=
    ((hqC.mul (continuous_const.sub continuous_id)).div_const _).measurable.ennreal_ofReal
  rw [combNonLeftFirst,← withDensity_smul _ hf]
  apply withDensity_congr_ae
  exact ae_of_all _ fun x => by
    change ENNReal.ofReal (combNonLeftMass D i) *
      ENNReal.ofReal (D.peakAt i x*(1-x)/combNonLeftMass D i) = _
    rw [← ENNReal.ofReal_mul hZ.le]
    congr 1
    field_simp

/-- Weighting a profile pair by its original middle or right
probability is exactly the same measure as using the tilted
first law and the corresponding normalized two-mark probability. -/
theorem comb_profile_mark_factor {D : CombDesign} (h : D.allowed)
    (i : Fin 3) (middle : Bool) :
    let γ := D.profileLink i
    let q := fun x => D.peakAt i x
    let w := fun z : ℝ × ℝ => if middle then z.2-z.1 else 1-z.2
    let p := fun z : ℝ × ℝ => if middle then combMiddleGivenNonLeft z.1 z.2
      else 1-combMiddleGivenNonLeft z.1 z.2
    ((((combCoreLaw i).withDensity (ENNReal.ofReal ∘ q)).prod γ).withDensity
      (ENNReal.ofReal ∘ w)) =
    (((ENNReal.ofReal (combNonLeftMass D i) • combNonLeftFirst D i).prod γ).withDensity
      (ENNReal.ofReal ∘ p)) := by
  intro γ q w p
  letI := comb_profile_finite h i
  have ha := comb_profile_ae h i
  rw [comb_non_left_first_scale h i]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc,_,hp,_⟩ := h
  have hqC : Continuous q := hc.continuous.comp (continuous_id.sub continuous_const)
  have hq : Measurable (ENNReal.ofReal ∘ q) := hqC.measurable.ennreal_ofReal
  have htilt : Measurable (fun x => ENNReal.ofReal (D.peakAt i x*(1-x))) :=
    (hqC.mul (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
  have hw : Measurable (ENNReal.ofReal ∘ w) := by
    cases middle <;> simp only [w,Function.comp_def,Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have hpr : Measurable (ENNReal.ofReal ∘ p) := by
    cases middle <;>
      simp only [p,combMiddleGivenNonLeft,Function.comp_def,Bool.false_eq_true,if_false,if_true] <;>
      fun_prop
  have hleft : Measurable (fun z : ℝ × ℝ => (ENNReal.ofReal ∘ q) z.1) :=
    hq.comp measurable_fst
  have hright : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (D.peakAt i z.1*(1-z.1))) :=
    htilt.comp measurable_fst
  rw [prod_withDensity_left hq,prod_withDensity_left htilt,
    ← withDensity_mul _ hleft hw, ← withDensity_mul _ hright hpr]
  apply withDensity_congr_ae
  have hrect : ∀ᵐ z ∂(combCoreLaw i).prod γ, z ∈ core i ×ˢ Icc (68/100:ℝ) (87/100) :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
      ((comb_core_ae i).mono fun _ hx => ha.mono fun _ hu => ⟨hx,hu⟩)
  filter_upwards [hrect] with z hz
  have hx := comb_core_range hz.1
  have hu : z.2 < 1 := by linarith only [hz.2.2]
  have hxu : z.1 ≤ z.2 := by linarith only [hx.2,hz.2.1]
  have hq₀ : 0 ≤ q z.1 := (hp (z.1-coreStart i)).1
  have ht₀ : 0 ≤ q z.1*(1-z.1) := mul_nonneg hq₀ (by linarith)
  have ⟨_,hm,hr⟩ := comb_non_left_weights hxu hu
  change ENNReal.ofReal (q z.1) * ENNReal.ofReal (w z) =
    ENNReal.ofReal (q z.1*(1-z.1)) * ENNReal.ofReal (p z)
  rw [← ENNReal.ofReal_mul hq₀, ← ENNReal.ofReal_mul ht₀]
  congr 1
  rw [mul_assoc]
  cases middle
  · exact congrArg (q z.1 * ·) hr.symm
  · exact congrArg (q z.1 * ·) hm.symm

/-- Integrating the middle probability against the tilted first law
cancels the non-left factor. The formula applies to the half-line
indicator in the discrepancy as well as the fitted score test. -/
theorem comb_profile_middle_expectation {D : CombDesign} (h : D.allowed)
    (i : Fin 3) (u : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x*combMiddleGivenNonLeft x u ∂combNonLeftFirst D i) =
      (∫ x, f x*(D.peakAt i x*(u-x)) ∂combCoreLaw i)/combNonLeftMass D i := by
  have hZ : 0 < combNonLeftMass D i := by linarith only [(comb_non_left_mass h i).1]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc,_,hp,_⟩ := h
  have hqC : Continuous (D.peakAt i) := hc.continuous.comp (continuous_id.sub continuous_const)
  have hf : Measurable (fun x => ENNReal.ofReal (D.peakAt i x*(1-x)/combNonLeftMass D i)) :=
    ((hqC.mul (continuous_const.sub continuous_id)).div_const _).measurable.ennreal_ofReal
  rw [combNonLeftFirst,integral_withDensity_eq_integral_toReal_smul hf (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards [comb_core_ae i] with x hx
  have hx₁ : 0 < 1-x := by linarith only [(comb_core_range hx).2]
  have hnon : 0 ≤ D.peakAt i x*(1-x)/combNonLeftMass D i :=
    div_nonneg (mul_nonneg (hp (x-coreStart i)).1 hx₁.le) hZ.le
  rw [smul_eq_mul,ENNReal.toReal_ofReal hnon,combMiddleGivenNonLeft]
  field_simp [hx₁.ne']
  ring

#print axioms comb_profile_middle_expectation
#print axioms comb_non_left_first_probability
#print axioms comb_non_left_first_scale
#print axioms comb_profile_mark_factor

end

end GW.LEANFULLC
