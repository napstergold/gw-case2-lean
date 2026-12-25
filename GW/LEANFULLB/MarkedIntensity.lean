import GW.LEANFULLB.LowerWindow
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The second-moment budget for the marked pair density in ESM S8. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

private theorem measurePreserving_first_gap :
    MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 - p.1)) volume volume :=
  measurePreserving_prod_sub (volume : Measure ℝ) volume

private theorem measurePreserving_second_gap :
    MeasurePreserving (fun p : ℝ × ℝ => (p.2, p.2 - p.1)) volume volume := by
  have H := (measurePreserving_add_prod (volume : Measure ℝ) volume).comp
    measurePreserving_first_gap
  convert H using 1
  ext p <;> simp [Function.comp_def]

private theorem marked_inverse_gap_integral {b D C : ℝ} (hb : 0 < b) (hbD : b ≤ D)
    (hC : 0 ≤ C) :
    (∫⁻ d in Icc b D, ENNReal.ofReal (C*d⁻¹)) =
      ENNReal.ofReal (C * Real.log (D/b)) := by
  have hi : ContinuousOn (fun d : ℝ => C*d⁻¹) (Icc b D) :=
    continuousOn_const.mul (continuousOn_id.inv₀ fun d hd => (hb.trans_le hd.1).ne')
  have hnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Icc b D)] (fun d => C*d⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with d hd
    exact mul_nonneg hC (inv_nonneg.mpr (hb.le.trans hd.1))
  have hmeas : Measurable (fun d : ℝ => C*d⁻¹) := measurable_const.mul measurable_id.inv
  have hInt : (∫ d in Icc b D, C*d⁻¹) = C * Real.log (D/b) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hbD,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hb (hb.trans_le hbD)]
  rw [← hInt, integral_eq_lintegral_of_nonneg_ae hnonneg hmeas.aestronglyMeasurable,
    ENNReal.ofReal_toReal]
  exact (hasFiniteIntegral_iff_ofReal hnonneg).mp
    (hi.integrableOn_Icc.hasFiniteIntegral) |>.ne

/-- A retained middle mark has density `J(u,v) * (v-u)` on the inspection
triangle. In window coordinates its squared weight costs only one inverse
gap. The two endpoint orientations each contribute a window of width `4h`. -/
theorem retained_middle_square_budget {a h b D C : ℝ} {J : ℝ × ℝ → ℝ}
    (hJ : Measurable J) (hcap : ∀ p ∈ retainedWindow a h b D, J p ≤ C)
    (hb : 0 < b) (hbD : b ≤ D) (hC : 0 ≤ C)
    (T : Set (ℝ × ℝ)) :
    let μ := (volume.restrict T).withDensity (fun p : ℝ × ℝ =>
      ENNReal.ofReal (J p * (p.2 - p.1)))
    (∫⁻ p, ENNReal.ofReal (retainedWeight a h b D p ^ 2) ∂μ) ≤
      2 * (ENNReal.ofReal (4*h) * ENNReal.ofReal (C * Real.log (D/b))) := by
  classical
  dsimp only
  let W := Ioc (a - 2*h) (a + 2*h)
  let U : ℝ → ℝ≥0∞ := W.indicator fun _ => 1
  let V : ℝ → ℝ≥0∞ := (Icc b D).indicator fun d => ENNReal.ofReal (C*d⁻¹)
  let f : ℝ × ℝ → ℝ≥0∞ := fun z => U z.1 * V z.2
  have hU : Measurable U := measurable_const.indicator measurableSet_Ioc
  have hV : Measurable V := ((measurable_const.mul measurable_id.inv).ennreal_ofReal).indicator
    measurableSet_Icc
  have hf : Measurable f := (hU.comp measurable_fst).mul (hV.comp measurable_snd)
  rw [lintegral_withDensity_eq_lintegral_mul _
    ((hJ.mul (measurable_snd.sub measurable_fst)).ennreal_ofReal)
    (((measurable_retainedWeight a h b D).pow_const 2).ennreal_ofReal)]
  calc
    _ ≤ ∫⁻ p : ℝ × ℝ, f (p.1, p.2 - p.1) + f (p.2, p.2 - p.1) := by
      apply lintegral_mono' Measure.restrict_le_self
      intro p
      change ENNReal.ofReal (J p * (p.2 - p.1)) *
        ENNReal.ofReal (retainedWeight a h b D p ^ 2) ≤
          f (p.1, p.2 - p.1) + f (p.2, p.2 - p.1)
      by_cases hp : p ∈ retainedWindow a h b D
      · have hd : 0 < p.2 - p.1 := hb.trans_le hp.1.1
        have hterm : ENNReal.ofReal (J p * (p.2 - p.1)) *
            ENNReal.ofReal ((1 / (p.2 - p.1)) ^ 2) ≤
              ENNReal.ofReal (C * (p.2 - p.1)⁻¹) := by
          calc
            _ ≤ ENNReal.ofReal (C * (p.2 - p.1)) *
                ENNReal.ofReal ((1 / (p.2 - p.1)) ^ 2) :=
              mul_le_mul_right' (ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_right (hcap p hp) hd.le)) _
            _ = _ := by
              rw [← ENNReal.ofReal_mul (mul_nonneg hC hd.le)]
              congr 1
              field_simp [hd.ne']
              ring
        have hweight : retainedWeight a h b D p ^ 2 = (1 / (p.2 - p.1)) ^ 2 := by
          simp only [retainedWeight, if_pos hp]
          split
          · exact neg_sq _
          · rfl
        rw [hweight]
        by_cases hleft : p.1 ∈ W
        · have hval : f (p.1, p.2 - p.1) = ENNReal.ofReal (C * (p.2 - p.1)⁻¹) := by
            simp [f, U, V, hleft, hp.1]
          rw [hval]
          exact hterm.trans (le_add_right (le_refl _))
        · have hright : p.2 ∈ W := hp.2.resolve_left hleft
          have hval : f (p.2, p.2 - p.1) = ENNReal.ofReal (C * (p.2 - p.1)⁻¹) := by
            simp [f, U, V, hright, hp.1]
          rw [hval]
          exact hterm.trans (le_add_left (le_refl _))
      · simp [retainedWeight, hp]
    _ = 2 * (∫⁻ z, f z) := by
      have hl : Measurable (fun p : ℝ × ℝ => f (p.1, p.2 - p.1)) :=
        hf.comp measurePreserving_first_gap.measurable
      rw [lintegral_add_left hl,
        measurePreserving_first_gap.lintegral_comp hf,
        measurePreserving_second_gap.lintegral_comp hf, two_mul]
    _ = _ := by
      change _ * (∫⁻ z, U z.1 * V z.2 ∂(volume : Measure ℝ).prod volume) = _
      rw [lintegral_prod_mul hU.aemeasurable hV.aemeasurable, lintegral_indicator measurableSet_Ioc,
        lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Ioc,
        marked_inverse_gap_integral hb hbD hC]
      congr 3
      ring

#print axioms retained_middle_square_budget

/-- A rectangle with its first endpoint in the core already supplies the
logarithmic tilted drift. The lower density bound is only used there. -/
theorem retained_middle_tilt_drift {a h b D c : ℝ} {J : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hJ : Measurable J) (hF : Measurable F) (hh : 0 < h) (hhb : h ≤ b) (hbD : b ≤ D)
    (hc : 0 ≤ c) (T : Set (ℝ × ℝ))
    (hrect : ∀ p : ℝ × ℝ, p.1 ∈ Ioc (a-h/8) (a+h/8) → p.2-p.1 ∈ Icc b D →
      p ∈ T ∧ c ≤ J p)
    (hclose : ∀ t ∈ Ioc (a-h/8) (a+h/8), |F t - t| ≤ h/8) :
    let μ := (volume.restrict T).withDensity (fun p : ℝ × ℝ =>
      ENNReal.ofReal (J p * (p.2 - p.1)))
    let e := retainedEndpoint a h
    let w := retainedWeight a h b D
    ENNReal.ofReal (h/4) * ENNReal.ofReal ((c*h^2/32) * Real.log (D/b)) ≤
      ∫⁻ p, ENNReal.ofReal (windowBump a h (F (e p)) * w p *
        (Real.exp (w p * windowBump a h (e p)) - 1)) ∂μ := by
  classical
  dsimp only
  let I := Ioc (a-h/8) (a+h/8)
  let R : Set (ℝ × ℝ) := I ×ˢ Icc b D
  let U : ℝ → ℝ≥0∞ := I.indicator fun _ => 1
  let V : ℝ → ℝ≥0∞ := (Icc b D).indicator fun d => ENNReal.ofReal ((c*h^2/32)*d⁻¹)
  have hU : Measurable U := measurable_const.indicator measurableSet_Ioc
  have hV : Measurable V := (measurable_const.mul measurable_id.inv).ennreal_ofReal.indicator
    measurableSet_Icc
  have hb := hh.trans_le hhb
  have hgain : Measurable (fun p => ENNReal.ofReal (windowBump a h (F (retainedEndpoint a h p)) *
      retainedWeight a h b D p * (Real.exp (retainedWeight a h b D p *
        windowBump a h (retainedEndpoint a h p)) - 1))) := by
    have hB := (windowBump_lipschitz a h).continuous.measurable
    have he := measurable_retainedEndpoint a h
    have hw := measurable_retainedWeight a h b D
    exact (((hB.comp (hF.comp he)).mul hw).mul
      ((Real.continuous_exp.measurable.comp (hw.mul (hB.comp he))).sub_const 1)).ennreal_ofReal
  have hR : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Icc
  have hrectInt : (∫⁻ p in R, ENNReal.ofReal ((c*h^2/32)*p.2⁻¹)) =
      ENNReal.ofReal (h/4) * ENNReal.ofReal ((c*h^2/32) * Real.log (D/b)) := by
    have heq : R.indicator (fun p => ENNReal.ofReal ((c*h^2/32)*p.2⁻¹)) =
        fun p => U p.1 * V p.2 := by
      funext p
      by_cases h₀ : p.1 ∈ I <;> by_cases h₁ : p.2 ∈ Icc b D <;>
        simp [R, U, V, h₀, h₁]
    rw [← lintegral_indicator hR, heq]
    change (∫⁻ p, U p.1 * V p.2 ∂(volume : Measure ℝ).prod volume) = _
    rw [lintegral_prod_mul hU.aemeasurable hV.aemeasurable, lintegral_indicator measurableSet_Ioc,
      lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Ioc,
      marked_inverse_gap_integral hb hbD (by positivity)]
    congr 3
    ring
  rw [← hrectInt, ← measurePreserving_first_gap.setLIntegral_comp_preimage hR
    ((measurable_const.mul measurable_snd.inv).ennreal_ofReal),
    lintegral_withDensity_eq_lintegral_mul _
      ((hJ.mul (measurable_snd.sub measurable_fst)).ennreal_ofReal) hgain]
  refine (setLIntegral_mono' (measurePreserving_first_gap.measurable hR) ?_).trans
    (lintegral_mono_set (fun p hp => (hrect p hp.1 hp.2).1))
  intro p hp
  have hp₁ : p.1 ∈ I := hp.1
  have hp₂ : p.2-p.1 ∈ Icc b D := hp.2
  have hd := hb.trans_le hp₂.1
  have hJp := (hrect p hp₁ hp₂).2
  have hwin : p.1 ∈ Ioc (a-2*h) (a+2*h) :=
    ⟨by linarith [hp₁.1], by linarith [hp₁.2]⟩
  have hw : p ∈ retainedWindow a h b D := ⟨hp₂, Or.inl hwin⟩
  let q := windowBump a h (F p.1)
  let v := windowBump a h p.1
  let d := p.2 - p.1
  have hcore : |p.1-a| ≤ h/8 := abs_le.mpr ⟨by linarith [hp₁.1], by linarith [hp₁.2]⟩
  have hq : h/4 ≤ q := windowBump_positive_core hcore (hclose p.1 hp₁)
  have hv : h/4 ≤ v := windowBump_positive_core hcore (by
    rw [sub_self, abs_zero]
    positivity)
  have hvmax : v ≤ h/2 := max_le (by positivity) (sub_le_self _ (abs_nonneg _))
  have hav : 0 ≤ v := (by positivity : 0 ≤ h/4).trans hv
  have haq : 0 ≤ q := (by positivity : 0 ≤ h/4).trans hq
  have hsmall : (1 : ℝ)*v/d ≤ 1/2 := by
    apply (div_le_iff₀ hd).mpr
    dsimp [d]
    linarith [hp₂.1]
  have hqv : h^2/16 ≤ q*v := by
    calc
      _ = (h/4)*(h/4) := by ring
      _ ≤ _ := mul_le_mul hq hv (by positivity) haq
  have hscore : h^2/(32*d^2) ≤ q * (-(1/d)) * (Real.exp (-(1/d)*v) - 1) := by
    calc
      _ = (h^2/16)/(2*d^2) := by ring
      _ ≤ q*v/(2*d^2) := div_le_div_of_nonneg_right hqv (by positivity)
      _ ≤ _ := by
        have hbase := fitted_middle_tilt_gain (s := -1) (h := 1) (w := v) (g := q) (d := d)
          (Or.inr rfl) zero_le_one hav hd haq hsmall
        have harg : -v/d = -(1/d)*v := by ring
        simpa only [one_mul, mul_one, neg_one_mul, harg, neg_div] using hbase
  have hmark : (c*h^2/32)*d⁻¹ ≤
      J p*d*(q * (-(1/d)) * (Real.exp (-(1/d)*v) - 1)) := by
    calc
      _ = (c*d) * (h^2/(32*d^2)) := by field_simp [show d ≠ 0 from hd.ne']; ring
      _ ≤ (J p*d) * (h^2/(32*d^2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJp hd.le) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hscore (mul_nonneg (hc.trans hJp) hd.le)
  change ENNReal.ofReal ((c*h^2/32)*d⁻¹) ≤
    ENNReal.ofReal (J p*d) * ENNReal.ofReal _
  simp only [retainedEndpoint, retainedWeight, if_pos hw, if_pos hwin]
  rw [← ENNReal.ofReal_mul (mul_nonneg (hc.trans hJp) hd.le)]
  exact ENNReal.ofReal_le_ofReal hmark

#print axioms retained_middle_tilt_drift

end GW.LEANFULLB
