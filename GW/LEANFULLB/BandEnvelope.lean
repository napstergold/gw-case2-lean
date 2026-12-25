import GW.LEANFULLB.RemainingScore
import GW.LEANFULLB.BandGrid

/-! The probability of a mark cancels one inverse probability in the
absolute retained score weight. This gives the mean bound for S8. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open private measurable_middleTag measurable_lastTag from GW.LEANFULLB.MarkedLaw

noncomputable section

private theorem inverse_tail_lintegral {s q : ℝ → ℝ} {a h C : ℝ}
    (hq : Measurable q)
    (hw : AEMeasurable (ENNReal.ofReal ∘ fun x => s x*q x) (volume.restrict (Ioo 0 1)))
    (hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < q x) (hcap : ∀ x ∈ Ioo (0 : ℝ) 1, s x ≤ C)
    (hC : 0 ≤ C) :
    (∫⁻ x, ENNReal.ofReal |(Ioc (a-2*h) (a+2*h)).indicator (fun t => 1/q t) x|
      ∂densityOn (Ioo 0 1) (fun x => s x*q x)) ≤ ENNReal.ofReal (4*h*C) := by
  let I := Ioc (a-2*h) (a+2*h)
  let f := I.indicator (fun t => 1/q t)
  let U := I.indicator (fun _ => ENNReal.ofReal C)
  change (∫⁻ x, ENNReal.ofReal |f x| ∂(volume.restrict (Ioo 0 1)).withDensity
    (ENNReal.ofReal ∘ fun x => s x*q x)) ≤ _
  have hf : Measurable (fun x => ENNReal.ofReal |f x|) :=
    (((measurable_const.div hq).indicator measurableSet_Ioc).abs).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul₀ hw hf.aemeasurable]
  calc
    _ ≤ ∫⁻ t, U t ∂volume.restrict (Ioo 0 1) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := volume)] with x hx
      change ENNReal.ofReal (s x * q x) * ENNReal.ofReal |f x| ≤ U x
      by_cases hi : x ∈ I
      · have hp := hpos x hx
        rw [show f x = 1/q x from indicator_of_mem hi _, show U x = ENNReal.ofReal C from indicator_of_mem hi _,
          abs_of_pos (one_div_pos.mpr hp)]
        calc
          _ ≤ ENNReal.ofReal (C*q x) * ENNReal.ofReal (1/q x) :=
            mul_le_mul_right' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hcap x hx) hp.le)) _
          _ = _ := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hC hp.le)]
            congr 1
            field_simp
      · simp [f, U, indicator_of_not_mem hi]
    _ ≤ ∫⁻ t, U t ∂volume := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [show U = I.indicator (fun _ => ENNReal.ofReal C) from rfl,
        lintegral_indicator measurableSet_Ioc, lintegral_const, Measure.restrict_apply_univ,
        Real.volume_Ioc, ← ENNReal.ofReal_mul hC]
      congr 1
      ring

private theorem inverse_middle_lintegral {J : ℝ × ℝ → ℝ} {a h b C : ℝ}
    (hJ : ContinuousOn J (closedTriangle 0 1))
    (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ C)
    (hh : 0 ≤ h) (hC : 0 ≤ C) :
    (∫⁻ p, ENNReal.ofReal |retainedWeight a h b 1 p|
      ∂(volume.restrict (orderedTriangle 0 1)).withDensity
        (fun p : ℝ × ℝ => ENNReal.ofReal (J p * (p.2-p.1)))) ≤ ENNReal.ofReal (8*h*C) := by
  classical
  let T := orderedTriangle (0 : ℝ) 1
  let I := Ioc (a-2*h) (a+2*h)
  let A := I ×ˢ Ioo (0 : ℝ) 1
  let B := Ioo (0 : ℝ) 1 ×ˢ I
  let f := fun p => ENNReal.ofReal |retainedWeight a h b 1 p|
  let U := A.indicator (fun _ => ENNReal.ofReal C)
  let V := B.indicator (fun _ => ENNReal.ofReal C)
  have hT : MeasurableSet T := (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hsub : T ⊆ closedTriangle 0 1 := fun _ hp =>
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩
  have hw : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (J p * (p.2-p.1))) (volume.restrict T) :=
    (((hJ.mono hsub).mul (continuous_snd.sub continuous_fst).continuousOn).aemeasurable hT).ennreal_ofReal
  have hf : Measurable f := (measurable_retainedWeight a h b 1).abs.ennreal_ofReal
  have hA : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Ioo
  have hB : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioc
  change (∫⁻ p, f p ∂(volume.restrict T).withDensity _) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul₀ hw hf.aemeasurable]
  calc
    _ ≤ ∫⁻ p, U p + V p ∂volume.restrict T := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hT (μ := volume)] with p hp
      by_cases hin : p ∈ retainedWindow a h b 1
      · have hd := sub_pos.mpr hp.2.2
        have hvalue : |retainedWeight a h b 1 p| = 1/(p.2-p.1) := by
          simp only [retainedWeight, if_pos hin]
          split
          · rw [abs_neg, abs_of_pos (one_div_pos.mpr hd)]
          · exact abs_of_pos (one_div_pos.mpr hd)
        have hx : ENNReal.ofReal (J p*(p.2-p.1)) * f p ≤ ENNReal.ofReal C := by
          change _ * ENNReal.ofReal |retainedWeight a h b 1 p| ≤ _
          rw [hvalue]
          calc
            _ ≤ ENNReal.ofReal (C*(p.2-p.1)) * ENNReal.ofReal (1/(p.2-p.1)) :=
              mul_le_mul_right' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hcap p hp) hd.le)) _
            _ = _ := by
              rw [← ENNReal.ofReal_mul (mul_nonneg hC hd.le)]
              congr 1
              field_simp
        rcases hin.2 with hl | hr
        · rw [show U p = ENNReal.ofReal C from indicator_of_mem (s := A) ⟨hl, hp.2.1⟩ _]
          exact hx.trans (le_add_right (le_refl _))
        · rw [show V p = ENNReal.ofReal C from indicator_of_mem (s := B) ⟨hp.1, hr⟩ _]
          exact hx.trans (le_add_left (le_refl _))
      · simp [f, retainedWeight, hin]
    _ ≤ ∫⁻ p, U p + V p ∂(volume : Measure (ℝ × ℝ)) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [lintegral_add_left (measurable_const.indicator hA),
        show V = B.indicator (fun _ => ENNReal.ofReal C) from rfl,
        lintegral_indicator hA, lintegral_indicator hB, lintegral_const, lintegral_const,
        Measure.restrict_apply_univ, Measure.restrict_apply_univ,
        show A = I ×ˢ Ioo (0 : ℝ) 1 from rfl, show B = Ioo (0 : ℝ) 1 ×ˢ I from rfl,
        Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
      simp only [sub_zero, ENNReal.ofReal_one, mul_one, one_mul]
      have hwidth : 0 ≤ a+2*h-(a-2*h) := by linarith
      rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (mul_nonneg hC hwidth) (mul_nonneg hC hwidth)]
      congr 1
      ring

/-- Under the observed-cell law, the absolute retained score weight has
mean at most a constant times the width of the window. -/
theorem mixed_full_retained_mean {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {a h b C : ℝ} (hh : 0 ≤ h) (hC : 0 ≤ C)
    (hc₀ : ∀ x ∈ Ioo (0 : ℝ) 1, s₀ x ≤ C) (hc₁ : ∀ x ∈ Ioo (0 : ℝ) 1, s₁ x ≤ C)
    (hJ : ∀ p ∈ orderedTriangle 0 1, J p ≤ C) :
    (∫ x, |fullRetainedWeight a h b x| ∂(cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))) ≤
      (16*C)*h := by
  let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
  let f := fun x => ENNReal.ofReal |fullRetainedWeight a h b x|
  have hf := measurable_fullRetainedWeight a h b
  have hs₀ := hμ.2.1.continuousOn.mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1))
  have hs₁ := hμ.2.2.1.continuousOn.mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1))
  have hw₀ : AEMeasurable (ENNReal.ofReal ∘ fun x => s₀ x*x) (volume.restrict (Ioo 0 1)) :=
    ((hs₀.mul continuous_id.continuousOn).aemeasurable measurableSet_Ioo).ennreal_ofReal
  have hw₁ : AEMeasurable (ENNReal.ofReal ∘ fun x => s₁ x*(1-x)) (volume.restrict (Ioo 0 1)) :=
    ((hs₁.mul (continuous_const.sub continuous_id).continuousOn).aemeasurable measurableSet_Ioo).ennreal_ofReal
  have hleft := inverse_tail_lintegral (a := a) (h := h) measurable_id hw₀ (fun _ hx => hx.1) hc₀ hC
  have hright := inverse_tail_lintegral (a := a) (h := h) (measurable_const.sub measurable_id)
    hw₁ (fun _ hx => sub_pos.mpr hx.2) hc₁ hC
  have hm := inverse_middle_lintegral (a := a) (b := b) hμ.2.2.2.2.2.1.continuousOn hJ hh hC
  have hright_eq (x : ℝ) : f (Sum.inr (Sum.inr x)) =
      ENNReal.ofReal |(Ioc (a-2*h) (a+2*h)).indicator (fun t => 1/(1-t)) x| := by
    classical
    by_cases hx : x ∈ Ioc (a-2*h) (a+2*h) <;>
      simp [f, fullRetainedWeight, indicator_apply, hx]
  have hR : (∫⁻ x, f (Sum.inr (Sum.inr x)) ∂densityOn (Ioo 0 1) (fun x => s₁ x*(1-x))) ≤
      ENNReal.ofReal (4*h*C) := by
    simp_rw [hright_eq]
    exact hright
  have H : (∫⁻ x, f x ∂P) ≤ ENNReal.ofReal ((16*C)*h) := by
    change (∫⁻ x, f x ∂(cellBase μ).withDensity _) ≤ _
    rw [mixed_marked_law hμ, lintegral_add_measure, lintegral_add_measure,
      lintegral_map hf.abs.ennreal_ofReal measurable_inl, lintegral_map hf.abs.ennreal_ofReal measurable_middleTag,
      lintegral_map hf.abs.ennreal_ofReal measurable_lastTag]
    refine (add_le_add (add_le_add hleft hm) hR).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) hf.abs.aestronglyMeasurable,
    ← ENNReal.toReal_ofReal (show 0 ≤ 16*C*h by positivity)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top H

#print axioms mixed_full_retained_mean

end
end GW.LEANFULLB
