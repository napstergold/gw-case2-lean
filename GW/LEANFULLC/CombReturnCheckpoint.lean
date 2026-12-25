import GW.LEANFULLC.CombReturnSlabFit
import GW.LEANFULLC.CombReturnMarks
import GW.LEANFULLC.CombLawDecomposition

/-! In the ordinary experiment, the checkpoint window has no first visits. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open private component_sum from GW.LEANFULLC.CombLawDecomposition

private theorem comb_first_outside_checkpoint_density {D : CombDesign} (h : D.allowed)
    {z : ℝ × ℝ} (hz : z ∈ orderedTriangle 0 1) (hx : (78/100 : ℝ) ≤ z.1) :
    D.density z = 0 := by
  have hcopy := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hb, _, _, _, _, _, _⟩ := hcopy
  have hint (i : Fin 3) : combInternalComponent D i z = 0 := by
    have hzero : D.bumpAt i z.1 = 0 := by
      by_contra hh
      have hs : z.1-coreStart i ∈ tsupport D.bump := subset_closure hh
      have hcore : z.1 ∈ core i :=
        ⟨by linarith only [(hb hs).1], by linarith only [(hb hs).2]⟩
      linarith only [(comb_core_range hcore).2, hx]
    simp [combInternalComponent, hzero]
  have hrect (i : Fin 3) : combRectangleComponent i z = 0 := by
    apply indicator_of_not_mem
    intro hz'
    linarith only [(comb_core_range (i := i) hz'.1).2, hx]
  have hprofile (i : Fin 3) : D.profileComponent i z = 0 := by
    have hzero : D.peakAt i z.1 = 0 := by
      by_contra hh
      linarith only [(comb_peak_range h i hh).2, hx]
    simp [CombDesign.profileComponent, hzero]
  have hout : combOutsideComponent z = 0 := by
    apply indicator_of_not_mem
    rintro ⟨hz' | hz', _⟩
    · linarith only [hz'.1.2, hx]
    · linarith only [hz'.2, hx]
  rw [component_sum z hz, hout]
  simp [hint, hrect, hprofile]

theorem comb_return_first_before_checkpoint {D : CombDesign} (h : D.allowed) :
    ∀ᵐ z ∂D.visitLaw, z.1 < (78/100 : ℝ) := by
  apply ae_iff.2
  let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ici (78/100 : ℝ)
  have hA : MeasurableSet A := measurable_fst measurableSet_Ici
  have hΔ : MeasurableSet (orderedTriangle (0 : ℝ) 1) :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  simp only [not_lt]
  change D.visitLaw A = 0
  rw [CombDesign.visitLaw, originalDesign, withDensity_apply _ hA, Measure.restrict_restrict hA]
  calc
    _ = ∫⁻ _ : ℝ × ℝ, 0 ∂volume.restrict (A ∩ orderedTriangle 0 1) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (hA.inter hΔ)] with z hz
      simp [Function.comp_def, comb_first_outside_checkpoint_density h hz.2 hz.1]
    _ = _ := lintegral_zero

/-- Every ordinary sample has its first visits below the lower
checkpoint, almost surely. -/
theorem comb_return_sample_first_before_checkpoint {D : CombDesign} (h : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (n : ℕ) :
    ∀ᵐ w ∂sampleLaw μ id n, ∀ i : Fin n, (visitPair (w i).1).1 < (78/100 : ℝ) := by
  have hv := comb_return_first_before_checkpoint h
  rw [← hμ, ae_map_iff (f := visitPair) visitPair_embedding.measurable.aemeasurable
    (measurableSet_lt measurable_fst measurable_const)] at hv
  have hbase : ∀ᵐ o ∂observationBase μ, (visitPair o.1).1 < (78/100 : ℝ) := by
    unfold observationBase
    rw [← Measure.sum_fintype, Measure.ae_sum_iff]
    intro m
    exact (ae_map_iff (measurable_id.prodMk measurable_const).aemeasurable
      (measurableSet_lt (measurable_fst.comp (visitPair_embedding.measurable.comp measurable_fst))
        measurable_const)).2 hv
  have hobs : ∀ᵐ o ∂observationLaw μ id, (visitPair o.1).1 < (78/100 : ℝ) :=
    (withDensity_absolutelyContinuous _ _).ae_le hbase
  letI := observationLaw_probability μ validCDF_id
  exact ae_all_iff.2 (fun i => (Measure.tendsto_eval_ae_ae
    (μ := fun _ : Fin n => observationLaw μ id) (i := i)).eventually hobs)

/-- At each row, the likelihood's localization on the open checkpoint window
retains exactly the middle and right marks whose second visit is in it. -/
theorem comb_return_checkpoint_localize (F : ℝ → ℝ) (o : Observation)
    (hfirst : (visitPair o.1).1 < (78/100 : ℝ)) :
    let W := Ioo (78/100 : ℝ) (869/1000)
    (combSwitchObservation o).separated W ∧
    (combSwitchObservation o).localize W F =
      if (visitPair o.1).2 ∈ W ∧ o.2 ≠ 0 then
        some ((visitPair o.1).2, if o.2 = 1 then
          .lowerPartner (F (visitPair o.1).1) else .rightTail) else none := by
  classical
  intro W
  have hout : (visitPair o.1).1 ∉ W := fun hm => (not_lt_of_ge hfirst.le) hm.1
  by_cases hm₀ : o.2 = 0
  · simp [combSwitchObservation, hm₀, LEANSW.Observation.separated,
      LEANSW.Observation.localize, hout]
  by_cases hm₁ : o.2 = 1
  · simp [combSwitchObservation, hm₀, hm₁, LEANSW.Observation.separated,
      LEANSW.Observation.localize, hout]
  · simp [combSwitchObservation, hm₀, hm₁, LEANSW.Observation.separated,
      LEANSW.Observation.localize]

#print axioms comb_return_first_before_checkpoint
#print axioms comb_return_sample_first_before_checkpoint
#print axioms comb_return_checkpoint_localize

end GW.LEANFULLC
