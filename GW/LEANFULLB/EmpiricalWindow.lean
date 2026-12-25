import GW.LEANFULLB.EndpointMeasure
import GW.LEANFULLB.MixedTrial

/-! The retained fitted score on a finite marked Poisson configuration. -/

open MeasureTheory Set

namespace GW.LEANFULLB

open LEANMIX
open GW.KMONL_5B (Configuration markSum)
open private weightedMark weightedMark_measurable compensatedMark from GW.LEANFULLB.PoissonPrefix
open private measurable_retainedCellEndpoint abs_retainedCellWeight_le from GW.LEANFULLB.MixedTrial

noncomputable section

private def empiricalMarks {α : Type*} [MeasurableSpace α] (w : Configuration α) :
    Measure α :=
  ∑ i : Fin w.1, Measure.dirac (w.2 i)

private theorem empiricalMarks_finite {α : Type*} [MeasurableSpace α] (w : Configuration α) :
    IsFiniteMeasure (empiricalMarks w) := by
  unfold empiricalMarks
  infer_instance

private theorem integral_empiricalMarks {α : Type*} [MeasurableSpace α] (w : Configuration α)
    {f : α → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂empiricalMarks w) = markSum f w := by
  unfold empiricalMarks markSum
  rw [integral_finset_sum_measure (fun i _ => integrable_dirac' (a := w.2 i)
    hf.stronglyMeasurable)]
  exact Finset.sum_congr rfl fun i _ => integral_dirac' f (w.2 i) hf.stronglyMeasurable

/-- The retained mark weight vanishes unless its designated endpoint is
in the half-open trial window. In particular the left endpoint makes
no contribution to a closed prefix. -/
theorem retainedCellWeight_zero_off_endpoint {a h b D : ℝ} (c : Cell)
    (hc : retainedCellEndpoint a h c ∉ Ioc (a-2*h) (a+2*h)) :
    retainedCellWeight a h b D c = 0 := by
  classical
  rcases c with x | p | x
  · rfl
  · change retainedEndpoint a h p ∉ Ioc (a-2*h) (a+2*h) at hc
    have hp : p ∉ retainedWindow a h b D := by
      intro hw
      rcases hw.2 with h₁ | h₂
      · exact hc (by simpa only [retainedEndpoint, if_pos h₁] using h₁)
      · by_cases h₁ : p.1 ∈ Ioc (a-2*h) (a+2*h)
        · exact hc (by simpa only [retainedEndpoint, if_pos h₁] using h₁)
        · exact hc (by simpa only [retainedEndpoint, if_neg h₁] using h₂)
    simp [retainedCellWeight, retainedWeight, hp]
  · rfl

/-- The trial prefix event bounds the centered retained score in every
monotone fitted tent direction on the same configuration. -/
theorem retained_fitted_score_of_prefix (σ : Measure Cell) [IsFiniteMeasure σ]
    (w : Configuration Cell) {a h b D A : ℝ} (hh : 0 ≤ h) (hb : 0 < b)
    {F : ℝ → ℝ} (hF : Monotone F)
    (hp : ∀ t ∈ Icc (a-2*h) (a+2*h),
      |weightedPrefix σ (retainedCellEndpoint a h) (retainedCellWeight a h b D) (a-2*h) t w| ≤ A) :
    let e := retainedCellEndpoint a h
    let g := retainedCellWeight a h b D
    let f := fun c => g c * windowBump a h (F (e c))
    |markSum f w - ∫ x, f x ∂σ| ≤ h*A := by
  dsimp only
  let e := retainedCellEndpoint a h
  let g := retainedCellWeight a h b D
  have he := measurable_retainedCellEndpoint a h
  have hg := measurable_retainedCellWeight a h b D
  letI := empiricalMarks_finite w
  have hf : Measurable (fun c => g c * windowBump a h (F (e c))) :=
    hg.mul ((windowBump_lipschitz a h).continuous.measurable.comp (hF.measurable.comp he))
  change |markSum (fun c => g c * windowBump a h (F (e c))) w -
    ∫ x, g x * windowBump a h (F (e x)) ∂σ| ≤ h*A
  rw [← integral_empiricalMarks w hf]
  refine signed_endpoint_fitted_tent_bound (empiricalMarks w) σ he hg (one_div_pos.mpr hb).le
    (abs_retainedCellWeight_le hb) (l := a-2*h) (r := a+2*h)
    (by linarith) hh hF retainedCellWeight_zero_off_endpoint ?_
  intro t ht
  rw [← integral_indicator (he measurableSet_Icc), ← integral_indicator (he measurableSet_Icc)]
  change |(∫ x, weightedMark e g (Icc (a-2*h) t) x ∂empiricalMarks w) -
    ∫ x, weightedMark e g (Icc (a-2*h) t) x ∂σ| ≤ A
  rw [integral_empiricalMarks w (weightedMark_measurable he hg measurableSet_Icc)]
  exact hp t ht

#print axioms retainedCellWeight_zero_off_endpoint
#print axioms retained_fitted_score_of_prefix

end
end GW.LEANFULLB
