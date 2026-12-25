import GW.LEANFULLB.CompactUpper
import GW.LEANFULLB.StripeModel
import GW.LEANH4.StripeSampling

/-! The labeled experiment and the original maximizing fibre in Proposition 7. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANG1 (Sample fits reduce sampleLaw visitPair)
open LEANH4 (stripeSchedule labeledObservationLaw labeledSample_forget stripeSchedule_pair)
open LEANINT10 (originalRow originalSampleLaw_transport measurable_originalRow)
open private original_sample_bad_le from GW.LEANFULLB.CompactUpper
open private stripeEvent_cdf from GW.LEANFULLB.StripeModel

/-- The ordered visit representation has the original pair-and-mark law. -/
theorem stripe_ordered_samples_original (n : ℕ) :
    (sampleLaw stripeSchedule id n).map (originalRow (OrderIso.refl ℝ)) =
      originalSamples stripeEventLaw stripeInspectionLaw n :=
  originalSampleLaw_transport stripeEventLaw stripeSchedule stripeInspectionLaw (OrderIso.refl ℝ)
    stripeSchedule_pair (fun _ hy => stripeEvent_cdf (Ioo_subset_Icc_self hy)) n

/-- Forgetting the component label and unpacking the visits recovers the
original experiment with independent event times. -/
theorem stripe_labeled_samples_original (n : ℕ) :
    (Measure.pi (fun _ : Fin n => labeledObservationLaw)).map
      (fun s => originalRow (OrderIso.refl ℝ) (fun i => (s i).2)) =
        originalSamples stripeEventLaw stripeInspectionLaw n := by
  let forget (s : Fin n → LEANH4.LabeledObservation) : Sample n := fun i => (s i).2
  have hf : Measurable forget :=
    measurable_pi_lambda _ (fun i => measurable_snd.comp (measurable_pi_apply i))
  change (Measure.pi (fun _ : Fin n => labeledObservationLaw)).map
    (originalRow (OrderIso.refl ℝ) ∘ forget) = _
  rw [← Measure.map_map (measurable_originalRow _) hf]
  exact (congrArg (Measure.map (originalRow (OrderIso.refl ℝ))) (labeledSample_forget n)).trans
    (stripe_ordered_samples_original n)

/-- Keeping or forgetting the component label uses the same three marked
cell probabilities in the candidate CDF. -/
theorem stripe_original_maximizers_iff_fits {n : ℕ} (s : Sample n) {F : ℝ → ℝ} :
    F ∈ originalMaximizers (originalRow (OrderIso.refl ℝ) s) ↔ IsCDF F ∧ F ∈ fits s := by
  have hreduce : originalCell ∘ originalRow (OrderIso.refl ℝ) s = reduce ∘ s := by
    funext i
    change originalCell (visitPair (s i).1, (s i).2) = reduce (s i)
    generalize s i = o
    rcases o with ⟨v, j⟩
    fin_cases j
    · rfl
    · change (.inr (.inl (visitPair v)) : LEANMIX.Cell) = LEANMIX.occupied v (1 : Fin 3)
      exact (LEANMIX.occupied_middle v (0 : Fin 1)).symm
    · change (.inr (.inr (v.val 1)) : LEANMIX.Cell) = LEANMIX.occupied v (2 : Fin 3)
      exact (LEANMIX.occupied_last v).symm
  change F ∈ maximizingCDFs (originalCell ∘ originalRow (OrderIso.refl ℝ) s) ↔ _
  rw [hreduce]
  exact ⟨fun hF => ⟨hF.1, (maximizingCDFs_reduce_iff_fits s hF.1).mp hF⟩,
    fun ⟨hF, hf⟩ => (maximizingCDFs_reduce_iff_fits s hF).mpr hf⟩

/-- A fit-uniform probability bound for the ordered samples gives the
same outer probability bound for the original sample. -/
theorem stripe_original_outer_of_ordered {n : ℕ} {z : ℝ} :
    originalSamples stripeEventLaw stripeInspectionLaw n {row |
      ∃ F ∈ originalMaximizers row, z ≤ |scaledAt n F (1 / 2) (1 / 2)|} ≤
    sampleLaw stripeSchedule id n {s | ∃ F ∈ fits s, z ≤ |scaledAt n F (1 / 2) (1 / 2)|} := by
  let A : Set (Sample n) := {s | ∃ F ∈ fits s, z ≤ |scaledAt n F (1 / 2) (1 / 2)|}
  let P := sampleLaw stripeSchedule id n
  refine (original_sample_bad_le (OrderIso.refl ℝ) stripeEventLaw stripeSchedule stripeInspectionLaw
    stripeSchedule_pair (fun _ hy => stripeEvent_cdf (Ioo_subset_Icc_self hy))
    (measurableSet_toMeasurable P A) ?_).trans_eq (measure_toMeasurable A)
  rintro s ⟨F, hF, hlarge⟩
  exact subset_toMeasurable P A ⟨F, ((stripe_original_maximizers_iff_fits s).mp hF).2, hlarge⟩

/-- A uniform ordered-sample limit transports to the entire original
maximizing set, with the exceptional probability interpreted as outer probability. -/
theorem stripe_uniform_rate_of_ordered
    (h : ∀ z > (0 : ℝ), Tendsto (fun n => sampleLaw stripeSchedule id n {s |
      ∃ F ∈ fits s, z ≤ |scaledAt n F (1 / 2) (1 / 2)|}) atTop (𝓝 0)) :
    ∀ z > (0 : ℝ), Tendsto (fun n => originalSamples stripeEventLaw stripeInspectionLaw n {row |
      ∃ F ∈ originalMaximizers row, z ≤ |scaledAt n F (1 / 2) (1 / 2)|}) atTop (𝓝 0) := by
  intro z hz
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (h z hz) ε hε] with n hn
  exact stripe_original_outer_of_ordered.trans hn

/-- The ordered-sample convergence criterion suffices for the original
pointwise assertion in Proposition 7. -/
theorem stripe_rate_of_ordered
    (h : ∀ z > (0 : ℝ), Tendsto (fun n => sampleLaw stripeSchedule id n {s |
      ∃ F ∈ fits s, z ≤ |scaledAt n F (1 / 2) (1 / 2)|}) atTop (𝓝 0)) :
    stripeRate stripeEventLaw stripeInspectionLaw := by
  intro choose hchoose z hz ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (stripe_uniform_rate_of_ordered h z hz)
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)] with n hn
  refine (measure_mono_ae ?_).trans hn
  filter_upwards [hchoose.2 n] with row hF hlarge
  exact ⟨choose n row, hF, (show z < |scaledAt n (choose n row) (1 / 2) (1 / 2)| from hlarge).le⟩

#print axioms stripe_ordered_samples_original
#print axioms stripe_labeled_samples_original
#print axioms stripe_original_maximizers_iff_fits
#print axioms stripe_original_outer_of_ordered
#print axioms stripe_uniform_rate_of_ordered
#print axioms stripe_rate_of_ordered

end GW.LEANFULLB
