import GW.LEANFULLA.HalvingBridge
import GW.LEANFULLB.MixedClock

/-! The schedule experiment behind the reduced mixed sample in Theorem 3. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLB

open LEANMIX (Cell Design Schedule visitMeasure)
open LEANFULLA (OriginalSchedule ScheduleDraw Sample SmoothMixedDesign
  stratum transformSchedule transformDesign quantileOccupied sampleLaw)
open private sigmaMk_embedding from GW.LEANFULLA.Experiment
open private truncatedVisits_eq from GW.LEANFULLB.MixedFibre

private def scheduleInOriginalTime {a b : ℝ} {m : ℕ} (e : ℝ ≃o ℝ)
    (ha : e a = 0) (hb : e b = 1) (s : Schedule m) : OriginalSchedule a b m :=
  ⟨e.symm ∘ s.val, e.symm.strictMono.comp s.property.1, fun i => by
    have hi := s.property.2 i
    exact ⟨e.lt_iff_lt.mp (by simpa only [Function.comp_apply, ha, e.apply_symm_apply] using hi.1),
      e.lt_iff_lt.mp (by simpa only [Function.comp_apply, hb, e.apply_symm_apply] using hi.2)⟩⟩

private theorem measurable_scheduleInOriginalTime {a b : ℝ} {m : ℕ}
    (e : ℝ ≃o ℝ) (ha : e a = 0) (hb : e b = 1) :
    Measurable (scheduleInOriginalTime (m := m) e ha hb) := by
  apply Measurable.subtype_mk
  exact measurable_pi_lambda _ fun i => e.symm.continuous.measurable.comp (LEANMIX.measurable_visit i)

/-- Draw the schedule length and then carry every visit back to original time. -/
def fixedTruthScheduleLaw {a b : ℝ} (μ : Design) (e : ℝ ≃o ℝ)
    (ha : e a = 0) (hb : e b = 1) : Measure (ScheduleDraw a b) :=
  Measure.sum fun m => (μ m).map (Sigma.mk m ∘ scheduleInOriginalTime e ha hb)

private theorem fixedTruthScheduleLaw_stratum {a b : ℝ} (μ : Design) (e : ℝ ≃o ℝ)
    (ha : e a = 0) (hb : e b = 1) (m : ℕ) :
    stratum (fixedTruthScheduleLaw μ e ha hb) m = (μ m).map (scheduleInOriginalTime e ha hb) := by
  have em := sigmaMk_embedding (X := OriginalSchedule a b) m
  ext A hA
  rw [stratum, em.comap_apply, fixedTruthScheduleLaw, Measure.sum_apply _ (em.measurableSet_image.mpr hA),
    tsum_eq_single m]
  · rw [← Measure.map_map em.measurable (measurable_scheduleInOriginalTime e ha hb),
      Measure.map_apply em.measurable (em.measurableSet_image.mpr hA), preimage_image_eq _ em.injective]
  · intro k hk
    rw [Measure.map_apply ((sigmaMk_embedding k).measurable.comp
      (measurable_scheduleInOriginalTime e ha hb)) (em.measurableSet_image.mpr hA)]
    have he : (Sigma.mk k ∘ scheduleInOriginalTime (m := k) e ha hb) ⁻¹' (Sigma.mk m '' A) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      rintro s ⟨v, _, hv⟩
      exact hk (congrArg Sigma.fst hv).symm
    rw [he, measure_empty]

theorem fixed_truth_schedule_probability {a b : ℝ} {μ : Design} (hμ : (∑' m, μ m univ) = 1)
    (e : ℝ ≃o ℝ) (ha : e a = 0) (hb : e b = 1) :
    IsProbabilityMeasure (fixedTruthScheduleLaw μ e ha hb) := by
  constructor
  rw [fixedTruthScheduleLaw, Measure.sum_apply _ MeasurableSet.univ, ← hμ]
  apply tsum_congr
  intro m
  rw [Measure.map_apply ((sigmaMk_embedding m).measurable.comp
    (measurable_scheduleInOriginalTime e ha hb)) MeasurableSet.univ, preimage_univ]

/-- The forward clock exactly recovers the original quantile design. -/
theorem fixed_truth_schedule_transform {a b : ℝ} {H : ℝ → ℝ} (μ : Design) (e : ℝ ≃o ℝ)
    (he : EqOn e H (Ioo a b)) (ha : e a = 0) (hb : e b = 1) (hm : Measurable H)
    (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1)) :
    transformDesign (fixedTruthScheduleLaw μ e ha hb) hH hI = μ := by
  funext m
  rw [transformDesign, fixedTruthScheduleLaw_stratum,
    Measure.map_map (LEANFULLA.measurable_transformSchedule hm hH hI)
      (measurable_scheduleInOriginalTime e ha hb)]
  have hid : transformSchedule hH hI ∘ scheduleInOriginalTime (m := m) e ha hb = id := by
    funext s
    apply Subtype.ext
    funext i
    have hi := (scheduleInOriginalTime e ha hb s).property.2 i
    change H (e.symm (s.val i)) = s.val i
    exact (he hi).symm.trans (e.apply_symm_apply _)
  rw [hid, Measure.map_id]

theorem fixed_truth_schedule_smooth {a b : ℝ} {H : ℝ → ℝ} {μ : Design}
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (e : ℝ ≃o ℝ) (he : EqOn e H (Ioo a b)) (ha : e a = 0) (hb : e b = 1)
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1)) :
    SmoothMixedDesign (fixedTruthScheduleLaw μ e ha hb) H s₀ s₁ J := by
  obtain ⟨hf, hl, hp, hv, ht⟩ :=
    LEANFULLA.intensities_transform (fixedTruthScheduleLaw μ e ha hb) hm hH hI
  rw [fixed_truth_schedule_transform μ e he ha hb hm hH hI] at hf hl hp hv ht
  obtain ⟨_, hc₀, hc₁, hn₀, hn₁, hcJ, hnJ, hs₀, hs₁, hJ, hdom⟩ := hμ
  refine ⟨hc₀, hc₁, hcJ, hn₀, hn₁, hnJ, hf.symm.trans hs₀, hl.symm.trans hs₁,
    hp.symm.trans hJ, ?_⟩
  rw [← hv]
  rcases hdom with ⟨C, N, hC⟩ | hC
  · exact Or.inl ⟨C, N, by rwa [← ht N, ← truncatedVisits_eq]⟩
  · exact Or.inr hC

/-- Reducing the lifted schedule experiment gives the existing marked sample law. -/
theorem fixed_truth_schedule_marked_samples {a b : ℝ} (ν : ProbabilityMeasure ℝ)
    {μ : Design} (hμ : (∑' m, μ m univ) = 1)
    (e : ℝ ≃o ℝ) (he : EqOn e (cdf (ν : Measure ℝ)) (Ioo a b))
    (ha : e a = 0) (hb : e b = 1)
    (hH : StrictMonoOn (cdf (ν : Measure ℝ)) (Ioo a b))
    (hI : MapsTo (cdf (ν : Measure ℝ)) (Ioo a b) (Ioo 0 1)) (n : ℕ) :
    (sampleLaw (fixedTruthScheduleLaw μ e ha hb) ν n).map
      (fun (w : Sample a b n) i => quantileOccupied hH hI (w i)) = mixedSamples μ n := by
  letI := fixed_truth_schedule_probability hμ e ha hb
  rw [LEANFULLA.occupied_quantile_sample_law _ _ _ hH hI,
    fixed_truth_schedule_transform μ e he ha hb (monotone_cdf _).measurable hH hI]
  rfl

end GW.LEANFULLB
