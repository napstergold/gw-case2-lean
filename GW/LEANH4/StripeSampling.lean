import GW.LEANG1.Design
import GW.LEANCEX2.Design

/-! The labeled stripe sample and its ordinary likelihood experiment. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
open GW.LEANG1 GW.LEANMIX GW.LEANCEX GW.LEANCEX2

namespace GW.LEANH4

private theorem visitPair_range_triangle : range visitPair = triangle := by
  ext p
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨(v.property.2 0).1, v.property.1 (by decide), (v.property.2 1).2⟩
  · intro hp
    obtain ⟨ha, hab, hb⟩ := hp
    let v : Fin 2 → ℝ := ![p.1, p.2]
    have hstrict : StrictMono v := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i
      exact hab
    have hv (i : Fin 2) : v i ∈ Ioo (0 : ℝ) 1 := by
      fin_cases i
      · exact ⟨ha, hab.trans hb⟩
      · exact ⟨ha.trans hab, hb⟩
    exact ⟨⟨v, hstrict, hv⟩, rfl⟩

/-- The inspection pair law, expressed on the ordered schedule subtype. -/
noncomputable def stripeSchedule : Measure (Schedule 1) := mixture.comap visitPair

theorem stripeSchedule_pair : stripeSchedule.map visitPair = mixture := by
  rw [stripeSchedule, visitPair_embedding.map_comap, visitPair_range_triangle]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  exact mixture_supported

noncomputable instance : IsProbabilityMeasure stripeSchedule := by
  refine ⟨?_⟩
  calc
    stripeSchedule univ = (stripeSchedule.map visitPair) univ := by
      simp [Measure.map_apply visitPair_embedding.measurable MeasurableSet.univ]
    _ = 1 := stripeSchedule_pair ▸ mixture_probability.measure_univ

private theorem observationLaw_add (μ ν : Measure (Schedule 1)) (F : ℝ → ℝ) :
    observationLaw (μ + ν) F = observationLaw μ F + observationLaw ν F := by
  have h : observationBase (μ + ν) = observationBase μ + observationBase ν := by
    unfold observationBase
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact Measure.map_add μ ν (show Measurable (fun v : Schedule 1 => (v, i)) from
      measurable_id.prodMk measurable_const)
  rw [observationLaw, h, withDensity_add_measure]
  rfl

private noncomputable def baseComponent : Measure (Schedule 1) :=
  (ENNReal.ofReal (2 / 3 : ℝ) • triangleMeasure).comap visitPair

private noncomputable def stripeComponent : Measure (Schedule 1) :=
  (ENNReal.ofReal (2 / 3 : ℝ) • explicitStripe).comap visitPair

/-- The observed visits and mark, together with the generating component. -/
abbrev LabeledObservation := Bool × Observation

private def tag (b : Bool) (o : Observation) : LabeledObservation := (b, o)

private theorem measurable_tag (b : Bool) : Measurable (tag b) :=
  measurable_const.prodMk measurable_id

private theorem map_tag_forget (b : Bool) (μ : Measure Observation) :
    (μ.map (tag b)).map Prod.snd = μ := by
  rw [Measure.map_map measurable_snd (measurable_tag b)]
  exact Measure.map_id

/-- The labeled design times counting measure on the three marks. -/
noncomputable def labeledBase : Measure LabeledObservation :=
  (observationBase baseComponent).map (tag false) +
    (observationBase stripeComponent).map (tag true)

theorem labeledBase_forget : labeledBase.map Prod.snd = observationBase stripeSchedule := by
  rw [labeledBase, Measure.map_add _ _ measurable_snd, map_tag_forget, map_tag_forget,
    stripeSchedule, mixture, visitPair_embedding.comap_add]
  symm
  unfold observationBase
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact Measure.map_add _ _ (show Measurable (fun v : Schedule 1 => (v, i)) from
    measurable_id.prodMk measurable_const)

/-- The marked-cell probability as a density. -/
noncomputable def observationDensity (F : ℝ → ℝ) (o : Observation) : ℝ≥0∞ :=
  ENNReal.ofReal (cellMass F (reduce o))

/-- A labeled observation law uses exactly the conventional likelihood
density. Its label changes the base measure and leaves the density ratio unchanged. -/
noncomputable def labeledLaw (F : ℝ → ℝ) : Measure LabeledObservation :=
  (observationLaw baseComponent F).map (tag false) +
    (observationLaw stripeComponent F).map (tag true)

theorem labeledLaw_withDensity {F : ℝ → ℝ} (hF : ValidCDF F) :
    labeledLaw F = labeledBase.withDensity (observationDensity F ∘ Prod.snd) := by
  have hd : Measurable (observationDensity F) :=
    ((measurable_cellMass hF.1.measurable).comp measurable_reduce).ennreal_ofReal
  have htag (b : Bool) (μ : Measure (Schedule 1)) :
      (observationLaw μ F).map (tag b) =
        ((observationBase μ).map (tag b)).withDensity (observationDensity F ∘ Prod.snd) := by
    ext s hs
    rw [Measure.map_apply (measurable_tag b) hs, observationLaw,
      withDensity_apply _ ((measurable_tag b) hs), withDensity_apply _ hs,
      Measure.restrict_map (measurable_tag b) hs,
      lintegral_map (hd.comp measurable_snd) (measurable_tag b)]
    rfl
  rw [labeledLaw, labeledBase, withDensity_add_measure, htag, htag]

theorem labeledLaw_forget (F : ℝ → ℝ) :
    (labeledLaw F).map Prod.snd = observationLaw stripeSchedule F := by
  rw [labeledLaw, Measure.map_add _ _ measurable_snd, map_tag_forget, map_tag_forget,
    ← observationLaw_add, stripeSchedule, mixture, visitPair_embedding.comap_add]
  rfl

/-- The observed law of the labeled experiment when the true CDF is uniform. -/
noncomputable abbrev labeledObservationLaw : Measure LabeledObservation := labeledLaw id

noncomputable instance : IsProbabilityMeasure labeledObservationLaw := by
  letI := observationLaw_probability stripeSchedule validCDF_id
  refine ⟨?_⟩
  calc
    labeledObservationLaw univ = (labeledObservationLaw.map Prod.snd) univ := by
      simp [Measure.map_apply measurable_snd MeasurableSet.univ]
    _ = 1 := labeledLaw_forget id ▸ measure_univ

/-- Independent labeled observations project to the exact finite sample
whose likelihood is maximized by the ordinary NPMLE. -/
theorem labeledSample_forget (n : ℕ) :
    (Measure.pi (fun _ : Fin n => labeledObservationLaw)).map
      (fun s i => (s i).2) = sampleLaw stripeSchedule id n := by
  letI := observationLaw_probability stripeSchedule validCDF_id
  exact (measurePreserving_pi _ _ (fun _ => ⟨measurable_snd, labeledLaw_forget id⟩)).map_eq

/-- The uniform event-time law on the unit interval. -/
noncomputable def uniformEvent : Measure ℝ := volume.restrict (Icc 0 1)

noncomputable instance : IsProbabilityMeasure uniformEvent := by
  refine ⟨?_⟩
  rw [uniformEvent, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- Independent uniform event times and stripe schedules generate the same
ordinary row after applying the case-two mark. -/
theorem stripe_sample_from_uniform (n : ℕ) :
    (Measure.pi (fun _ : Fin n => stripeSchedule.prod uniformEvent)).map
      (fun s i => observe id (s i)) = sampleLaw stripeSchedule id n := by
  apply sampleLaw_from_independent stripeSchedule uniformEvent measurable_id (monotone_id.monotoneOn _)
  intro y hy
  change cdf uniformEvent y = y
  have h : Iic y ∩ Icc (0 : ℝ) 1 = Icc 0 y := by
    ext t
    exact ⟨fun ht => ⟨ht.2.1, ht.1⟩, fun ht => ⟨ht.2, ht.1, ht.2.trans hy.2.le⟩⟩
  rw [cdf_eq_real, MeasureTheory.measureReal_def, uniformEvent,
    Measure.restrict_apply measurableSet_Iic, h, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal hy.1.le]

#print axioms stripeSchedule_pair
#print axioms labeledBase_forget
#print axioms labeledLaw_withDensity
#print axioms labeledLaw_forget
#print axioms labeledSample_forget
#print axioms stripe_sample_from_uniform

end GW.LEANH4
