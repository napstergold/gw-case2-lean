import GW.LEANFULLD.UniformCohort
import GW.LEANFULLA.JointLimit
import GW.LEANFULLB.FixedTruthJumpComparison

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLD

open LEANG1 (orderedTriangle originalDesign visitPair visitPair_embedding)
open LEANJ4A (twoVisitDesign)
open private visitPair_range from GW.LEANG1.Design
open private sigmaMk_embedding from GW.LEANFULLA.Experiment
open private stratum_of_one_map stratum_of_one_map_other smoothMixed_of_transform
  from GW.LEANFULLA.JointCompactDesign
open private measure_sum_at_one from GW.LEANFULLB.CompactReduction

noncomputable section

def scheduleFromPair (k : ℝ × ℝ → ℝ) : Measure (LEANMIX.Schedule 1) :=
  (originalDesign 0 1 k).comap visitPair

theorem scheduleFromPair_map (k : ℝ × ℝ → ℝ) :
    (scheduleFromPair k).map visitPair = originalDesign 0 1 k := by
  rw [scheduleFromPair, visitPair_embedding.map_comap, visitPair_range, originalDesign,
    restrict_withDensity, Measure.restrict_restrict]
  · simp
  all_goals
    exact (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))

instance scheduleFromPair_probability (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign 0 1 k)] :
    IsProbabilityMeasure (scheduleFromPair k) := by
  constructor
  rw [← measure_univ (μ := originalDesign 0 1 k), ← scheduleFromPair_map k,
    Measure.map_apply visitPair_embedding.measurable MeasurableSet.univ, preimage_univ]

def uniformScheduleProbability : ProbabilityMeasure (LEANFULLA.OriginalSchedule 0 1 1) :=
  ⟨scheduleFromPair uniformVisitDensity, inferInstance⟩

def uniformScheduleDraw : ProbabilityMeasure (LEANFULLA.ScheduleDraw 0 1) :=
  uniformScheduleProbability.map (sigmaMk_embedding (X := LEANFULLA.OriginalSchedule 0 1) 1).measurable.aemeasurable

abbrev uniformDesignB := twoVisitDesign (scheduleFromPair uniformVisitDensity)
abbrev uniformFirst : ℝ → ℝ := fun t => 2 * (1 - t)
abbrev uniformLast : ℝ → ℝ := fun t => 2 * t

theorem two_visit_measure (μ : Measure (LEANMIX.Schedule 1)) :
    LEANMIX.visitMeasure (twoVisitDesign μ) = (μ.map visitPair).map Prod.fst +
      (μ.map visitPair).map Prod.snd := by
  let visits j := ∑ i : Fin (j + 1), ((twoVisitDesign μ) j).map (fun s => s.val i)
  change Measure.sum visits = _
  rw [measure_sum_at_one visits (fun j hj => by simp [visits, LEANJ4A.twoVisitDesign_at_other μ hj])]
  dsimp only [visits]
  rw [LEANJ4A.twoVisitDesign_at_one, Fin.sum_univ_two,
    Measure.map_map measurable_fst visitPair_embedding.measurable,
    Measure.map_map measurable_snd visitPair_embedding.measurable]
  rfl

theorem uniform_mixed_design_B : LEANFULLB.MixedSmooth uniformDesignB uniformFirst uniformLast uniformVisitDensity := by
  obtain ⟨h₀, h₁, hJ⟩ := LEANFULLB.compact_visit_intensities (scheduleFromPair uniformVisitDensity)
  rw [scheduleFromPair_map, uniformVisits_marginals.1] at h₀
  rw [scheduleFromPair_map, uniformVisits_marginals.2] at h₁
  rw [scheduleFromPair_map] at hJ
  refine ⟨LEANFULLB.compact_design_mass _, by fun_prop, by fun_prop,
    fun x hx => by change 0 ≤ 2 * (1 - x); linarith [hx.2],
    fun x hx => by change 0 ≤ 2 * x; linarith [hx.1],
    contDiffOn_const, fun _ _ => by norm_num, h₀, h₁, hJ, Or.inl ⟨1, 2, ?_⟩⟩
  simp [LEANFULLB.compact_visit_truncation]

theorem two_visit_uniform_clock (k : ℝ × ℝ → ℝ)
    (hH : StrictMonoOn (cdf uniformEvent : ℝ → ℝ) (Ioo 0 1))
    (hI : MapsTo (cdf uniformEvent : ℝ → ℝ) (Ioo 0 1) (Ioo 0 1)) :
    LEANFULLA.transformDesign ((scheduleFromPair k).map (Sigma.mk 1)) hH hI =
      twoVisitDesign (scheduleFromPair k) := by
  funext m
  rw [LEANFULLA.transformDesign]
  by_cases hm : m = 1
  · subst m
    rw [stratum_of_one_map, LEANJ4A.twoVisitDesign_at_one]
    have hid : LEANFULLA.transformSchedule (m := 1) hH hI = id := by
      funext s
      apply Subtype.ext
      funext i
      exact uniformEvent_cdf (Ioo_subset_Icc_self (s.property.2 i))
    rw [hid, Measure.map_id]
  · rw [stratum_of_one_map_other _ hm, Measure.map_zero, LEANJ4A.twoVisitDesign_at_other _ hm]

theorem uniform_mixed_design_A :
    LEANFULLA.SmoothMixedDesign uniformScheduleDraw.toMeasure (cdf uniformEvent)
      uniformFirst uniformLast uniformVisitDensity := by
  obtain ⟨hH, hI⟩ := LEANFULLA.cdf_clock zero_lt_one uniformEvent_smooth
  apply smoothMixed_of_transform (monotone_cdf uniformEvent).measurable (hH := hH) (hI := hI)
  change LEANFULLB.MixedSmooth
    (LEANFULLA.transformDesign ((scheduleFromPair uniformVisitDensity).map (Sigma.mk 1)) hH hI) _ _ _
  rw [two_visit_uniform_clock]
  exact uniform_mixed_design_B

theorem uniform_mixed_floor : LEANFULLB.VisitsBoundedBelow (LEANMIX.visitMeasure uniformDesignB) := by
  rw [two_visit_measure, scheduleFromPair_map, uniformVisits_marginals.1, uniformVisits_marginals.2,
    tailDensity_add (by fun_prop) (fun _ hx => by linarith [hx.2]) (fun _ hx => by linarith [hx.1])]
  exact ⟨uniformFirst + uniformLast, ⟨2, by norm_num, fun x _ => by
    change 2 ≤ 2 * (1 - x) + 2 * x
    linarith⟩, rfl⟩

theorem uniform_mixed_B_selection (t : ℝ) :
    ∃ choose, LEANFULLB.IsSelection (LEANFULLB.mixedSamples uniformDesignB)
      (fun _ => LEANFULLB.mixedOriginalMaximizers 0 1 uniformEventProbability) choose t :=
  LEANFULLB.exists_mixed_original_selection zero_lt_one _ uniformEvent_density_B _
    uniform_mixed_design_B.1 t

open private compactLikelihood_eq_reduced from GW.LEANFULLA.JointLimit
open private compact_representative_cdf from GW.LEANFULLB.FixedTruthCompact
open private isCDF_comp_clock from GW.LEANFULLB.MixedFibre
open private liftSample unitClock from GW.LEANEXIST.Existence

private theorem cdf_formats (F : ℝ → ℝ) : LEANFULLA.IsCDF F ↔ LEANFULLB.IsCDF F := by
  constructor
  · rintro ⟨hm, hr, hbot, htop⟩
    let G : StieltjesFunction := ⟨F, hm, hr⟩
    have hprob : IsProbabilityMeasure G.measure :=
      ⟨by rw [G.measure_univ hbot htop, sub_zero, ENNReal.ofReal_one]⟩
    exact ⟨G.measure, hprob, congrArg (fun H : StieltjesFunction => (H : ℝ → ℝ))
      (cdf_measure_stieltjesFunction G hbot htop).symm⟩
  · rintro ⟨ν, _, rfl⟩
    exact ⟨monotone_cdf ν, (cdf ν).right_continuous, tendsto_cdf_atBot ν, tendsto_cdf_atTop ν⟩

theorem uniform_compact_A_selection :
    ∃ choose : (n : ℕ) → (Fin n → LEANFULLA.CompactObservation) → ℝ → ℝ,
      (∀ n, Measurable (fun p : (Fin n → LEANFULLA.CompactObservation) × ℝ => choose n p.1 p.2)) ∧
      ∀ n, ∀ᵐ w ∂LEANFULLA.compactSampleLaw uniformEvent uniformVisits n,
        choose n w ∈ LEANFULLA.maximizingFits LEANFULLA.compactLikelihood w := by
  let choose := LEANEXIST.originalRepresentative (a := 0) (b := 1) zero_lt_one
  refine ⟨choose, LEANEXIST.measurable_originalRepresentative _, ?_⟩
  intro n
  have hl (w : Fin n → LEANFULLA.CompactObservation) (F : ℝ → ℝ) :
      LEANFULLA.compactLikelihood w F = LEANINT10.originalLikelihood w F := by
    rw [compactLikelihood_eq_reduced]
    rfl
  change ∀ᵐ w ∂LEANINT10.originalSampleLaw uniformEvent uniformVisits n, _
  filter_upwards [LEANEXIST.originalRepresentative_ae_mem_originalFits zero_lt_one
    uniformEvent uniformVisitDensity n] with w hw
  have hCDF (s : LEANINT10.OriginalSample n) : LEANFULLB.IsCDF (choose n s) :=
    isCDF_comp_clock (compact_representative_cdf (liftSample (unitClock zero_lt_one) s)) _
  refine ⟨(cdf_formats _).mpr (hCDF w), fun G hg => ?_⟩
  rw [hl, hl]
  obtain ⟨ν, _, rfl⟩ := (cdf_formats G).mp hg
  exact hw.2 _ ⟨monotone_cdf ν, fun x _ => ⟨cdf_nonneg ν x, cdf_le_one ν x⟩⟩

theorem uniform_mixed_A_selection :
    ∃ choose : (n : ℕ) → LEANFULLA.Sample 0 1 n → ℝ → ℝ,
      (∀ n, Measurable (fun p : LEANFULLA.Sample 0 1 n × ℝ => choose n p.1 p.2)) ∧
      ∀ n, ∀ᵐ w ∂LEANFULLA.sampleLaw uniformScheduleDraw.toMeasure uniformEvent n,
        choose n w ∈ LEANFULLA.maximizingFits LEANFULLA.likelihood w := by
  obtain ⟨choose, hm, hfit⟩ := uniform_compact_A_selection
  let compact n := @LEANFULLA.compactRowOfSchedules 0 1 n
  refine ⟨fun n w => choose n (compact n w), fun n => (hm n).comp
    ((LEANFULLA.measurable_compactRowOfSchedules.comp measurable_fst).prodMk measurable_snd), ?_⟩
  intro n
  have hlaw : (LEANFULLA.sampleLaw uniformScheduleDraw.toMeasure uniformEvent n).map (compact n) =
      LEANFULLA.compactSampleLaw uniformEvent uniformVisits n := by
    change (LEANFULLA.sampleLaw (uniformScheduleProbability.toMeasure.map (Sigma.mk 1))
      uniformEventProbability.toMeasure n).map (compact n) = _
    rw [LEANFULLA.compactSampleLaw_of_twoVisit, show
      (uniformScheduleProbability.toMeasure.map (fun s => (s.val 0, s.val 1))) =
        uniformVisits from scheduleFromPair_map _]
    rfl
  have ha := hfit n
  rw [← hlaw] at ha
  have hb := ae_of_ae_map LEANFULLA.measurable_compactRowOfSchedules.aemeasurable ha
  filter_upwards [LEANFULLA.ae_twoVisit_sample uniformScheduleProbability uniformEventProbability n, hb]
    with w hs hw
  exact LEANFULLA.compact_maximizingFits_of_row hs ▸ hw

#print axioms uniform_mixed_design_A
#print axioms uniform_mixed_design_B
#print axioms uniform_mixed_floor
#print axioms uniform_mixed_A_selection
#print axioms uniform_compact_A_selection
#print axioms uniform_mixed_B_selection

end
end GW.LEANFULLD
