import GW.LEANFULLD.Statement
import GW.LEANFULLC.CombFittingIntegrals

/-! The probability-clock representation and (R2) for Track C's comb. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLD

open LEANG1 LEANFULLC LEANMIX LEANUNIF LEANINT10
open LEANQR (symmetricRow)
open private visitPair_range measurableSet_triangle from GW.LEANG1.Design
open private rowKernel ordered from GW.LEANUNIF.Energy
open private comb_weight_eq_marginals from GW.LEANFULLC.CombFittingIntegrals

private abbrev I := Icc (0 : ℝ) 1

noncomputable section

abbrev combRows (D : CombDesign) (p : ℝ × ℝ) : ℝ :=
  symmetricRow D.density p.1 p.2

theorem comb_rows_measurable {D : CombDesign} (hD : D.allowed) : Measurable (combRows D) :=
  (comb_density_measurable hD).comp
    ((measurable_fst.min measurable_snd).prodMk (measurable_fst.max measurable_snd))

theorem comb_rows_symmetric (D : CombDesign) (x u : ℝ) : combRows D (x,u) = combRows D (u,x) := by
  simp only [combRows, symmetricRow, min_comm, max_comm]

theorem comb_rows_law (D : CombDesign) : originalDesign 0 1 (combRows D) = D.visitLaw := by
  unfold CombDesign.visitLaw originalDesign
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_triangle 0 1)] with p hp
  have h := hp.2.2.le
  simp only [Function.comp_apply, combRows, symmetricRow, min_eq_left h, max_eq_right h]

/-- The ordered-pair law lifted through the existing visit-pair embedding. -/
noncomputable abbrev combSchedule (D : CombDesign) : Measure (Schedule 1) :=
  compactScheduleLaw 0 1 D.density id

theorem comb_schedule_pair (D : CombDesign) : (combSchedule D).map visitPair = D.visitLaw := by
  rw [combSchedule, compactScheduleLaw, visitPair_embedding.map_comap, visitPair_range]
  simp only [Prod.map_id, Measure.map_id, CombDesign.visitLaw, originalDesign,
    restrict_withDensity (measurableSet_triangle 0 1),
    Measure.restrict_restrict (measurableSet_triangle 0 1), inter_self]

theorem comb_schedule_probability {D : CombDesign} (hD : D.allowed) :
    IsProbabilityMeasure (combSchedule D) := by
  haveI := comb_probability_design hD
  constructor
  have heq := Measure.map_apply (μ := combSchedule D) visitPair_embedding.measurable
    (s := univ) MeasurableSet.univ
  rw [preimage_univ, comb_schedule_pair] at heq
  exact heq.symm.trans measure_univ

theorem uniform_cdf_on_interior (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = volume.restrict I) {y : ℝ} (hy : y ∈ Ioo 0 1) : cdf ν y = y := by
  rw [cdf_eq_real, hν, measureReal_restrict_apply measurableSet_Iic,
    show Iic y ∩ I = Icc 0 y by
      ext x
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hy.2.le⟩⟩]
  simp [measureReal_def, Real.volume_Icc, hy.1.le]

theorem comb_original_sample_transport {D : CombDesign} (hD : D.allowed)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν = volume.restrict I) (n : ℕ) :
    (sampleLaw (combSchedule D) id n).map (originalRow (OrderIso.refl ℝ)) =
      originalSampleLaw ν D.visitLaw n := by
  haveI := comb_schedule_probability hD
  apply originalSampleLaw_transport ν (combSchedule D) D.visitLaw (OrderIso.refl ℝ) _ _ n
  · simpa only [OrderIso.symm_refl, OrderIso.refl_apply, Prod.map_id', Function.id_comp] using
      comb_schedule_pair D
  · exact fun _ hy => uniform_cdf_on_interior ν hν hy

theorem comb_rows_floor {D : CombDesign} (hD : D.allowed) :
    ∃ c > (0 : ℝ), ∀ᵐ u ∂(volume : Measure ℝ).restrict I, c ≤ pooledRowMass (combRows D) u := by
  obtain ⟨c,hc,hfloor⟩ := comb_pooled_floor hD
  obtain ⟨K,_,hK⟩ := comb_density_bounds hD
  have hrestrict : (volume : Measure ℝ).restrict (Ioo 0 1) =
      (volume : Measure ℝ).restrict I := Measure.restrict_congr_set Ioo_ae_eq_Icc
  refine ⟨2*c,by positivity,?_⟩
  rw [← hrestrict]
  filter_upwards [hfloor,ae_restrict_mem (μ := volume) (s := Ioo 0 1) measurableSet_Ioo] with u hfu hu
  rw [pooledRowMass_eq_two_visitWeight (comb_rows_symmetric D)
    (fun p _ => (hK (min p.1 p.2, max p.1 p.2)).1) (Ioo_subset_Icc_self hu)]
  have hweight : visitWeight (combRows D) u = visitWeight D.density u := by
    unfold visitWeight
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x _
    simp only [rowKernel, ordered, combRows, symmetricRow,
      min_eq_left (min_le_max : min u x ≤ max u x),
      max_eq_right (min_le_max : min u x ≤ max u x)]
  rw [hweight, comb_weight_eq_marginals hD hu]
  exact mul_le_mul_of_nonneg_left hfu (by norm_num)

theorem comb_rows_r2 {D : CombDesign} (hD : D.allowed) :
    ∃ H > (0 : ℝ), ∀ x, RowIntegralBound (combRows D) x H := by
  obtain ⟨K,hK,hcap⟩ := comb_density_bounds hD
  obtain ⟨c,hc,hfloor⟩ := comb_rows_floor hD
  let J := combRows D
  let H := K^2/c
  refine ⟨H,by positivity,fun x => ?_⟩
  let s := I ∩ {u | 0 < pooledRowMass J u}
  let q (u : ℝ) := J (x,u)^2 / pooledRowMass J u
  have hm : Measurable (pooledRowMass J) := by
    unfold pooledRowMass
    exact measurable_const.mul
      (comb_rows_measurable hD).stronglyMeasurable.integral_prod_left'.measurable
  have hq : Measurable q :=
    (((comb_rows_measurable hD).comp (measurable_const.prodMk measurable_id)).pow_const 2).div hm
  have hgood : ∀ᵐ u ∂(volume : Measure ℝ).restrict s,
      0 ≤ q u ∧ q u ≤ H := by
    apply ae_mono (Measure.restrict_mono (show s ⊆ I from inter_subset_left) le_rfl)
    filter_upwards [hfloor] with u hu
    have hpos : 0 < pooledRowMass J u := hc.trans_le hu
    have hsq : J (x,u)^2 ≤ K^2 := pow_le_pow_left₀ (hcap _).1 (hcap _).2 2
    exact ⟨div_nonneg (sq_nonneg _) hpos.le,
      (div_le_div_of_nonneg_right hsq hpos.le).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) hc hu)⟩
  have hvol : volume s ≤ 1 :=
    (measure_mono inter_subset_left : volume s ≤ volume I).trans_eq (by simp [Real.volume_Icc])
  have hconst : IntegrableOn (fun _ : ℝ => H) s :=
    integrableOn_const.2 (Or.inr (hvol.trans_lt ENNReal.one_lt_top))
  have hint : IntegrableOn q s := hconst.mono' hq.aestronglyMeasurable
    (hgood.mono fun u hu => (Real.norm_of_nonneg hu.1).trans_le hu.2)
  refine ⟨hint, (integral_mono_ae hint hconst (hgood.mono fun _ hu => hu.2)).trans ?_⟩
  rw [setIntegral_const, smul_eq_mul, mul_comm]
  apply mul_le_of_le_one_right (by dsimp [H]; positivity)
  rw [measureReal_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top hvol

#print axioms comb_rows_measurable
#print axioms comb_rows_symmetric
#print axioms comb_rows_law
#print axioms comb_schedule_pair
#print axioms comb_schedule_probability
#print axioms uniform_cdf_on_interior
#print axioms comb_original_sample_transport
#print axioms comb_rows_floor
#print axioms comb_rows_r2

end

end GW.LEANFULLD
