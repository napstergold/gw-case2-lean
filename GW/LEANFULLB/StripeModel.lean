import GW.LEANFULLB.StripeMarginal

/-! The explicit model in Proposition 7, up to the fitted-rate estimate. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Topology

namespace GW.LEANFULLB

open LEANG1 (orderedTriangle originalDesign)
open LEANCEX (explicitStripe explicitStripe_probability localBump stripeWeight)
open LEANCEX2 (mixture mixture_probability triangleMeasure mixtureFirstDensity
  stripeDensity stripe_support stripe_normalizer_pos)

open private orderedTriangle_eq_stripe from GW.LEANFULLB.StripeGeometry

noncomputable def stripeEventLaw : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Icc 0 1), ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num⟩⟩

noncomputable def stripeInspectionLaw : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨mixture, mixture_probability⟩

private theorem stripeEvent_cdf {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cdf (stripeEventLaw : Measure ℝ) t = t := by
  rw [cdf_eq_real]
  change (volume.restrict (Icc (0 : ℝ) 1)).real (Iic t) = t
  rw [measureReal_restrict_apply measurableSet_Iic,
    show Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t by
      ext x
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2⟩⟩,
    Real.volume_real_Icc_of_le ht.1, sub_zero]

private theorem stripeJointDensity_eq_const {p : ℝ × ℝ} (hp : p.2 ≤ 3 / 4) :
    stripeJointDensity p = 2 / 3 := by
  have hz : stripeDensity p = 0 := by
    by_contra h
    exact (not_lt_of_ge hp) (stripe_support h).2.2.2
  simp [stripeJointDensity, hz]

theorem stripe_local_conditions :
    LocalConditions (cdf (stripeEventLaw : Measure ℝ)) stripeInspectionLaw stripeJointDensity
      (1 / 2) := by
  have hnear : (cdf (stripeEventLaw : Measure ℝ) : ℝ → ℝ) =ᶠ[𝓝 (1 / 2 : ℝ)] id := by
    filter_upwards [Ioo_mem_nhds (by norm_num : 0 < (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    exact stripeEvent_cdf (Ioo_subset_Icc_self ht)
  refine ⟨contDiff_id.contDiffAt.congr_of_eventuallyEq hnear, ?_, ?_, ?_, ?_, ?_⟩
  · rw [((hasDerivAt_id (1 / 2 : ℝ)).congr_of_eventuallyEq hnear).deriv]
    exact zero_lt_one
  · refine ⟨1 / 8, by norm_num, ?_, ?_, ?_⟩
    · apply continuousOn_const.congr
      intro p hp
      apply stripeJointDensity_eq_const
      have hp₂ : p.2 ∈ Metric.ball (1 / 2 : ℝ) (1 / 8) := by
        rw [← ball_prod_same] at hp
        exact hp.2.2
      rw [Real.ball_eq_Ioo] at hp₂
      linarith [hp₂.2]
    · apply continuousOn_const.congr
      intro u hu
      apply stripeJointDensity_eq_const
      have h := hu.1
      rw [Real.ball_eq_Ioo] at h
      linarith [h.2]
    · intro u hu
      have h := hu.1
      rw [Real.ball_eq_Ioo] at h
      have hu' : u < 3 / 4 := by linarith [h.2]
      rw [stripeJointDensity_eq_const hu'.le]
      apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu')] with v hv
      exact (stripeJointDensity_eq_const (show v ≤ 3 / 4 from hv.le)).symm
  · rw [stripeJointDensity_eq_const (by norm_num)]
    norm_num
  · rw [stripeEvent_cdf (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)]
    norm_num
  · change (mixture (Iic (1 / 2 : ℝ) ×ˢ Iic (1 / 2 : ℝ))).toReal ∈ Ioo 0 1
    rw [LEANCEX2.mixture_cdf_at_target, ENNReal.toReal_ofReal (by norm_num)]
    norm_num

private theorem stripeFirstDensity_restrict :
    mixture.map Prod.fst = densityOn (Ioo 0 1) mixtureFirstDensity := by
  have hzero : ∀ t ∉ Ioo (0 : ℝ) 1, mixtureFirstDensity t = 0 := by
    intro t ht
    have hlocal : localBump t = 0 := by
      by_contra h
      change t ∈ support (⇑localBump) at h
      rw [localBump.support_eq, Real.ball_eq_Ioo] at h
      change t ∈ Ioo ((1 / 2 : ℝ) - 1 / 8) (1 / 2 + 1 / 8) at h
      exact ht ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [mixtureFirstDensity, indicator_of_not_mem ht]
    simp [stripeWeight, hlocal]
  rw [LEANCEX2.mixture_first_density, densityOn, ← withDensity_indicator measurableSet_Ioo]
  congr 1
  funext t
  by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> simp [ht, hzero]

private theorem stripe_mixture_gap :
    ∃ (σ : ProbabilityMeasure (ℝ × ℝ)) (d : ℝ), 0 < d ∧
      (σ : Measure (ℝ × ℝ)) {p | p.2 - p.1 < d} = 0 ∧
      mixture = (1 / 3 : ℝ≥0∞) • originalDesign 0 1 (fun _ => 2) + (2 / 3 : ℝ≥0∞) •
        (σ : Measure (ℝ × ℝ)) := by
  refine ⟨⟨explicitStripe, explicitStripe_probability⟩, 1 / 3, by norm_num, ?_, ?_⟩
  · have hs : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 < 1 / 3} :=
      measurableSet_lt (measurable_snd.sub measurable_fst) measurable_const
    change ((volume.prod volume).withDensity (fun p => ENNReal.ofReal (stripeDensity p))) _ = 0
    rw [withDensity_apply _ hs, ← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume.prod volume) hs] with p hp
    have hz : stripeDensity p = 0 := by
      by_contra hn
      exact (not_lt_of_ge hp.le) (stripe_support hn).2.1
    rw [hz, ENNReal.ofReal_zero]
  · have hbase : originalDesign 0 1 (fun _ => 2) = ENNReal.ofReal 2 • triangleMeasure := by
      rw [originalDesign, orderedTriangle_eq_stripe, Measure.volume_eq_prod]
      exact withDensity_const _
    rw [hbase, smul_smul]
    unfold mixture
    change ENNReal.ofReal (2 / 3 : ℝ) • triangleMeasure +
        ENNReal.ofReal (2 / 3 : ℝ) • explicitStripe =
      ((1 / 3 : ℝ≥0∞) * ENNReal.ofReal 2) • triangleMeasure +
        (2 / 3 : ℝ≥0∞) • explicitStripe
    norm_num [ENNReal.ofReal_div_of_pos, div_eq_mul_inv, mul_comm]

/-- Every design assertion of Proposition 7 holds for these fixed
laws. The only input still needed is convergence of the fitted value. -/
theorem stripes_of_explicit_rate (hrate : stripeRate stripeEventLaw stripeInspectionLaw) :
    stripesStatement := by
  obtain ⟨hnonneg, hsmooth, hdiag⟩ := stripeJointDensity_regular
  refine ⟨stripeEventLaw, stripeInspectionLaw, stripeJointDensity, mixtureFirstDensity,
    rfl, stripeJointDensity_law, hnonneg, hsmooth, hdiag, ?_, stripeFirstDensity_restrict,
    ?_, stripe_first_cdf_derivative, stripeJointDensity_boundary, stripe_mixture_gap,
    stripe_local_conditions, hrate⟩
  · simpa [stripeInspectionLaw, ENNReal.ofReal_div_of_pos] using LEANCEX2.mixture_visit_lower
  · refine ⟨_, div_pos (by norm_num : (0 : ℝ) < 2 / 3) stripe_normalizer_pos, ?_⟩
    simpa only [mul_comm] using LEANCEX2.mixture_first_density_asymptotic

#print axioms stripe_local_conditions
#print axioms stripes_of_explicit_rate

end GW.LEANFULLB
