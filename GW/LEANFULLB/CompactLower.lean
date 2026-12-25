import GW.LEANFULLB.CompactUpper
import GW.LEANFULLB.CompactIntensities
import GW.LEANFULLB.MixedLower

/-! Specialize the lower bound to two visits and transport it to event time. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANG1 (Sample compactScheduleLaw originalDesign reduce measurable_reduce sampleLaw fits)
open LEANINT10 (originalRow originalFits_transport)
open LEANMIX (Cell Schedule)
open LEANJ4A (twoVisitDesign)
open private original_sample_bad_le originalMaximizers_mem_originalFits originalRow_interior
  from GW.LEANFULLB.CompactUpper
open private isCDF_comp_clock supError_clock_eq from GW.LEANFULLB.MixedFibre

/-- The compact-original lower bound applies to every maximizing
interpolation of the ordinary likelihood. -/
theorem compact_supnorm_lower {a b l u : ℝ} (ν : ProbabilityMeasure ℝ)
    (ι : ProbabilityMeasure (ℝ × ℝ)) {f : ℝ → ℝ} {k : ℝ × ℝ → ℝ}
    (hf : EventDensity a b ν f) (hk : PairDensity a b ι k)
    (hal : a < l) (hlu : l < u) (hub : u < b) (hdiag : ∀ t ∈ Icc l u, 0 < k (t,t)) :
    ∃ c > 0, ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      originalSamples ν ι n {row | ∃ F ∈ originalMaximizers row,
        supError (Icc l u) F (cdf (ν : Measure ℝ)) < c*cubeRate n} ≤ ENNReal.ofReal δ := by
  let x := (l+u)/2
  have hx : x ∈ Ioo l u := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hx' : x ∈ Ioo a b := ⟨hal.trans hx.1, hx.2.trans hub⟩
  have hab := hal.trans (hlu.trans hub)
  obtain ⟨f', hf', hfeq⟩ := LEANWHIT.contDiff_extension_Icc hab hf.smooth
  obtain ⟨k', hk', hkeq⟩ := LEANWHIT.contDiff_extension_triangle hab hk.smooth
  obtain ⟨m, hm, hmin⟩ := hf.positive
  have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < f' t := by
    rw [hfeq ht]
    exact hm.trans_le (hmin t ht)
  have hν : (ν : Measure ℝ) = densityOn (Icc a b) f' := by
    rw [hf.law]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc (μ := volume)] with t ht
    exact congrArg ENNReal.ofReal (hfeq ht).symm
  have hι : (ι : Measure (ℝ × ℝ)) = originalDesign a b k' := hk.law.trans
    (LEANH1.design_eq_of_eqOn_triangle (fun p hp =>
      hkeq ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩)).symm
  letI : IsProbabilityMeasure (originalDesign a b k') := hι ▸ inferInstance
  have hnonneg (p : ℝ × ℝ) (ht : p.1 ∈ Icc a b) (hu : p.2 ∈ Icc a b)
      (htu : p.1 ≤ p.2) : 0 ≤ k' p := by
    rw [hkeq ⟨ht, hu, htu⟩]
    exact hk.nonneg p ⟨ht, hu, htu⟩
  let F₀ : ℝ → ℝ := cdf (ν : Measure ℝ)
  let y := F₀ x
  let μ := compactScheduleLaw a b k' F₀
  letI : IsProbabilityMeasure μ := LEANINT4.compact_schedule_probability hx'
    hf'.continuous.continuousOn hpos ν hν k'
  obtain ⟨e, g, _, hQ, he, ha, hb, hg, hg₀, hgf⟩ :=
    LEANINT10.smooth_compact_clock hab hf' hpos ν hν
  obtain ⟨J, G, _, _, hG, hJG, _, hJ₀, _, _, hμ, hJdiag, horig, hinv⟩ :=
    LEANINT10.transport_inspection_density hx' hf'.continuous.continuousOn hpos ν hν
      hk' hnonneg e hQ he ha hb hg hg₀ hgf
  have hJsmooth : ContDiffOn ℝ 2 J (closedTriangle 0 1) := hG.contDiffOn.congr hJG
  have hms := compact_mixed_smooth μ hJsmooth (fun p _ => hJ₀ p) hμ
  have hxe : e x = y := he (Ioo_subset_Icc_self hx')
  have hy : y ∈ Ioo (e l) (e u) := hxe ▸ ⟨e.strictMono hx.1, e.strictMono hx.2⟩
  have hJpos : 0 < J (y,y) := by
    rw [hJdiag, hkeq ⟨Ioo_subset_Icc_self hx', Ioo_subset_Icc_self hx', le_rfl⟩]
    exact div_pos (hdiag x (Ioo_subset_Icc_self hx)) (pow_pos (hpos x (Ioo_subset_Icc_self hx')) 2)
  obtain ⟨c, hc, hlow⟩ := mixed_quantile_supnorm_lower hms (ha ▸ e.strictMono hal) hy
    (hb ▸ e.strictMono hub) hJpos
  refine ⟨c, hc, fun δ hδ => ?_⟩
  filter_upwards [hlow δ hδ] with n hn
  let reduc (s : Sample n) := fun i => reduce (s i)
  have hred : Measurable reduc := measurable_pi_lambda _ fun i => measurable_reduce.comp (measurable_pi_apply i)
  let P := mixedSamples (twoVisitDesign μ) n
  let S : Set (Rows Cell n) :=
    {row | ∃ F ∈ maximizingCDFs row, supError (Icc (e l) (e u)) F id < c*cubeRate n}
  let bad := reduc ⁻¹' (toMeasurable P S)
  have hbad : MeasurableSet bad := hred (measurableSet_toMeasurable P S)
  have hmass : sampleLaw μ id n bad ≤ ENNReal.ofReal δ := by
    change sampleLaw μ id n (reduc ⁻¹' toMeasurable P S) ≤ _
    rw [← Measure.map_apply hred (measurableSet_toMeasurable P S), compact_reduced_sample_law,
      measure_toMeasurable]
    exact hn
  refine (original_sample_bad_le e (ν : Measure ℝ) μ ι (horig.trans hι.symm) hinv hbad ?_).trans hmass
  rintro s ⟨F, hF, hclose⟩
  apply subset_toMeasurable P S
  have hfit : F ∘ e.symm ∈ fits s := (originalFits_transport e ha hb s F).mp
    (originalMaximizers_mem_originalFits hab (originalRow_interior e ha hb s) hF)
  refine ⟨F ∘ e.symm, (maximizingCDFs_reduce_iff_fits s (isCDF_comp_clock hF.1 e.symm)).mpr hfit, ?_⟩
  have hK : Icc l u ⊆ Icc a b := fun _ ht => ⟨hal.le.trans ht.1, ht.2.trans hub.le⟩
  rwa [← e.image_Icc l u, supError_clock_eq ν e he hK]

#print axioms compact_supnorm_lower

/-- Both bounds of Theorem 5 in the compact two-visit experiment. -/
theorem compact_supnorm : SupnormCompact := by
  intro a b l u ν ι f k hf hk hal hlu hub hdiag
  exact ⟨compact_supnorm_lower ν ι hf hk hal hlu hub hdiag,
    compact_supnorm_upper ν ι hf hk hal hlu hub hdiag⟩

#print axioms compact_supnorm

end GW.LEANFULLB
