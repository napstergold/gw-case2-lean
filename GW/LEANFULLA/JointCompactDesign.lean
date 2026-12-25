import GW.LEANFULLA.HalvingBridge
import GW.LEANFULLB.CompactIntensities
import GW.LEANINT10.Density

/-! A smooth compact pair design is a mixed design supported on schedules of length two. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX (Schedule)
open LEANG1 (originalDesign compactScheduleLaw quantileDensity visitPair)
open LEANJ4A (twoVisitDesign twoVisitDesign_at_one twoVisitDesign_at_other)
open private sigmaMk_embedding from GW.LEANFULLA.Experiment

/-- Put the quantile visits back on the original time scale. -/
def originalTwoVisit {a b : ℝ} (e : ℝ ≃o ℝ) (ha : e a = 0) (hb : e b = 1)
    (s : Schedule 1) : OriginalSchedule a b 1 :=
  ⟨e.symm ∘ s.val, e.symm.strictMono.comp s.property.1, fun i => by
    change e.symm (s.val i) ∈ Ioo a b
    obtain ⟨hl,hr⟩ := s.property.2 i
    exact ⟨e.strictMono.lt_iff_lt.mp (by simpa only [ha,e.apply_symm_apply] using hl),
      e.strictMono.lt_iff_lt.mp (by simpa only [hb,e.apply_symm_apply] using hr)⟩⟩

theorem measurable_originalTwoVisit {a b : ℝ} (e : ℝ ≃o ℝ) (ha : e a = 0) (hb : e b = 1) :
    Measurable (originalTwoVisit e ha hb) :=
  (measurable_pi_lambda _ fun i => e.symm.continuous.measurable.comp (LEANMIX.measurable_visit i)).subtype_mk

private theorem stratum_of_one_map {a b : ℝ} (ρ : Measure (OriginalSchedule a b 1)) :
    stratum (ρ.map (Sigma.mk 1)) 1 = ρ :=
  (sigmaMk_embedding (X := OriginalSchedule a b) 1).comap_map ρ

private theorem stratum_of_one_map_other {a b : ℝ} (ρ : Measure (OriginalSchedule a b 1))
    {m : ℕ} (hm : m ≠ 1) : stratum (ρ.map (Sigma.mk 1)) m = 0 := by
  ext S hS
  let h₁ := sigmaMk_embedding (X := OriginalSchedule a b) 1
  let hm' := sigmaMk_embedding (X := OriginalSchedule a b) m
  rw [stratum, hm'.comap_apply _ _, Measure.map_apply h₁.measurable (hm'.measurableSet_image.mpr hS)]
  have he : Sigma.mk 1 ⁻¹' (Sigma.mk m '' S) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    rintro s ⟨v,hv,he⟩
    exact hm (congrArg Sigma.fst he)
  simp [he]

private theorem smoothMixed_of_transform {a b : ℝ} {η : Measure (ScheduleDraw a b)} {H : ℝ → ℝ}
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hm : Measurable H)
    {hH : StrictMonoOn H (Ioo a b)} {hI : MapsTo H (Ioo a b) (Ioo 0 1)}
    (h : LEANFULLB.MixedSmooth (transformDesign η hH hI) s₀ s₁ J) :
    SmoothMixedDesign η H s₀ s₁ J := by
  obtain ⟨hfirst, hlast, hpair, hv, htrunc⟩ := intensities_transform η hm hH hI
  rcases h with ⟨_, hs₀, hs₁, hn₀, hn₁, hJ, hnJ, h₀, h₁, hA, hdom⟩
  refine ⟨hs₀, hs₁, hJ, hn₀, hn₁, hnJ, hfirst.symm.trans h₀, hlast.symm.trans h₁,
    hpair.symm.trans hA, ?_⟩
  rcases hdom with ⟨C,N,hC⟩ | ⟨C,hC⟩
  · refine Or.inl ⟨C,N,?_⟩
    have heq : LEANMIX.truncVisitMeasure (transformDesign η hH hI) N =
        LEANFULLB.truncatedVisits (transformDesign η hH hI) N := by
      unfold LEANMIX.truncVisitMeasure LEANMIX.visitMeasure LEANFULLB.truncatedVisits
      congr 1
      funext m
      split <;> simp [*]
    rw [← hv, ← htrunc, heq]
    exact hC
  · exact Or.inr ⟨C, by simpa only [hv] using hC⟩

set_option maxHeartbeats 700000 in
/-- Build one quantile pair density, with the correct diagonal at every
interior time, and transport the corresponding two-visit schedule law. -/
theorem compact_joint_design {a b : ℝ} (hab : a < b) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hν : SmoothEventLaw a b ν f) {k : ℝ × ℝ → ℝ}
    [IsProbabilityMeasure (originalDesign a b k)]
    (hk : ContDiffOn ℝ 2 k (closedTriangle a b)) (hk₀ : ∀ p ∈ closedTriangle a b, 0 ≤ k p) :
    ∃ (ρ : ProbabilityMeasure (OriginalSchedule a b 1)) (s₀ s₁ : ℝ → ℝ) (J : ℝ × ℝ → ℝ),
      ρ.toMeasure.map (fun s => (s.val 0,s.val 1)) = originalDesign a b k ∧
      SmoothMixedDesign (ρ.toMeasure.map (Sigma.mk 1)) (cdf ν) s₀ s₁ J ∧
      ∀ t ∈ Ioo a b, J (cdf ν t,cdf ν t) = k (t,t) / f t ^ 2 := by
  obtain ⟨f', hf', hfeq⟩ := LEANWHIT.contDiff_extension_Icc hab hν.1
  obtain ⟨k', hk', hkeq⟩ := LEANWHIT.contDiff_extension_triangle hab hk
  have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < f' t := hfeq ht ▸ hν.2.1 t ht
  have hν' : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f') := by
    rw [hν.2.2]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc (μ := volume)] with t ht
    exact congrArg ENNReal.ofReal (hfeq ht).symm
  have hK : originalDesign a b k' = originalDesign a b k :=
    LEANH1.design_eq_of_eqOn_triangle (fun p hp =>
      hkeq ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2.1,hp.2.2.le⟩)
  letI : IsProbabilityMeasure (originalDesign a b k') := hK.symm ▸ inferInstance
  let H : ℝ → ℝ := cdf ν
  let μ := compactScheduleLaw a b k' H
  have hmid : (a+b)/2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  letI : IsProbabilityMeasure μ := LEANINT4.compact_schedule_probability hmid
    hf'.continuous.continuousOn hpos ν hν' k'
  obtain ⟨e,g,_,hQ,he,ha,hb,hg,hg₀,hgf⟩ := LEANINT10.smooth_compact_clock hab hf' hpos ν hν'
  let J := quantileDensity e.symm g k'
  have hbin := e.symm.image_Ioo 0 1
  have ha' : e.symm 0 = a := e.symm_apply_eq.mpr ha.symm
  have hb' : e.symm 1 = b := e.symm_apply_eq.mpr hb.symm
  rw [ha',hb'] at hbin
  have hbij : BijOn e.symm (Ioo (0 : ℝ) 1) (Ioo a b) :=
    ⟨fun x hx => hbin ▸ mem_image_of_mem e.symm hx, e.symm.injective.injOn, hbin.ge⟩
  have hm : Measurable H := (monotone_cdf ν).measurable
  have hleft (x : ℝ) (hx : x ∈ Ioo a b) : e.symm (H x) = x := by
    change e.symm (cdf ν x) = x
    rw [← he (Ioo_subset_Icc_self hx), e.symm_apply_apply]
  have hright (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : H (e.symm y) = y :=
    (he (Ioo_subset_Icc_self (hbij.mapsTo hy))).symm.trans (e.apply_symm_apply _)
  obtain ⟨_,_,_,hderiv⟩ := LEANG1.compact_event_cdf hab hf'.continuous.continuousOn
    (fun x hx => (hpos x hx).le) ν hν'
  have hdf (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt H (f' (e.symm y)) (e.symm y) ∧ 0 < f' (e.symm y) :=
    ⟨hderiv _ (hbij.mapsTo hy),hpos _ (Ioo_subset_Icc_self (hbij.mapsTo hy))⟩
  have hmapped (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : e.symm y ∈ Icc a b := by
    rw [← ha',← hb']
    exact ⟨e.symm.monotone hy.1, e.symm.monotone hy.2⟩
  have hJ : ContDiff ℝ 2 J :=
    (hk'.comp ((hQ.comp contDiff_fst).prodMk (hQ.comp contDiff_snd))).div
      ((hg.comp (hQ.comp contDiff_fst)).mul (hg.comp (hQ.comp contDiff_snd)))
      (fun p => mul_ne_zero (hg₀ (e.symm p.1)).ne' (hg₀ (e.symm p.2)).ne')
  have hJ₀ (p : ℝ × ℝ) (hp : p ∈ closedTriangle 0 1) : 0 ≤ J p := by
    have hp' : (e.symm p.1,e.symm p.2) ∈ closedTriangle a b :=
      ⟨hmapped _ hp.1, hmapped _ hp.2.1, e.symm.monotone hp.2.2⟩
    exact div_nonneg (hkeq hp' ▸ hk₀ _ hp') (mul_nonneg (hg₀ _).le (hg₀ _).le)
  have hμ : μ.map visitPair = originalDesign 0 1 J := by
    rw [LEANG1.compactScheduleLaw_pair hm hbij (e.symm.strictMono.strictMonoOn _) hright
      (fun _ _ => hQ.continuous.continuousAt) hdf]
    apply LEANH1.design_eq_of_eqOn_triangle
    intro p hp
    simp only [J, quantileDensity, hgf (hmapped _ (Ioo_subset_Icc_self hp.1)),
      hgf (hmapped _ (Ioo_subset_Icc_self hp.2.1))]
  let τ := originalTwoVisit e ha hb
  have hτ : Measurable τ := measurable_originalTwoVisit e ha hb
  let ρ : ProbabilityMeasure (OriginalSchedule a b 1) := ProbabilityMeasure.map
    (⟨μ,inferInstance⟩ : ProbabilityMeasure (Schedule 1)) hτ.aemeasurable
  let η := ρ.toMeasure.map (Sigma.mk 1)
  obtain ⟨hH,hI⟩ := cdf_clock hab hν
  have htrans : transformDesign η hH hI = twoVisitDesign μ := by
    funext m
    by_cases hm' : m = 1
    · subst m
      rw [twoVisitDesign_at_one]
      change (stratum η 1).map (transformSchedule hH hI) = μ
      rw [stratum_of_one_map]
      change (μ.map τ).map (transformSchedule hH hI) = μ
      rw [Measure.map_map (measurable_transformSchedule hm hH hI) hτ,
        show transformSchedule hH hI ∘ τ = id by
          funext s
          apply Subtype.ext
          funext i
          exact hright _ (s.property.2 i),
        Measure.map_id]
    · change (stratum η m).map (transformSchedule hH hI) = _
      rw [stratum_of_one_map_other _ hm', Measure.map_zero, twoVisitDesign_at_other _ hm']
  refine ⟨ρ, LEANANC.upperMass (LEANQR.symmetricRow J), LEANANC.lowerMass (LEANQR.symmetricRow J), J, ?_, ?_, ?_⟩
  · change (μ.map τ).map (fun s : OriginalSchedule a b 1 => (s.val 0,s.val 1)) = _
    have hp : Measurable (fun s : OriginalSchedule a b 1 => (s.val 0,s.val 1)) :=
      ((measurable_pi_apply 0).comp measurable_subtype_coe).prodMk
        ((measurable_pi_apply 1).comp measurable_subtype_coe)
    rw [Measure.map_map hp hτ]
    change μ.map (Prod.map e.symm e.symm ∘ visitPair) = _
    rw [LEANG1.compactScheduleLaw_original_pair hm hbij (e.symm.strictMono.strictMonoOn _) hright
      hQ.continuous hleft hdf, hK]
  · apply smoothMixed_of_transform hm (hH := hH) (hI := hI)
    rw [htrans]
    exact LEANFULLB.compact_mixed_smooth μ hJ.contDiffOn hJ₀ hμ
  · intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have hktt : k' (t,t) = k (t,t) := hkeq ⟨ht',ht',le_rfl⟩
    have hft : g t = f t := (hgf ht').trans (hfeq ht')
    change J (H t,H t) = _
    simp only [J, quantileDensity, hleft t ht, hktt,hft,pow_two]

#print axioms compact_joint_design

end GW.LEANFULLA
