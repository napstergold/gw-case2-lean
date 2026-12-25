import GW.LEANFULLC.FlooredRows

/-! Changing the ordered pair density on a null set preserves the
two marginal densities almost everywhere. -/

open MeasureTheory Set

namespace GW.LEANFULLC

theorem visit_marginals_congr_ae {a b : ℝ} {k k' : ℝ × ℝ → ℝ}
    (h : k =ᵐ[volume.restrict (LEANG1.orderedTriangle a b)] k') :
    (firstVisitDensity b k =ᵐ[volume.restrict (Ioo a b)] firstVisitDensity b k') ∧
    (secondVisitDensity a k =ᵐ[volume.restrict (Ioo a b)] secondVisitDensity a k') := by
  let P (p : ℝ × ℝ) := p ∈ LEANG1.orderedTriangle a b → k p = k' p
  have hs : MeasurableSet (LEANG1.orderedTriangle a b) :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hP : ∀ᵐ p ∂(volume : Measure ℝ).prod volume, P p := by
    rw [← Measure.volume_eq_prod]
    exact (ae_restrict_iff' hs).mp h
  have hswap : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding
  have hPm : ∀ᵐ p ∂Measure.map Prod.swap ((volume : Measure ℝ).prod volume), P p := by
    rw [Measure.prod_swap]
    exact hP
  have hPs : ∀ᵐ p ∂(volume : Measure ℝ).prod volume, P p.swap := hswap.ae_map_iff.mp hPm
  have hP₁ := (Measure.ae_ae_of_ae_prod hP).filter_mono
    (ae_mono (Measure.restrict_le_self : volume.restrict (Ioo a b) ≤ volume))
  have hP₂ := (Measure.ae_ae_of_ae_prod hPs).filter_mono
    (ae_mono (Measure.restrict_le_self : volume.restrict (Ioo a b) ≤ volume))
  constructor
  · filter_upwards [hP₁, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    unfold firstVisitDensity
    apply integral_congr_ae
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hx] with u hu huI
    exact hu ⟨hxI, ⟨hxI.1.trans huI.1, huI.2⟩, huI.1⟩
  · filter_upwards [hP₂, ae_restrict_mem measurableSet_Ioo] with u hu huI
    unfold secondVisitDensity
    apply integral_congr_ae
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hu] with x hx hxI
    exact hx ⟨⟨hxI.1, hxI.2.trans huI.2⟩, huI, hxI.2⟩

/-- The pooled floor transfers to any measurable version of the
physical pair density. -/
theorem pooled_floor_congr_ae {a b : ℝ} {k k' : ℝ × ℝ → ℝ}
    (h : k =ᵐ[volume.restrict (LEANG1.orderedTriangle a b)] k') :
    pooledFloor a b k ↔ pooledFloor a b k' := by
  obtain ⟨h₁, h₂⟩ := visit_marginals_congr_ae h
  have hp := h₁.add h₂
  constructor
  · rintro ⟨c, hc, hfloor⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [hp, hfloor] with x hx hxFloor
    exact hx ▸ hxFloor
  · rintro ⟨c, hc, hfloor⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [hp, hfloor] with x hx hxFloor
    exact hx.symm ▸ hxFloor

/-- Transport the original pooled floor using a bounded Borel
representative. Its outer sections need no continuity. -/
theorem quantile_floor_of_measurable_version {a b : ℝ} {Q : ℝ ≃o ℝ}
    (ha : Q 0 = a) (hb : Q 1 = b) {f w : ℝ → ℝ} {k k' : ℝ × ℝ → ℝ}
    (hw : Continuous w)
    (hQ' : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt Q (w x) x)
    (hwEq : ∀ x ∈ Icc (0 : ℝ) 1, w x = (f (Q x))⁻¹)
    {c B : ℝ} (hc : 0 < c) (hfloor : ∀ x, c ≤ w x)
    (hpool : pooledFloor a b k)
    (hversion : k =ᵐ[volume.restrict (LEANG1.orderedTriangle a b)] k')
    (hk' : Measurable k') (hB : ∀ p, |k' p| ≤ B) :
    ∃ d > (0 : ℝ), ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1),
      d ≤ pooledRowMass (reflectedQuantileDensity Q f k') u := by
  apply pooled_floor_quantile ha hb hw hQ' hwEq hc hfloor ((pooled_floor_congr_ae hversion).mp hpool)
  apply Filter.Eventually.of_forall
  intro u
  have hm : Measurable (fun t : ℝ => k' (sortVisits (t,Q u))) :=
    hk'.comp (lipschitzWith_sortVisits.continuous.measurable.comp
      (measurable_id.prodMk measurable_const))
  have hint : IntegrableOn (fun _ : ℝ => B) (Icc a b) :=
    integrableOn_const.2 (Or.inr (measure_Icc_lt_top (μ := volume)))
  exact hint.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by
    simpa only [Real.norm_eq_abs] using hB (sortVisits (t,Q u)))

#print axioms visit_marginals_congr_ae
#print axioms pooled_floor_congr_ae
#print axioms quantile_floor_of_measurable_version

end GW.LEANFULLC
