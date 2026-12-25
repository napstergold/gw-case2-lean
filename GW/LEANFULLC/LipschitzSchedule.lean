import GW.LEANFULLC.LipschitzVisits

/-! The physical Lipschitz assumptions give the visit-density inputs to
S6.3 for the actual quantile schedule law. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace GW.LEANFULLC

open LEANG1

private abbrev unitInterval := Icc (0 : ℝ) 1
private abbrev square := unitInterval ×ˢ unitInterval

/-- Covers the visit regularity, (R1), (R2) and the scale in the first
case of Theorem 9. The score and switch arguments are separate. -/
theorem lipschitz_schedule_bounds {a b target : ℝ} (ht : target ∈ Ioo a b)
    {f : ℝ → ℝ} {k : ℝ × ℝ → ℝ} {Cf Ck c : ℝ≥0}
    (hf : LipschitzOnWith Cf f (Icc a b)) (hk : LipschitzOnWith Ck k (closedOrdered a b))
    (hc : 0 < c) (hfloor : ∀ x ∈ Icc a b, (c : ℝ) ≤ f x)
    (hnonneg : ∀ p ∈ closedOrdered a b, 0 ≤ k p) (hdiag : 0 < k (target,target))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure (originalDesign a b k)]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f)) :
    let μ := compactScheduleLaw a b k (cdf ν)
    let y := cdf ν target
    IsProbabilityMeasure μ ∧ y ∈ Ioo 0 1 ∧
    ∃ (J : ℝ × ℝ → ℝ) (C : ℝ≥0) (K : ℝ), Measurable J ∧
      LipschitzOnWith C J square ∧ 0 < K ∧
      (∀ p ∈ square, 0 ≤ J p ∧ J p ≤ K) ∧
      (∀ x u, J (x,u) = J (u,x)) ∧
      μ.map visitPair = originalDesign 0 1 J ∧
      J (y,y) = k (target,target) / f target ^ 2 ∧ 0 < J (y,y) ∧
      (∀ t, 0 < t → t < 1 → (∫ x in Icc 0 (1-t), ∫ v in unitInterval,
        |J (x+t,v) - J (x,v)|) ≤ (C : ℝ) * t) ∧
      ∀ x ∈ unitInterval, RowIntegralBound J x (2 * K) := by
  intro μ y
  have hpos (x : ℝ) (hx : x ∈ Icc a b) : 0 < f x :=
    (NNReal.coe_pos.mpr hc).trans_le (hfloor x hx)
  obtain ⟨e, _, _, he, ha, hb, _, _, _, _, _, _, hQ⟩ :=
    continuous_compact_clock (ht.1.trans ht.2) hf.continuousOn hc hfloor ν hν
  obtain ⟨hpair, _, hprob, hy, hyDiag, _⟩ :=
    clock_schedule_transport ht hf.continuousOn hpos ν hν k e he ha hb
  have ha' : e.symm 0 = a := e.symm_apply_eq.mpr ha.symm
  have hb' : e.symm 1 = b := e.symm_apply_eq.mpr hb.symm
  have hQmap : MapsTo e.symm unitInterval (Icc a b) := by
    intro x hx
    exact ⟨ha' ▸ e.symm.monotone hx.1, hb' ▸ e.symm.monotone hx.2⟩
  obtain ⟨J, C, K, hJ, hLip, hK, hJK, hsym, horder, hlaw, hR1, hR2⟩ :=
    lipschitz_visits_quantile_bounds hQ e.symm.monotone hQmap hf hk hc hfloor hnonneg
  have hd := (horder (y,y) ⟨Ioo_subset_Icc_self hy, Ioo_subset_Icc_self hy⟩ le_rfl).trans hyDiag
  refine ⟨hprob, hy, J, C, K, hJ, hLip, hK, hJK, hsym, hpair.trans hlaw.symm, hd, ?_, hR1, hR2⟩
  rw [hd]
  exact div_pos hdiag (pow_pos (hpos _ (Ioo_subset_Icc_self ht)) 2)

#print axioms lipschitz_schedule_bounds

end GW.LEANFULLC
