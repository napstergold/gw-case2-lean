import GW.LEANFULLC.Clock

/-! The Jacobian and the two inspection laws need only a continuous positive
clock density. The regularity of the visits is used later in the estimates. -/

open Function MeasureTheory ProbabilityTheory Set

namespace GW.LEANFULLC

open LEANG1

/-- The independent inspection law has the existing quantile density under
any order-isomorphism extension of the event CDF. -/
theorem clock_schedule_transport {a b target : ℝ} (ht : target ∈ Ioo a b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < f x)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (fun x => ENNReal.ofReal (f x)))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)]
    (e : ℝ ≃o ℝ) (he : EqOn e (cdf ν) (Icc a b)) (ha : e a = 0) (hb : e b = 1) :
    let μ := compactScheduleLaw a b k (cdf ν)
    let y := cdf ν target
    μ.map visitPair = originalDesign 0 1 (quantileDensity e.symm f k) ∧
      μ.map (Prod.map e.symm e.symm ∘ visitPair) = originalDesign a b k ∧
      IsProbabilityMeasure μ ∧ y ∈ Ioo 0 1 ∧
      quantileDensity e.symm f k (y,y) = k (target,target) / f target ^ 2 ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, cdf ν (e.symm x) = x := by
  intro μ y
  have ha' : e.symm 0 = a := e.symm_apply_eq.mpr ha.symm
  have hb' : e.symm 1 = b := e.symm_apply_eq.mpr hb.symm
  have hbij : BijOn e.symm (Ioo (0 : ℝ) 1) (Ioo a b) :=
    ⟨fun x hx => by
      simpa only [ha', hb'] using
        (show e.symm x ∈ Ioo (e.symm 0) (e.symm 1) from
          ⟨e.symm.strictMono hx.1, e.symm.strictMono hx.2⟩),
      e.symm.injective.injOn, by
        change Ioo a b ⊆ e.symm '' Ioo 0 1
        rw [e.symm.image_Ioo, ha', hb']⟩
  have hright (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : cdf ν (e.symm x) = x :=
    (he (Ioo_subset_Icc_self (hbij.mapsTo hx))).symm.trans (e.apply_symm_apply x)
  have hleft (t : ℝ) (h : t ∈ Ioo a b) : e.symm (cdf ν t) = t := by
    rw [← he (Ioo_subset_Icc_self h), e.symm_apply_apply]
  obtain ⟨_, _, _, hderiv⟩ := compact_event_cdf (ht.1.trans ht.2) hf
    (fun x hx => (hpos x hx).le) ν hν
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (cdf ν) (f (e.symm x)) (e.symm x) ∧ 0 < f (e.symm x) :=
    ⟨hderiv _ (hbij.mapsTo hx), hpos _ (Ioo_subset_Icc_self (hbij.mapsTo hx))⟩
  have hy : y ∈ Ioo 0 1 := by
    rw [show y = e target from (he (Ioo_subset_Icc_self ht)).symm, ← ha, ← hb]
    exact ⟨e.strictMono ht.1, e.strictMono ht.2⟩
  have hm := (monotone_cdf ν).measurable
  have hmono := e.symm.strictMono.strictMonoOn (Ioo (0 : ℝ) 1)
  have hQ := e.symm.continuous
  have hcont (x : ℝ) (_ : x ∈ Ioo (0 : ℝ) 1) : ContinuousAt e.symm x := hQ.continuousAt
  exact ⟨compactScheduleLaw_pair hm hbij hmono hright hcont hd,
    compactScheduleLaw_original_pair hm hbij hmono hright hQ hleft hd,
    compactScheduleLaw_probability hm hbij hmono hright hcont hd,
    hy, diagonal_density k (hleft _ ht), hright⟩

#print axioms clock_schedule_transport

end GW.LEANFULLC
