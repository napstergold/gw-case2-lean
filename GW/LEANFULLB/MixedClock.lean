import GW.LEANFULLB.MixedFibre

/-! The sup-norm transport needs an increasing clock on the line. The
event-density hypotheses supply it by linear continuation at the support
boundaries. -/

open Function MeasureTheory ProbabilityTheory Set

namespace GW.LEANFULLB

/-- Extend the compact event CDF to an order isomorphism. The mixed
sup-norm comparison uses only the clock on the event support. -/
theorem eventDensity_orderIso {a b : ℝ} (hab : a < b) (ν : ProbabilityMeasure ℝ)
    {f : ℝ → ℝ} (hf : EventDensity a b ν f) :
    ∃ e : ℝ ≃o ℝ, EqOn e (cdf (ν : Measure ℝ)) (Icc a b) ∧ e a = 0 ∧ e b = 1 := by
  let F := cdf (ν : Measure ℝ)
  obtain ⟨c, hc, hlower⟩ := hf.positive
  obtain ⟨hFc, ha, hb, hderiv⟩ := LEANG1.compact_event_cdf hab hf.smooth.continuousOn
    (fun t ht => hc.le.trans (hlower t ht)) (ν : Measure ℝ) hf.law
  change ContinuousOn F (Icc a b) at hFc
  change F a = 0 at ha
  change F b = 1 at hb
  have hstrict : StrictMonoOn F (Icc a b) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := f) (convex_Icc a b) hFc
    · simpa only [interior_Icc] using fun t ht => (hderiv t ht).hasDerivWithinAt (s := Ioo a b)
    · simpa only [interior_Icc] using fun t ht => hc.trans_le (hlower t (Ioo_subset_Icc_self ht))
  have hmono : Monotone F := monotone_cdf (ν : Measure ℝ)
  let E (x : ℝ) := (F x + min (x-a) 0) + max (x-b) 0
  have heq : EqOn E F (Icc a b) := by
    intro x hx
    simp [E, min_eq_right (sub_nonneg.mpr hx.1), max_eq_right (sub_nonpos.mpr hx.2)]
  have hE : StrictMono E := by
    intro x y hxy
    have hxa : x-a < y-a := sub_lt_sub_right hxy _
    have hxb : x-b < y-b := sub_lt_sub_right hxy _
    have hmin : min (x-a) 0 ≤ min (y-a) 0 := min_le_min hxa.le le_rfl
    have hmax : max (x-b) 0 ≤ max (y-b) 0 := max_le_max hxb.le le_rfl
    by_cases hx : x < a
    · have hmin' : min (x-a) 0 < min (y-a) 0 :=
        (min_le_left _ _).trans_lt (lt_min hxa (sub_neg.mpr hx))
      exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt (hmono hxy.le) hmin') hmax
    · by_cases hy : b < y
      · have hmax' : max (x-b) 0 < max (y-b) 0 :=
          (max_lt hxb (sub_pos.mpr hy)).trans_le (le_max_left _ _)
        exact add_lt_add_of_le_of_lt (add_le_add (hmono hxy.le) hmin) hmax'
      · have hFx : F x < F y := hstrict ⟨le_of_not_gt hx, hxy.le.trans (le_of_not_gt hy)⟩
          ⟨(le_of_not_gt hx).trans hxy.le, le_of_not_gt hy⟩ hxy
        exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le hFx hmin) hmax
  have hsurj : Surjective E := by
    intro y
    by_cases hy₀ : y < 0
    · have hx : a+y < a := by linarith
      have hF₀ : F (a+y) = 0 := le_antisymm ((hmono hx.le).trans_eq ha) (cdf_nonneg _ _)
      refine ⟨a+y, ?_⟩
      dsimp only [E]
      rw [hF₀, min_eq_left (sub_nonpos.mpr hx.le),
        max_eq_right (sub_nonpos.mpr (hx.le.trans hab.le))]
      ring
    · by_cases hy₁ : 1 < y
      · have hx : b < b+(y-1) := by linarith
        have hF₁ : F (b+(y-1)) = 1 :=
          le_antisymm (cdf_le_one _ _) (hb.ge.trans (hmono hx.le))
        refine ⟨b+(y-1), ?_⟩
        dsimp only [E]
        rw [hF₁, min_eq_right (sub_nonneg.mpr (hab.le.trans hx.le)),
          max_eq_left (sub_nonneg.mpr hx.le)]
        ring
      · have hy : y ∈ Icc (F a) (F b) :=
          ⟨ha.le.trans (le_of_not_gt hy₀), (le_of_not_gt hy₁).trans hb.ge⟩
        obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hab.le hFc hy
        exact ⟨x, (heq hx).trans hxy⟩
  let e := StrictMono.orderIsoOfSurjective E hE hsurj
  exact ⟨e, heq, (heq (left_mem_Icc.mpr hab.le)).trans ha,
    (heq (right_mem_Icc.mpr hab.le)).trans hb⟩

/-- Once the two statistical bounds hold on each interior quantile
interval with positive diagonal, the paper's original-time conclusion
follows with the same constants. -/
theorem mixed_supnorm_of_quantile_intervals {a b l u : ℝ} (ν : ProbabilityMeasure ℝ)
    {f : ℝ → ℝ} (hf : EventDensity a b ν f) (μ : LEANMIX.Design)
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (hl : a < l) (hlu : l < u) (hu : u < b)
    (hdiag : ∀ t ∈ Icc l u, 0 < J (cdf (ν : Measure ℝ) t, cdf (ν : Measure ℝ) t))
    (hquantile : ∀ {v w : ℝ}, 0 < v → v < w → w < 1 →
      (∀ y ∈ Icc v w, 0 < J (y,y)) →
      SupnormConclusion (mixedSamples μ) (fun _ => maximizingCDFs) id (Icc v w)) :
    SupnormConclusion (mixedSamples μ) (fun _ => mixedOriginalMaximizers a b ν)
      (cdf (ν : Measure ℝ)) (Icc l u) := by
  obtain ⟨e, he, ha, hb⟩ := eventDensity_orderIso (hl.trans (hlu.trans hu)) ν hf
  have hK : Icc l u ⊆ Icc a b := Icc_subset_Icc hl.le hu.le
  have himage : e '' Icc l u = Icc (e l) (e u) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨e.monotone ht.1, e.monotone ht.2⟩
    · intro hy
      refine ⟨e.symm y, ⟨?_, ?_⟩, e.apply_symm_apply y⟩
      · simpa only [e.symm_apply_apply] using e.symm.monotone hy.1
      · simpa only [e.symm_apply_apply] using e.symm.monotone hy.2
  apply mixed_supnorm_of_quantile ν e he ha hb μ hμ.1 hK
  rw [himage]
  apply hquantile (ha ▸ e.strictMono hl) (e.strictMono hlu) (hb ▸ e.strictMono hu)
  intro y hy
  obtain ⟨t, ht, rfl⟩ := himage.symm ▸ hy
  simpa only [he (hK ht)] using hdiag t ht

#print axioms eventDensity_orderIso
#print axioms mixed_supnorm_of_quantile_intervals

end GW.LEANFULLB
