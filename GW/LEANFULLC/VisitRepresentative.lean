import GW.LEANFULLC.VisitRegularity

/-! Choose a Borel version off the strip while keeping the specified
continuous version on the strip, including the diagonal. -/

open Function MeasureTheory Set

namespace GW.LEANFULLC

private theorem measurableSet_orderedStrip (a b width : ℝ) :
    MeasurableSet (orderedStrip a b width) := by
  have h₁ : IsClosed (closedOrdered a b) := by
    have h : IsClosed ((Icc a b ×ˢ Icc a b) ∩ {p : ℝ × ℝ | p.1 ≤ p.2}) :=
      (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_fst continuous_snd)
    convert h using 1
    ext p
    exact and_assoc.symm
  have h₂ : IsClosed {p : ℝ × ℝ | p.2 - p.1 ≤ width} :=
    isClosed_le (continuous_snd.sub continuous_fst) continuous_const
  exact (h₁.inter h₂).measurableSet

theorem measurable_visit_version {a b width B : ℝ} {k : ℝ × ℝ → ℝ}
    (hB : 0 ≤ B) (hk : AEMeasurable k (volume.restrict (LEANG1.orderedTriangle a b)))
    (hcont : ContinuousOn k (orderedStrip a b width))
    (hcap : ∀ p ∈ closedOrdered a b, 0 ≤ k p ∧ k p ≤ B) :
    ∃ k' : ℝ × ℝ → ℝ, Measurable k' ∧
      EqOn k' k (orderedStrip a b width) ∧
      (∀ p, 0 ≤ k' p ∧ k' p ≤ B) ∧
      k' =ᵐ[volume.restrict (LEANG1.orderedTriangle a b)] k ∧
      LEANG1.originalDesign a b k' = LEANG1.originalDesign a b k := by
  classical
  let s := orderedStrip a b width
  let m := hk.mk k
  let clip (p : ℝ × ℝ) := max 0 (min B (m p))
  let k' := s.piecewise k clip
  have hs : MeasurableSet s := measurableSet_orderedStrip a b width
  have hc : Measurable clip := measurable_const.max (measurable_const.min hk.measurable_mk)
  have hm : Measurable (s.piecewise k (fun _ => 0)) :=
    hcont.measurable_piecewise continuousOn_const hs
  have hm' : k' = s.piecewise (s.piecewise k (fun _ => 0)) clip := by
    ext p
    by_cases h : p ∈ s <;> simp [k', piecewise, h]
  have hk'_meas : Measurable k' := by
    rw [hm']
    exact hm.piecewise hs hc
  have hEq : EqOn k' k s := fun _ hp => piecewise_eq_of_mem _ _ _ hp
  have hk'cap (p : ℝ × ℝ) : 0 ≤ k' p ∧ k' p ≤ B := by
    by_cases h : p ∈ s
    · rw [hEq h]
      exact hcap p h.1
    · simp only [k', piecewise_eq_of_not_mem _ _ _ h, clip]
      exact ⟨le_max_left _ _, max_le hB (min_le_left _ _)⟩
  have Htri : MeasurableSet (LEANG1.orderedTriangle a b) :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hAE : k' =ᵐ[volume.restrict (LEANG1.orderedTriangle a b)] k := by
    filter_upwards [hk.ae_eq_mk, ae_restrict_mem Htri] with p hp ht
    by_cases h : p ∈ s
    · exact hEq h
    · have hb := hcap p ⟨Ioo_subset_Icc_self ht.1, Ioo_subset_Icc_self ht.2.1, ht.2.2.le⟩
      simp only [k', piecewise_eq_of_not_mem _ _ _ h, clip, ← (show k p = m p from hp),
        min_eq_right hb.2, max_eq_right hb.1]
  refine ⟨k', hk'_meas, hEq, hk'cap, hAE, ?_⟩
  unfold LEANG1.originalDesign
  exact withDensity_congr_ae (hAE.fun_comp ENNReal.ofReal)

#print axioms measurable_visit_version

end GW.LEANFULLC
