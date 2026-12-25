import GW.LEANFULLC.FlooredSchedule

/-! Transport the strip representative and its local Hölder bound to the
probability scale. The integrated translation bound uses the outer sections. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GW.LEANFULLC

open LEANG1

private abbrev unitInterval := Icc (0 : ℝ) 1
private abbrev square := unitInterval ×ˢ unitInterval

/-- The narrow strip, diagonal value, and (R2) for the third case of
Theorem 9. Keep the clock and representative for the outer-section bound. -/
theorem holder_strip_schedule_bounds {a b target width : ℝ} (ht : target ∈ Ioo a b)
    (hwidth : 0 < width) {f : ℝ → ℝ} {k : ℝ × ℝ → ℝ} {Cf Ck α β c B : ℝ≥0}
    (hf : HolderOnWith Cf α f (Icc a b)) (hα : 0 < α)
    (hk : HolderOnWith Ck β k (orderedStrip a b width)) (hβ : 0 < β)
    (hc : 0 < c) (hfloor : ∀ x ∈ Icc a b, (c : ℝ) ≤ f x)
    (hkm : AEMeasurable k (volume.restrict (orderedTriangle a b)))
    (hcap : ∀ p ∈ closedOrdered a b, 0 ≤ k p ∧ k p ≤ (B : ℝ))
    (hdiag : 0 < k (target,target)) (hpool : pooledFloor a b k)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure (originalDesign a b k)]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f)) :
    let μ := compactScheduleLaw a b k (cdf ν)
    let y := cdf ν target
    IsProbabilityMeasure μ ∧ y ∈ Ioo 0 1 ∧
    ∃ (Q : ℝ ≃o ℝ) (w : ℝ → ℝ) (k' J : ℝ × ℝ → ℝ) (C γ : ℝ≥0) (δ K : ℝ),
      LipschitzWith c⁻¹ Q ∧ Q 0 = a ∧ Q 1 = b ∧ MapsTo Q unitInterval (Icc a b) ∧
      Continuous w ∧ (∃ d > (0 : ℝ), ∀ x, d ≤ w x) ∧
      (∀ x, HasDerivAt Q (w x) x) ∧ (∀ x ∈ unitInterval, w x = (f (Q x))⁻¹) ∧
      Measurable k' ∧ EqOn k' k (orderedStrip a b width) ∧
      (∀ p, 0 ≤ k' p ∧ k' p ≤ (B : ℝ)) ∧ k' =ᵐ[volume.restrict (orderedTriangle a b)] k ∧
      Measurable J ∧ EqOn J (reflectedQuantileDensity Q f k') square ∧
      0 < δ ∧ 0 < γ ∧ γ ≤ 1 ∧ γ ≤ α ∧ γ ≤ β ∧ HolderOnWith C γ J (diagonalStrip δ) ∧ 0 < K ∧
      (∀ p ∈ square, 0 ≤ J p ∧ J p ≤ K) ∧
      (∀ x u, J (x,u) = J (u,x)) ∧ μ.map visitPair = originalDesign 0 1 J ∧
      J (y,y) = k (target,target) / f target ^ 2 ∧ 0 < J (y,y) ∧
      ∀ x ∈ unitInterval, RowIntegralBound J x K := by
  intro μ y
  obtain ⟨k', hk', heq, hcap', hver, _⟩ :=
    measurable_visit_version B.coe_nonneg hkm (hk.continuousOn hβ) hcap
  have hdt : (target,target) ∈ orderedStrip a b width :=
    ⟨⟨Ioo_subset_Icc_self ht, Ioo_subset_Icc_self ht, le_rfl⟩, by simpa using hwidth.le⟩
  obtain ⟨hprob, hy, Q, w, J, K, hQ, ha, hb, hmap, hw, hwFloor, hQ', hwEq,
    hJ, hEq, hK, hbound, hsym, hlaw, hd, hR2⟩ :=
    floored_schedule_clock ht (hf.continuousOn hα) hc hfloor hpool hver hk' hcap' (heq hdt) ν hν
  let γ := min 1 (min α β)
  let δ := (c : ℝ) * width
  have hc' := NNReal.coe_pos.mpr hc
  have hδ : ((c⁻¹ : ℝ≥0) : ℝ) * δ ≤ width := by
    dsimp only [δ]
    rw [NNReal.coe_inv, ← mul_assoc, inv_mul_cancel₀ hc'.ne', one_mul]
  have hT := sorted_clock_maps_strip hQ hmap hδ
  obtain ⟨C, hreg⟩ := reflected_quantile_holder (inter_subset_left : diagonalStrip δ ⊆ square) hQ hmap hT hf hk
    ((min_le_right _ _).trans (min_le_left _ _) : γ ≤ α)
    ((min_le_right _ _).trans (min_le_right _ _) : γ ≤ β) hc hfloor
    (fun p hp => by simpa only [abs_of_nonneg (hcap p hp.1).1] using (hcap p hp.1).2)
  have hEq' : EqOn J (reflectedQuantileDensity Q f k) (diagonalStrip δ) := by
    intro p hp
    rw [hEq hp.1]
    unfold reflectedQuantileDensity
    exact congrArg (fun z => z * _) (heq (hT hp))
  have hJreg : HolderOnWith C γ J (diagonalStrip δ) := by
    intro p hp q hq
    rw [hEq' hp, hEq' hq]
    exact hreg p hp q hq
  refine ⟨hprob, hy, Q, w, k', J, C, γ, δ, K, hQ, ha, hb, hmap, hw, hwFloor, hQ', hwEq,
    hk', heq, hcap', hver, hJ, hEq, mul_pos hc' hwidth, lt_min one_pos (lt_min hα hβ),
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), hJreg, hK, hbound, hsym, hlaw, hd, ?_, hR2⟩
  rw [hd]
  exact div_pos hdiag (pow_pos (hc'.trans_le (hfloor _ (Ioo_subset_Icc_self ht))) 2)

#print axioms holder_strip_schedule_bounds

end GW.LEANFULLC
