import GW.LEANFULLC.FlooredSchedule

/-! The global Hölder alternative of the physical-time check in S6.3. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace GW.LEANFULLC

open LEANG1

private abbrev unitInterval := Icc (0 : ℝ) 1
private abbrev square := unitInterval ×ˢ unitInterval

/-- All visit-density inputs of S6.3 for the global Hölder case of
Theorem 9, with the actual visit law and the diagonal scale. -/
theorem global_holder_schedule_bounds {a b target : ℝ} (ht : target ∈ Ioo a b)
    {f : ℝ → ℝ} {k : ℝ × ℝ → ℝ} {Cf Ck α β c : ℝ≥0}
    (hf : HolderOnWith Cf α f (Icc a b)) (hα : 0 < α)
    (hk : HolderOnWith Ck β k (closedOrdered a b)) (hβ : 0 < β)
    (hc : 0 < c) (hfloor : ∀ x ∈ Icc a b, (c : ℝ) ≤ f x)
    (hkm : AEMeasurable k (volume.restrict (orderedTriangle a b)))
    (hnonneg : ∀ p ∈ closedOrdered a b, 0 ≤ k p) (hdiag : 0 < k (target,target))
    (hpool : pooledFloor a b k)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure (originalDesign a b k)]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f)) :
    let μ := compactScheduleLaw a b k (cdf ν)
    let y := cdf ν target
    IsProbabilityMeasure μ ∧ y ∈ Ioo 0 1 ∧
    ∃ (J : ℝ × ℝ → ℝ) (C γ : ℝ≥0) (K : ℝ), Measurable J ∧
      0 < γ ∧ γ ≤ 1 ∧ HolderOnWith C γ J square ∧ 0 < K ∧
      (∀ p ∈ square, 0 ≤ J p ∧ J p ≤ K) ∧
      (∀ x u, J (x,u) = J (u,x)) ∧ μ.map visitPair = originalDesign 0 1 J ∧
      J (y,y) = k (target,target) / f target ^ 2 ∧ 0 < J (y,y) ∧
      (∀ t, 0 < t → t < 1 → (∫ x in Icc 0 (1-t), ∫ v in unitInterval,
        |J (x+t,v) - J (x,v)|) ≤ (C : ℝ) * t ^ (γ : ℝ)) ∧
      ∀ x ∈ unitInterval, RowIntegralBound J x K := by
  intro μ y
  have htriangle : IsCompact (closedOrdered a b) := by
    have H : IsCompact ((Icc a b ×ˢ Icc a b) ∩ {p : ℝ × ℝ | p.1 ≤ p.2}) :=
      (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)
    convert H using 1
    ext p
    exact and_assoc.symm
  have hstrip : orderedStrip a b (b-a) = closedOrdered a b := by
    refine inter_eq_left.mpr fun p hp => ?_
    change p.2 - p.1 ≤ b - a
    exact sub_le_sub hp.2.1.2 hp.1.1
  obtain ⟨B, hB⟩ := htriangle.exists_bound_of_continuousOn (hk.continuousOn hβ)
  let Kphys := Real.toNNReal B
  have hcap (p : ℝ × ℝ) (hp : p ∈ closedOrdered a b) : |k p| ≤ (Kphys : ℝ) := by
    rw [← Real.norm_eq_abs]
    exact (hB p hp).trans (Real.le_coe_toNNReal B)
  obtain ⟨k', hk', heq, hcap', hver, _⟩ := measurable_visit_version Kphys.coe_nonneg hkm
    (by rw [hstrip]; exact hk.continuousOn hβ)
    (fun p hp => ⟨hnonneg p hp, (le_abs_self _).trans (hcap p hp)⟩)
  rw [hstrip] at heq
  have hdt : (target,target) ∈ closedOrdered a b :=
    ⟨Ioo_subset_Icc_self ht, Ioo_subset_Icc_self ht, le_rfl⟩
  obtain ⟨hprob, hy, Q, _, J, K, hQ, _, _, hmap, _, _, _, _, hJ, hEq, hK, hbound, hsym, hlaw, hd, hR2⟩ :=
    floored_schedule_clock ht (hf.continuousOn hα) hc hfloor hpool hver hk' hcap' (heq hdt) ν hν
  let γ := min 1 (min α β)
  have hT : MapsTo (sortVisits ∘ Prod.map Q Q) square (closedOrdered a b) :=
    fun _ hp => sortVisits_mem ⟨hmap hp.1, hmap hp.2⟩
  obtain ⟨C, hreg⟩ := reflected_quantile_holder (Subset.rfl : square ⊆ square) hQ hmap hT hf hk
    ((min_le_right _ _).trans (min_le_left _ _) : γ ≤ α)
    ((min_le_right _ _).trans (min_le_right _ _) : γ ≤ β) hc hfloor hcap
  have hEq' : EqOn J (reflectedQuantileDensity Q f k) square := by
    intro p hp
    rw [hEq hp]
    unfold reflectedQuantileDensity
    exact congrArg (fun z => z * _) (heq (hT hp))
  have hJreg : HolderOnWith C γ J square := by
    intro p hp q hq
    rw [hEq' hp, hEq' hq]
    exact hreg p hp q hq
  refine ⟨hprob, hy, J, C, γ, K, hJ, lt_min one_pos (lt_min hα hβ), min_le_left _ _, hJreg,
    hK, hbound, hsym, hlaw, hd, ?_, fun _ ht₁ ht₂ => integrated_shift_control_of_holder hJ hJreg ht₁ ht₂,
    hR2⟩
  rw [hd]
  exact div_pos hdiag (pow_pos ((NNReal.coe_pos.mpr hc).trans_le (hfloor _ (Ioo_subset_Icc_self ht))) 2)

#print axioms global_holder_schedule_bounds

end GW.LEANFULLC
