import GW.LEANFULLC.VisitRegularity

/-! The Lipschitz case of the physical-time check in S6.3. -/

open Function MeasureTheory Set
open scoped NNReal

namespace GW.LEANFULLC

private abbrev unitInterval := Icc (0 : ℝ) 1
private abbrev square := unitInterval ×ˢ unitInterval

private theorem isCompact_closedOrdered (a b : ℝ) : IsCompact (closedOrdered a b) := by
  have h : IsCompact ((Icc a b ×ˢ Icc a b) ∩ {p : ℝ × ℝ | p.1 ≤ p.2}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)
  convert h using 1
  ext p
  exact and_assoc.symm

private theorem orderedTriangle_subset_square : LEANG1.orderedTriangle 0 1 ⊆ square :=
  fun _ hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1⟩

/-- For Lipschitz physical densities, the reflected visit density satisfies
(R1) with exponent one and (R2) even when some rows have zero mass. -/
theorem lipschitz_visits_quantile_bounds {a b : ℝ} {Q f : ℝ → ℝ} {k : ℝ × ℝ → ℝ}
    {L Cf Ck c : ℝ≥0} (hQ : LipschitzWith L Q) (hmono : Monotone Q)
    (hmap : MapsTo Q unitInterval (Icc a b))
    (hf : LipschitzOnWith Cf f (Icc a b)) (hk : LipschitzOnWith Ck k (closedOrdered a b))
    (hc : 0 < c) (hfloor : ∀ x ∈ Icc a b, (c : ℝ) ≤ f x)
    (hnonneg : ∀ p ∈ closedOrdered a b, 0 ≤ k p) :
    ∃ (J : ℝ × ℝ → ℝ) (C : ℝ≥0) (K : ℝ), Measurable J ∧
      LipschitzOnWith C J square ∧ 0 < K ∧
      (∀ p ∈ square, 0 ≤ J p ∧ J p ≤ K) ∧
      (∀ x u, J (x,u) = J (u,x)) ∧
      (∀ p ∈ square, p.1 ≤ p.2 → J p = LEANG1.quantileDensity Q f k p) ∧
      LEANG1.originalDesign 0 1 J = LEANG1.originalDesign 0 1 (LEANG1.quantileDensity Q f k) ∧
      (∀ t, 0 < t → t < 1 → (∫ x in Icc 0 (1-t), ∫ v in unitInterval,
        |J (x+t,v) - J (x,v)|) ≤ (C : ℝ) * t) ∧
      ∀ x ∈ unitInterval, RowIntegralBound J x (2 * K) := by
  classical
  let j := reflectedQuantileDensity Q f k
  let J := square.piecewise j (fun _ => 0)
  have hT : MapsTo (sortVisits ∘ Prod.map Q Q) square (closedOrdered a b) :=
    fun _ hp => sortVisits_mem ⟨hmap hp.1, hmap hp.2⟩
  obtain ⟨B, hB⟩ := (isCompact_closedOrdered a b).exists_bound_of_continuousOn hk.continuousOn
  have hcap (p : ℝ × ℝ) (hp : p ∈ closedOrdered a b) : |k p| ≤ Real.toNNReal B := by
    rw [← Real.norm_eq_abs]
    exact (hB p hp).trans (Real.le_coe_toNNReal B)
  obtain ⟨C, hj⟩ := reflected_quantile_holder (Subset.rfl : square ⊆ square) hQ hmap hT
    hf.holderOnWith hk.holderOnWith le_rfl le_rfl hc hfloor hcap
  have hjLip := holderOnWith_one.mp hj
  have hEq : EqOn J j square := fun _ hp => piecewise_eq_of_mem _ _ _ hp
  have hJ : Measurable J := by
    change Measurable (square.piecewise j (fun _ => 0))
    exact hjLip.continuousOn.measurable_piecewise continuousOn_const (measurableSet_Icc.prod measurableSet_Icc)
  have hJLip : LipschitzOnWith C J square := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [hEq hp, hEq hq]
    exact hjLip.dist_le_mul p hp q hq
  have hcompact : IsCompact square := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hJLip.continuousOn
  let K := max 1 (max M (C : ℝ))
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hJK (p : ℝ × ℝ) (hp : p ∈ square) : J p ≤ K := by
    have h : |J p| ≤ M := by simpa only [Real.norm_eq_abs] using hM p hp
    exact (le_abs_self _).trans (h.trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hnon (p : ℝ × ℝ) (hp : p ∈ square) : 0 ≤ J p := by
    rw [hEq hp]
    dsimp only [j, reflectedQuantileDensity]
    exact mul_nonneg (hnonneg _ (hT hp))
      (mul_nonneg (inv_nonneg.mpr (c.coe_nonneg.trans (hfloor _ (hmap hp.1))))
        (inv_nonneg.mpr (c.coe_nonneg.trans (hfloor _ (hmap hp.2)))))
  have hsym (x u : ℝ) : J (x,u) = J (u,x) := by
    by_cases h : (x,u) ∈ square
    · rw [hEq h, hEq (show (u,x) ∈ square from ⟨h.2, h.1⟩)]
      exact reflectedQuantileDensity_symmetric Q f k x u
    · have h' : (u,x) ∉ square := fun hh => h ⟨hh.2, hh.1⟩
      simp only [J, piecewise_eq_of_not_mem _ _ _ h, piecewise_eq_of_not_mem _ _ _ h']
  have horder (p : ℝ × ℝ) (hp : p ∈ square) (hp' : p.1 ≤ p.2) :
      J p = LEANG1.quantileDensity Q f k p :=
    (hEq hp).trans (reflectedQuantileDensity_eq_ordered hmono hp')
  refine ⟨J, C, K, hJ, hJLip, hK, fun p hp => ⟨hnon p hp, hJK p hp⟩, hsym, horder, ?_, ?_, ?_⟩
  · have hs : MeasurableSet (LEANG1.orderedTriangle 0 1) :=
      (measurable_fst measurableSet_Ioo).inter
        ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
    unfold LEANG1.originalDesign
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hs] with p hp
    simp only [comp_apply, horder p (orderedTriangle_subset_square hp) hp.2.2.le]
  · intro t ht ht'
    simpa only [NNReal.coe_one, Real.rpow_one] using
      integrated_shift_control_of_holder hJ hJLip.holderOnWith ht ht'
  · intro x hx
    exact integrated_row_control_of_lipschitz hJ hJLip hnon hK hJK
      ((le_max_right _ _).trans (le_max_right _ _)) hx

#print axioms lipschitz_visits_quantile_bounds

end GW.LEANFULLC
