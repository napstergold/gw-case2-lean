import GW.LEANANCH2.Fubini

/-! ESM (R3) for a visit density bounded on the unit square. -/

open MeasureTheory Set

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANANC LEANQR LEANINT9 LEANJ4A LEANFBALL

/-- The existing marked-score proof applies to rough square densities.
The test is written as `q * u`, the form used in the auxiliary equation. -/
theorem rough_information_weak_score (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hsym : ∀ x v, J (x,v) = J (v,x))
    (hμ : μ.map visitPair = originalDesign 0 1 J) {K : ℝ} (hK : 0 ≤ K)
    (hcap : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, J p ∈ Icc 0 K)
    {n : ℕ} (hn : 2 ≤ n) {row : Sample n} (hrect : RectangleCounts μ row)
    {F u : ℝ → ℝ} (hF : F ∈ fits row) {E T : ℝ}
    (hE : weightedError (twoVisitDesign μ) F ≤ E)
    (hφ : ContDiff ℝ 3 (fun x => GW.q x * u x)) (hT : 0 ≤ T)
    (hder : ∀ j ≤ 3, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv j (fun t => GW.q t * u t) x| ≤ T) :
    let S := fun x v => J (x,v)
    let f := fun x => (F x - x) * infoOnProduct S (upperMass S) (lowerMass S) u x
    Integrable f LEANANC.rowMeasure ∧
      |∫ x, f x ∂LEANANC.rowMeasure| ≤
        2571 * T * (E ^ 2 + (n : ℝ) ^ (-1/2 : ℝ) * (Real.log n) ^ (1/2 : ℝ)) := by
  intro S f
  let I := Icc (0 : ℝ) 1
  let boundedJ (p : ℝ × ℝ) := max 0 (min K (J p))
  have hbJ : Measurable boundedJ := measurable_const.max (measurable_const.min hJ)
  have hsame (p : ℝ × ℝ) (hp : p ∈ I ×ˢ I) : boundedJ p = J p := by
    simp [boundedJ, min_eq_right (hcap p hp).2, max_eq_right (hcap p hp).1]
  have htri : MeasurableSet (orderedTriangle (0 : ℝ) 1) :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hpair : μ.map visitPair = originalDesign 0 1 boundedJ := by
    rw [hμ, originalDesign, originalDesign]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem htri] with p hp
    exact congrArg ENNReal.ofReal (hsame p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1⟩).symm
  have hrow (x v : ℝ) (hx : x ∈ I) (hv : v ∈ I) : symmetricRow boundedJ x v = S x v := by
    rcases le_total x v with h | h
    · simpa only [symmetricRow, min_eq_left h, max_eq_right h] using hsame (x,v) ⟨hx,hv⟩
    · simpa only [symmetricRow, min_eq_right h, max_eq_left h] using
        (hsame (v,x) ⟨hv,hx⟩).trans (hsym v x)
  obtain ⟨hint, hbound⟩ := LEANANCH2.compact_information_weak_score μ hbJ
    (fun _ => le_max_left _ _) hpair hK (fun _ => max_le hK (min_le_left _ _))
    hn hrect hF hE hφ (by simp [GW.q]) (by simp [GW.q]) hT hder
  let R := symmetricRow boundedJ
  have hmass (x : ℝ) (hx : x ∈ I) (s : Set ℝ) :
      (∫ v in I, s.indicator (R x) v) = ∫ v in I, s.indicator (S x) v := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    by_cases h : v ∈ s
    · simpa only [indicator_of_mem h] using hrow x v hx hv
    · simp only [indicator_of_not_mem h]
  have heq : (fun x => (F x - x) * infoOnProduct R (upperMass R) (lowerMass R) u x)
      =ᵐ[LEANANC.rowMeasure] f := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
      with x hx
    change (F x - x) * infoOnProduct R (upperMass R) (lowerMass R) u x =
      (F x - x) * infoOnProduct S (upperMass S) (lowerMass S) u x
    have hkernel : (∫ v in I, R x v * ((GW.q x*u x - GW.q v*u v) / |x-v|)) =
        ∫ v in I, S x v * ((GW.q x*u x - GW.q v*u v) / |x-v|) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro v hv
      exact congrArg (fun c => c * ((GW.q x*u x - GW.q v*u v) / |x-v|)) (hrow x v hx hv)
    have hu : upperMass R x = upperMass S x := hmass x hx (Ioi x)
    have hl : lowerMass R x = lowerMass S x := hmass x hx (Iio x)
    unfold infoOnProduct
    rw [hu, hl]
    exact congrArg (fun z => (F x - x) *
      (((1 - x) * upperMass S x + x * lowerMass S x) * u x + z)) hkernel
  exact ⟨hint.congr heq, by rwa [← integral_congr_ae heq]⟩

#print axioms rough_information_weak_score

end GW.LEANFULLC
