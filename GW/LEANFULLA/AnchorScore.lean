import GW.LEANFULLA.VisitDensity

/-! The sample weak-score estimate with the energy and regularity used by
the mixed inverse test. -/

open MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANANC (infoOnProduct)
open LEANFBALL (weightedError weightedErrorSq)
open LEANG1 (orderedTriangle originalDesign)
open LEANMIX (cellBase reducedLikelihood)
open LEANK1B (weakScore dividedDifference)
open LEANQR (symmetricRow)

open private bounded_design from GW.LEANFULLA.Coarse
open private isClosed_closedTriangle ordered_subset_closed tailDensity_congr_unit from GW.LEANFULLA.Marginals
open private orderedPair_mem from GW.LEANFULLA.VisitDensity
open private measurableSet_triangle from GW.LEANFULLA.InformationPairing

private abbrev I := Icc (0 : ℝ) 1
private abbrev V := LEANANC.rowMeasure

/-- The marked rectangle estimate supplies the inverse-test weak-score
premise with the squared fitting energy. Densities only need to be
continuous on their supports. -/
theorem mixed_anchor_score_of_stationary {a b : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a b)} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J)
    [IsFiniteMeasure (cellBase (transformDesign η hH hI))]
    [IsProbabilityMeasure (cellLaw (transformDesign η hH hI))]
    {n : ℕ} (hn : 2 ≤ n) {row : CellSample n} (hl : ∀ i, row i ∈ legalCells)
    (hrect : RectangleCounts (transformDesign η hH hI) row)
    {F u : ℝ → ℝ} (hF : IsCDF F)
    (hφ : ContDiff ℝ 3 (fun x => GW.q x * u x)) {A : ℝ} (hA : 0 ≤ A)
    (hder : ∀ j ≤ 3, ∀ x ∈ I, |iteratedDeriv j (fun y => GW.q y * u y) x| ≤ A)
    (hzero : ∑ i, weakScore (dividedDifference (deriv (fun y => GW.q y * u y))) F (row i) = 0) :
    let S := symmetricRow J
    let e := fun x => F x - x
    let E := weightedError (transformDesign η hH hI) F
    Integrable (fun x => e x * infoOnProduct S s₀ s₁ u x) V ∧
    |∫ x, e x * infoOnProduct S s₀ s₁ u x ∂V| ≤
      2571 * A * (E ^ 2 + (n : ℝ) ^ (-1 / 2 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ)) := by
  let μ := transformDesign η hH hI
  let e := fun x => F x - x
  let E := weightedError μ F
  let S := symmetricRow J
  let l := I.indicator s₀
  let r := I.indicator s₁
  let K := (closedTriangle 0 1).indicator J
  let G := symmetricRow K
  have hlm : Measurable l := by
    change Measurable (I.indicator s₀)
    rw [← piecewise_eq_indicator]
    exact hd.1.continuousOn.measurable_piecewise continuousOn_const measurableSet_Icc
  have hrm : Measurable r := by
    change Measurable (I.indicator s₁)
    rw [← piecewise_eq_indicator]
    exact hd.2.1.continuousOn.measurable_piecewise continuousOn_const measurableSet_Icc
  have hKm : Measurable K := by
    change Measurable ((closedTriangle 0 1).indicator J)
    rw [← piecewise_eq_indicator]
    exact hd.2.2.1.continuousOn.measurable_piecewise continuousOn_const
      isClosed_closedTriangle.measurableSet
  have hle {x : ℝ} (hx : x ∈ I) : l x = s₀ x := indicator_of_mem hx _
  have hre {x : ℝ} (hx : x ∈ I) : r x = s₁ x := indicator_of_mem hx _
  have hKe {p : ℝ × ℝ} (hp : p ∈ closedTriangle 0 1) : K p = J p := indicator_of_mem hp _
  have hlν := tailDensity_congr_unit (f := l) (g := s₀) (fun _ hx => hle (Ioo_subset_Icc_self hx))
  have hrν := tailDensity_congr_unit (f := r) (g := s₁) (fun _ hx => hre (Ioo_subset_Icc_self hx))
  have hKν : originalDesign 0 1 K = originalDesign 0 1 J := by
    apply withDensity_congr_ae
    exact (ae_restrict_mem measurableSet_triangle).mono fun _ hp =>
      congrArg ENNReal.ofReal (hKe (ordered_subset_closed hp))
  have hbase : cellBase μ = (tailDensity l).map Sum.inl +
      (originalDesign 0 1 K).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity r).map (fun x => Sum.inr (Sum.inr x)) := by
    rw [hlν, hrν, hKν]
    exact occupied_base_of_mixed_design hm hH hI hd
  obtain ⟨hc₀, hc₁, hcJ, hn₀, hn₁, hnJ, _⟩ := hd
  obtain ⟨M, hM, hM₀, hM₁, hMJ⟩ := bounded_design hc₀.continuousOn hc₁.continuousOn hcJ.continuousOn
  have hbound₀ (x : ℝ) (hx : x ∈ Ioo 0 1) : l x ∈ Icc 0 M := by
    rw [hle (Ioo_subset_Icc_self hx)]
    exact ⟨hn₀ x (Ioo_subset_Icc_self hx), hM₀ x hx⟩
  have hbound₁ (x : ℝ) (hx : x ∈ Ioo 0 1) : r x ∈ Icc 0 M := by
    rw [hre (Ioo_subset_Icc_self hx)]
    exact ⟨hn₁ x (Ioo_subset_Icc_self hx), hM₁ x hx⟩
  have hboundJ (p : ℝ × ℝ) (hp : p ∈ orderedTriangle 0 1) : K p ∈ Icc 0 M := by
    rw [hKe (ordered_subset_closed hp)]
    exact ⟨hnJ p (ordered_subset_closed hp), hMJ p hp⟩
  obtain ⟨hi, hscore⟩ := mixed_information_weak_score_of_stationary μ hbase hlm hrm hKm hM
    hbound₀ hbound₁ hboundJ hn hl hrect hF hφ hA hder hzero
  have heq : ∀ᵐ x ∂V, e x * infoOnProduct G l r u x = e x * infoOnProduct S s₀ s₁ u x := by
    filter_upwards [LEANANC.ae_mem_interval] with x hx
    have hrow : (∫ v in I, G x v * ((GW.q x * u x - GW.q v * u v) / |x - v|)) =
        ∫ v in I, S x v * ((GW.q x * u x - GW.q v * u v) / |x - v|) := by
      apply integral_congr_ae
      filter_upwards [LEANANC.ae_mem_interval] with v hv
      have hG : G x v = S x v := hKe (orderedPair_mem hx hv)
      rw [hG]
    simp only [infoOnProduct, hle hx, hre hx, hrow]
  change Integrable (fun x => e x * infoOnProduct S s₀ s₁ u x) V ∧ _
  refine ⟨hi.congr heq, ?_⟩
  change |∫ x, e x * infoOnProduct G l r u x ∂V| ≤
    2568 * A * ((n : ℝ) ^ (-1 / 2 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ)) +
      2 * A * (weightedErrorSq μ F).toReal at hscore
  change |∫ x, e x * infoOnProduct S s₀ s₁ u x ∂V| ≤ _
  rw [← integral_congr_ae heq]
  apply hscore.trans
  have hE : E ^ 2 = (weightedErrorSq μ F).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  rw [← hE]
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hs : 0 ≤ (n : ℝ) ^ (-1 / 2 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (Real.log_nonneg hn₁) _)
  nlinarith only [mul_nonneg hA hs, mul_nonneg hA (sq_nonneg E)]

theorem mixed_anchor_score {a b : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a b)} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J)
    [IsFiniteMeasure (cellBase (transformDesign η hH hI))]
    [IsProbabilityMeasure (cellLaw (transformDesign η hH hI))]
    {n : ℕ} (hn : 2 ≤ n) {row : CellSample n} (hl : ∀ i, row i ∈ legalCells)
    (hrect : RectangleCounts (transformDesign η hH hI) row)
    {F u : ℝ → ℝ} (hF : F ∈ maximizingFits reducedLikelihood row)
    (hφ : ContDiff ℝ 3 (fun x => GW.q x * u x)) {A : ℝ} (hA : 0 ≤ A)
    (hder : ∀ j ≤ 3, ∀ x ∈ I, |iteratedDeriv j (fun y => GW.q y * u y) x| ≤ A) :
    let S := symmetricRow J
    let e := fun x => F x - x
    let E := weightedError (transformDesign η hH hI) F
    Integrable (fun x => e x * infoOnProduct S s₀ s₁ u x) V ∧
    |∫ x, e x * infoOnProduct S s₀ s₁ u x ∂V| ≤
      2571 * A * (E ^ 2 + (n : ℝ) ^ (-1 / 2 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ)) := by
  exact mixed_anchor_score_of_stationary hm hH hI hd hn hl hrect hF.1 hφ hA hder
    (mixed_smooth_sample_score_zero hF hl hφ (by simp [GW.q]) (by simp [GW.q]) hder)

#print axioms mixed_anchor_score_of_stationary
#print axioms mixed_anchor_score

end GW.LEANFULLA
