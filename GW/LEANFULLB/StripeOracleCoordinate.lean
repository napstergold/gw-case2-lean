import GW.LEANFULLB.StripeOracleScales

/-! A single visit indexes each retained oracle score in S9. -/

open Classical MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANG1 (visitPair visitPair_embedding Observation)
open LEANH4 (LabeledObservation labeledObservationLaw)
open LEANCEX2 (triangle triangleMeasure)
open LEANCEX (explicitStripe)
open private stripeBaseMarkScore from GW.LEANFULLB.StripeMarkedPrefix
open private atomless_marginals_of_ac from GW.LEANCEX2.Design

noncomputable section

private def usesFirstVisit (b : ℝ) (k : Bool) (i : Fin 3) (p : ℝ × ℝ) : Prop :=
  k = true ∨ i = 0 ∨ (i = 1 ∧ b ≤ |p.2-1/2|)

/-- The visit at which the retained score enters a prefix. For a baseline
middle mark, a second visit outside the cutoff strip can only serve as a partner. -/
def stripeOracleCoordinate (b : ℝ) (o : LabeledObservation) : ℝ :=
  let p := visitPair o.2.1
  if usesFirstVisit b o.1 o.2.2 p then p.1 else p.2

theorem measurable_stripeOracleCoordinate (b : ℝ) :
    Measurable (stripeOracleCoordinate b) := by
  have hp : Measurable (fun o : LabeledObservation => visitPair o.2.1) :=
    visitPair_embedding.measurable.comp (measurable_fst.comp measurable_snd)
  have hk : Measurable (fun o : LabeledObservation => o.1) := measurable_fst
  have hi : Measurable (fun o : LabeledObservation => o.2.2) :=
    measurable_snd.comp measurable_snd
  have hcond : MeasurableSet {o : LabeledObservation |
      usesFirstVisit b o.1 o.2.2 (visitPair o.2.1)} := by
    exact (hk (measurableSet_singleton true)).union ((hi (measurableSet_singleton 0)).union
      ((hi (measurableSet_singleton 1)).inter
        (measurableSet_le measurable_const
          (continuous_abs.measurable.comp ((measurable_snd.comp hp).sub_const (1/2))))))
  exact (measurable_fst.comp hp).ite hcond (measurable_snd.comp hp)

/-- Replacing the full window by a prefix only tests the single local visit. -/
theorem stripe_oracle_score_single_coordinate {W : Set ℝ} {b : ℝ} (hb : 0 < b)
    (hW : ∀ t ∈ W, |t-1/2| ≤ b/4) (x c : ℝ) (o : LabeledObservation) :
    stripeLabeledOracleScore (W ∩ Iic c) b x o =
      (if stripeOracleCoordinate b o ≤ c then stripeLabeledOracleScore W b x o else 0) := by
  rcases o with ⟨k, v, i⟩
  cases k
  · fin_cases i
    · by_cases h : (visitPair v).1 ≤ c <;>
        simp [stripeOracleCoordinate, usesFirstVisit, stripeLabeledOracleScore, stripeLabeledLocalScore,
          stripeLabeledBaseScore, stripeBaseMarkScore, stripeBaseScores, h]
    · by_cases hr : b ≤ |(visitPair v).2-1/2|
      · have h₂ : (visitPair v).2 ∉ W := fun h => by linarith [hW _ h]
        simp only [one_div] at hr
        by_cases h : (visitPair v).1 ≤ c <;>
          simp [stripeOracleCoordinate, usesFirstVisit, stripeLabeledOracleScore, stripeLabeledLocalScore,
            stripeLabeledBaseScore, stripeBaseMarkScore, stripeBaseScores, hr, h₂, h]
      · simp only [one_div] at hr
        by_cases h : (visitPair v).2 ≤ c <;>
          simp [stripeOracleCoordinate, usesFirstVisit, stripeLabeledOracleScore, stripeLabeledLocalScore,
            stripeLabeledBaseScore, stripeBaseMarkScore, stripeBaseScores, hr, h]
    · by_cases h : (visitPair v).2 ≤ c <;>
        simp [stripeOracleCoordinate, usesFirstVisit, stripeLabeledOracleScore, stripeLabeledLocalScore,
          stripeLabeledBaseScore, stripeBaseMarkScore, stripeBaseScores, h]
  · by_cases h : (visitPair v).1 ≤ c <;> by_cases hv : (visitPair v).1 ∈ W <;>
      simp [stripeOracleCoordinate, usesFirstVisit, stripeLabeledOracleScore, stripeLabeledLocalScore,
        stripeLabeledBaseScore, Set.indicator_apply, h, hv]

private theorem coordinate_fibers_null {μ : Measure (ℝ × ℝ)}
    (hm : NoAtoms (μ.map Prod.fst) ∧ NoAtoms (μ.map Prod.snd)) (t : ℝ) :
    ∀ᵐ p ∂μ, p.1 ≠ t ∧ p.2 ≠ t := by
  letI := hm.1
  letI := hm.2
  have h₁ : μ (Prod.fst ⁻¹' {t}) = 0 := by
    rw [← Measure.map_apply measurable_fst (measurableSet_singleton t), measure_singleton]
  have h₂ : μ (Prod.snd ⁻¹' {t}) = 0 := by
    rw [← Measure.map_apply measurable_snd (measurableSet_singleton t), measure_singleton]
  rw [ae_iff]
  exact measure_mono_null
    (by intro p hp; simpa only [mem_setOf_eq, not_and_or, not_not, mem_union,
      mem_preimage, mem_singleton_iff] using hp) (measure_union_null h₁ h₂)

/-- The selected visit has no atoms under the actual labeled observation law. -/
theorem stripe_oracle_coordinate_noAtoms (b : ℝ) :
    NoAtoms (labeledObservationLaw.map (stripeOracleCoordinate b)) := by
  constructor
  intro t
  let S := stripeOracleCoordinate b ⁻¹' {t}
  have hS : MeasurableSet S := measurable_stripeOracleCoordinate b (measurableSet_singleton t)
  rw [Measure.map_apply (measurable_stripeOracleCoordinate b) (measurableSet_singleton t)]
  change labeledObservationLaw S = 0
  rw [← lintegral_indicator_one hS]
  let q := fun (k : Bool) (p : ℝ × ℝ) (i : Fin 3) =>
    (if (if usesFirstVisit b k i p then p.1 else p.2) = t then 1 else 0 : ℝ≥0∞)
  have hq (k : Bool) (i : Fin 3) : Measurable (fun p => q k p i) := by
    have hs : MeasurableSet {p : ℝ × ℝ | usesFirstVisit b k i p} := by
      by_cases hk : k = true ∨ i = 0
      · rcases hk with hk | hk <;> simp [usesFirstVisit, hk]
      · by_cases hi : i = 1
        · have hk' : k = false := by cases k <;> simp_all
          subst k
          subst i
          simpa [usesFirstVisit, one_div, show (1 : Fin 3) ≠ 0 by decide] using
            (measurableSet_le (measurable_const (a := b)) (show Measurable
              (fun p : ℝ × ℝ => |p.2-1/2|) from
              continuous_abs.measurable.comp (measurable_snd.sub_const (1/2))))
        · simp [usesFirstVisit, hi, not_or.mp hk]
    exact measurable_const.ite ((measurable_fst.ite hs measurable_snd) (measurableSet_singleton t))
      measurable_const
  change (∫⁻ o, S.indicator (fun _ => (1 : ℝ≥0∞)) o ∂labeledObservationLaw) = 0
  rw [stripe_labeled_pair_lintegral (measurable_const.indicator hS) hq (by
    intro k v i
    simp only [S, q, indicator_apply, mem_preimage, mem_singleton_iff, stripeOracleCoordinate,
      Pi.one_apply])]
  have hzero (μ : Measure (ℝ × ℝ)) (hm : NoAtoms (μ.map Prod.fst) ∧ NoAtoms (μ.map Prod.snd))
      (k : Bool) :
      (∫⁻ p, ∑ i : Fin 3, ENNReal.ofReal (stripeTrueMarkMass p i) * q k p i ∂μ) = 0 := by
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [coordinate_fibers_null hm t] with p hp
    have hz (i : Fin 3) : q k p i = 0 := by
      dsimp only [q]
      split_ifs <;> simp_all
    simp [hz]
  have hbase : triangleMeasure ≪ volume.prod volume :=
    Measure.restrict_le_self.absolutelyContinuous
  rw [hzero triangleMeasure (atomless_marginals_of_ac hbase) false,
    hzero _ LEANCEX2.stripe_atomless_marginals true]
  simp

/-- The selected visit stays inside the unit interval for every row. -/
theorem stripe_oracle_coordinate_unit (b : ℝ) (o : LabeledObservation) :
    stripeOracleCoordinate b o ∈ Ioo (0 : ℝ) 1 := by
  unfold stripeOracleCoordinate
  dsimp only
  split_ifs
  · exact o.2.1.property.2 0
  · exact o.2.1.property.2 1

#print axioms stripe_oracle_coordinate_unit
#print axioms measurable_stripeOracleCoordinate
#print axioms stripe_oracle_score_single_coordinate
#print axioms stripe_oracle_coordinate_noAtoms

end
end GW.LEANFULLB
