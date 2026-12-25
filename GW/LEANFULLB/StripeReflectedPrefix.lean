import GW.LEANFULLB.StripeReflectedMoments

/-! Prefix indexing for the labeled reflected score. -/

open Classical Filter MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANG1 (visitPair visitPair_embedding)
open LEANH4 (LabeledObservation labeledObservationLaw)
open private stripeBaseMarkScore from GW.LEANFULLB.StripeMarkedPrefix
open private stripe_oracle_trial_levels from GW.LEANFULLB.StripeOraclePopulation
open private stripe_base_mark_cap abs_inv_le_of_lower from GW.LEANFULLB.StripeOracleEnvelope

/-- The reflected stripe chooses its second visit. Baseline rows use the
same coordinate rule as in the original orientation. -/
noncomputable def stripeReflectedOracleCoordinate (b : ℝ) (o : LabeledObservation) : ℝ :=
  if o.1 = true then (visitPair o.2.1).2 else stripeOracleCoordinate b o

theorem measurable_stripeReflectedOracleCoordinate (b : ℝ) :
    Measurable (stripeReflectedOracleCoordinate b) :=
  (measurable_snd.comp (visitPair_embedding.measurable.comp (measurable_fst.comp measurable_snd))).ite
    (measurable_fst (measurableSet_singleton true)) (measurable_stripeOracleCoordinate b)

theorem stripe_reflected_oracle_coordinate_unit (b : ℝ) (o : LabeledObservation) :
    stripeReflectedOracleCoordinate b o ∈ Ioo (0 : ℝ) 1 := by
  unfold stripeReflectedOracleCoordinate
  split_ifs
  · exact o.2.1.property.2 1
  · exact stripe_oracle_coordinate_unit b o

/-- Both visits in the reflected law avoid each deterministic cutoff. -/
theorem stripe_reflected_visits_avoid_ae (c : ℝ) :
    ∀ᵐ o : LabeledObservation ∂stripeReflectedLabeledLaw,
      (visitPair o.2.1).1 ≠ c ∧ (visitPair o.2.1).2 ≠ c := by
  let p (o : LabeledObservation) := visitPair o.2.1
  have hp : Measurable p := visitPair_embedding.measurable.comp (measurable_fst.comp measurable_snd)
  have hc := measurableSet_singleton c
  have hs : MeasurableSet {o : LabeledObservation | (p o).1 ≠ c ∧ (p o).2 ≠ c} :=
    (((measurable_fst.comp hp) hc).compl).inter (((measurable_snd.comp hp) hc).compl)
  apply (ae_map_iff measurable_stripeReflectLabeled.aemeasurable hs).mpr
  filter_upwards [stripe_labeled_visits_avoid_ae (1-c)] with o ho
  change (visitPair (stripeReflectLabeled o).2.1).1 ≠ c ∧
    (visitPair (stripeReflectLabeled o).2.1).2 ≠ c
  rw [stripe_reflect_labeled_pair]
  exact ⟨fun h => ho.2 (by dsimp [stripeReflectPair] at h; linarith),
    fun h => ho.1 (by dsimp [stripeReflectPair] at h; linarith)⟩

theorem stripe_reflected_oracle_coordinate_noAtoms (b : ℝ) :
    NoAtoms (stripeReflectedLabeledLaw.map (stripeReflectedOracleCoordinate b)) := by
  constructor
  intro c
  rw [Measure.map_apply (measurable_stripeReflectedOracleCoordinate b) (measurableSet_singleton c)]
  have hn : ∀ᵐ o : LabeledObservation ∂stripeReflectedLabeledLaw,
      stripeReflectedOracleCoordinate b o ≠ c := by
    filter_upwards [stripe_reflected_visits_avoid_ae c] with o ho
    unfold stripeReflectedOracleCoordinate stripeOracleCoordinate
    dsimp only
    split_ifs <;> first | exact ho.1 | exact ho.2
  simpa only [ae_iff, not_ne_iff, mem_preimage, mem_singleton_iff] using hn

/-- Restriction to a shorter prefix tests just the selected coordinate. -/
theorem stripe_reflected_oracle_single_coordinate {W : Set ℝ} {b : ℝ} (hb : 0 < b)
    (hW : ∀ t ∈ W, |t-1/2| ≤ b/4) (x c : ℝ) (o : LabeledObservation) :
    stripeReflectedOracleScore (W ∩ Iic c) b x o =
      if stripeReflectedOracleCoordinate b o ≤ c then stripeReflectedOracleScore W b x o else 0 := by
  rcases o with ⟨k,v,i⟩
  cases k
  · simpa [stripeReflectedOracleScore, stripeReflectedLocalScore, stripeReflectedOracleCoordinate,
      stripeLabeledOracleScore, stripeLabeledLocalScore] using
      stripe_oracle_score_single_coordinate hb hW x c (false,v,i)
  · by_cases h : (visitPair v).2 ≤ c <;> by_cases hv : (visitPair v).2 ∈ W <;>
      simp [stripeReflectedOracleScore, stripeReflectedOracleCoordinate, stripeReflectedLocalScore,
        stripeLabeledBaseScore, h, hv]

/-- The original cap works for the reflected scores at the same cutoff. -/
theorem eventual_stripe_reflected_oracle_full_cap {z : ℝ} (hz : 0 < z) :
    ∀ᶠ n : ℕ in atTop,
      let a := (z/2)*(logScale n)⁻¹
      let δ := (n : ℝ)^(-(1/5) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      ∀ᵐ o ∂stripeReflectedLabeledLaw,
        |stripeReflectedOracleScore (Ioc (1/2-a) (1/2+3*δ)) b (1/2-2*a) o| ≤ 4/b := by
  filter_upwards [eventual_stripe_oracle_geometry hz] with n hg
  dsimp only at hg ⊢
  let a := (z/2)*(logScale n)⁻¹
  let δ := (n : ℝ)^(-(1/5) : ℝ)
  let b := (n : ℝ)^(-(19/100) : ℝ)
  let W := Ioc (1/2-a) (1/2+3*δ)
  let x : ℝ := 1/2-2*a
  let w : ℝ → ℝ := fun t => (t+x)/2
  obtain ⟨ha, ha₁, hb, hb₁, hall⟩ := hg
  have hl : a+3*δ ∈ Icc a (a+3*δ) := ⟨le_add_of_nonneg_right (by dsimp [δ]; positivity), le_rfl⟩
  obtain ⟨hl₁, hW⟩ := hall _ hl
  have he : (1/2 : ℝ)-a+(a+3*δ) = 1/2+3*δ := by ring
  have hn (t : ℝ) (ht : t ∈ W) : |t-1/2| ≤ b/4 := (hW _ (by rwa [he])).1
  have hw (t : ℝ) (ht : t ∈ W) : w t ∈ Icc (1/4) (3/4) ∧ |t-w t| ≤ b/4 := by
    have ht' : t ∈ Ioc (1/2-a) (1/2-a+(a+3*δ)) := by rwa [he]
    obtain ⟨h₁, h₂, h₃⟩ := stripe_oracle_trial_levels ha.le ha₁ hl₁ ht'
    exact ⟨h₁, (abs_of_nonneg (sub_nonneg.mpr h₂)).trans_le (h₃.trans (hW _ ht').2)⟩
  filter_upwards [stripe_reflected_remote_distance_ae] with o hor
  rcases o with ⟨k,v,i⟩
  let p := visitPair v
  have hB : 0 < 4/b := by positivity
  change |stripeReflectedOracleScore W b x (k,v,i)| ≤ 4/b
  cases k
  · have hp : p.1 ≤ p.2 := (v.property.1 (by decide : (0 : Fin 2) < 1)).le
    simpa [stripeReflectedOracleScore, stripeLabeledBaseScore, stripeReflectedLocalScore, p, w] using
      stripe_base_mark_cap hb hb₁ hn hw hp i
  · have hremote : p.1 ≤ 1/8 := (hor rfl).2
    by_cases ht : p.2 ∈ W
    · have hlo : 1/2-a < p.2 := ht.1
      have ha' : a ≤ 1/16 := ha₁
      have hg₁ : 1/4 ≤ w p.2-p.1 := by dsimp only [w, x]; linarith
      have hg₂ : 1/4 ≤ 1-w p.2 := by linarith [(hw _ ht).1.2]
      have hsmall : (4/b)⁻¹ ≤ (1/4 : ℝ) := by rw [inv_div]; linarith
      simp [stripeReflectedOracleScore, stripeLabeledBaseScore, stripeReflectedLocalScore,
        show (visitPair v).2 ∈ W from ht]
      change |stripeReflectedOracleMark (w p.2) p i| ≤ 4/b
      fin_cases i
      · simpa [stripeReflectedOracleMark] using hB.le
      · simpa [stripeReflectedOracleMark, one_div] using abs_inv_le_of_lower hB (hsmall.trans hg₁)
      · simpa [stripeReflectedOracleMark, one_div] using abs_inv_le_of_lower hB (hsmall.trans hg₂)
    · have ht' : (visitPair v).2 ∉ W := ht
      simpa [stripeReflectedOracleScore, stripeLabeledBaseScore, stripeReflectedLocalScore, ht'] using hB.le

end GW.LEANFULLB
