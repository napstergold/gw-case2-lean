import GW.LEANFULLB.StripeOracleCoordinate

/-! Retained scores have a common cap under the labeled observation law. -/

open Classical Filter MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANG1 (visitPair visitPair_embedding Observation)
open LEANH4 (LabeledObservation labeledObservationLaw)
open LEANCEX (explicitStripe)
open LEANCEX2 (stripe_support)
open private explicit_stripe_density_ae stripeOracleMark stripe_oracle_trial_levels
  from GW.LEANFULLB.StripeOraclePopulation
open private stripeBaseMarkScore from GW.LEANFULLB.StripeMarkedPrefix

private theorem stripe_labeled_gap_ae :
    ∀ᵐ o : LabeledObservation ∂labeledObservationLaw,
      o.1 = true → 1/3 ≤ (visitPair o.2.1).2-(visitPair o.2.1).1 := by
  let S : Set (ℝ × ℝ) := {p | p.2-p.1 < 1/3}
  have hS : MeasurableSet S := measurableSet_lt (measurable_snd.sub measurable_fst) measurable_const
  let T : Set LabeledObservation := {o | o.1 = true ∧ visitPair o.2.1 ∈ S}
  have hT : MeasurableSet T :=
    (measurable_fst (measurableSet_singleton true)).inter
      ((visitPair_embedding.measurable.comp (measurable_fst.comp measurable_snd)) hS)
  have he : labeledObservationLaw T = 0 := by
    rw [← lintegral_indicator_one hT]
    change (∫⁻ o, T.indicator (fun _ => (1 : ℝ≥0∞)) o ∂labeledObservationLaw) = 0
    let q (k : Bool) (p : ℝ × ℝ) (_ : Fin 3) : ℝ≥0∞ :=
      if k = true then S.indicator (fun _ => 1) p else 0
    have hq (k : Bool) (i : Fin 3) : Measurable (fun p => q k p i) := by
      cases k
      · exact measurable_const
      · exact measurable_const.indicator hS
    have hz : ∀ᵐ p ∂explicitStripe, p ∉ S := by
      filter_upwards [explicit_stripe_density_ae] with p hp
      exact not_lt_of_ge (stripe_support hp).2.1.le
    rw [stripe_labeled_pair_lintegral (measurable_const.indicator hT) hq (by
      intro k v i
      by_cases hk : k = true <;> simp [T, q, hk, indicator_apply])]
    have hs : (∫⁻ p, ∑ i : Fin 3, ENNReal.ofReal (stripeTrueMarkMass p i) * q true p i
        ∂explicitStripe) = 0 := by
      rw [← lintegral_zero]
      apply lintegral_congr_ae
      filter_upwards [hz] with p hp
      simp [q, hp]
    rw [hs]
    simp [q]
  have hae : ∀ᵐ o ∂labeledObservationLaw, o ∉ T := by
    rw [ae_iff]
    simpa only [not_not, setOf_mem_eq] using he
  filter_upwards [hae] with o ho hk
  exact le_of_not_gt fun hp => ho ⟨hk, hp⟩

private theorem abs_inv_le_of_lower {B d : ℝ} (hB : 0 < B) (hd : B⁻¹ ≤ d) :
    |d⁻¹| ≤ B := by
  have hd₀ := (inv_pos.mpr hB).trans_le hd
  rw [abs_of_pos (inv_pos.mpr hd₀), inv_le_comm₀ hd₀ hB]
  exact hd

private theorem stripe_base_mark_cap {W : Set ℝ} {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1)
    (hW : ∀ t ∈ W, |t-1/2| ≤ b/4) {w : ℝ → ℝ}
    (hw : ∀ t ∈ W, w t ∈ Icc (1/4) (3/4) ∧ |t-w t| ≤ b/4)
    {p : ℝ × ℝ} (hp : p.1 ≤ p.2) (i : Fin 3) :
    |stripeBaseMarkScore W b w p i| ≤ 4/b := by
  have hB : 0 < 4/b := by positivity
  have hsmall : (4/b)⁻¹ ≤ (1/4 : ℝ) := by rw [inv_div]; linarith
  have hmid : (4/b)⁻¹ ≤ b/2 := by rw [inv_div]; linarith
  fin_cases i
  · change |(if p.1 ∈ W then (w p.1)⁻¹ else 0)| ≤ 4/b
    split_ifs with h
    · exact abs_inv_le_of_lower hB (hsmall.trans (hw _ h).1.1)
    · simpa only [abs_zero] using hB.le
  · change |(if p.1 ∈ W ∧ b ≤ |p.2-1/2| then -(p.2-w p.1)⁻¹ else 0) +
        (if p.2 ∈ W ∧ b ≤ |p.1-1/2| then (w p.2-p.1)⁻¹ else 0)| ≤ 4/b
    split_ifs with h₁ h₂ h₂
    · linarith [hW _ h₂.1, h₁.2]
    · rw [add_zero, abs_neg]
      have hg := stripe_retained_gap (hW _ h₁.1) h₁.2
      rw [abs_of_nonneg (sub_nonneg.mpr hp)] at hg
      exact abs_inv_le_of_lower hB (hmid.trans (by linarith [(abs_le.mp (hw _ h₁.1).2).1]))
    · rw [zero_add]
      have hg := stripe_retained_gap (hW _ h₂.1) h₂.2
      rw [abs_of_nonpos (sub_nonpos.mpr hp), neg_sub] at hg
      exact abs_inv_le_of_lower hB (hmid.trans (by linarith [(abs_le.mp (hw _ h₂.1).2).2]))
    · simpa only [add_zero, abs_zero] using hB.le
  · change |(if p.2 ∈ W then -(1-w p.2)⁻¹ else 0)| ≤ 4/b
    split_ifs with h
    · rw [abs_neg]
      exact abs_inv_le_of_lower hB (hsmall.trans (by linarith [(hw _ h).1.2]))
    · simpa only [abs_zero] using hB.le

/-- The fixed full-window weight has an almost-everywhere bound on the actual
labeled sample. Every smaller prefix inherits this bound. -/
theorem stripe_oracle_score_cap {W : Set ℝ} {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1)
    (hW : ∀ t ∈ W, |t-1/2| ≤ b/4) {x : ℝ}
    (hw : ∀ t ∈ W, (t+x)/2 ∈ Icc (1/4) (3/4) ∧ (t+x)/2 ≤ t ∧ t-(t+x)/2 ≤ b/4) :
    ∀ᵐ o ∂labeledObservationLaw, |stripeLabeledOracleScore W b x o| ≤ 4/b := by
  filter_upwards [stripe_labeled_gap_ae] with o hgap
  rcases o with ⟨k, v, i⟩
  let p := visitPair v
  cases k
  · have hp : p.1 ≤ p.2 := (v.property.1 (by decide : (0 : Fin 2) < 1)).le
    have hw' (t : ℝ) (ht : t ∈ W) : (t+x)/2 ∈ Icc (1/4) (3/4) ∧ |t-(t+x)/2| ≤ b/4 := by
      exact ⟨(hw t ht).1, (abs_of_nonneg (sub_nonneg.mpr (hw t ht).2.1)).trans_le (hw t ht).2.2⟩
    simpa [stripeLabeledOracleScore, stripeLabeledBaseScore, stripeLabeledLocalScore, p] using
      stripe_base_mark_cap hb hb₁ hW hw' hp i
  · have hg : 1/3 ≤ p.2-p.1 := hgap rfl
    have hB : 0 < 4/b := by positivity
    have hsmall : (4/b)⁻¹ ≤ (1/4 : ℝ) := by rw [inv_div]; linarith
    change |0 + (Prod.fst ⁻¹' W).indicator (fun p => stripeOracleMark x p i) p| ≤ 4/b
    rw [zero_add]
    by_cases h : p.1 ∈ W
    · rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' W from h)]
      fin_cases i
      · change |1/((p.1+x)/2)| ≤ 4/b
        rw [one_div]
        exact abs_inv_le_of_lower hB (hsmall.trans (hw _ h).1.1)
      · change |-(1/(p.2-(p.1+x)/2))| ≤ 4/b
        rw [abs_neg, one_div]
        exact abs_inv_le_of_lower hB (hsmall.trans (by linarith [(hw _ h).2.1]))
      · simpa [stripeOracleMark] using hB.le
    · rw [indicator_of_not_mem (show p ∉ Prod.fst ⁻¹' W from h), abs_zero]
      exact hB.le

/-- The cap applies to the full S9 window at the cutoff used by the paper. -/
theorem eventual_stripe_oracle_full_cap {z : ℝ} (hz : 0 < z) :
    ∀ᶠ n : ℕ in atTop,
      let a := (z/2)*(logScale n)⁻¹
      let δ := (n : ℝ)^(-(1/5) : ℝ)
      let b := (n : ℝ)^(-(19/100) : ℝ)
      ∀ᵐ o ∂labeledObservationLaw,
        |stripeLabeledOracleScore (Ioc (1/2-a) (1/2+3*δ)) b (1/2-2*a) o| ≤ 4/b := by
  filter_upwards [eventual_stripe_oracle_geometry hz] with n hg
  dsimp only at hg ⊢
  let a := (z/2)*(logScale n)⁻¹
  let δ := (n : ℝ)^(-(1/5) : ℝ)
  let b := (n : ℝ)^(-(19/100) : ℝ)
  obtain ⟨ha, ha₁, hb, hb₁, hall⟩ := hg
  have hl : a+3*δ ∈ Icc a (a+3*δ) := ⟨le_add_of_nonneg_right (by dsimp [δ]; positivity), le_rfl⟩
  obtain ⟨hl₁, hW⟩ := hall _ hl
  have he : (1/2 : ℝ)-a+(a+3*δ) = 1/2+3*δ := by ring
  rw [he] at hW
  apply stripe_oracle_score_cap hb hb₁ (fun t ht => (hW t ht).1)
  intro t ht
  have ht' : t ∈ Ioc (1/2-a) (1/2-a+(a+3*δ)) := by rwa [he]
  obtain ⟨h₁, h₂, h₃⟩ := stripe_oracle_trial_levels ha.le ha₁ hl₁ ht'
  exact ⟨h₁, h₂, h₃.trans (hW t ht).2⟩

#print axioms stripe_oracle_score_cap
#print axioms eventual_stripe_oracle_full_cap

end GW.LEANFULLB
