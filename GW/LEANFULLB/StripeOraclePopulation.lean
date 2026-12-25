import GW.LEANFULLB.StripeOracleMean
import GW.LEANFULLB.StripePrefixMass

/-! Population moments for a prefix of the actual labeled score. -/

open Classical MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANG1 (visitPair visitPair_embedding Observation)
open LEANH4 (LabeledObservation labeledObservationLaw)
open LEANCEX (explicitStripe explicitStripe_probability stripeWeight localBump)
open LEANCEX2 (stripeDensity stripe_support stripe_normalizer_pos stripe_oracle_prefix_drift)
open private stripeDensity_measurable oracle_mean_ge_tilt from GW.LEANCEX2.Design
open private integrable_stripe_score_of_second_moment measurable_stripeLabeledBaseScore
  from GW.LEANFULLB.StripeOracleMean

noncomputable section

private def stripeOracleMark (x : ℝ) (p : ℝ × ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then 1 / ((p.1+x)/2) else if i = 1 then -(1 / (p.2-(p.1+x)/2)) else 0

private theorem measurable_stripeOracleMark (x : ℝ) (i : Fin 3) :
    Measurable (fun p => stripeOracleMark x p i) := by
  have hw : Measurable (fun p : ℝ × ℝ => (p.1+x)/2) :=
    (measurable_fst.add_const x).div_const 2
  fin_cases i
  · exact measurable_const.div hw
  · exact (measurable_const.div (measurable_snd.sub hw)).neg
  · exact measurable_const

/-- The singular component pays only at the local first visit. -/
def stripeLabeledLocalScore (W : Set ℝ) (x : ℝ) (o : LabeledObservation) : ℝ :=
  if o.1 = true then (Prod.fst ⁻¹' W).indicator (fun p => stripeOracleMark x p o.2.2)
    (visitPair o.2.1) else 0

private theorem measurable_stripeLabeledLocalScore {W : Set ℝ} (hW : MeasurableSet W)
    (x : ℝ) : Measurable (stripeLabeledLocalScore W x) := by
  have hp : Measurable (fun o : Observation =>
      (Prod.fst ⁻¹' W).indicator (fun p => stripeOracleMark x p o.2) (visitPair o.1)) :=
    measurable_from_prod_countable fun i =>
      ((measurable_stripeOracleMark x i).indicator (measurable_fst hW)).comp visitPair_embedding.measurable
  exact (hp.comp measurable_snd).ite (measurable_fst (measurableSet_singleton true)) measurable_const

private theorem explicit_stripe_density_ae : ∀ᵐ p ∂explicitStripe, stripeDensity p ≠ 0 := by
  change ∀ᵐ p ∂(volume.prod volume).withDensity (fun p => ENNReal.ofReal (stripeDensity p)), _
  rw [ae_withDensity_iff stripeDensity_measurable.ennreal_ofReal]
  filter_upwards with p hp hz
  simp [hz] at hp

/-- The singular-component second moment after sampling the true mark. -/
theorem stripe_labeled_local_second_moment {a l x : ℝ}
    (ha : 0 ≤ a) (hal : a ≤ l) (ha₀ : a ≤ 1/16) (hl₀ : l-a ≤ 1/16)
    (hx : x ∈ Icc (3/8) (1/2)) :
    let W := Ioc (1/2-a) (1/2-a+l)
    (∫⁻ o, ENNReal.ofReal (stripeLabeledLocalScore W x o ^ 2) ∂labeledObservationLaw) ≤
      36 * ENNReal.ofReal (20 * l ^ (1/10 : ℝ) / (∫ t, stripeWeight localBump t)) := by
  dsimp only
  let W := Ioc (1/2-a) (1/2-a+l)
  let S : Set (ℝ × ℝ) := Prod.fst ⁻¹' W
  let q := fun (k : Bool) (p : ℝ × ℝ) (i : Fin 3) =>
    if k = true then S.indicator (fun p => ENNReal.ofReal (stripeOracleMark x p i ^ 2)) p else 0
  have hS : MeasurableSet S := measurable_fst measurableSet_Ioc
  have hq (k : Bool) (i : Fin 3) : Measurable (fun p => q k p i) := by
    cases k
    · simp [q]
    · exact ((measurable_stripeOracleMark x i).pow_const 2).ennreal_ofReal.indicator hS
  have hg := measurable_stripeLabeledLocalScore (W := W) measurableSet_Ioc x
  rw [stripe_labeled_pair_lintegral (hg.pow_const 2).ennreal_ofReal hq]
  · have hz : (∫⁻ p, ∑ i, ENNReal.ofReal (stripeTrueMarkMass p i) * q false p i
        ∂LEANCEX2.triangleMeasure) = 0 := by simp [q]
    rw [hz, zero_add]
    have he :
        (∫⁻ p, ∑ i, ENNReal.ofReal (stripeTrueMarkMass p i) * q true p i ∂explicitStripe) =
          ∫⁻ p in S, ENNReal.ofReal (p.1 * (1/((p.1+x)/2))^2 +
            (p.2-p.1) * (1/(p.2-(p.1+x)/2))^2) ∂explicitStripe := by
      rw [← lintegral_indicator hS]
      apply lintegral_congr_ae
      filter_upwards [explicit_stripe_density_ae] with p hp
      have ⟨ht, hgap, _, _⟩ := stripe_support hp
      by_cases hs : p ∈ S
      · simp [Fin.sum_univ_three, q, stripeTrueMarkMass, stripeOracleMark, hs, ENNReal.ofReal_add,
          ← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (by linarith : 0 ≤ p.2-p.1),
          mul_nonneg, sq_nonneg, ht.le, show 0 ≤ p.2-p.1 by linarith]
      · simp [q, hs]
    rw [he]
    exact (mul_le_mul_left' (stripe_prefix_second_moment ha hal ha₀ hl₀ hx) _).trans
      (mul_le_of_le_one_left' (by norm_num : ENNReal.ofReal (2/3 : ℝ) ≤ 1))
  · intro k v i
    change ENNReal.ofReal ((if k = true then S.indicator (fun p => stripeOracleMark x p i)
      (visitPair v) else 0) ^ 2) = q k (visitPair v) i
    by_cases hk : k = true <;> by_cases hs : visitPair v ∈ S <;> simp [q, hk, hs]

/-- The singular component retains its positive prefix drift under the
actual observation law, with the mixture weight (2/3). -/
theorem stripe_labeled_local_mean_lower {a l : ℝ}
    (ha : 0 < a) (hal : a ≤ l) (ha₀ : a ≤ 1/16) (hl₀ : l-a ≤ 1/16) :
    let W := Ioc (1/2-a) (1/2-a+l)
    (2/3 : ℝ) * ((l * l ^ (1/10 : ℝ))/8 / (∫ t, stripeWeight localBump t)) ≤
      ∫ o, stripeLabeledLocalScore W (1/2-2*a) o ∂labeledObservationLaw := by
  dsimp only
  let W := Ioc (1/2-a) (1/2-a+l)
  let S : Set (ℝ × ℝ) := Prod.fst ⁻¹' W
  let x : ℝ := 1/2-2*a
  let q := fun (k : Bool) (p : ℝ × ℝ) (i : Fin 3) =>
    if k = true then S.indicator (fun p => stripeOracleMark x p i) p else 0
  let f : ℝ × ℝ → ℝ := fun p =>
    p.1/((p.1+x)/2) - (p.2-p.1)/(p.2-(p.1+x)/2)
  have hS : MeasurableSet S := measurable_fst measurableSet_Ioc
  have hq (k : Bool) (i : Fin 3) : Measurable (fun p => q k p i) := by
    cases k
    · simp [q]
    · exact (measurable_stripeOracleMark x i).indicator hS
  have hg := measurable_stripeLabeledLocalScore (W := W) measurableSet_Ioc x
  have hx : x ∈ Icc (3/8) (1/2) := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hgi := integrable_stripe_score_of_second_moment hg
    ((stripe_labeled_local_second_moment ha.le hal ha₀ hl₀ hx).trans_lt
      (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top))
  rw [stripe_labeled_pair_integral hg hgi hq (fun _ _ _ => rfl)]
  have he (p : ℝ × ℝ) : ∑ i, stripeTrueMarkMass p i * q true p i = S.indicator f p := by
    by_cases hp : p ∈ S
    · simp [Fin.sum_univ_three, q, hp, f, stripeTrueMarkMass, stripeOracleMark, div_eq_mul_inv]
      ring
    · simp [q, hp]
  simp_rw [he]
  simp only [q, Bool.false_eq_true, if_false, mul_zero, Finset.sum_const_zero, integral_zero, zero_add]
  rw [integral_indicator hS]
  have hfm : Measurable f := by
    have hw : Measurable (fun p : ℝ × ℝ => (p.1+x)/2) :=
      (measurable_fst.add_const x).div_const 2
    exact (measurable_fst.div hw).sub ((measurable_snd.sub measurable_fst).div (measurable_snd.sub hw))
  have hf : ∀ᵐ p ∂explicitStripe.restrict S, 0 ≤ f p ∧ ‖f p‖ ≤ 6 := by
    filter_upwards [ae_restrict_mem (μ := explicitStripe) hS, ae_restrict_of_ae explicit_stripe_density_ae]
      with p hp hn
    change 1/2-a < p.1 ∧ p.1 ≤ 1/2-a+l at hp
    have ⟨ht, hgap, hu, hur⟩ := stripe_support hn
    let w := (p.1+x)/2
    have hw : 1/6 ≤ w := by dsimp [w, x]; linarith [hp.1]
    have hw₀ : 0 < w := by linarith
    have hwu : w < p.2 := by dsimp [w, x]; linarith [hp.2]
    have htw : 0 ≤ p.1-w := by dsimp [w, x]; linarith [hp.1]
    have h₁ : w ≤ 1 := by linarith
    have hmean := htw.trans (oracle_mean_ge_tilt htw hw₀ h₁ hwu)
    refine ⟨hmean, ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hmean]
    refine (sub_le_self _ (div_nonneg (by linarith) (sub_nonneg.mpr hwu.le))).trans ?_
    rw [div_le_iff₀ hw₀]
    linarith
  letI : IsProbabilityMeasure explicitStripe := explicitStripe_probability
  have hfi : IntegrableOn f S explicitStripe :=
    (integrable_const (6 : ℝ)).mono' hfm.aestronglyMeasurable (hf.mono fun _ hp => hp.2)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hd := stripe_oracle_prefix_drift ha hal ha₀ hl₀
  change ENNReal.ofReal _ ≤ ∫⁻ p in S, ENNReal.ofReal (f p) ∂explicitStripe at hd
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (hf.mono fun _ hp => hp.1)] at hd
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (hf.mono fun _ hp => hp.1))).1 hd

/-- The retained oracle score with the true remote partners and the chosen
prefix tilted toward the trial level. -/
def stripeLabeledOracleScore (W : Set ℝ) (b x : ℝ) (o : LabeledObservation) : ℝ :=
  stripeLabeledBaseScore W b (fun t => (t+x)/2) o + stripeLabeledLocalScore W x o

theorem measurable_stripeLabeledOracleScore {W : Set ℝ} (hW : MeasurableSet W) (b x : ℝ) :
    Measurable (stripeLabeledOracleScore W b x) :=
  (measurable_stripeLabeledBaseScore hW b ((measurable_id.add_const x).div_const 2)).add
    (measurable_stripeLabeledLocalScore hW x)

private theorem stripe_oracle_trial_levels {a l t : ℝ} (ha : 0 ≤ a) (ha₀ : a ≤ 1/16)
    (hl₀ : l-a ≤ 1/16) (ht : t ∈ Ioc (1/2-a) (1/2-a+l)) :
    let x : ℝ := 1/2-2*a
    let w := (t+x)/2
    w ∈ Icc (1/4) (3/4) ∧ w ≤ t ∧ t-w ≤ (t-x)/2 := by
  change 1/2-a < t ∧ t ≤ 1/2-a+l at ht
  exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
    by linarith [ht.1], le_of_eq (by ring)⟩

/-- Both labels on the same prefix give the sum of their second moments. -/
theorem stripe_labeled_oracle_second_moment {a l b : ℝ}
    (ha : 0 ≤ a) (hal : a ≤ l) (ha₀ : a ≤ 1/16) (hl₀ : l-a ≤ 1/16)
    (hb : 0 < b) (hb₁ : b ≤ 1)
    (hW : ∀ t ∈ Ioc (1/2-a) (1/2-a+l), |t-1/2| ≤ b/4)
    (hw : ∀ t ∈ Ioc (1/2-a) (1/2-a+l), (t-(1/2-2*a))/2 ≤ b/4) :
    let W := Ioc (1/2-a) (1/2-a+l)
    (∫⁻ o, ENNReal.ofReal (stripeLabeledOracleScore W b (1/2-2*a) o ^ 2)
      ∂labeledObservationLaw) ≤
      ENNReal.ofReal (l*(32+8*Real.log (1/(b/2)))) +
        36 * ENNReal.ofReal (20 * l ^ (1/10 : ℝ) / (∫ t, stripeWeight localBump t)) := by
  dsimp only
  let W := Ioc (1/2-a) (1/2-a+l)
  let x : ℝ := 1/2-2*a
  let w : ℝ → ℝ := fun t => (t+x)/2
  have hx : x ∈ Icc (3/8) (1/2) := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hwm : Measurable w := (measurable_id.add_const x).div_const 2
  have hlevels (t : ℝ) (ht : t ∈ W) : w t ∈ Icc (1/4) (3/4) ∧ |t-w t| ≤ b/4 := by
    obtain ⟨hlevel, hlow, hhigh⟩ := stripe_oracle_trial_levels ha ha₀ hl₀ ht
    rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
    exact ⟨hlevel, hhigh.trans (hw t ht)⟩
  have hbase := stripe_labeled_base_second_moment (show 1/2-a ≤ 1/2-a+l by linarith)
    hb hb₁ hwm hW hlevels
  have hloc := stripe_labeled_local_second_moment ha hal ha₀ hl₀ hx
  rw [show 1/2-a+l-(1/2-a) = l by ring] at hbase
  have he (o : LabeledObservation) :
      ENNReal.ofReal (stripeLabeledOracleScore W b x o ^ 2) =
        ENNReal.ofReal (stripeLabeledBaseScore W b w o ^ 2) +
          ENNReal.ofReal (stripeLabeledLocalScore W x o ^ 2) := by
    cases h : o.1 <;> simp [stripeLabeledOracleScore, stripeLabeledBaseScore, stripeLabeledLocalScore, h, w]
  rw [lintegral_congr he, lintegral_add_right _
    ((measurable_stripeLabeledLocalScore measurableSet_Ioc x).pow_const 2).ennreal_ofReal]
  exact add_le_add hbase hloc

theorem stripe_labeled_oracle_mean_lower {a l b : ℝ}
    (ha : 0 < a) (hal : a ≤ l) (ha₀ : a ≤ 1/16) (hl₀ : l-a ≤ 1/16)
    (hb : 0 < b) (hb₁ : b ≤ 1)
    (hW : ∀ t ∈ Ioc (1/2-a) (1/2-a+l), |t-1/2| ≤ b/4)
    (hw : ∀ t ∈ Ioc (1/2-a) (1/2-a+l), (t-(1/2-2*a))/2 ≤ b/4) :
    let W := Ioc (1/2-a) (1/2-a+l)
    (2/3 : ℝ) * ((l * l ^ (1/10 : ℝ))/8 / (∫ t, stripeWeight localBump t)) - 2*b*l ≤
      ∫ o, stripeLabeledOracleScore W b (1/2-2*a) o ∂labeledObservationLaw := by
  dsimp only
  let W := Ioc (1/2-a) (1/2-a+l)
  let x : ℝ := 1/2-2*a
  let w : ℝ → ℝ := fun t => (t+x)/2
  have hac : 1/2-a ≤ 1/2-a+l := by linarith
  have hx : x ∈ Icc (3/8) (1/2) := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hwm : Measurable w := (measurable_id.add_const x).div_const 2
  have hlevels (t : ℝ) (ht : t ∈ W) :
      w t ∈ Icc (1/4) (3/4) ∧ w t ≤ t ∧ t-w t ≤ b/4 := by
    obtain ⟨hw₁, hw₂, hw₃⟩ := stripe_oracle_trial_levels ha.le ha₀ hl₀ ht
    exact ⟨hw₁, hw₂, hw₃.trans (hw t ht)⟩
  have hbase := stripe_labeled_base_mean_lower hac hb hb₁ hwm hW hlevels
  have hloc := stripe_labeled_local_mean_lower ha hal ha₀ hl₀
  have hbase₂ := stripe_labeled_base_second_moment hac hb hb₁ hwm hW (fun t ht =>
    ⟨(hlevels t ht).1, by simpa only [abs_of_nonneg (sub_nonneg.mpr (hlevels t ht).2.1)]
                         using (hlevels t ht).2.2⟩)
  have hbi := integrable_stripe_score_of_second_moment
    (measurable_stripeLabeledBaseScore measurableSet_Ioc b hwm) (hbase₂.trans_lt ENNReal.ofReal_lt_top)
  have hli := integrable_stripe_score_of_second_moment
    (measurable_stripeLabeledLocalScore measurableSet_Ioc x)
    ((stripe_labeled_local_second_moment ha.le hal ha₀ hl₀ hx).trans_lt
      (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top))
  rw [show 1/2-a+l-(1/2-a) = l by ring] at hbase
  change _ ≤ ∫ o, stripeLabeledBaseScore W b w o + stripeLabeledLocalScore W x o ∂labeledObservationLaw
  rw [integral_add hbi hli]
  linarith [add_le_add hbase hloc]

#print axioms stripe_labeled_local_second_moment
#print axioms stripe_labeled_local_mean_lower
#print axioms measurable_stripeLabeledOracleScore
#print axioms stripe_labeled_oracle_second_moment
#print axioms stripe_labeled_oracle_mean_lower

end
end GW.LEANFULLB
