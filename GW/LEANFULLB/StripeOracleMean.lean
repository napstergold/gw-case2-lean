import GW.LEANFULLB.StripeMarkedPrefix

/-! Signed expectations under the labeled experiment in ESM S9. -/

open Classical MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANG1 (visitPair visitPair_embedding Observation)
open LEANH4 (LabeledObservation labeledObservationLaw)
open LEANCEX (explicitStripe)
open LEANCEX2 (triangle triangleMeasure stripeDensity stripe_support)
open private triangle_measurable stripeDensity_measurable from GW.LEANCEX2.Design
open private stripeBaseMarkScore measurable_stripeBaseMarkScore stripeTrueMarkMass_measurable
  from GW.LEANFULLB.StripeMarkedPrefix

noncomputable section

private theorem stripe_triangle_ae : ∀ᵐ p ∂triangleMeasure, p ∈ triangle :=
  ae_restrict_mem triangle_measurable

private theorem explicit_stripe_triangle_ae : ∀ᵐ p ∂explicitStripe, p ∈ triangle := by
  change ∀ᵐ p ∂(volume.prod volume).withDensity (fun p => ENNReal.ofReal (stripeDensity p)),
    p ∈ triangle
  rw [ae_withDensity_iff stripeDensity_measurable.ennreal_ofReal]
  filter_upwards with p hp
  have hn : stripeDensity p ≠ 0 := by
    intro hz
    simp [hz] at hp
  obtain ⟨ht, hgap, hu, _⟩ := stripe_support hn
  exact ⟨ht, by linarith, hu⟩

private theorem stripeTrueMarkMass_nonneg {p : ℝ × ℝ} (hp : p ∈ triangle) (i : Fin 3) :
    0 ≤ stripeTrueMarkMass p i := by
  change 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1 at hp
  fin_cases i <;> simp [stripeTrueMarkMass] <;> linarith [hp.1, hp.2.1, hp.2.2]

private def stripeConditionalPart (q : (ℝ × ℝ) → Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ i, stripeTrueMarkMass p i * max (q p i) 0

private theorem stripeConditionalPart_measurable {q : (ℝ × ℝ) → Fin 3 → ℝ}
    (hq : ∀ i, Measurable (fun p => q p i)) : Measurable (stripeConditionalPart q) :=
  Finset.measurable_sum _ fun i _ =>
    (stripeTrueMarkMass_measurable i).mul ((hq i).max measurable_const)

private theorem stripeConditionalPart_nonneg {q : (ℝ × ℝ) → Fin 3 → ℝ}
    {p : ℝ × ℝ} (hp : p ∈ triangle) : 0 ≤ stripeConditionalPart q p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (stripeTrueMarkMass_nonneg hp i) (le_max_right _ _)

private theorem ofReal_max_zero (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, ENNReal.ofReal_eq_zero.mpr h, ENNReal.ofReal_zero]

private theorem stripe_conditional_part_lintegral {μ : Measure (ℝ × ℝ)}
    (hμ : ∀ᵐ p ∂μ, p ∈ triangle) (q : (ℝ × ℝ) → Fin 3 → ℝ) :
    (∫⁻ p, ∑ i, ENNReal.ofReal (stripeTrueMarkMass p i) * ENNReal.ofReal (q p i) ∂μ) =
      ∫⁻ p, ENNReal.ofReal (stripeConditionalPart q p) ∂μ := by
  apply lintegral_congr_ae
  filter_upwards [hμ] with p hp
  rw [stripeConditionalPart, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_mul (stripeTrueMarkMass_nonneg hp i), ofReal_max_zero]
  · exact fun i _ => mul_nonneg (stripeTrueMarkMass_nonneg hp i) (le_max_right _ _)

private theorem stripe_labeled_positive_integral {g : LabeledObservation → ℝ} (hg : Measurable g)
    (hgi : Integrable g labeledObservationLaw)
    {q : Bool → (ℝ × ℝ) → Fin 3 → ℝ} (hq : ∀ b i, Measurable (fun p => q b p i))
    (he : ∀ b v i, g (b, v, i) = q b (visitPair v) i) :
    (∫ o, max (g o) 0 ∂labeledObservationLaw) =
      (2/3 : ℝ) * ((∫ p, stripeConditionalPart (q false) p ∂triangleMeasure) +
        (∫ p, stripeConditionalPart (q true) p ∂explicitStripe)) ∧
      Integrable (stripeConditionalPart (q false)) triangleMeasure ∧
      Integrable (stripeConditionalPart (q true)) explicitStripe := by
  let f := stripeConditionalPart (q false)
  let k := stripeConditionalPart (q true)
  have hfn : 0 ≤ᵐ[triangleMeasure] f := stripe_triangle_ae.mono fun _ hp =>
    stripeConditionalPart_nonneg hp
  have hkn : 0 ≤ᵐ[explicitStripe] k := explicit_stripe_triangle_ae.mono fun _ hp =>
    stripeConditionalPart_nonneg hp
  have hf : AEStronglyMeasurable f triangleMeasure :=
    (stripeConditionalPart_measurable (hq false)).aestronglyMeasurable
  have hk : AEStronglyMeasurable k explicitStripe :=
    (stripeConditionalPart_measurable (hq true)).aestronglyMeasurable
  have hgn : 0 ≤ᵐ[labeledObservationLaw] fun o => max (g o) 0 :=
    ae_of_all _ fun _ => le_max_right _ _
  have hgiPos : Integrable (fun o => max (g o) 0) labeledObservationLaw := hgi.sup (integrable_const 0)
  have hsplit :
      (∫⁻ o, ENNReal.ofReal (max (g o) 0) ∂labeledObservationLaw) =
        ENNReal.ofReal (2/3 : ℝ) * ((∫⁻ p, ENNReal.ofReal (f p) ∂triangleMeasure) +
          (∫⁻ p, ENNReal.ofReal (k p) ∂explicitStripe)) := by
    simp only [ofReal_max_zero]
    rw [stripe_labeled_pair_lintegral hg.ennreal_ofReal
      (fun b i => (hq b i).ennreal_ofReal) (fun b v i => congrArg ENNReal.ofReal (he b v i)),
      stripe_conditional_part_lintegral stripe_triangle_ae,
      stripe_conditional_part_lintegral explicit_stripe_triangle_ae]
  have hfin := (hasFiniteIntegral_iff_ofReal hgn).mp hgiPos.hasFiniteIntegral
  rw [hsplit] at hfin
  have hsum := ENNReal.lt_top_of_mul_ne_top_right hfin.ne
    (by norm_num : ENNReal.ofReal (2/3 : ℝ) ≠ 0)
  have hff := lt_of_le_of_lt le_self_add hsum
  have hkf := lt_of_le_of_lt le_add_self hsum
  refine ⟨?_, ⟨hf, (hasFiniteIntegral_iff_ofReal hfn).2 hff⟩,
    ⟨hk, (hasFiniteIntegral_iff_ofReal hkn).2 hkf⟩⟩
  rw [integral_eq_lintegral_of_nonneg_ae hgn hgiPos.1, hsplit,
    integral_eq_lintegral_of_nonneg_ae hfn hf, integral_eq_lintegral_of_nonneg_ae hkn hk,
    ENNReal.toReal_mul, ENNReal.toReal_add hff.ne hkf.ne,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2/3)]

private theorem stripe_conditional_part_sub_eq (q : (ℝ × ℝ) → Fin 3 → ℝ) (p : ℝ × ℝ) :
    stripeConditionalPart q p - stripeConditionalPart (fun p i => -q p i) p =
      ∑ i, stripeTrueMarkMass p i * q p i := by
  unfold stripeConditionalPart
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_sub]
  congr 1
  rcases le_total 0 (q p i) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- A signed row score is averaged over its three marks with the true
cell masses, then integrated over the two weighted pair laws. -/
theorem stripe_labeled_pair_integral {g : LabeledObservation → ℝ} (hg : Measurable g)
    (hgi : Integrable g labeledObservationLaw)
    {q : Bool → (ℝ × ℝ) → Fin 3 → ℝ} (hq : ∀ b i, Measurable (fun p => q b p i))
    (he : ∀ b v i, g (b, v, i) = q b (visitPair v) i) :
    (∫ o, g o ∂labeledObservationLaw) =
      (2/3 : ℝ) * ((∫ p, ∑ i, stripeTrueMarkMass p i * q false p i ∂triangleMeasure) +
        (∫ p, ∑ i, stripeTrueMarkMass p i * q true p i ∂explicitStripe)) := by
  obtain ⟨hp, hpf, hpt⟩ := stripe_labeled_positive_integral hg hgi hq he
  obtain ⟨hm, hmf, hmt⟩ := stripe_labeled_positive_integral hg.neg hgi.neg
    (q := fun b p i => -q b p i) (fun b i => (hq b i).neg)
    (fun b v i => congrArg Neg.neg (he b v i))
  have hpg : Integrable (fun o => max (g o) 0) labeledObservationLaw := hgi.sup (integrable_const 0)
  have hmg : Integrable (fun o => max (-g o) 0) labeledObservationLaw := hgi.neg.sup (integrable_const 0)
  have hs (o : LabeledObservation) : max (g o) 0 - max (-g o) 0 = g o := by
    rcases le_total 0 (g o) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  simp_rw [← stripe_conditional_part_sub_eq, integral_sub hpf hmf, integral_sub hpt hmt]
  rw [show g = (fun o => max (g o) 0 - max (-g o) 0) from (funext hs).symm,
    integral_sub hpg hmg, hp, hm]
  ring

private theorem measurable_stripeLabeledBaseScore {W : Set ℝ} (hW : MeasurableSet W)
    (b : ℝ) {w : ℝ → ℝ} (hw : Measurable w) : Measurable (stripeLabeledBaseScore W b w) := by
  have hpair : Measurable (fun o : Observation => stripeBaseMarkScore W b w (visitPair o.1) o.2) :=
    measurable_from_prod_countable fun i =>
      (measurable_stripeBaseMarkScore hW b hw i).comp visitPair_embedding.measurable
  exact (hpair.comp measurable_snd).ite (measurable_fst (measurableSet_singleton false)) measurable_const

private theorem integrable_stripe_score_of_second_moment {g : LabeledObservation → ℝ}
    (hg : Measurable g)
    (h : (∫⁻ o, ENNReal.ofReal (g o ^ 2) ∂labeledObservationLaw) < ∞) :
    Integrable g labeledObservationLaw := by
  refine ⟨hg.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine (lintegral_mono (g := fun o => ENNReal.ofReal (g o ^ 2) + 1) ?_).trans_lt ?_
  · intro o
    change ENNReal.ofReal ‖g o‖ ≤ ENNReal.ofReal (g o ^ 2) + 1
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sq_nonneg (g o)) zero_le_one, Real.norm_eq_abs]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total 0 (g o) with hp | hp
    · rw [abs_of_nonneg hp]; nlinarith [sq_nonneg (g o - 1)]
    · rw [abs_of_nonpos hp]; nlinarith [sq_nonneg (g o + 1)]
  · rw [lintegral_add_right _ measurable_const, lintegral_const]
    exact ENNReal.add_lt_top.mpr ⟨h, by simp⟩

/-- The baseline truncation loss under the marked law is at most
`2 b` times the prefix length. -/
theorem stripe_labeled_base_mean_lower {a c b : ℝ} (hac : a ≤ c) (hb : 0 < b) (hb₁ : b ≤ 1)
    {w : ℝ → ℝ} (hwm : Measurable w)
    (hW : ∀ t ∈ Ioc a c, |t - 1/2| ≤ b/4)
    (hw : ∀ t ∈ Ioc a c, w t ∈ Icc (1/4) (3/4) ∧ w t ≤ t ∧ t-w t ≤ b/4) :
    -(2*b*(c-a)) ≤ ∫ o, stripeLabeledBaseScore (Ioc a c) b w o ∂labeledObservationLaw := by
  let W := Ioc a c
  let q := fun (k : Bool) p i => if k = false then stripeBaseMarkScore W b w p i else 0
  have hg := measurable_stripeLabeledBaseScore (W := W) measurableSet_Ioc b hwm
  have h₂ := stripe_labeled_base_second_moment hac hb hb₁ hwm hW
    (fun t ht => ⟨(hw t ht).1, by rw [abs_of_nonneg (sub_nonneg.mpr (hw t ht).2.1)]; exact (hw t ht).2.2⟩)
  have hgi := integrable_stripe_score_of_second_moment hg (h₂.trans_lt ENNReal.ofReal_lt_top)
  have hq (k : Bool) (i : Fin 3) : Measurable (fun p => q k p i) := by
    cases k
    · exact measurable_stripeBaseMarkScore measurableSet_Ioc b hwm i
    · simp [q]
  rw [stripe_labeled_pair_integral hg hgi hq (fun _ _ _ => rfl)]
  have he (p : ℝ × ℝ) : ∑ i, stripeTrueMarkMass p i * q false p i = stripeBaseOracleMean W b w p := by
    simp [Fin.sum_univ_three, q, stripeTrueMarkMass, stripeBaseMarkScore, stripeBaseOracleMean]
    ring
  simp_rw [he]
  simp only [q, Bool.true_eq_false, if_false, mul_zero, Finset.sum_const_zero, integral_zero, add_zero]
  have hmean := stripe_base_oracle_mean_lower hac hb hwm hW hw
  have hcost : 0 ≤ 2*b*(c-a) := mul_nonneg (by positivity) (sub_nonneg.mpr hac)
  linarith

#print axioms stripe_labeled_pair_integral
#print axioms stripe_labeled_base_mean_lower

end
end GW.LEANFULLB
