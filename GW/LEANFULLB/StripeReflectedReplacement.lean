import GW.LEANFULLB.StripeReflectedConcentration

/-! Replace the true partner by its fitted value in a reflected score. -/

open Classical Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANG1 (fits visitPair)
open LEANG3 (Except)
open LEANH4 (LabeledObservation)
open LEANCEX (stripeWeight localBump)
open LEANCEX2 (stripe_normalizer_pos)
open private reciprocal_replacement_square from GW.LEANFULLB.StripeReplacementEnvelope
open private stripe_replacement_scale_geometry from GW.LEANFULLB.StripeReplacementFitting
open private measurable_stripeLabeledBaseScore from GW.LEANFULLB.StripeOracleMean
open private stripe_oracle_trial_levels from GW.LEANFULLB.StripeOraclePopulation
open private stripe_replacement_mean_small from GW.LEANFULLB.StripeReplacementBudget
open private stripe_replacement_threshold_slack from GW.LEANFULLB.StripeFittedDrift

noncomputable section

/-- On the reflected stripe only the middle mark uses the fitted partner. -/
def stripeReflectedFittedScore (W : Set ℝ) (b x : ℝ) (F : ℝ → ℝ) (o : LabeledObservation) : ℝ :=
  let p := visitPair o.2.1
  if o.1 = false then stripeFittedScore W b x F o
  else if o.2.2 = 1 then
    if p.2 ∈ W then ((p.2+x)/2-F p.1)⁻¹ else 0
  else stripeReflectedLocalScore W x o

/-- A common nonnegative bound for all fits, with the tighter error on
singular rows and the coarse error on baseline rows. -/
def stripeReflectedReplacementEnvelope (W : Set ℝ) (b x D E : ℝ) (o : LabeledObservation) : ℝ :=
  2*(if o.1 = true then E else D)*(stripeReflectedOracleScore W b x o)^2

theorem measurable_stripeReflectedReplacementEnvelope {W : Set ℝ}
    (hW : MeasurableSet W) (b x D E : ℝ) : Measurable (stripeReflectedReplacementEnvelope W b x D E) :=
  (Measurable.const_mul (measurable_const.ite (measurable_fst (measurableSet_singleton true))
    measurable_const) 2).mul ((measurable_stripeReflectedOracleScore hW b x).pow_const 2)

theorem stripe_reflected_replacement_envelope_nonneg {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (W : Set ℝ) (b x : ℝ) (o : LabeledObservation) : 0 ≤ stripeReflectedReplacementEnvelope W b x D E o := by
  unfold stripeReflectedReplacementEnvelope
  exact mul_nonneg (mul_nonneg (by norm_num) (by split_ifs <;> assumption)) (sq_nonneg _)

/-- A smaller prefix can only remove a row's nonnegative correction. -/
theorem stripe_reflected_replacement_prefix_le {W : Set ℝ} {b D E : ℝ}
    (hb : 0 < b) (hW : ∀ t ∈ W, |t-1/2| ≤ b/4) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (x c : ℝ) (o : LabeledObservation) :
    stripeReflectedReplacementEnvelope (W ∩ Iic c) b x D E o ≤
      stripeReflectedReplacementEnvelope W b x D E o := by
  unfold stripeReflectedReplacementEnvelope
  rw [stripe_reflected_oracle_single_coordinate hb hW]
  by_cases h : stripeReflectedOracleCoordinate b o ≤ c
  · rw [if_pos h]
  · rw [if_neg h, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    exact stripe_reflected_replacement_envelope_nonneg hD hE W b x o

/-- The correction at the first visit is controlled by the fitted error in
the initial band. All baseline terms use the previous correction. -/
theorem stripe_reflected_fitted_score_error {W : Set ℝ} {b x D E : ℝ} {F : ℝ → ℝ}
    (hb : 0 < b) (hD₀ : 0 ≤ D) (hE₀ : 0 ≤ E) (hD : D ≤ b/8) (hE : E ≤ 1/8)
    (hW : ∀ t ∈ W, |t-1/2| ≤ b/4)
    (hw : ∀ t ∈ W, |(t+x)/2-t| ≤ b/4 ∧ (t+x)/2 ∈ Icc (3/8) (5/8))
    (hF : ∀ t ∈ Ioo (0 : ℝ) 1, |F t-t| ≤ D)
    (o : LabeledObservation)
    (hremote : o.1 = true → (visitPair o.2.1).2 ∈ W →
      (visitPair o.2.1).1 ≤ 1/8 ∧ |F (visitPair o.2.1).1-(visitPair o.2.1).1| ≤ E) :
    |stripeReflectedFittedScore W b x F o - stripeReflectedOracleScore W b x o| ≤
      stripeReflectedReplacementEnvelope W b x D E o := by
  obtain ⟨k,v,i⟩ := o
  let p := visitPair v
  let w := (p.2+x)/2
  cases k
  · have h := stripe_fitted_score_error hb hD₀ hE₀ hD hE hW
      (fun t ht => ⟨(hw t ht).1,(hw t ht).2.2⟩) hF (false,v,i) (by simp)
    simpa [stripeReflectedFittedScore, stripeReflectedOracleScore, stripeReflectedLocalScore,
      stripeReflectedReplacementEnvelope, stripeReplacementEnvelope, stripeLabeledOracleScore,
      stripeLabeledLocalScore] using h
  · by_cases hi : i = 1
    · subst i
      by_cases ht : p.2 ∈ W
      · have ⟨hp,hfit⟩ := hremote rfl ht
        change p.1 ≤ 1/8 at hp
        have hwlo : (3/8 : ℝ) ≤ w := (hw _ ht).2.1
        have hq : 1/4 ≤ w-p.1 := by linarith
        have he : |w-F p.1-(w-p.1)| ≤ E := by
          rw [show w-F p.1-(w-p.1) = -(F p.1-p.1) by ring, abs_neg]
          exact hfit
        have herr := reciprocal_replacement_square (show 0 < w-p.1 by linarith) he
          (show 2*E ≤ w-p.1 by linarith)
        have ht' : (visitPair v).2 ∈ W := ht
        simpa [stripeReflectedFittedScore, stripeReflectedOracleScore, stripeReflectedLocalScore,
          stripeReflectedReplacementEnvelope, stripeLabeledBaseScore, stripeReflectedOracleMark,
          p, w, ht', one_div, ← inv_pow] using herr
      · have ht' : (visitPair v).2 ∉ W := ht
        simp [stripeReflectedFittedScore, stripeReflectedOracleScore, stripeReflectedLocalScore,
          stripeReflectedReplacementEnvelope, stripeLabeledBaseScore, ht']
    · have he : stripeReflectedFittedScore W b x F (true,v,i) =
          stripeReflectedOracleScore W b x (true,v,i) := by
        simp [stripeReflectedFittedScore, stripeReflectedOracleScore, stripeLabeledBaseScore, hi]
      rw [he, sub_self, abs_zero]
      exact stripe_reflected_replacement_envelope_nonneg hD₀ hE₀ W b x (true,v,i)

/-- The separate square bounds give the expected replacement cost. -/
theorem stripe_reflected_replacement_lintegral {a l b D E : ℝ}
    (ha : 0 ≤ a) (hal : a ≤ l) (ha₀ : a ≤ 1/16) (hl₀ : l-a ≤ 1/16)
    (hb : 0 < b) (hb₁ : b ≤ 1) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hW : ∀ t ∈ Ioc (1/2-a) (1/2-a+l), |t-1/2| ≤ b/4)
    (hw : ∀ t ∈ Ioc (1/2-a) (1/2-a+l),
      (t+(1/2-2*a))/2 ∈ Icc (1/4) (3/4) ∧ |t-(t+(1/2-2*a))/2| ≤ b/4) :
    let W := Ioc (1/2-a) (1/2-a+l)
    (∫⁻ o, ENNReal.ofReal (stripeReflectedReplacementEnvelope W b (1/2-2*a) D E o)
      ∂stripeReflectedLabeledLaw) ≤
      ENNReal.ofReal (2*D*(l*(32+8*Real.log (1/(b/2))))) +
        ENNReal.ofReal (128*E)*ENNReal.ofReal (20*l^(1/10 : ℝ)/(∫ t, stripeWeight localBump t)) := by
  dsimp only
  let W := Ioc (1/2-a) (1/2-a+l)
  let x : ℝ := 1/2-2*a
  let u := stripeLabeledBaseScore W b (fun t => (t+x)/2)
  let v := stripeReflectedLocalScore W x
  have hu : Measurable u := measurable_stripeLabeledBaseScore measurableSet_Ioc b
    ((measurable_id.add_const x).div_const 2)
  have hv : Measurable v := measurable_stripeReflectedLocalScore measurableSet_Ioc x
  have hbnd := stripe_reflected_base_second_moment (show 1/2-a ≤ 1/2-a+l by linarith)
    hb hb₁ ((measurable_id.add_const x).div_const 2) hW hw
  rw [show 1/2-a+l-(1/2-a) = l by ring] at hbnd
  have hs := stripe_reflected_local_second_moment ha hal ha₀ hl₀
  have he (o : LabeledObservation) : stripeReflectedReplacementEnvelope W b x D E o =
      2*D*(u o)^2+2*E*(v o)^2 := by
    cases h : o.1 <;> simp [stripeReflectedReplacementEnvelope, stripeReflectedOracleScore,
      stripeLabeledBaseScore, stripeReflectedLocalScore, h, u, v]
  change (∫⁻ o, ENNReal.ofReal (stripeReflectedReplacementEnvelope W b x D E o)
    ∂stripeReflectedLabeledLaw) ≤ _
  simp_rw [he]
  have hadd (o : LabeledObservation) : ENNReal.ofReal (2*D*(u o)^2+2*E*(v o)^2) =
      ENNReal.ofReal (2*D*(u o)^2)+ENNReal.ofReal (2*E*(v o)^2) :=
    ENNReal.ofReal_add (by positivity) (by positivity)
  simp_rw [hadd, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2*D by positivity),
    ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2*E by positivity)]
  rw [lintegral_add_left (measurable_const.mul (hu.pow_const 2).ennreal_ofReal),
    lintegral_const_mul _ (hu.pow_const 2).ennreal_ofReal,
    lintegral_const_mul _ (hv.pow_const 2).ennreal_ofReal]
  refine add_le_add (mul_le_mul_left' hbnd _) ((mul_le_mul_left' hs _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_ofNat 64, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*E)]
  congr 2
  ring

end
end GW.LEANFULLB
