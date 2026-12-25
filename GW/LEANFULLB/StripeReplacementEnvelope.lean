import GW.LEANFULLB.StripeFittedPartner
import GW.LEANFULLB.StripeOraclePopulation

/-! The fitted and oracle retained scores on the labeled observation space. -/

open Classical MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANG1 (visitPair)
open LEANH4 (LabeledObservation labeledObservationLaw)
open LEANCEX (stripeWeight localBump)
open private stripeBaseMarkScore from GW.LEANFULLB.StripeMarkedPrefix
open private stripeOracleMark measurable_stripeLabeledLocalScore
  from GW.LEANFULLB.StripeOraclePopulation
open private measurable_stripeLabeledBaseScore from GW.LEANFULLB.StripeOracleMean
open private visitPair_range_triangle from GW.LEANH4.StripeSampling

noncomputable section

private theorem reciprocal_replacement_square {q q' E : ℝ}
    (hq : 0 < q) (he : |q'-q| ≤ E) (hE : 2*E ≤ q) :
    |q'⁻¹-q⁻¹| ≤ 2*E*(q⁻¹)^2 := by
  have hhalf : q/2 ≤ q' := by linarith [(abs_le.mp he).1]
  have hq' := (half_pos hq).trans_le hhalf
  have hprod : q^2/2 ≤ q'*q := by
    nlinarith only [mul_le_mul_of_nonneg_right hhalf hq.le]
  rw [← one_div, ← one_div, reciprocal_score_error hq hq', abs_one, one_mul]
  calc
    _ ≤ E/(q'*q) := div_le_div_of_nonneg_right he (by positivity)
    _ ≤ E/(q^2/2) := div_le_div_of_nonneg_left ((abs_nonneg _).trans he) (by positivity) hprod
    _ = _ := by field_simp; ring

/-- The scores of the retained marks at the trial level with the partner
evaluated at the fit. Only a middle mark involves a partner. -/
def stripeFittedScore (W : Set ℝ) (b x : ℝ) (F : ℝ → ℝ) (o : LabeledObservation) : ℝ :=
  let p := visitPair o.2.1
  let w := fun t => (t+x)/2
  if o.2.2 ≠ 1 then stripeLabeledOracleScore W b x o
  else if o.1 = true then
    if p.1 ∈ W then -(F p.2-w p.1)⁻¹ else 0
  else
    (if p.1 ∈ W ∧ b ≤ |p.2-1/2| then -(F p.2-w p.1)⁻¹ else 0) +
    (if p.2 ∈ W ∧ b ≤ |p.1-1/2| then (w p.2-F p.1)⁻¹ else 0)

/-- A single measurable envelope serves all fits in the two fitting balls. -/
def stripeReplacementEnvelope (W : Set ℝ) (b x D E : ℝ) (o : LabeledObservation) : ℝ :=
  2*D*(stripeLabeledBaseScore W b (fun t => (t+x)/2) o)^2 +
  2*E*(stripeLabeledLocalScore W x o)^2

theorem measurable_stripeReplacementEnvelope {W : Set ℝ} (hW : MeasurableSet W)
    (b x D E : ℝ) : Measurable (stripeReplacementEnvelope W b x D E) := by
  exact (((measurable_stripeLabeledBaseScore hW b
    ((measurable_id.add_const x).div_const 2)).pow_const 2).const_mul (2*D)).add
    (((measurable_stripeLabeledLocalScore hW x).pow_const 2).const_mul (2*E))

theorem stripe_replacement_envelope_nonneg {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (W : Set ℝ) (b x : ℝ) (o : LabeledObservation) :
    0 ≤ stripeReplacementEnvelope W b x D E o := by
  unfold stripeReplacementEnvelope
  positivity

/-- The two oracle squares bound the partner correction for each retained
mark. The remote fitting bound is needed only on a stripe row in the window. -/
theorem stripe_fitted_score_error {W : Set ℝ} {b x D E : ℝ} {F : ℝ → ℝ}
    (hb : 0 < b) (hD₀ : 0 ≤ D) (hE₀ : 0 ≤ E) (hD : D ≤ b/8) (hE : E ≤ 1/8)
    (hW : ∀ t ∈ W, |t-1/2| ≤ b/4)
    (hw : ∀ t ∈ W, |(t+x)/2-t| ≤ b/4 ∧ (t+x)/2 ≤ 5/8)
    (hF : ∀ t ∈ Ioo (0 : ℝ) 1, |F t-t| ≤ D)
    (o : LabeledObservation)
    (hremote : o.1 = true → (visitPair o.2.1).1 ∈ W →
      7/8 ≤ (visitPair o.2.1).2 ∧ |F (visitPair o.2.1).2-(visitPair o.2.1).2| ≤ E) :
    |stripeFittedScore W b x F o - stripeLabeledOracleScore W b x o| ≤
      stripeReplacementEnvelope W b x D E o := by
  by_cases hi : o.2.2 = 1
  · rcases o with ⟨k, v, i⟩
    change i = 1 at hi
    subst i
    let p := visitPair v
    let w := fun t => (t+x)/2
    have hp : 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1 := by
      have h : p ∈ range visitPair := ⟨v, rfl⟩
      rwa [visitPair_range_triangle] at h
    have h₁ := hF p.1 ⟨hp.1, hp.2.1.trans hp.2.2⟩
    have h₂ := hF p.2 ⟨hp.1.trans hp.2.1, hp.2.2⟩
    cases k
    · have hz : stripeLabeledLocalScore W x (false, v, 1) = 0 := by simp [stripeLabeledLocalScore]
      have he : stripeLabeledOracleScore W b x (false, v, 1) =
          (if p.1 ∈ W ∧ b ≤ |p.2-1/2| then -(p.2-w p.1)⁻¹ else 0) +
          (if p.2 ∈ W ∧ b ≤ |p.1-1/2| then (w p.2-p.1)⁻¹ else 0) := by
        simp [stripeLabeledOracleScore, hz, stripeLabeledBaseScore, stripeBaseMarkScore, stripeBaseScores, p, w]
      unfold stripeReplacementEnvelope
      rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero,
        show stripeLabeledBaseScore W b w (false, v, 1) =
          stripeLabeledOracleScore W b x (false, v, 1) by simp [stripeLabeledOracleScore, hz, w], he]
      change |((if p.1 ∈ W ∧ b ≤ |p.2-1/2| then -(F p.2-w p.1)⁻¹ else 0) +
          (if p.2 ∈ W ∧ b ≤ |p.1-1/2| then (w p.2-F p.1)⁻¹ else 0)) -
        ((if p.1 ∈ W ∧ b ≤ |p.2-1/2| then -(p.2-w p.1)⁻¹ else 0) +
          (if p.2 ∈ W ∧ b ≤ |p.1-1/2| then (w p.2-p.1)⁻¹ else 0))| ≤ _
      split_ifs with hl hr hr
      · linarith only [hW _ hr.1, hl.2, hb]
      · simp only [add_zero, neg_sq]
        rw [show -(F p.2-w p.1)⁻¹ - (-(p.2-w p.1)⁻¹) =
          -((F p.2-w p.1)⁻¹-(p.2-w p.1)⁻¹) by ring, abs_neg]
        have hg := stripe_retained_gap (hW _ hl.1) hl.2
        rw [abs_of_pos (sub_pos.mpr hp.2.1)] at hg
        have hwl : w p.1-p.1 ≤ b/4 := (abs_le.mp (hw _ hl.1).1).2
        have hq : p.2-p.1-b/4 ≤ p.2-w p.1 := by linarith
        exact reciprocal_replacement_square (by linarith)
          (by simpa only [sub_sub_sub_cancel_right] using h₂) (by linarith)
      · simp only [zero_add]
        have hg := stripe_retained_gap (hW _ hr.1) hr.2
        rw [abs_of_neg (sub_neg.mpr hp.2.1), neg_sub] at hg
        have hwr : -(b/4) ≤ w p.2-p.2 := (abs_le.mp (hw _ hr.1).1).1
        have hq : p.2-p.1-b/4 ≤ w p.2-p.1 := by linarith
        exact reciprocal_replacement_square (by linarith)
          (by rw [show w p.2-F p.1-(w p.2-p.1) = -(F p.1-p.1) by ring, abs_neg]; exact h₁)
          (by linarith)
      · simp
    · have hz : stripeLabeledBaseScore W b w (true, v, 1) = 0 := by simp [stripeLabeledBaseScore]
      change (true = true → p.1 ∈ W → 7/8 ≤ p.2 ∧ |F p.2-p.2| ≤ E) at hremote
      by_cases ht : p.1 ∈ W
      · obtain ⟨hv, hf⟩ := hremote rfl ht
        have hwmax : w p.1 ≤ 5/8 := (hw _ ht).2
        have hq : 1/4 ≤ p.2-w p.1 := by linarith
        simp [stripeFittedScore, stripeReplacementEnvelope, stripeLabeledOracleScore, hz,
          stripeLabeledLocalScore, stripeLabeledBaseScore, stripeOracleMark, p, w, ht]
        change |-(F p.2-w p.1)⁻¹ + (p.2-w p.1)⁻¹| ≤ 2*E*((p.2-w p.1)^2)⁻¹
        rw [show -(F p.2-w p.1)⁻¹ + (p.2-w p.1)⁻¹ =
          -((F p.2-w p.1)⁻¹-(p.2-w p.1)⁻¹) by ring, abs_neg, ← inv_pow]
        exact reciprocal_replacement_square (by linarith)
          (by simpa only [sub_sub_sub_cancel_right] using hf) (by linarith)
      · simpa [stripeFittedScore, stripeLabeledOracleScore, stripeLabeledLocalScore,
          stripeLabeledBaseScore, p, ht] using
          stripe_replacement_envelope_nonneg hD₀ hE₀ W b x (true, v, 1)
  · have hz : stripeFittedScore W b x F o = stripeLabeledOracleScore W b x o := by
      simp [stripeFittedScore, hi]
    rw [hz, sub_self, abs_zero]
    exact stripe_replacement_envelope_nonneg hD₀ hE₀ W b x o

/-- The integrals of the two oracle squares give the S9 expected
replacement costs without a separate inverse-gap integration. -/
theorem stripe_replacement_envelope_lintegral {a l b x D E : ℝ}
    (ha : 0 ≤ a) (hal : a ≤ l) (ha₀ : a ≤ 1/16) (hl₀ : l-a ≤ 1/16)
    (hb : 0 < b) (hb₁ : b ≤ 1) (hx : x ∈ Icc (3/8) (1/2))
    (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hW : ∀ t ∈ Ioc (1/2-a) (1/2-a+l), |t-1/2| ≤ b/4)
    (hw : ∀ t ∈ Ioc (1/2-a) (1/2-a+l),
      (t+x)/2 ∈ Icc (1/4) (3/4) ∧ |t-(t+x)/2| ≤ b/4) :
    let W := Ioc (1/2-a) (1/2-a+l)
    (∫⁻ o, ENNReal.ofReal (stripeReplacementEnvelope W b x D E o) ∂labeledObservationLaw) ≤
      ENNReal.ofReal (2*D*(l*(32+8*Real.log (1/(b/2))))) +
        ENNReal.ofReal (72*E) * ENNReal.ofReal (20*l^(1/10 : ℝ)/(∫ t, stripeWeight localBump t)) := by
  let W := Ioc (1/2-a) (1/2-a+l)
  let u := stripeLabeledBaseScore W b (fun t => (t+x)/2)
  let v := stripeLabeledLocalScore W x
  have hu : Measurable u := measurable_stripeLabeledBaseScore measurableSet_Ioc b
    ((measurable_id.add_const x).div_const 2)
  have hv : Measurable v := measurable_stripeLabeledLocalScore measurableSet_Ioc x
  have ha' : (1/2:ℝ)-a ≤ 1/2-a+l := by linarith
  have hbnd := stripe_labeled_base_second_moment ha' hb hb₁
    ((measurable_id.add_const x).div_const 2) hW hw
  have heq : (1/2:ℝ)-a+l-(1/2-a) = l := by ring
  rw [heq] at hbnd
  have hs := stripe_labeled_local_second_moment ha hal ha₀ hl₀ hx
  change (∫⁻ o, ENNReal.ofReal (2*D*(u o)^2+2*E*(v o)^2) ∂labeledObservationLaw) ≤ _
  have hadd (o : LabeledObservation) : ENNReal.ofReal (2*D*(u o)^2+2*E*(v o)^2) =
      ENNReal.ofReal (2*D*(u o)^2)+ENNReal.ofReal (2*E*(v o)^2) :=
    ENNReal.ofReal_add (by positivity) (by positivity)
  simp_rw [hadd]
  simp_rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2*D by positivity),
    ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2*E by positivity)]
  rw [lintegral_add_left (measurable_const.mul (hu.pow_const 2).ennreal_ofReal),
    lintegral_const_mul _ (hu.pow_const 2).ennreal_ofReal,
    lintegral_const_mul _ (hv.pow_const 2).ennreal_ofReal]
  refine add_le_add (mul_le_mul_left' hbnd _) ((mul_le_mul_left' hs _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_ofNat 36, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*E)]
  congr 2
  ring

#print axioms measurable_stripeReplacementEnvelope
#print axioms stripe_replacement_envelope_nonneg
#print axioms stripe_fitted_score_error
#print axioms stripe_replacement_envelope_lintegral

end
end GW.LEANFULLB
