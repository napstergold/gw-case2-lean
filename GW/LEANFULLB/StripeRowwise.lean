import GW.LEANFULLB.StripeComparison

/-! The damped directional score of each observed stripe-experiment row. -/

open Set

namespace GW.LEANFULLB

open LeanHalv
open LEANG1 (reduce visitPair)
open LEANH1 (density)
open LEANH4 (LabeledObservation cellDerivative)
open LEANMIX (Schedule occupied occupied_last occupied_middle cellMass)
open private usesFirstVisit from GW.LEANFULLB.StripeOracleCoordinate
open private stripeOracleMark from GW.LEANFULLB.StripeOraclePopulation
open private stripeBaseMarkScore from GW.LEANFULLB.StripeMarkedPrefix

private theorem stripe_direction_outside {a c t x ρ η : ℝ} {F : ℝ → ℝ}
    (hF : Monotone F) (hρ : 0 < ρ) (hstop : psi x ρ η (F c) = 0)
    (ha : t ≠ a) (ht : t ∉ Ioc a c) : direction F a x ρ η t = 0 := by
  by_cases h : a < t
  · exact direction_zero_right hF hρ
      (le_of_not_ge fun htc => ht ⟨h, htc⟩) hstop
  · exact if_neg (fun hle => ha (le_antisymm (le_of_not_gt h) hle))

private theorem stripe_zero_charge {a c b t u : ℝ} {v : Schedule 1}
    (hv : visitPair v = (t,u))
    (h₁ : ¬ (t ∈ Ioc a c ∧ |u-1/2| < b))
    (h₂ : ¬ (u ∈ Ioc a c ∧ |t-1/2| < b)) :
    stripeDiscardedAt a c b (false,v,1) = none := by
  classical
  simp [stripeDiscardedAt, hv, h₁, h₂, -mem_Ioc, -one_div]

/-- With both visits off the left boundary, the actual likelihood row
dominates its retained trial score after the damping and discarded charges. -/
theorem stripe_labeled_rowwise_score {a c b x ρ η δ D : ℝ} {F : ℝ → ℝ}
    (hb : 0 < b) (hρ : 0 < ρ) (hη : 0 ≤ η) (hδ : 0 < δ)
    (hF : Monotone F) (hstop : psi x ρ η (F c) = 0)
    (hW : ∀ t ∈ Ioc a c, |t-1/2| ≤ b/4)
    (hw : ∀ t ∈ Ioc a c, let w := (t+x)/2
      abs (w-t) ≤ b/4 ∧ w ∈ Icc (1/4) (5/8) ∧ δ ≤ w-x)
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1, |F t-t| ≤ D)
    (hfW : ∀ t ∈ Ioc a c, F t ∈ Icc (1/4) (5/8))
    (hD : D ≤ b/8) (o : LabeledObservation)
    (ha₁ : (visitPair o.2.1).1 ≠ a) (ha₂ : (visitPair o.2.1).2 ≠ a)
    (hremote : o.1 = true → c < (visitPair o.2.1).2 ∧ 3/4 ≤ F (visitPair o.2.1).2)
    (hpos : 0 < density F o.2) :
    psi x ρ η (F (stripeOracleCoordinate b o)) * stripeFittedScore (Ioc a c) b x F o -
        64*(ρ*(1+b⁻¹^2)*Real.exp (-δ/ρ)) -
        (stripeDiscardedAt a c b o).elim 0 (fun t => (psi x ρ η (F t)+η)/ρ) ≤
      cellDerivative (direction F a x ρ η) (reduce o.2) / density F o.2 := by
  classical
  obtain ⟨k,v,j⟩ := o
  let t := (visitPair v).1
  let u := (visitPair v).2
  let W := Ioc a c
  let w (s : ℝ) := (s+x)/2
  let q (s : ℝ) := psi x ρ η (F s)
  let V := direction F a x ρ η
  let e := 64*(ρ*(1+b⁻¹^2)*Real.exp (-δ/ρ))
  let charge (s : ℝ) := (q s+η)/ρ
  have hvpair : visitPair v = (t,u) := rfl
  have htu : t < u := v.property.1 (by decide)
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := v.property.2 0
  have hu01 : u ∈ Ioo (0 : ℝ) 1 := v.property.2 1
  have hloc (s : ℝ) (hs : s ∈ W) : V s = q s := if_pos hs.1.le
  have hout (s : ℝ) (hs : s ≠ a) (hsW : s ∉ W) : V s = 0 :=
    stripe_direction_outside hF hρ hstop hs hsW
  have hsep (s : ℝ) (hs : s ∈ W) (hsfar : b ≤ |s-1/2|) : False := by
    linarith [hW s hs]
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have htail₀ (s : ℝ) (hs : s ∈ W) : q s*(w s)⁻¹-e ≤ V s/F s := by
    have hSeg := (stripe_retained_tail_segment (Icc_subset_Icc_right (by norm_num) (hfW s hs))
      (Icc_subset_Icc_right (by norm_num) (hw s hs).2.1)).1
    have hh := stripe_retained_damping_bound hρ hη hδ (hw s hs).2.2 hb
      (by norm_num : (0 : ℝ) < 1/4) (Or.inl (by norm_num)) (Or.inl hSeg)
    simpa only [sub_zero, ← div_eq_mul_inv, hloc _ hs, q, e, w] using hh
  have htail₁ (s : ℝ) (hs : s ∈ W) : q s*(-(1-w s)⁻¹)-e ≤ -V s/(1-F s) := by
    have hSeg := (stripe_retained_tail_segment (Icc_subset_Icc_right (by norm_num) (hfW s hs))
      (Icc_subset_Icc_right (by norm_num) (hw s hs).2.1)).2
    have hh := stripe_retained_damping_bound hρ hη hδ (hw s hs).2.2 hb
      (by norm_num : (0 : ℝ) < 1/4) (Or.inl (by norm_num)) (Or.inr hSeg)
    rw [show w s-1 = -(1-w s) by ring, show F s-1 = -(1-F s) by ring,
      inv_neg, inv_neg] at hh
    change q s * -(1-w s)⁻¹ - e ≤ q s * -(1-F s)⁻¹ at hh
    simpa only [div_eq_mul_inv, neg_mul, mul_neg, hloc _ hs] using hh
  have hmiddle (htW : t ∈ W) (huW : u ∉ W) {d : ℝ} (hd : 0 < d)
      (hfloor : 1/8 ≤ d ∨ 3*b/8 ≤ d) (hgap : F u-w t ≥ d ∧ F u-F t ≥ d) :
      q t*(-(F u-w t)⁻¹)-e ≤ (V u-V t)/(F u-F t) := by
    have hh := stripe_retained_damping_bound hρ hη hδ (hw t htW).2.2 hb hd hfloor (Or.inr hgap)
    rw [show w t-F u = -(F u-w t) by ring, show F t-F u = -(F u-F t) by ring,
      inv_neg, inv_neg] at hh
    change q t * -(F u-w t)⁻¹-e ≤ q t * -(F u-F t)⁻¹ at hh
    simpa only [hout u ha₂ huW, zero_sub, div_eq_mul_inv, neg_mul, mul_neg, hloc _ htW] using hh
  have hlast : occupied v (2 : Fin 3) = .inr (.inr u) := occupied_last v
  have hmid : occupied v (1 : Fin 3) = .inr (.inl (t,u)) := occupied_middle v 0
  change t ≠ a at ha₁
  change u ≠ a at ha₂
  change k = true → c < u ∧ 3/4 ≤ F u at hremote
  change q (stripeOracleCoordinate b (k,v,j)) * stripeFittedScore W b x F (k,v,j) - e -
    (stripeDiscardedAt a c b (k,v,j)).elim 0 charge ≤ cellDerivative V (reduce (v,j)) / density F (v,j)
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
  cases k
  · rcases hj with rfl | rfl | rfl
    · change _ ≤ V t/F t
      by_cases htW : t ∈ W
      · simpa [stripeFittedScore, stripeLabeledOracleScore, stripeLabeledBaseScore,
          stripeLabeledLocalScore, stripeBaseMarkScore, stripeBaseScores, stripeOracleCoordinate,
          usesFirstVisit, stripeDiscardedAt, hvpair, -mem_Ioc, -one_div, htW, w]
          using htail₀ t htW
      · simpa [stripeFittedScore, stripeLabeledOracleScore, stripeLabeledBaseScore,
          stripeLabeledLocalScore, stripeBaseMarkScore, stripeBaseScores, stripeDiscardedAt,
          hvpair, -mem_Ioc, -one_div, htW, hout t ha₁ htW] using neg_nonpos.mpr he
    · simp only [density, reduce, hmid, cellMass, cellDerivative]
      by_cases h₁ : t ∈ W ∧ b ≤ |u-1/2|
      · have huW : u ∉ W := fun hu => hsep u hu h₁.2
        have hQ : stripeDiscardedAt a c b (false,v,1) = none :=
          stripe_zero_charge hvpair (fun h => (not_lt_of_ge h₁.2) h.2) (fun h => huW h.1)
        obtain ⟨hd, _, hright⟩ :=
          stripe_retained_base_segment hb (hW t h₁.1) h₁.2 (hw t h₁.1).1
            (hf t ht01) (hf u hu01) hD
        have hh := hmiddle h₁.1 huW hd.1 (Or.inr hd.2) (hright htu)
        simpa [stripeFittedScore, stripeOracleCoordinate, usesFirstVisit, hvpair,
          -mem_Ioc, -one_div, h₁, h₁.2, huW, hQ, w] using hh
      · by_cases h₂ : u ∈ W ∧ b ≤ |t-1/2|
        · have htW : t ∉ W := fun ht => hsep t ht h₂.2
          have huNear : ¬ b ≤ |u-1/2| := fun h => hsep u h₂.1 h
          have hQ : stripeDiscardedAt a c b (false,v,1) = none :=
            stripe_zero_charge hvpair (fun h => htW h.1) (fun h => (not_lt_of_ge h₂.2) h.2)
          obtain ⟨hd, hleft, _⟩ :=
            stripe_retained_base_segment hb (hW u h₂.1) h₂.2 (hw u h₂.1).1
              (hf u hu01) (hf t ht01) hD
          have hh := stripe_retained_damping_bound hρ hη hδ (hw u h₂.1).2.2 hb hd.1 (Or.inr hd.2)
            (Or.inl (hleft htu))
          change q u * (w u-F t)⁻¹-e ≤ q u * (F u-F t)⁻¹ at hh
          have hh' : q u * (w u-F t)⁻¹-e ≤ V u/(F u-F t) := by
            rw [div_eq_mul_inv (V u), hloc _ h₂.1]
            exact hh
          simp only [hout t ha₁ htW, sub_zero]
          simpa [stripeFittedScore, stripeOracleCoordinate, usesFirstVisit, hvpair,
            -mem_Ioc, -one_div, h₁, h₂, huNear, hQ, w] using hh'
        · have hgap : F t < F u := by
            simpa only [density, reduce, hmid, cellMass, sub_pos] using hpos
          have hh := stripe_discarded_direction hF hρ hη hstop (false,v,1) rfl rfl ha₁ hgap
            (fun ht => lt_of_not_ge fun h => h₁ ⟨ht,h⟩)
          have hineq : -e - (stripeDiscardedAt a c b (false,v,1)).elim 0 charge ≤
              -((stripeDiscardedAt a c b (false,v,1)).elim 0 charge) := by linarith
          have hh' : -((stripeDiscardedAt a c b (false,v,1)).elim 0 charge) ≤
              (V u-V t)/(F u-F t) := by
            cases h : stripeDiscardedAt a c b (false,v,1) <;>
              simpa only [hvpair, V, charge, q, h, Option.elim_none, Option.elim_some] using hh
          simpa [stripeFittedScore, hvpair, -mem_Ioc, -one_div, h₁, h₂, zero_sub]
            using hineq.trans hh'
    · simp only [density, reduce, hlast, cellMass, cellDerivative]
      by_cases huW : u ∈ W
      · simpa [stripeFittedScore, stripeLabeledOracleScore, stripeLabeledBaseScore,
          stripeLabeledLocalScore, stripeBaseMarkScore, stripeBaseScores, stripeOracleCoordinate,
          usesFirstVisit, stripeDiscardedAt, hvpair, -mem_Ioc, -one_div, huW, w]
          using htail₁ u huW
      · simpa [stripeFittedScore, stripeLabeledOracleScore, stripeLabeledBaseScore,
          stripeLabeledLocalScore, stripeBaseMarkScore, stripeBaseScores, stripeDiscardedAt,
          hvpair, -mem_Ioc, -one_div, huW, hout u ha₂ huW] using neg_nonpos.mpr he
  · obtain ⟨huc, hFu⟩ := hremote rfl
    have huW : u ∉ W := fun h => (not_le_of_gt huc) h.2
    have huZero : V u = 0 := hout u ha₂ huW
    rcases hj with rfl | rfl | rfl
    · change _ ≤ V t/F t
      by_cases htW : t ∈ W
      · simpa [stripeFittedScore, stripeLabeledOracleScore, stripeLabeledBaseScore,
          stripeLabeledLocalScore, stripeOracleMark, stripeOracleCoordinate, usesFirstVisit,
          stripeDiscardedAt, hvpair, -mem_Ioc, htW, indicator_apply,
          one_div, w] using htail₀ t htW
      · simpa [stripeFittedScore, stripeLabeledOracleScore, stripeLabeledBaseScore,
          stripeLabeledLocalScore, stripeDiscardedAt, hvpair, -mem_Ioc, -one_div, htW,
          indicator_apply, hout t ha₁ htW] using neg_nonpos.mpr he
    · simp only [density, reduce, hmid, cellMass, cellDerivative]
      by_cases htW : t ∈ W
      · have hb₁ := stripe_retained_remote_segment (hfW t htW).2 (hw t htW).2.1.2 hFu
        have hh := hmiddle htW huW (by norm_num : (0 : ℝ) < 1/8) (Or.inl le_rfl) hb₁
        simpa [stripeFittedScore, stripeOracleCoordinate, usesFirstVisit, stripeDiscardedAt,
          hvpair, -mem_Ioc, -one_div, htW, w] using hh
      · simpa [stripeFittedScore, stripeDiscardedAt, hvpair, -mem_Ioc, -one_div, htW,
          huZero, hout t ha₁ htW] using neg_nonpos.mpr he
    · simp only [density, reduce, hlast, cellMass, cellDerivative]
      simpa [stripeFittedScore, stripeLabeledOracleScore, stripeLabeledBaseScore,
        stripeLabeledLocalScore, stripeOracleMark, stripeDiscardedAt, huZero,
        indicator_apply] using neg_nonpos.mpr he

#print axioms stripe_labeled_rowwise_score

end GW.LEANFULLB
