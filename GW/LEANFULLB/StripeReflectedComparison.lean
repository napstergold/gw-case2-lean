import GW.LEANFULLB.StripeReflectedDiscarded

/-! The finite likelihood comparison in the reflected orientation. -/

open Set

namespace GW.LEANFULLB

open LeanHalv
open LEANG1 (reduce visitPair fits)
open LEANH1 (density)
open LEANH4 (LabeledObservation cellDerivative fit_damped_direction_nonpos)
open LEANMIX (occupied occupied_last occupied_middle cellMass)
open private stripe_direction_outside from GW.LEANFULLB.StripeRowwise

/-- A fitted correction still enters the prefix at the same visit. -/
theorem stripe_reflected_fitted_single_coordinate {W : Set ℝ} {b : ℝ} (hb : 0 < b)
    (hW : ∀ t ∈ W, |t-1/2| ≤ b/4) (x c : ℝ) (F : ℝ → ℝ) (o : LabeledObservation) :
    stripeReflectedFittedScore (W ∩ Iic c) b x F o =
      if stripeReflectedOracleCoordinate b o ≤ c then stripeReflectedFittedScore W b x F o else 0 := by
  obtain ⟨k,v,i⟩ := o
  cases k
  · simpa [stripeReflectedFittedScore, stripeReflectedOracleCoordinate] using
      stripe_fitted_score_single_coordinate hb hW x c F (false,v,i)
  · by_cases hi : i = 1 <;> by_cases hc : (visitPair v).2 ≤ c <;>
      by_cases ht : (visitPair v).2 ∈ W <;>
      simp [stripeReflectedFittedScore, stripeReflectedOracleCoordinate, stripeReflectedLocalScore, hi, hc, ht]

/-- The first visit on a reflected stripe row has zero direction. The
second visit contributes to the middle and right likelihood terms. -/
theorem stripe_reflected_rowwise_score {a c b x ρ η δ D : ℝ} {F : ℝ → ℝ}
    (hb : 0 < b) (hρ : 0 < ρ) (hη : 0 ≤ η) (hδ : 0 < δ)
    (hF : Monotone F) (hstop : psi x ρ η (F c) = 0)
    (hW : ∀ t ∈ Ioc a c, |t-1/2| ≤ b/4)
    (hw : ∀ t ∈ Ioc a c, let w := (t+x)/2
      abs (w-t) ≤ b/4 ∧ w ∈ Icc (3/8) (5/8) ∧ δ ≤ w-x)
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1, |F t-t| ≤ D)
    (hfW : ∀ t ∈ Ioc a c, F t ∈ Icc (3/8) (5/8))
    (hD : D ≤ b/8) (o : LabeledObservation)
    (ha₁ : (visitPair o.2.1).1 ≠ a) (ha₂ : (visitPair o.2.1).2 ≠ a)
    (hremote : o.1 = true → (visitPair o.2.1).1 < a ∧ F (visitPair o.2.1).1 ≤ 1/4)
    (hpos : 0 < density F o.2) :
    psi x ρ η (F (stripeReflectedOracleCoordinate b o)) * stripeReflectedFittedScore (Ioc a c) b x F o -
        64*(ρ*(1+b⁻¹^2)*Real.exp (-δ/ρ)) -
        (stripeDiscardedAt a c b o).elim 0 (fun t => (psi x ρ η (F t)+η)/ρ) ≤
      cellDerivative (direction F a x ρ η) (reduce o.2) / density F o.2 := by
  classical
  obtain ⟨k,v,i⟩ := o
  cases k
  · have htrial (t : ℝ) (ht : t ∈ Ioc a c) : let w := (t+x)/2
        |w-t| ≤ b/4 ∧ w ∈ Icc (1/4) (5/8) ∧ δ ≤ w-x := by
      have hh := hw t ht
      exact ⟨hh.1,⟨(by norm_num : (1/4 : ℝ) ≤ 3/8).trans hh.2.1.1,hh.2.1.2⟩,hh.2.2⟩
    have hloc (t : ℝ) (ht : t ∈ Ioc a c) : F t ∈ Icc (1/4) (5/8) :=
      ⟨(by norm_num : (1/4 : ℝ) ≤ 3/8).trans (hfW t ht).1,(hfW t ht).2⟩
    simpa [stripeReflectedFittedScore, stripeReflectedOracleCoordinate] using
      stripe_labeled_rowwise_score hb hρ hη hδ hF hstop hW htrial hf hloc hD
        (false,v,i) ha₁ ha₂ (by simp) hpos
  · let t := (visitPair v).1
    let u := (visitPair v).2
    let W := Ioc a c
    let w := (u+x)/2
    let q := psi x ρ η (F u)
    let V := direction F a x ρ η
    let e := 64*(ρ*(1+b⁻¹^2)*Real.exp (-δ/ρ))
    have hpair : visitPair v = (t,u) := rfl
    have ⟨hta,hFt⟩ := hremote rfl
    change t < a at hta
    change F t ≤ 1/4 at hFt
    change t ≠ a at ha₁
    change u ≠ a at ha₂
    have ht0 : V t = 0 := if_neg (not_le_of_gt hta)
    have hloc (hu : u ∈ W) : V u = q := if_pos hu.1.le
    have hout (hu : u ∉ W) : V u = 0 := stripe_direction_outside hF hρ hstop ha₂ hu
    have he : 0 ≤ e := by dsimp [e]; positivity
    have hlast : occupied v (2 : Fin 3) = .inr (.inr u) := occupied_last v
    have hmiddle : occupied v (1 : Fin 3) = .inr (.inl (t,u)) := occupied_middle v 0
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    change q * stripeReflectedFittedScore W b x F (true,v,i) - e -
      (stripeDiscardedAt a c b (true,v,i)).elim 0 (fun t => (psi x ρ η (F t)+η)/ρ) ≤
        cellDerivative V (reduce (v,i)) / density F (v,i)
    rcases hi with rfl | rfl | rfl
    · change _ ≤ V t/F t
      simp [stripeReflectedFittedScore, stripeReflectedLocalScore, stripeReflectedOracleMark,
        stripeDiscardedAt, ht0, neg_nonpos.mpr he]
    · simp only [density, reduce, hmiddle, cellMass, cellDerivative, ht0, sub_zero]
      by_cases hu : u ∈ W
      · have hwlo : (3/8 : ℝ) ≤ w := (hw _ hu).2.1.1
        have hFlo := (hfW _ hu).1
        have hg : (1/8 : ℝ) ≤ w-F t ∧ 1/8 ≤ F u-F t :=
          ⟨by linarith, by linarith⟩
        have h := stripe_retained_damping_bound hρ hη hδ (hw _ hu).2.2 hb
          (by norm_num : (0 : ℝ) < 1/8) (Or.inl le_rfl) (Or.inl hg)
        change q*(w-F t)⁻¹-e ≤ q*(F u-F t)⁻¹ at h
        simpa [stripeReflectedFittedScore, stripeDiscardedAt, hpair, w, hu, hloc hu,
          div_eq_mul_inv, -mem_Ioc, -one_div] using h
      · simpa [stripeReflectedFittedScore, stripeDiscardedAt, hpair, hu, hout hu, -mem_Ioc]
          using neg_nonpos.mpr he
    · simp only [density, reduce, hlast, cellMass, cellDerivative]
      by_cases hu : u ∈ W
      · have htrial : w ∈ Icc (1/4) (3/4) :=
          ⟨(by norm_num : (1/4 : ℝ) ≤ 3/8).trans (hw _ hu).2.1.1,
            (hw _ hu).2.1.2.trans (by norm_num)⟩
        have hfit : F u ∈ Icc (1/4) (3/4) :=
          ⟨(by norm_num : (1/4 : ℝ) ≤ 3/8).trans (hfW _ hu).1,
            (hfW _ hu).2.trans (by norm_num)⟩
        have htail := (stripe_retained_tail_segment hfit htrial).2
        have h := stripe_retained_damping_bound hρ hη hδ (hw _ hu).2.2 hb
          (by norm_num : (0 : ℝ) < 1/4) (Or.inl (by norm_num)) (Or.inr htail)
        change q*(w-1)⁻¹-e ≤ q*(F u-1)⁻¹ at h
        rw [show w-1 = -(1-w) by ring, show F u-1 = -(1-F u) by ring, inv_neg, inv_neg] at h
        simpa [stripeReflectedFittedScore, stripeReflectedLocalScore, stripeReflectedOracleMark,
          stripeDiscardedAt, hpair, w, hu, hloc hu, div_eq_mul_inv, mul_neg, -mem_Ioc, -one_div] using h
      · simpa [stripeReflectedFittedScore, stripeReflectedLocalScore, stripeDiscardedAt, hpair,
          hu, hout hu, -mem_Ioc] using neg_nonpos.mpr he

/-- The finite prefix lower bound for the actual labeled rows. A retained
score and a discarded charge keep their respective endpoint coordinates.
The latter contributes one even when both visits fall in a prefix. -/
theorem stripe_reflected_weighted_penalized_prefix {n : ℕ} {a y c b x ρ m : ℝ}
    (hyc : y ≤ c) (hb : 0 < b) (hW : ∀ t ∈ Ioc a c, |t-1/2| ≤ b/4)
    (F : ℝ → ℝ) (row : Fin n → LabeledObservation) (w : ℝ → ℝ)
    (hw : Antitone w) (h₀ : ∀ t, 0 ≤ w t) (hplateau : ∀ t ≤ y, w t = w y)
    (hp : ∀ u ∈ Icc y c, m ≤ (∑ i, stripeReflectedFittedScore (Ioc a u) b x F (row i)) -
      stripeDiscardedCount (Ioc a u) b row / ρ) :
    w y*m ≤ (∑ i, w (stripeReflectedOracleCoordinate b (row i))*stripeReflectedFittedScore (Ioc a c) b x F (row i)) -
      (∑ i, (stripeDiscardedAt a c b (row i)).elim 0 w)/ρ := by
  classical
  let q (i : Fin n) := stripeReflectedOracleCoordinate b (row i)
  let B (i : Fin n) := stripeReflectedFittedScore (Ioc a c) b x F (row i)
  let charge (i : Fin n) := stripeDiscardedAt a c b (row i)
  let p : Fin n ⊕ Fin n → ℝ := Sum.elim (fun i => min (q i) c) (fun i => (charge i).getD y)
  let s : Fin n ⊕ Fin n → ℝ := Sum.elim B (fun i => (charge i).elim 0 (fun _ => -(1/ρ)))
  have hpbound : ∀ i, p i ≤ c := by
    rintro (i | i)
    · exact min_le_right _ _
    · change (charge i).getD y ≤ c
      cases h : charge i with
      | none => simpa only [h, Option.getD_none] using hyc
      | some t => exact (show (charge i).getD y = t by simp [h]) ▸
          (stripe_discarded_at_mem h).2
  have hB (i : Fin n) (u : ℝ) (hu : u ≤ c) :
      stripeReflectedFittedScore (Ioc a u) b x F (row i) = if q i ≤ u then B i else 0 := by
    have he : Ioc a c ∩ Iic u = Ioc a u := by
      ext t
      exact ⟨fun ht => ⟨ht.1.1, ht.2⟩, fun ht => ⟨⟨ht.1, ht.2.trans hu⟩, ht.2⟩⟩
    simpa only [he] using stripe_reflected_fitted_single_coordinate hb hW x u F (row i)
  have hzero (i : Fin n) (hi : ¬ q i ≤ c) : B i = 0 := by
    simpa only [B, if_neg hi] using hB i c le_rfl
  have htermB (i : Fin n) (u : ℝ) (hu : u ≤ c) :
      (if p (Sum.inl i) ≤ u then s (Sum.inl i) else 0) =
        stripeReflectedFittedScore (Ioc a u) b x F (row i) := by
    rw [hB i u hu]
    change (if min (q i) c ≤ u then B i else 0) = _
    by_cases hi : q i ≤ c
    · rw [min_eq_left hi]
    · simp [hzero i hi]
  have htermN (i : Fin n) (u : ℝ) (hu : u ≤ c) :
      (if p (Sum.inr i) ≤ u then s (Sum.inr i) else 0) =
        -((stripeDiscardedRows (Ioc a u) b).indicator (fun _ => (1 : ℝ)) (row i))/ρ := by
    have hi := stripe_discarded_at_prefix (a := a) (b := b) hu (row i)
    change (row i ∈ stripeDiscardedRows (Ioc a u) b ↔ ∃ t, charge i = some t ∧ t ≤ u) at hi
    change (if (charge i).getD y ≤ u then (charge i).elim 0 (fun _ => -(1/ρ)) else 0) = _
    cases h : charge i with
    | none =>
      have hn : row i ∉ stripeDiscardedRows (Ioc a u) b := by
        simp [h] at hi
        exact hi
      simp [h, indicator_apply, hn]
    | some t =>
      have ht : row i ∈ stripeDiscardedRows (Ioc a u) b ↔ t ≤ u := by
        simpa only [h, Option.some.injEq, exists_eq_left'] using hi
      simp [h, indicator_apply, ht, apply_ite (fun z : ℝ => -z/ρ), neg_div]
  have hprefix (u : ℝ) (hu : u ∈ Icc y c) : m ≤ ∑ i, if p i ≤ u then s i else 0 := by
    rw [Fintype.sum_sum_type]
    simp only [htermB _ _ hu.2, htermN _ _ hu.2, neg_div, Finset.sum_neg_distrib,
      ← Finset.sum_div, ← sub_eq_add_neg, stripeDiscardedCount]
    exact hp u hu
  have hweighted := stripe_weighted_sample_prefix hyc p s w hpbound hw h₀ hplateau hprefix
  rw [Fintype.sum_sum_type] at hweighted
  have hweightedB (i : Fin n) : w (p (Sum.inl i))*s (Sum.inl i) = w (q i)*B i := by
    change w (min (q i) c)*B i = _
    by_cases hi : q i ≤ c
    · rw [min_eq_left hi]
    · simp [hzero i hi]
  have hweightedN (i : Fin n) :
      w (p (Sum.inr i))*s (Sum.inr i) = -((charge i).elim 0 w)/ρ := by
    change w ((charge i).getD y)*(charge i).elim 0 (fun _ => -(1/ρ)) = _
    cases h : charge i <;> simp [h, neg_div, div_eq_mul_inv]
  simpa only [hweightedB, hweightedN, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div,
    ← sub_eq_add_neg, q, B, charge] using hweighted

/-- The finite likelihood switch for the observed rows. Given a
rowwise damping estimate and the penalized prefix margin, optimality
of the ordinary fit forces a strict crossing at the target. -/
theorem stripe_reflected_crossing_of_rowwise_scores {n : ℕ} {a y c b x ρ η m e : ℝ}
    (hyc : y ≤ c) (hb : 0 < b) (hW : ∀ t ∈ Ioc a c, |t-1/2| ≤ b/4)
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hstop : psi x ρ η 1 = 0)
    {F : ℝ → ℝ} {row : Fin n → LabeledObservation} (hF : F ∈ fits (fun i => (row i).2))
    (hp : ∀ u ∈ Icc y c, m ≤ (∑ i, stripeReflectedFittedScore (Ioc a u) b x F (row i)) -
      stripeDiscardedCount (Ioc a u) b row / ρ)
    (hmargin : (n : ℝ)*e+(n : ℝ)*η/ρ < (1-η)*m)
    (hrow : ∀ i, psi x ρ η (F (stripeReflectedOracleCoordinate b (row i))) *
      stripeReflectedFittedScore (Ioc a c) b x F (row i) - e -
      (stripeDiscardedAt a c b (row i)).elim 0 (fun t => (psi x ρ η (F t)+η)/ρ) ≤
        cellDerivative (direction F a x ρ η) (reduce (row i).2) / density F (row i).2) :
    x < F y := by
  by_contra! hFy
  let w (t : ℝ) := psi x ρ η (F t)
  let s (i : Fin n) := w (stripeReflectedOracleCoordinate b (row i)) * stripeReflectedFittedScore (Ioc a c) b x F (row i)
  let Q (i : Fin n) := (stripeDiscardedAt a c b (row i)).elim 0 w
  have hw : Antitone w := (psi_antitone hρ).comp_monotone hF.1.1
  have hw₀ (t : ℝ) : 0 ≤ w t := psi_nonneg ..
  have hwy : w y = 1-η := psi_plateau hFy hη₁
  have hplateau (t : ℝ) (ht : t ≤ y) : w t = w y := by
    rw [hwy]
    exact psi_plateau ((hF.1.1 ht).trans hFy) hη₁
  have hweight : (1-η)*m ≤ (∑ i, s i) - (∑ i, Q i)/ρ := by
    have h := stripe_reflected_weighted_penalized_prefix hyc hb hW F row w hw hw₀ hplateau hp
    rw [hwy] at h
    exact h
  have hcharge (i : Fin n) :
      (stripeDiscardedAt a c b (row i)).elim 0 (fun t => (w t+η)/ρ) ≤ (Q i+η)/ρ := by
    dsimp only [Q]
    cases h : stripeDiscardedAt a c b (row i)
    · simpa only [h, Option.elim_none, zero_add] using div_nonneg hη hρ.le
    · simp [h]
  have hall (i : Fin n) : s i - e - (Q i+η)/ρ ≤
      cellDerivative (direction F a x ρ η) (reduce (row i).2) / density F (row i).2 := by
    exact (sub_le_sub_left (hcharge i) _).trans (hrow i)
  have hsum := (Finset.sum_le_sum fun i _ => hall i).trans
    (fit_damped_direction_nonpos (tL := a) hF hρ hstop)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div] at hsum
  linarith only [hmargin, hweight, hsum]

end GW.LEANFULLB
