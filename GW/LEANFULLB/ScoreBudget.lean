import GW.LEANFULLB.DiscardedMean

/-! Combine the four score contributions in the lower-bound argument of S8. -/

open MeasureTheory Set

namespace GW.LEANFULLB

open LEANMIX
open LEANFULLA (legalCells)
open LEANG1 (orderedTriangle)

noncomputable section

/-- The cost of replacing the true denominator by the fitted denominator
on a retained record. The short middle records use a different bound. -/
def retainedReciprocalError (a h b : ℝ) (F : ℝ → ℝ) (c : Cell) : ℝ := by
  classical
  exact if ∃ p : ℝ × ℝ, c = .inr (.inl p) ∧ p.2-p.1 < b then 0 else
    |cellSlope (fittedWindowDirection a h F) c / cellMass F c -
      cellSlope (fittedWindowDirection a h F) c / cellMass id c|

/-- Each record contributes at least its retained oracle score less the
reciprocal replacement cost and the short-gap count. -/
theorem fitted_score_ge_retained_sub_errors {a h b : ℝ} {F : ℝ → ℝ} (hwidth : 4*h < b)
    (hoff : ∀ t ∉ Ioc (a-2*h) (a+2*h), windowBump a h (F t) = 0)
    {c : Cell} (hc : c ∈ legalCells) (hmass : 0 < cellMass F c) :
    fullRetainedWeight a h b c * windowBump a h (F (retainedCellEndpoint a h c)) -
        shortGapWeight a h b c - retainedReciprocalError a h b F c ≤
      cellSlope (fittedWindowDirection a h F) c / cellMass F c := by
  classical
  let g := fittedWindowDirection a h F
  have hsplit := window_oracle_score_split hwidth hoff c hc
  by_cases hshort : ∃ p : ℝ × ℝ, c = .inr (.inl p) ∧ p.2-p.1 < b
  · obtain ⟨p, rfl, hp⟩ := hshort
    have htriangle : p ∈ orderedTriangle (0 : ℝ) 1 := hc
    have hw : p ∉ retainedWindow a h b 1 := fun h => (not_le_of_gt hp) h.1.1
    have hz : fullRetainedWeight a h b (.inr (.inl p)) = 0 := by
      simp [fullRetainedWeight, retainedWeight, hw]
    have he : retainedReciprocalError a h b F (.inr (.inl p)) = 0 := by
      rw [retainedReciprocalError, if_pos ⟨p, rfl, hp⟩]
    rw [hz, zero_mul, he, sub_zero, zero_sub]
    exact fitted_short_gap_score_lower htriangle hp (sub_pos.mp hmass) hoff
  · have hzero : discardedOracleScore a h b F c = 0 := by
      rcases c with t | p | t
      · rfl
      · have hp : ¬ p.2-p.1 < b := fun hp => hshort ⟨p, rfl, hp⟩
        simp [discardedOracleScore, Set.indicator_of_not_mem, hp]
      · rfl
    rw [hzero, add_zero] at hsplit
    rw [← hsplit, retainedReciprocalError, if_neg hshort]
    have hw : 0 ≤ shortGapWeight a h b c := (shortGapWeight_bounds a h b c).1
    linarith only [hw, neg_abs_le (cellSlope g c / cellMass F c - cellSlope g c / cellMass id c)]

/-- Once the centered oracle margin beats the population, short-gap and
reciprocal budgets, a maximizing CDF cannot be close on this window. -/
theorem no_maximizing_fit_of_window_budget {n : ℕ} {row : Rows Cell n}
    (hrow : ∀ i, row i ∈ legalCells) {F : ℝ → ℝ} (hF : F ∈ maximizingCDFs row)
    (hmass : ∀ i, 0 < cellMass F (row i)) {a h b : ℝ} (hwidth : 4*h < b)
    (h₀ : windowBump a h 0 = 0) (h₁ : windowBump a h 1 = 0)
    (hoff : ∀ t ∉ Ioc (a-2*h) (a+2*h), windowBump a h (F t) = 0)
    {mean margin compensator shortCost reciprocalCost : ℝ}
    (hcentered : margin ≤ (∑ i, fullRetainedWeight a h b (row i) *
      windowBump a h (F (retainedCellEndpoint a h (row i)))) - n*mean)
    (hmean : -compensator ≤ n*mean)
    (hshort : (∑ i, shortGapWeight a h b (row i)) ≤ shortCost)
    (hrecip : (∑ i, retainedReciprocalError a h b F (row i)) ≤ reciprocalCost)
    (hbudget : compensator + shortCost + reciprocalCost < margin) : False := by
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    fitted_score_ge_retained_sub_errors hwidth hoff (hrow i) (hmass i)
  simp only [Finset.sum_sub_distrib] at hsum
  have hmax := maximizing_direction_score_nonpos hF hmass (δ := 1) zero_lt_one
    (fun τ hτ => isCDF_value_perturbation hF.1 (windowBump_lipschitz a h) h₀ h₁ hτ.1
      (by simpa using hτ.2))
  change (∑ i, cellSlope (fittedWindowDirection a h F) (row i) / cellMass F (row i)) ≤ 0 at hmax
  linarith only [hsum, hmax, hcentered, hmean, hshort, hrecip, hbudget]

#print axioms fitted_score_ge_retained_sub_errors
#print axioms no_maximizing_fit_of_window_budget

end
end GW.LEANFULLB
