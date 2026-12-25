import GW.LEANFULLB.ShortGap
import GW.LEANFULLB.Supnorm
import GW.LEANFULLA.Brackets

/-! The retained oracle score equals the full score after removing the
short middle gaps. The fitted score on each removed record is bounded. -/

open MeasureTheory Set

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open LEANFULLA (legalCells)
open private windowBump_bounds from GW.LEANFULLB.MixedTrial

noncomputable section

/-- The value tent is zero outside the time window, using the fit at
the two edges and monotonicity. -/
theorem fitted_tent_support {F : ℝ → ℝ} {a h η : ℝ} (hF : Monotone F)
    (hh : 0 < h) (hη : η ≤ 1/2)
    (hl : |F (a-2*h)-(a-2*h)| ≤ η*h) (hu : |F (a+2*h)-(a+2*h)| ≤ η*h)
    {t : ℝ} (ht : t ∉ Ioc (a-2*h) (a+2*h)) : windowBump a h (F t) = 0 := by
  apply windowBump_zero
  have hsmall := mul_le_mul_of_nonneg_right hη hh.le
  by_cases hleft : t ≤ a-2*h
  · have hmono := hF hleft
    linarith [(abs_le.mp hl).2, neg_abs_le (F t-a)]
  · have hright : a+2*h < t := lt_of_not_ge fun h => ht ⟨lt_of_not_ge hleft, h⟩
    have hmono := hF hright.le
    linarith [(abs_le.mp hu).1, le_abs_self (F t-a)]

def fittedWindowDirection (a h : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  windowBump a h (F t)

def discardedOracleScore (a h b : ℝ) (F : ℝ → ℝ) : Cell → ℝ := by
  classical
  exact Sum.elim (fun _ => 0) (Sum.elim
    (({p : ℝ × ℝ | p.2-p.1 < b}).indicator
      (fun p => cellSlope (fittedWindowDirection a h F) (.inr (.inl p))/(p.2-p.1))) (fun _ => 0))

/-- On each legal observation the designated endpoint weight is exactly
the true-denominator score after dropping gaps below the cutoff. -/
theorem window_oracle_score_split {a h b : ℝ} {F : ℝ → ℝ} (hwidth : 4*h < b)
    (hoff : ∀ t ∉ Ioc (a-2*h) (a+2*h), windowBump a h (F t) = 0)
    (c : Cell) (hc : c ∈ legalCells) :
    cellSlope (fittedWindowDirection a h F) c / cellMass id c =
      fullRetainedWeight a h b c * windowBump a h (F (retainedCellEndpoint a h c)) +
        discardedOracleScore a h b F c := by
  classical
  let I := Ioc (a-2*h) (a+2*h)
  let g := fittedWindowDirection a h F
  rcases c with t | p | t
  · change g t/t = I.indicator (fun t => 1/t) t * g t + 0
    by_cases ht : t ∈ I
    · rw [indicator_of_mem ht, add_zero, one_div, div_eq_mul_inv, mul_comm]
    · rw [show g t = 0 from hoff t ht]
      simp
  · have hp : p ∈ orderedTriangle (0 : ℝ) 1 := hc
    have hgap : p.2-p.1 ≤ 1 := by linarith [hp.1.1, hp.2.1.2]
    have he : p ∈ retainedWindow a h b 1 ↔ b ≤ p.2-p.1 ∧ (p.1 ∈ I ∨ p.2 ∈ I) := by
      change (p.2-p.1 ∈ Icc b 1 ∧ _) ↔ _
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hgap⟩, h.2⟩⟩
    change (g p.2-g p.1)/(p.2-p.1) = retainedWeight a h b 1 p * g (retainedEndpoint a h p) +
      ({q : ℝ × ℝ | q.2-q.1 < b}).indicator (fun q => (g q.2-g q.1)/(q.2-q.1)) p
    by_cases hb : p.2-p.1 < b
    · have hn : p ∉ retainedWindow a h b 1 := fun h => (not_le_of_gt hb) (he.mp h).1
      simp [indicator_of_mem (show p ∈ {q : ℝ × ℝ | q.2-q.1 < b} from hb), retainedWeight, hn]
    · rw [indicator_of_not_mem (show p ∉ {q : ℝ × ℝ | q.2-q.1 < b} from hb), add_zero]
      by_cases hl : p.1 ∈ I
      · change p.1 ∈ Ioc (a-2*h) (a+2*h) at hl
        have hw := he.mpr ⟨le_of_not_gt hb, Or.inl hl⟩
        have hr : p.2 ∉ I := fun hr => retainedWindow_unique_endpoint hwidth hw ⟨hl, hr⟩
        rw [show g p.2 = 0 from hoff p.2 hr, zero_sub]
        simp only [retainedWeight, retainedEndpoint, if_pos hw, if_pos hl, one_div, div_eq_mul_inv, neg_mul]
        ring
      · change p.1 ∉ Ioc (a-2*h) (a+2*h) at hl
        by_cases hr : p.2 ∈ I
        · have hw := he.mpr ⟨le_of_not_gt hb, Or.inr hr⟩
          rw [show g p.1 = 0 from hoff p.1 hl, sub_zero]
          simp only [retainedWeight, retainedEndpoint, if_pos hw, if_neg hl, one_div, div_eq_mul_inv]
          ring
        · have hn : p ∉ retainedWindow a h b 1 := fun h => (he.mp h).2.elim hl hr
          rw [show g p.1 = 0 from hoff p.1 hl, show g p.2 = 0 from hoff p.2 hr]
          simp [retainedWeight, hn]
  · change -g t/(1-t) = I.indicator (fun t => -(1/(1-t))) t * g t + 0
    by_cases ht : t ∈ I
    · rw [indicator_of_mem ht, add_zero, one_div, div_eq_mul_inv, neg_mul, neg_mul]
      ring
    · rw [show g t = 0 from hoff t ht]
      simp

/-- For a short middle gap the fitted difference quotient costs at most
one, because the tent is 1-Lipschitz in fitted values. -/
theorem fitted_short_gap_score_lower {a h b : ℝ} {F : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ orderedTriangle 0 1)
    (hgap : p.2-p.1 < b) (hfit : F p.1 < F p.2)
    (hoff : ∀ t ∉ Ioc (a-2*h) (a+2*h), windowBump a h (F t) = 0) :
    -shortGapWeight a h b (.inr (.inl p)) ≤
      (windowBump a h (F p.2) - windowBump a h (F p.1))/(F p.2-F p.1) := by
  classical
  let I := Ioc (a-2*h) (a+2*h)
  by_cases ht : p.1 ∈ I ∨ p.2 ∈ I
  · have hw : p ∈ retainedWindow a h 0 b := ⟨⟨sub_nonneg.mpr hp.2.2.le, hgap.le⟩, ht⟩
    simp only [shortGapWeight, Sum.elim_inr, Sum.elim_inl, indicator_of_mem hw]
    apply (le_div_iff₀ (sub_pos.mpr hfit)).mpr
    have hLip := (windowBump_lipschitz a h).dist_le_mul (F p.2) (F p.1)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_of_pos (sub_pos.mpr hfit)] at hLip
    linarith [neg_abs_le (windowBump a h (F p.2)-windowBump a h (F p.1))]
  · have h₁ : p.1 ∉ I := fun h => ht (Or.inl h)
    have h₂ : p.2 ∉ I := fun h => ht (Or.inr h)
    have hw : p ∉ retainedWindow a h 0 b := fun h => ht h.2
    simp [shortGapWeight, hw, hoff p.1 h₁, hoff p.2 h₂]

#print axioms fitted_tent_support
#print axioms window_oracle_score_split
#print axioms fitted_short_gap_score_lower

end
end GW.LEANFULLB
