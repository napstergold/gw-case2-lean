import GW.LEANFULLB.ScoreBudget
import GW.LEANFULLB.ReciprocalGrid

/-! Relate the fitted-denominator error to the grid envelope in S8. -/

open Set

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open private windowBump_bounds from GW.LEANFULLB.MixedTrial

/-- If both endpoints are in the fitting interval, the retained error
is bounded by the product of the direction height, the error tolerance
and the squared reciprocal that is controlled on the grid. -/
theorem local_middle_reciprocal_cost {a h b E : ℝ} {F : ℝ → ℝ} (hh : 0 ≤ h)
    (hcut : 4*E ≤ b) (hoff : ∀ t ∉ Ioc (a-2*h) (a+2*h), windowBump a h (F t) = 0)
    {p : ℝ × ℝ} (hp : p ∈ orderedTriangle 0 1)
    (h₀ : |F p.1-p.1| ≤ E) (h₁ : |F p.2-p.2| ≤ E) :
    retainedReciprocalError a h b F (.inr (.inl p)) ≤
      (2*h*E) * retainedCellWeight a h b 1 (.inr (.inl p))^2 := by
  classical
  have hE := (abs_nonneg _).trans h₀
  have hcoeff : 0 ≤ 2*h*E := by positivity
  let I := Ioc (a-2*h) (a+2*h)
  let c : Cell := .inr (.inl p)
  by_cases hsmall : p.2-p.1 < b
  · have hshort : ∃ q : ℝ × ℝ, c = .inr (.inl q) ∧ q.2-q.1 < b := ⟨p, rfl, hsmall⟩
    change retainedReciprocalError a h b F c ≤ _
    rw [retainedReciprocalError, if_pos hshort]
    exact mul_nonneg hcoeff (sq_nonneg _)
  · have hlong : ¬∃ q : ℝ × ℝ, c = .inr (.inl q) ∧ q.2-q.1 < b := by
      rintro ⟨q, hq, hqsmall⟩
      have heq : p = q := Sum.inl.inj (Sum.inr.inj hq)
      exact hsmall (heq.symm ▸ hqsmall)
    change retainedReciprocalError a h b F c ≤ (2*h*E) * retainedCellWeight a h b 1 c^2
    rw [retainedReciprocalError, if_neg hlong]
    let q := windowBump a h (F p.2) - windowBump a h (F p.1)
    change |q/(F p.2-F p.1) - q/(p.2-p.1)| ≤ _
    by_cases htouch : p.1 ∈ I ∨ p.2 ∈ I
    · have hq : |q| ≤ h/2 := by
        have ha := windowBump_bounds (a := a) hh (F p.1)
        have hb := windowBump_bounds (a := a) hh (F p.2)
        apply abs_le.mpr
        dsimp only [q]
        exact ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
      have hd : 0 < p.2-p.1 := sub_pos.mpr hp.2.2
      have hgap : F p.2-F p.1 = p.2-p.1+((F p.2-p.2)-(F p.1-p.1)) := by ring
      have he := local_reciprocal_score_error hd (hcut.trans (le_of_not_gt hsmall)) hq h₀ h₁ hgap
      have hw : p ∈ retainedWindow a h b 1 :=
        ⟨⟨le_of_not_gt hsmall, by linarith [hp.1.1, hp.2.1.2]⟩, htouch⟩
      refine he.trans_eq ?_
      change 4*(h/2)*E/(p.2-p.1)^2 = 2*h*E*(retainedWeight a h b 1 p)^2
      by_cases hs : p.1 ∈ I
      · have hs' : p.1 ∈ Ioc (a-2*h) (a+2*h) := hs
        simp only [retainedWeight, if_pos hw, if_pos hs', neg_sq, one_div]
        rw [inv_pow, div_eq_mul_inv]
        ring
      · have hs' : p.1 ∉ Ioc (a-2*h) (a+2*h) := hs
        simp only [retainedWeight, if_pos hw, if_neg hs', one_div]
        rw [inv_pow, div_eq_mul_inv]
        ring
    · have hfirst : p.1 ∉ I := fun hx => htouch (Or.inl hx)
      have hlast : p.2 ∉ I := fun hx => htouch (Or.inr hx)
      have hq : q = 0 := by simp only [q, hoff _ hfirst, hoff _ hlast, sub_self]
      rw [hq, zero_div, zero_div, sub_self, abs_zero]
      exact mul_nonneg hcoeff (sq_nonneg _)

#print axioms local_middle_reciprocal_cost

end GW.LEANFULLB
