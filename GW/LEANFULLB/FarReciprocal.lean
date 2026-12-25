import GW.LEANFULLB.ReciprocalCost
import GW.LEANFULLB.GapSeparation

/-! A distant middle record pays the error at its partner rather than a
second local fitting tolerance. -/

open Set

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open private windowBump_bounds from GW.LEANFULLB.MixedTrial

/-- The same estimate applies when the distant partner is the first or
the second visit. Here `t` is the visit at the window and `v` is its partner. -/
theorem distant_middle_reciprocal_cost {a h b E d l r : ℝ} {F : ℝ → ℝ}
    (hh : 0 ≤ h) (hd : 0 < d) (hE : 4*E ≤ d)
    (hF : Monotone F) (hfit : ∀ x ∈ Icc l r, |F x-x| ≤ E)
    (hwindow : Ioc (a-2*h) (a+2*h) ⊆ Icc (l+d) (r-d))
    {p : ℝ × ℝ} (hp : p ∈ orderedTriangle 0 1) {t v : ℝ}
    (ht : t ∈ Ioc (a-2*h) (a+2*h)) (hv : v ∉ Icc l r)
    (hpairs : (p.1 = t ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = t)) (hlr : l ≤ r) :
    retainedReciprocalError a h b F (.inr (.inl p)) ≤ (h/2)*(E+|F v-v|)/(d/2)^2 := by
  classical
  have hnear := hwindow ht
  have hclose := hfit t ⟨by linarith [hnear.1], by linarith [hnear.2]⟩
  have hE₀ := (abs_nonneg _).trans hclose
  have hsep := distant_partner_gap_lower hF hd hE hnear hv hclose
    (hfit l (left_mem_Icc.mpr hlr)) (hfit r (right_mem_Icc.mpr hlr))
  let q := windowBump a h (F p.2) - windowBump a h (F p.1)
  have hq : |q| ≤ h/2 := by
    have h₀ := windowBump_bounds (a := a) hh (F p.1)
    have h₁ := windowBump_bounds (a := a) hh (F p.2)
    apply abs_le.mpr
    dsimp only [q]
    exact ⟨by linarith [h₀.2,h₁.1], by linarith [h₀.1,h₁.2]⟩
  have hsep' : d/2 ≤ p.2-p.1 ∧ d/2 ≤ F p.2-F p.1 := by
    have hm := hF hp.2.2.le
    rw [← abs_of_nonneg (sub_nonneg.mpr hp.2.2.le), ← abs_of_nonneg (sub_nonneg.mpr hm)]
    rcases hpairs with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · simpa only [h₀,h₁] using hsep
    · simpa only [h₀,h₁, abs_sub_comm t v, abs_sub_comm (F t) (F v)] using hsep
  have hsum : |F p.1-p.1| + |F p.2-p.2| ≤ E+|F v-v| := by
    rcases hpairs with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · simpa only [h₀,h₁] using add_le_add_right hclose |F v-v|
    · simpa only [h₀,h₁, add_comm] using add_le_add_right hclose |F v-v|
  have hgap : F p.2-F p.1 = p.2-p.1+((F p.2-p.2)-(F p.1-p.1)) := by ring
  unfold retainedReciprocalError
  split
  · positivity
  · change |q/(F p.2-F p.1) - q/(p.2-p.1)| ≤ _
    exact (distant_reciprocal_score_error (half_pos hd) hsep'.1 hsep'.2 hq hgap).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity)) (sq_nonneg _))

#print axioms distant_middle_reciprocal_cost

end GW.LEANFULLB
