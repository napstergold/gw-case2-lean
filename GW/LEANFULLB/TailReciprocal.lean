import GW.LEANFULLB.ReciprocalCost

/-! Tail marks use denominators bounded away from zero inside the window. -/

open Set

namespace GW.LEANFULLB

open LEANMIX
open private windowBump_bounds from GW.LEANFULLB.MixedTrial

theorem tail_reciprocal_cost {a h b E d : ℝ} {F : ℝ → ℝ}
    (hh : 0 ≤ h) (hd : 0 < d) (he : E ≤ d)
    (hwindow : Ioc (a-2*h) (a+2*h) ⊆ Icc (2*d) (1-2*d))
    (hfit : ∀ t ∈ Ioc (a-2*h) (a+2*h), |F t-t| ≤ E)
    (hoff : ∀ t ∉ Ioc (a-2*h) (a+2*h), windowBump a h (F t) = 0) (t : ℝ) :
    let cost := (Ioc (a-2*h) (a+2*h)).indicator (fun _ => (h/2)*E/d^2) t
    retainedReciprocalError a h b F (.inl t) ≤ cost ∧
      retainedReciprocalError a h b F (.inr (.inr t)) ≤ cost := by
  classical
  dsimp only
  let q := windowBump a h (F t)
  rw [retainedReciprocalError, if_neg (by simp), retainedReciprocalError, if_neg (by simp)]
  change |q/F t - q/t| ≤ _ ∧ |-q/(1-F t) - -q/(1-t)| ≤ _
  by_cases ht : t ∈ Ioc (a-2*h) (a+2*h)
  · rw [indicator_of_mem ht]
    have htime := hwindow ht
    have hf := hfit t ht
    have hq : |q| ≤ h/2 := by
      have hq := windowBump_bounds (a := a) hh (F t)
      exact (abs_of_nonneg hq.1).symm ▸ hq.2
    have hleft := distant_reciprocal_score_error (q := q) (Q := h/2) (d := t) (d' := F t)
      (e₁ := 0) (e₂ := F t-t) hd (by linarith [htime.1])
      (by linarith [htime.1, (abs_le.mp hf).1]) hq (by ring)
    have hright := distant_reciprocal_score_error (q := -q) (Q := h/2) (d := 1-t) (d' := 1-F t)
      (e₁ := F t-t) (e₂ := 0) hd (by linarith [htime.2])
      (by linarith [htime.2, (abs_le.mp hf).2]) (by rwa [abs_neg]) (by ring)
    have hcost := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ h/2))
      (sq_nonneg d)
    exact ⟨(by simpa using hleft : |q/F t - q/t| ≤ _).trans hcost,
      (by simpa using hright : |-q/(1-F t) - -q/(1-t)| ≤ _).trans hcost⟩
  · simp [q, hoff t ht, indicator_of_not_mem ht]

#print axioms tail_reciprocal_cost

end GW.LEANFULLB
