import GW.LEANH4.Direction
import GW.LEANSW.Switch

/-! Directional comparison on the actual occupied-cell sample. -/

open Set
open scoped BigOperators

namespace GW.LEANJ4C

open LEANG1 LEANMIX LEANH1 LEANH4 LeanHalv LEANSW

/-- A retained mark has one active coordinate and, for middle cells,
a partner outside the cutoff band. -/
noncomputable def boundaryMark (F : ℝ → ℝ) (W B : Set ℝ) : Cell → Option (ℝ × Mark) := by
  classical
  exact fun c => match c with
    | .inl t => if t ∈ W then some (t, .leftTail) else none
    | .inr (.inr t) => if t ∈ W then some (t, .rightTail) else none
    | .inr (.inl (u,v)) =>
      if u ∈ W ∧ v ∉ B then some (u, .upperPartner (F v))
      else if v ∈ W ∧ u ∉ B then some (v, .lowerPartner (F u))
      else none

/-- A discarded middle mark costs one count at its active lower visit. -/
noncomputable def boundaryShort (W B : Set ℝ) : Cell → Option ℝ := by
  classical
  exact fun c => match c with
    | .inr (.inl (u,v)) => if u ∈ W ∧ v ∈ B then some u else none
    | _ => none

private theorem directional_cell_lower {F : ℝ → ℝ} (hF : Monotone F)
    {l u x r η : ℝ} (hr : 0 < r)
    (hstop : psi x r η (F u) = 0) {B : Set ℝ} (hWB : Ico l u ⊆ B)
    (w H : ℝ → ℝ) (c : Cell) (hp : 0 < cellMass F c)
    (hret : ∀ t m, boundaryMark F (Ico l u) B c = some (t,m) →
      psi x r η (F t) * m.score (w t) -
        r * H t * Real.exp (-(w t - x) / r) ≤ psi x r η (F t) * m.score (F t)) :
    ((boundaryMark F (Ico l u) B c).map fun (t,m) =>
      psi x r η (F t) * m.score (w t) -
        r * H t * Real.exp (-(w t - x) / r)).getD 0 -
      ((boundaryShort (Ico l u) B c).map fun t => (psi x r η (F t) + η) / r).getD 0 ≤
        cellDerivative (direction F l x r η) c / cellMass F c := by
  classical
  let W := Ico l u
  let V := direction F l x r η
  have hon {t} (ht : t ∈ W) : V t = psi x r η (F t) := if_pos ht.1
  have hoff {t} (ht : t ∉ W) : V t = 0 := by
    by_cases hl : l ≤ t
    · exact direction_zero_right hF hr (le_of_not_gt fun hu => ht ⟨hl,hu⟩) hstop
    · exact if_neg hl
  have hV (t : ℝ) : 0 ≤ V t := by
    by_cases ht : t ∈ W
    · rw [hon ht]
      exact psi_nonneg ..
    · rw [hoff ht]
  change (∀ t m, boundaryMark F W B c = some (t,m) → _) at hret
  change ((boundaryMark F W B c).map _).getD 0 -
    ((boundaryShort W B c).map _).getD 0 ≤ cellDerivative V c / cellMass F c
  rcases c with t | (⟨a,b⟩ | t)
  · by_cases ht : t ∈ W
    · have h := hret t .leftTail (by simp [boundaryMark, ht])
      simpa [boundaryMark, boundaryShort, ht, cellDerivative, cellMass,
        hon ht, Mark.score, Mark.sign, Mark.gap, div_eq_mul_inv] using h
    · simp [boundaryMark, boundaryShort, ht, cellDerivative, cellMass, hoff ht]
  · have hab : F a < F b := sub_pos.mp hp
    have hab' : a ≤ b := le_of_not_gt fun h => (not_le_of_gt hab) (hF h.le)
    by_cases ha : a ∈ W
    · by_cases hbB : b ∈ B
      · have haB := hWB ha
        have h := ((discarded_direction (x := x) (η := η) hr hab' hab).2 ha.1).2
        simpa [boundaryMark, boundaryShort, ha, hbB, haB, cellDerivative, cellMass] using h
      · have hb : b ∉ W := fun hb => hbB (hWB hb)
        have h := hret a (.upperPartner (F b)) (by simp [boundaryMark, ha, hbB])
        simpa [boundaryMark, boundaryShort, ha, hbB, cellDerivative, cellMass,
          hon ha, hoff hb, zero_sub, neg_mul, Mark.score, Mark.sign, Mark.gap, div_eq_mul_inv] using h
    · by_cases hb : b ∈ W
      · by_cases haB : a ∈ B
        · simp only [boundaryMark, boundaryShort, ha, hb, haB, not_true_eq_false,
            and_false, false_and, if_false, Option.map_none, Option.getD_none, sub_zero,
            cellDerivative, cellMass, hoff ha]
          simpa using div_nonneg (hV b) hp.le
        · have h := hret b (.lowerPartner (F a)) (by simp [boundaryMark, ha, hb, haB])
          simpa [boundaryMark, boundaryShort, ha, hb, haB, cellDerivative, cellMass,
            hon hb, hoff ha, Mark.score, Mark.sign, Mark.gap, div_eq_mul_inv] using h
      · simp [boundaryMark, boundaryShort, ha, hb, cellDerivative, cellMass, hoff ha, hoff hb]
  · by_cases ht : t ∈ W
    · have h := hret t .rightTail (by simp [boundaryMark, ht])
      simpa [boundaryMark, boundaryShort, ht, cellDerivative, cellMass,
        hon ht, Mark.score, Mark.sign, Mark.gap, div_eq_mul_inv] using h
    · simp [boundaryMark, boundaryShort, ht, cellDerivative, cellMass, hoff ht]

/-- The weighted directional score, including the manuscript's clipped
short-count correction, is nonpositive on every maximizing fit. -/
theorem fit_retained_direction {n : ℕ} {s : Sample n} {F : ℝ → ℝ} (hF : F ∈ fits s)
    {l u x r η : ℝ} (hr : 0 < r) (hone : psi x r η 1 = 0)
    (hstop : psi x r η (F u) = 0) {B : Set ℝ} (hWB : Ico l u ⊆ B)
    (w : ℝ → ℝ) (H : Fin n → ℝ → ℝ)
    (hret : ∀ i t m, boundaryMark F (Ico l u) B (reduce (s i)) = some (t,m) →
      psi x r η (F t) * m.score (w t) -
        r * H i t * Real.exp (-(w t - x) / r) ≤ psi x r η (F t) * m.score (F t)) :
    (∑ i, (((boundaryMark F (Ico l u) B (reduce (s i))).map fun (t,m) =>
      psi x r η (F t) * m.score (w t) -
        r * H i t * Real.exp (-(w t - x) / r)).getD 0 -
      ((boundaryShort (Ico l u) B (reduce (s i))).map fun t =>
        (psi x r η (F t) + η) / r).getD 0)) ≤ 0 := by
  refine (Finset.sum_le_sum fun i _ => ?_).trans (fit_damped_direction_nonpos hF (tL := l) hr hone)
  exact directional_cell_lower hF.1.1 hr hstop hWB w (H i) (reduce (s i))
    ((fit_log_superlevel hF).1 i).2 (hret i)

/-- The four local scores all have derivative `-gap⁻²`. A deterministic
gap buffer therefore supplies the damping envelope in the comparison. -/
theorem retained_score_of_gap (m : Mark) {x r η v w γ : ℝ}
    (hr : 0 < r) (hη : 0 ≤ η) (hx : x < w) (hγ : 0 < γ)
    (hgap : ∀ z ∈ uIcc w v, γ ≤ m.gap z) :
    psi x r η v * m.score w - r * (γ ^ 2)⁻¹ * Real.exp (-(w-x)/r) ≤
      psi x r η v * m.score v := by
  have hp z hz : 0 < m.gap z := hγ.trans_le (hgap z hz)
  have hd (z : ℝ) (hz : z ∈ uIcc w v) :
      HasDerivAt m.score (-(m.gap z ^ 2)⁻¹) z := by
    have hg : HasDerivAt m.gap m.sign z := by
      cases m with
      | leftTail => exact hasDerivAt_id z
      | rightTail => simpa [Mark.gap, Mark.sign] using (hasDerivAt_id z).const_sub (1 : ℝ)
      | lowerPartner p => exact (hasDerivAt_id z).sub_const p
      | upperPartner p => simpa [Mark.gap, Mark.sign] using (hasDerivAt_id z).const_sub p
    have h := ((hg.inv (hp z hz).ne').const_mul m.sign)
    convert h using 1
    cases m <;> simp [Mark.sign, div_eq_mul_inv]
  refine retained_score hr hη hx (by positivity) ?_ (fun z hz => (hd z hz).hasDerivWithinAt) ?_
  · intro a ha b hb hab
    rw [← (m.hasDerivAt_logTerm (hp a ha)).deriv, ← (m.hasDerivAt_logTerm (hp b hb)).deriv]
    exact (m.strictAntiOn_deriv (hp w left_mem_uIcc) (hp v right_mem_uIcc)).antitoneOn ha hb hab
  · intro z hz
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hγ.le (hgap z hz) 2)

#print axioms fit_retained_direction
#print axioms retained_score_of_gap

end GW.LEANJ4C
