import GW.LEANFBALL.SingleScale
import GW.LEANFBALL.OracleMesh
import GW.LEANFBALL.PeelHandoff
import GW.LEANJ5B.Reflection

/-! Signed preliminary prefixes on the actual occupied-cell row. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace GW.LEANFBALL2

open LEANG1 LEANMIX LEANG3 LEANJ4C LEANFBALL LEANH4 LEANSW LeanHalv

noncomputable section

def preliminaryPrefix (y Δ c : ℝ) : Set ℝ := comparisonWindow y Δ ∩ Iic c

def retainedPrefixScore {n : ℕ} (row : Sample n) (F : ℝ → ℝ) (y Δ b c : ℝ) : ℝ := by
  classical
  exact ∑ i, ((boundaryMark F (comparisonWindow y Δ) (comparisonBand y b)
    (reduce (row i))).map fun (t,m) => if t ≤ c then m.score (comparisonLevel y Δ t)
    else 0).getD 0

def shortCount {n : ℕ} (row : Sample n) (y Δ b : ℝ) : ℝ :=
  ∑ i, ((boundaryShort (comparisonWindow y Δ) (comparisonBand y b) (reduce (row i))).map
    fun _ => (1 : ℝ)).getD 0

/-- The exact fit-dependent correction. The tail marks cancel in this difference. -/
def fittedExterior {n : ℕ} (row : Sample n) (F : ℝ → ℝ) (y Δ b c : ℝ) : ℝ :=
  retainedPrefixScore row F y Δ b c - retainedPrefixScore row id y Δ b c

theorem boundaryPrefix_decompose {n : ℕ} (row : Sample n) (F : ℝ → ℝ)
    (y Δ b ρ c : ℝ) :
    boundaryPrefix row F (comparisonLevel y Δ) (comparisonWindow y Δ)
        (comparisonBand y b) ρ c =
      retainedPrefixScore row id y Δ b c + fittedExterior row F y Δ b c -
        (∑ i, ((boundaryShort (comparisonWindow y Δ) (comparisonBand y b)
          (reduce (row i))).map fun t => if t ≤ c then (1 : ℝ) else 0).getD 0) / ρ := by
  classical
  unfold boundaryPrefix fittedExterior retainedPrefixScore
  rw [Finset.sum_sub_distrib, Finset.sum_div]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    cases h : boundaryShort (comparisonWindow y Δ) (comparisonBand y b) (reduce (row i)) with
    | none => simp
    | some t => by_cases ht : t ≤ c <;> simp [ht]

/-- Exact bridge between the fit-free row prefix and the Bernstein response.
In particular, the right cut includes a visit at equality. -/
theorem retainedPrefixScore_id {n : ℕ} (row : Sample n) {y Δ b c : ℝ}
    (hΔ : 0 < Δ) (hb : 10 * Δ ≤ b) :
    retainedPrefixScore row id y Δ b c =
      ∑ i, movingOracle y b (preliminaryPrefix y Δ c) (comparisonLevel y Δ)
        (visitPair (row i).1) (row i).2 := by
  classical
  have hsub {t : ℝ} (ht : t ∈ comparisonWindow y Δ) : t ∈ comparisonBand y b :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  unfold retainedPrefixScore
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨v,j⟩ := row i
  let a := v.val 0
  let d := v.val 1
  have had : a < d := v.property.1 (by decide : (0 : Fin 2) < 1)
  have hcut (t : ℝ) : t ∈ preliminaryPrefix y Δ c ↔
      t ∈ comparisonWindow y Δ ∧ t ≤ c := Iff.rfl
  have hA (ha : a ∈ comparisonWindow y Δ) :
      d ∉ comparisonBand y b ↔ y+b ≤ d := by
    have h := (hsub ha).1
    change ¬ (y-b < d ∧ d < y+b) ↔ _
    exact ⟨fun hd => le_of_not_gt fun h' => hd ⟨h.trans had,h'⟩,
      fun hd hb' => (not_lt_of_ge hd) hb'.2⟩
  have hD (hd : d ∈ comparisonWindow y Δ) :
      a ∉ comparisonBand y b ↔ a ≤ y-b := by
    have h := (hsub hd).2
    change ¬ (y-b < a ∧ a < y+b) ↔ _
    exact ⟨fun ha => le_of_not_gt fun h' => ha ⟨h',had.trans h⟩,
      fun ha hb' => (not_lt_of_ge ha) hb'.1⟩
  change ((boundaryMark id _ _ (occupied v j)).map _).getD 0 =
    movingOracle y b (preliminaryPrefix y Δ c) (comparisonLevel y Δ) (a,d) j
  fin_cases j
  · change ((boundaryMark id _ _ (occupied v (0 : Fin 3))).map _).getD 0 =
      movingOracle y b (preliminaryPrefix y Δ c) (comparisonLevel y Δ) (a,d) 0
    rw [show occupied v (0 : Fin 3) = .inl a from occupied_zero v]
    by_cases ha : a ∈ comparisonWindow y Δ <;> by_cases ha' : a ≤ c <;>
      simp [boundaryMark, movingOracle, hcut, ha, ha', Mark.score, Mark.gap, Mark.sign,
        one_div]
  · change ((boundaryMark id _ _ (occupied v (1 : Fin 3))).map _).getD 0 =
      movingOracle y b (preliminaryPrefix y Δ c) (comparisonLevel y Δ) (a,d) 1
    rw [show occupied v (1 : Fin 3) = .inr (.inl (a,d)) from occupied_middle v 0]
    have h₁ : (a ∈ comparisonWindow y Δ ∧ d ∉ comparisonBand y b) ↔
        (a ∈ comparisonWindow y Δ ∧ y+b ≤ d) :=
      ⟨fun h => ⟨h.1,(hA h.1).mp h.2⟩, fun h => ⟨h.1,(hA h.1).mpr h.2⟩⟩
    have h₂ : (d ∈ comparisonWindow y Δ ∧ a ∉ comparisonBand y b) ↔
        (d ∈ comparisonWindow y Δ ∧ a ≤ y-b) :=
      ⟨fun h => ⟨h.1,(hD h.1).mp h.2⟩, fun h => ⟨h.1,(hD h.1).mpr h.2⟩⟩
    have hdisj (h : a ∈ comparisonWindow y Δ ∧ d ∉ comparisonBand y b) :
        d ∉ comparisonWindow y Δ := fun hd => h.2 (hsub hd)
    by_cases ha : a ∈ comparisonWindow y Δ ∧ d ∉ comparisonBand y b
    · have hd := hdisj ha
      have hb' := (h₁.mp ha).2
      by_cases ha' : a ≤ c <;>
        simp [boundaryMark, movingOracle, hcut, ha, ha.1, ha', hd, hb',
          Mark.score, Mark.gap, Mark.sign, one_div]
      rw [neg_div, one_div, ← inv_neg, neg_sub]
    · have hna := not_congr h₁ |>.mp ha
      have hna' : ¬ ((a ∈ comparisonWindow y Δ ∧ a ≤ c) ∧ y+b ≤ d) :=
        fun h => hna ⟨h.1.1,h.2⟩
      by_cases hd : d ∈ comparisonWindow y Δ ∧ a ∉ comparisonBand y b
      · have ha' := (h₂.mp hd).2
        by_cases hd' : d ≤ c <;>
          simp [boundaryMark, movingOracle, hcut, ha, hna', hd, hd.1, hd', ha',
            Mark.score, Mark.gap, Mark.sign, one_div]
      · have hnd := not_congr h₂ |>.mp hd
        have hnd' : ¬ ((d ∈ comparisonWindow y Δ ∧ d ≤ c) ∧ a ≤ y-b) :=
          fun h => hnd ⟨h.1.1,h.2⟩
        simp [boundaryMark, movingOracle, hcut, ha, hd, hna', hnd']
  · change ((boundaryMark id _ _ (occupied v (2 : Fin 3))).map _).getD 0 =
      movingOracle y b (preliminaryPrefix y Δ c) (comparisonLevel y Δ) (a,d) 2
    rw [show occupied v (2 : Fin 3) = .inr (.inr d) from occupied_last v]
    by_cases hd : d ∈ comparisonWindow y Δ <;> by_cases hd' : d ≤ c <;>
      simp [boundaryMark, movingOracle, hcut, hd, hd', Mark.score, Mark.gap, Mark.sign,
        one_div]
    rw [neg_div, one_div, ← inv_neg, neg_sub]

/-- Upper-bound the cost of every prefix by the full discarded-mark count. -/
theorem prefix_lower_of_signed_budgets {n : ℕ} {row : Sample n} {F : ℝ → ℝ}
    {y Δ b ρ c A E S : ℝ} (hρ : 0 < ρ)
    (hA : A ≤ retainedPrefixScore row id y Δ b c)
    (hE : -E ≤ fittedExterior row F y Δ b c) (hS : shortCount row y Δ b ≤ S) :
    A - E - S / ρ ≤ boundaryPrefix row F (comparisonLevel y Δ)
      (comparisonWindow y Δ) (comparisonBand y b) ρ c := by
  classical
  have hs : (∑ i, ((boundaryShort (comparisonWindow y Δ) (comparisonBand y b)
      (reduce (row i))).map fun t => if t ≤ c then (1 : ℝ) else 0).getD 0) ≤
        shortCount row y Δ b := by
    unfold shortCount
    apply Finset.sum_le_sum
    intro i _
    cases h : boundaryShort (comparisonWindow y Δ) (comparisonBand y b) (reduce (row i)) with
    | none => simp
    | some t => by_cases ht : t ≤ c <;> simp [ht]
  rw [boundaryPrefix_decompose]
  linarith only [hA,hE,div_le_div_of_nonneg_right (hs.trans hS) hρ.le]

/-- Both orientation events are pulled back to the same original marked row.
The numerical budgets add and both predicates retain their exact endpoint conventions. -/
theorem except_two_orientations (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {n : ℕ} {e₁ e₂ : ℝ≥0∞} {good₁ good₂ : Sample n → Prop}
    (h₁ : Except (sampleLaw μ id n) e₁ good₁)
    (h₂ : Except (sampleLaw (μ.map LEANJ5B.reverseVisits) id n) e₂ good₂) :
    Except (sampleLaw μ id n) (e₁+e₂) (fun row => good₁ row ∧ good₂ (reflectSample row)) := by
  have h₂' : Except (sampleLaw μ id n) e₂ (good₂ ∘ reflectSample) := by
    rw [← LEANJ5B.reflect_sample_law μ n] at h₂
    obtain ⟨bad, hbad, hgood, hmass⟩ := h₂
    have hm : Measurable (@reflectSample n) :=
      measurable_pi_lambda _ (fun i =>
        ((LEANJ5B.measurable_reverseVisits.comp measurable_fst).prodMk
          ((measurable_of_countable (fun j : Fin 3 => j.rev)).comp measurable_snd)).comp
            (measurable_pi_apply i))
    exact ⟨reflectSample ⁻¹' bad, hm hbad, fun row hr => hgood _ hr,
      (Measure.map_apply hm hbad).symm.trans_le hmass⟩
  exact h₁.union h₂'

#print axioms boundaryPrefix_decompose
#print axioms retainedPrefixScore_id
#print axioms prefix_lower_of_signed_budgets
#print axioms except_two_orientations

end
end GW.LEANFBALL2
