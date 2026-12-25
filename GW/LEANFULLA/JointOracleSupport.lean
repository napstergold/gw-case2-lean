import GW.LEANFULLA.OracleMoments

/-! A subject contributes to two disjoint oracle windows only through a cell
that joins them. The retained denominators on that cell are bounded away from zero. -/

open Set

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFBALL

/-- On two ordered windows, only a middle cell whose two visits fall
one in each window can contribute to both row scores. The positive
number `d` is a common lower bound on the two trial gaps there. -/
theorem abs_mixed_oracle_cross_window_le {S T : Set ℝ}
    {y y' b b' x x' d : ℝ} (hd : 0 < d)
    (hST : ∀ s ∈ S, ∀ t ∈ T, s < t)
    (hx : ∀ t ∈ T, d ≤ t - x) (hx' : ∀ s ∈ S, d ≤ x' - s)
    {c : Cell} (hc : c ∈ legalCells) :
    |mixedMovingOracle y b S (fun _ => x) c * mixedMovingOracle y' b' T (fun _ => x') c| ≤
      (((Sum.inr ∘ Sum.inl) '' (S ×ˢ T)) : Set Cell).indicator (fun _ => (1 / d)^2) c := by
  classical
  have hdisj {u : ℝ} (hS : u ∈ S) (hT : u ∈ T) : False := (lt_irrefl u) (hST u hS u hT)
  have hrecip {v : ℝ} (hv : d ≤ |v|) : |1 / v| ≤ 1 / d := by
    rw [abs_div, abs_one]
    exact one_div_le_one_div_of_le hd hv
  rcases c with t | ⟨s, t⟩ | t
  · have hn : Sum.inl t ∉ ((Sum.inr ∘ Sum.inl) '' (S ×ˢ T) : Set Cell) := by
      rintro ⟨p, _, hp⟩
      cases hp
    rw [indicator_of_not_mem hn]
    by_cases ht : t ∈ S
    · have ht' : t ∉ T := fun h => hdisj ht h
      simp [mixedMovingOracle, ht, ht']
    · simp [mixedMovingOracle, ht]
  · have hst : s < t := hc.2.2
    have hjoin : ((Sum.inr (Sum.inl (s,t)) : Cell) ∈ (Sum.inr ∘ Sum.inl) '' (S ×ˢ T)) ↔
        s ∈ S ∧ t ∈ T := by simp [Function.comp_def]
    simp only [mixedMovingOracle, Sum.elim_inr, Sum.elim_inl, movingOracle,
      show (1 : Fin 3) ≠ 0 by decide, if_false, if_true]
    by_cases hS : s ∈ S
    · have hsT : s ∉ T := fun h => hdisj hS h
      by_cases hT : t ∈ T
      · have htS : t ∉ S := fun h => hdisj h hT
        rw [indicator_of_mem (hjoin.mpr ⟨hS, hT⟩)]
        simp only [hS, hT, hsT, htS, true_and, false_and, if_false]
        split_ifs <;> try (simp only [zero_mul, mul_zero, abs_zero]; positivity)
        rw [abs_mul, pow_two]
        have hleft : d ≤ |x - t| :=
          (hx t hT).trans (by simpa only [neg_sub] using neg_le_abs (x - t))
        exact mul_le_mul (hrecip hleft)
          (hrecip ((hx' s hS).trans (le_abs_self _))) (abs_nonneg _) (by positivity)
      · rw [indicator_of_not_mem (fun h => hT (hjoin.mp h).2)]
        simp [hsT, hT]
    · rw [indicator_of_not_mem (fun h => hS (hjoin.mp h).1)]
      by_cases htS : t ∈ S
      · have htT : t ∉ T := fun h => hdisj htS h
        have hsT : s ∉ T := fun h => (not_lt_of_ge hst.le) (hST t htS s h)
        simp [hsT, htT]
      · simp [hS, htS]
  · have hn : Sum.inr (Sum.inr t) ∉ ((Sum.inr ∘ Sum.inl) '' (S ×ˢ T) : Set Cell) := by
      rintro ⟨p, _, hp⟩
      cases hp
    rw [indicator_of_not_mem hn]
    by_cases ht : t ∈ S
    · have ht' : t ∉ T := fun h => hdisj ht h
      simp [mixedMovingOracle, ht, ht']
    · simp [mixedMovingOracle, ht]

#print axioms abs_mixed_oracle_cross_window_le

end GW.LEANFULLA
