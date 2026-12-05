import GW.LEANFBALL2.Margin

/-! Moving a cut changes the retained oracle only on the intervening visit strip. -/

open Set
open scoped BigOperators

namespace GW.LEANFBALL2

open LEANG1 LEANMIX LEANFBALL

noncomputable section

private theorem movingOracle_union {y b : ℝ} {S T : Set ℝ}
    (hST : Disjoint S T) (hT : ∀ t ∈ S ∪ T, t < y+b)
    (w : ℝ → ℝ) (p : ℝ × ℝ) (i : Fin 3) :
    movingOracle y b (S ∪ T) w p i =
      movingOracle y b S w p i + movingOracle y b T w p i := by
  classical
  have hdisjoint (x : ℝ) (hs : x ∈ S) : x ∉ T :=
    fun ht => disjoint_left.mp hST hs ht
  by_cases h₀ : i = 0
  · by_cases hs : p.1 ∈ S
    · simp [movingOracle, h₀, mem_union, hs, hdisjoint _ hs]
    · simp [movingOracle, h₀, mem_union, hs]
  · by_cases h₁ : i = 1
    · have h₁₀ : (1 : Fin 3) ≠ 0 := by decide
      by_cases hd : y+b ≤ p.2
      · have hs₂ : p.2 ∉ S := fun hs => (not_lt_of_ge hd) (hT _ (Or.inl hs))
        have ht₂ : p.2 ∉ T := fun ht => (not_lt_of_ge hd) (hT _ (Or.inr ht))
        by_cases hs : p.1 ∈ S
        · simp [movingOracle, h₁, h₁₀, mem_union, hd, hs, hdisjoint _ hs, hs₂, ht₂]
        · simp [movingOracle, h₁, h₁₀, mem_union, hd, hs, hs₂, ht₂]
      · by_cases hs : p.2 ∈ S
        · simp [movingOracle, h₁, h₁₀, mem_union, hd, hs, hdisjoint _ hs]
        · simp [movingOracle, h₁, h₁₀, mem_union, hd, hs]
    · by_cases hs : p.2 ∈ S
      · simp [movingOracle, h₀, h₁, mem_union, hs, hdisjoint _ hs]
      · simp [movingOracle, h₀, h₁, mem_union, hs]

/-- Exact finite-row rounding cost for an arbitrary pair of cuts. The strip
uses the same half-open convention as the oracle score. -/
theorem retained_prefix_rounding {n : ℕ} (row : Sample n)
    {y Δ b c₀ c₁ : ℝ} (hΔ : 0 < Δ) (hb : 10*Δ ≤ b)
    (hby : b ≤ y) (hby' : b ≤ 1-y) (hc : c₀ ≤ c₁) :
    |retainedPrefixScore row id y Δ b c₁ - retainedPrefixScore row id y Δ b c₀| ≤
      (2/b) * ∑ i, ((Ioc c₀ c₁).indicator (fun _ => (1 : ℝ)) (visitPair (row i).1).1 +
        (Ioc c₀ c₁).indicator (fun _ => (1 : ℝ)) (visitPair (row i).1).2) := by
  classical
  let W := comparisonWindow y Δ
  let S := preliminaryPrefix y Δ c₀
  let T := W ∩ Ioc c₀ c₁
  let w := comparisonLevel y Δ
  have hb₀ : 0 < b := by linarith
  have hST : Disjoint S T := disjoint_left.mpr fun _ hs ht => (not_lt_of_ge hs.2) ht.2.1
  have hcut : S ∪ T = preliminaryPrefix y Δ c₁ := by
    ext t
    constructor
    · rintro (hs | ht)
      · exact ⟨hs.1,hs.2.trans hc⟩
      · exact ⟨ht.1,ht.2.2⟩
    · intro ht
      by_cases h : t ≤ c₀
      · exact Or.inl ⟨ht.1,h⟩
      · exact Or.inr ⟨ht.1,lt_of_not_ge h,ht.2⟩
  have hvisit (t : ℝ) (ht : t ∈ W) : w t-y ∈ Icc (-(b/2)) (b/2) := by
    change y-Δ/8 ≤ t ∧ t < y+3*Δ at ht
    unfold w comparisonLevel
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hdiff : retainedPrefixScore row id y Δ b c₁ - retainedPrefixScore row id y Δ b c₀ =
      ∑ i, movingOracle y b T w (visitPair (row i).1) (row i).2 := by
    rw [retainedPrefixScore_id row hΔ hb, retainedPrefixScore_id row hΔ hb,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hcut, movingOracle_union hST (fun t ht => by
      rcases ht with ht | ht <;>
        have ht' : t < y+3*Δ := ht.1.2 <;> linarith)]
    ring
  rw [hdiff, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  let p := visitPair (row i).1
  have hbound := abs_movingOracle_le hb₀ hby hby'
    (fun t (ht : t ∈ T) => abs_le.mpr (hvisit t ht.1)) p (row i).2
  change |movingOracle y b T w p _| ≤ (2/b) *
    ((Ioc c₀ c₁).indicator (fun _ => (1 : ℝ)) p.1 +
      (Ioc c₀ c₁).indicator (fun _ => (1 : ℝ)) p.2)
  by_cases h₁ : p.1 ∈ Ioc c₀ c₁ <;> by_cases h₂ : p.2 ∈ Ioc c₀ c₁
  · simpa [indicator_of_mem h₁,indicator_of_mem h₂] using
      hbound.trans (le_mul_of_one_le_right (by positivity : 0 ≤ 2/b)
        (by norm_num : (1:ℝ) ≤ 1+1))
  · simpa [indicator_of_mem h₁,indicator_of_not_mem h₂] using hbound
  · simpa [indicator_of_not_mem h₁,indicator_of_mem h₂] using hbound
  · have h₁' : p.1 ∉ T := fun h => h₁ h.2
    have h₂' : p.2 ∉ T := fun h => h₂ h.2
    simp [movingOracle,h₁',h₂',indicator_of_not_mem h₁,indicator_of_not_mem h₂]

#print axioms retained_prefix_rounding

end
end GW.LEANFBALL2
