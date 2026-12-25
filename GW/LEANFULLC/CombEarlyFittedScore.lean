import GW.LEANFULLC.CombEarlyLikelihood
import GW.LEANFULLC.CombEarlyWeightedScore

/-! Weighted fitted scores across an early tooth, with complementary
slackness supplied by the ordinary likelihood. -/

open Set Finset Function

namespace GW.LEANFULLC

open LEANG1

noncomputable section

theorem comb_early_fitted_weighted_score {n : ℕ} (D : CombDesign) (w : Sample n)
    {F : ℝ → ℝ} (hF : F ∈ fits w) (hpos : 0 < F (78/100))
    (hfirst : ∀ i, (visitPair (w i).1).1 < 78/100)
    (hend : ∀ i, (visitPair (w i).1).2 ≠ 78/100 ∧ (visitPair (w i).1).2 ≠ 869/1000)
    {r : CombReturnSlabRank n}
    (hr : combReturnSlabOrder false 0 (fun j => combReturnLabel D (w j))
      (fun j => (combReturnObserved (w j)).1) r)
    {k m : ℕ} (hm : k+m < r.1.val)
    (hupper : F (combReturnRankVisit w r (k+m)) ≤ 87/100) :
    let P := combPrefixPotential w F ∘ combReturnRankCut w r
    let y := F ∘ combReturnRankVisit w r
    (13/100 : ℝ)*P (k+m+1)-P k ≤
      ∑ i ∈ Finset.range (m+1), (1-y (k+i))*(combReturnRankMark w r F (k+i)).score (y (k+i)) := by
  intro P y
  obtain ⟨hnonneg, hstep, hzero, _⟩ := comb_return_rank_potential D w hF hpos hfirst hend hr
  let Q (i : ℕ) := P (k+i)
  let Y (i : ℕ) := y (k+i)
  have hjump (i : ℕ) (hi : i < m) : (Y (i+1)-Y i)*Q (i+1) = 0 := by
    have hi₀ : k+i < r.1.val := by omega
    have hi₁ : k+(i+1) < r.1.val := by omega
    have hprev : combReturnRankCut w r (k+(i+1)) = combReturnRankVisit w r (k+i) := by
      unfold combReturnRankCut
      rw [if_neg (by omega : k+(i+1) ≠ 0), show k+(i+1)-1 = k+i by omega]
    have hmon : Y i ≤ Y (i+1) := by
      apply hF.1.1
      have ht := hr.2 (show (⟨k+i,hi₀⟩ : Fin r.1.val) < ⟨k+(i+1),hi₁⟩ from by
        change k+i < k+(i+1)
        omega)
      simpa only [Y, y, Function.comp_apply, combReturnRankVisit, dif_pos hi₀, dif_pos hi₁]
        using ht.le
    rcases lt_or_eq_of_le hmon with hj | hj
    · have he : Q (i+1) = 0 := hzero _ hi₁ (by rwa [hprev])
      rw [he, mul_zero]
    · rw [hj, sub_self, zero_mul]
  have hy₀ : 0 ≤ Y 0 := by
    have hk : k < r.1.val := by omega
    have ht := mem_range_self (f := r.2) (⟨k,hk⟩ : Fin r.1.val)
    rw [hr.1, comb_return_likelihood_rows D w hend] at ht
    have hle : (78/100 : ℝ) ≤ combReturnRankVisit w r k := by
      simpa only [combReturnRankVisit, dif_pos hk] using ht.1.1.le
    simpa only [Y,y,Function.comp_apply, Nat.add_zero] using hpos.le.trans (hF.1.1 hle)
  have hb := comb_early_weighted_score_bound Q Y m hjump (hnonneg _) (hnonneg _) hy₀ hupper
  refine (show (13/100 : ℝ)*P (k+m+1)-P k ≤ _ from by
    simpa only [Q, Y, Nat.add_assoc, Nat.add_zero] using hb).trans_eq ?_
  apply sum_congr rfl
  intro i hi
  have hi' : k+i < r.1.val := by have := Finset.mem_range.1 hi; omega
  simpa only [Nat.add_assoc] using
    congrArg (fun s => (1-y (k+i))*s) (hstep _ hi')

#print axioms comb_early_fitted_weighted_score

end

end GW.LEANFULLC
