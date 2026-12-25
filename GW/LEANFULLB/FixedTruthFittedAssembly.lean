import GW.LEANFULLB.FixedTruthNearShell
import GW.LEANFULLB.FixedTruthRemoteCut

/-! The true and fitted score terms use the same half-open block. -/

open Set

namespace GW.LEANFULLB

open LEANMIX (Cell)
open private remoteAnchor remotePartner from GW.LEANFULLB.FixedTruthRemoteCut

noncomputable def fixedTruthTailRowChange (F : ℝ → ℝ) (A : Set ℝ) (c : Cell) : ℝ :=
  match c with
  | .inl _ | .inr (.inr _) => blockRowScore A F c - blockRowScore A id c
  | .inr (.inl _) => 0

/-- Each contributing middle row has its block endpoint in one of the
two orientations and its partner on one side of the window partition. -/
theorem fixed_truth_fitted_row_score_split (F : ℝ → ℝ) (a ℓ y ρ : ℝ) (c : Cell) :
    let A := Ico a (a+ℓ)
    blockRowScore A F c - blockRowScore A id c =
      fixedTruthTailRowChange F A c +
        fixedTruthNearRowScore F a ℓ y ρ true c +
        fixedTruthNearRowScore F a ℓ y ρ false c +
        fixedTruthRemoteRowScore F a (a+ℓ) y ρ true c +
        fixedTruthRemoteRowScore F a (a+ℓ) y ρ false c := by
  classical
  dsimp only
  rcases c with t | ⟨t,u⟩ | u
  · simp [fixedTruthTailRowChange, fixedTruthNearRowScore, fixedTruthRemoteRowScore]
  · let A := Ico a (a+ℓ)
    let W := Icc (y-ρ) (y+ρ)
    have hzero (g : ℝ → ℝ) (h : t ∈ A ↔ u ∈ A) :
        blockRowScore (Ico a (a+ℓ)) g (.inr (.inl (t,u))) = 0 := by
      change blockRowScore A g (.inr (.inl (t,u))) = 0
      by_cases ht : t ∈ A
      · simp [blockRowScore, cellSlope, blockDirection, indicator_of_mem ht,
          indicator_of_mem (h.mp ht)]
      · simp [blockRowScore, cellSlope, blockDirection, indicator_of_not_mem ht,
          indicator_of_not_mem (mt h.mpr ht)]
    by_cases ht : t ∈ A <;> by_cases hu : u ∈ A
    · have he := iff_of_true ht hu
      simp only [hzero F he, hzero id he, sub_self, fixedTruthTailRowChange,
        fixedTruthNearRowScore, fixedTruthRemoteRowScore, ite_self, add_zero]
    · dsimp only [A] at ht hu
      by_cases hw : u ∈ W <;>
        dsimp only [W] at hw <;>
        simp [fixedTruthTailRowChange, fixedTruthNearRowScore, fixedTruthRemoteRowScore,
          ht, hu, hw, remoteAnchor, remotePartner]
    · dsimp only [A] at ht hu
      by_cases hw : t ∈ W <;>
        dsimp only [W] at hw <;>
        simp [fixedTruthTailRowChange, fixedTruthNearRowScore, fixedTruthRemoteRowScore,
          ht, hu, hw, remoteAnchor, remotePartner]
    · have he := iff_of_false ht hu
      simp only [hzero F he, hzero id he, sub_self, fixedTruthTailRowChange,
        fixedTruthNearRowScore, fixedTruthRemoteRowScore, ite_self, add_zero]
  · simp [fixedTruthTailRowChange, fixedTruthNearRowScore, fixedTruthRemoteRowScore]

/-- The nonnegative likelihood score at a cut forces the sum of the
true, tail and middle bounds to be nonnegative. -/
theorem fixed_truth_cut_score_nonneg_bound {n : ℕ} {row : Rows Cell n} {F : ℝ → ℝ}
    {a ℓ y ρ T V N R : ℝ}
    (hcut : 0 ≤ ∑ i, blockRowScore (Ico a (a+ℓ)) F (row i))
    (htrue : (∑ i, blockRowScore (Ico a (a+ℓ)) id (row i)) ≤ V)
    (htail : (∑ i, fixedTruthTailRowChange F (Ico a (a+ℓ)) (row i)) ≤ T)
    (hnear : ∀ upper, (∑ i, fixedTruthNearRowScore F a ℓ y ρ upper (row i)) ≤ N)
    (hremote : ∀ upper, (∑ i, fixedTruthRemoteRowScore F a (a+ℓ) y ρ upper (row i)) ≤ R) :
    0 ≤ V+T+2*N+2*R := by
  have hsplit (i : Fin n) := fixed_truth_fitted_row_score_split F a ℓ y ρ (row i)
  dsimp only at hsplit
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ) (fun i _ => hsplit i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
  linarith only [hcut,htrue,htail,hnear true,hnear false,hremote true,hremote false,hs]

#print axioms fixed_truth_fitted_row_score_split
#print axioms fixed_truth_cut_score_nonneg_bound

end GW.LEANFULLB
