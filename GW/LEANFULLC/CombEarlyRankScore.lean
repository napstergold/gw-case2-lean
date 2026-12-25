import GW.LEANFULLC.CombEarlyScoreBounds
import GW.LEANFULLC.CombReturnSlabSwitch

/-! Read the scores and discrepancies of a single-label stretch in
the increasing checkpoint order. -/

open Set Finset Function

namespace GW.LEANFULLC

open LEANG1

noncomputable section

def combReturnRankFirst {n : ℕ} (w : Sample n) (r : CombReturnSlabRank n) (j : ℕ) : ℝ :=
  if hj : j < r.1.val then (visitPair (w (r.2 ⟨j,hj⟩)).1).1 else 0

def combReturnRankMiddle {n : ℕ} (w : Sample n) (r : CombReturnSlabRank n) (j : ℕ) : Bool :=
  if hj : j < r.1.val then (combReturnObserved (w (r.2 ⟨j,hj⟩))).2.2 else false

def combReturnRankOracle {n : ℕ} (w : Sample n) (r : CombReturnSlabRank n) (J : Finset ℕ) : ℝ :=
  ∑ j ∈ J, combReturnScore (combReturnRankMiddle w r j) (combReturnRankVisit w r j)
    (combReturnRankFirst w r j)

def combReturnRankDiscrepancy {n : ℕ} (D : CombDesign) (w : Sample n)
    (r : CombReturnSlabRank n) (J : Finset ℕ) (i : Fin 3) : ℝ :=
  combReturnDiscrepancy D i J (combReturnRankFirst w r) (combReturnRankVisit w r)
    (combReturnRankMiddle w r)

open private comb_return_cut_bound from GW.LEANFULLC.CombReturnStretch

theorem comb_return_rank_near_test {D : CombDesign} (h : D.allowed) {n : ℕ}
    (w : Sample n) (r : CombReturnSlabRank n) (J : Finset ℕ) (i : Fin 3)
    {F : ℝ → ℝ} (hF : Monotone F) {y e₀ B R : ℝ} (hy : y ∈ Icc (79/100 : ℝ) (87/100))
    (he₀ : 0 ≤ e₀) (he₁ : e₀ ≤ 1/1000) (he₂ : e₀ ≤ D.peakWidth) (hB : 0 ≤ B)
    (herr : ∀ i x, x ∈ combPeakInterval D i → |F x-x| ≤ e₀)
    (hrows : ∀ j ∈ J, j < r.1.val)
    (hpeak : ∀ j ∈ J, combReturnRankFirst w r j ∈ combPeakInterval D i)
    (hband : ∀ j ∈ J, combReturnRankVisit w r j ∈ combCheckpointBand)
    (hnear : ∀ j ∈ J, |combReturnRankVisit w r j-y| ≤ R)
    (hforcing : ∀ u ∈ combCheckpointBand,
      |∫ x, (F x-x)*combReturnForcing D i u y x ∂combCoreLaw i| ≤ B) :
    0 ≤ combReturnRankDiscrepancy D w r J i ∧
    |(∑ j ∈ J, (combReturnRankMark w r F j).score y) - combReturnRankOracle w r J| ≤
      (J.card : ℝ)*(205*R+3*B+80*e₀^2) + 500*D.peakWidth*combReturnRankDiscrepancy D w r J i := by
  classical
  let T := combReturnRankFirst w r
  let U := combReturnRankVisit w r
  let mid := combReturnRankMiddle w r
  have hD : ∀ a : Fin 3, combReturnDiscrepancy D a (∅ : Finset ℕ) T U mid = 0 := by
    intro a
    simp [combReturnDiscrepancy, combReturnCut]
  have hsum : (∑ a : Fin 3, combReturnDiscrepancy D a (J.filter (fun _ => i = a)) T U mid) =
      combReturnRankDiscrepancy D w r J i := by
    rw [sum_eq_single i]
    · simp [combReturnRankDiscrepancy,T,U,mid]
    · intro a _ hai
      simpa [hai.symm] using hD a
    · simp
  have hn : 0 ≤ combReturnRankDiscrepancy D w r J i := by
    unfold combReturnRankDiscrepancy combReturnDiscrepancy
    apply (abs_nonneg (combReturnCut D i J T U mid 0)).trans
    have hb : BddAbove (range (fun q : ℚ => |combReturnCut D i J T U mid q|)) :=
      ⟨J.card, fun _ ⟨q,hq⟩ => hq ▸ comb_return_cut_bound h i J T U mid hband q⟩
    exact le_ciSup hb 0
  have hs := comb_return_stretch_near_test h J (fun _ => i) T U mid F hF hy he₀ he₁ he₂
      herr hpeak hband hB hnear (fun _ hj => hforcing _ (hband _ hj))
  rw [hsum] at hs
  refine ⟨hn, ?_⟩
  rw [show (∑ j ∈ J, (combReturnRankMark w r F j).score y) =
      ∑ j ∈ J, combReturnScore (mid j) y (F (T j)) by
    apply sum_congr rfl
    intro j hj
    have hj' := hrows j hj
    simpa only [combReturnRankMark,mid,T,combReturnRankMiddle,combReturnRankFirst,dif_pos hj']
      using comb_return_likelihood_mark_score F (w (r.2 ⟨j,hj'⟩)) y]
  exact hs

#print axioms comb_return_rank_near_test

end

end GW.LEANFULLC
