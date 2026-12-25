import GW.LEANFULLC.CombEarlyFittedScore
import GW.LEANFULLC.CombEarlyConstruction

/-! Convert the two potential bounds and the cell-average estimates
into the numerical sign in S10.5. -/

open Finset

namespace GW.LEANFULLC

open LEANG1 LEANJ4A

noncomputable section

theorem comb_early_average_positive {ι : Type*} (J : Finset ι)
    (Pout Pin score : ι → ℝ) (Q E : ℝ)
    (hscore : ∀ i ∈ J, (13/100 : ℝ)*Pout i-Pin i ≤ score i)
    (hout : (1/1000 : ℝ)*(3/4-1/8)*Q-E ≤ ∑ i ∈ J, Pout i)
    (hin : (∑ i ∈ J, Pin i) ≤ (1/1000 : ℝ)*(2/128)*Q+E)
    (hE : (113/100 : ℝ)*E ≤ (1/1000 : ℝ)*(11/320)*Q) :
    (1/1000 : ℝ)/32*Q ≤ ∑ i ∈ J, score i := by
  have hSum := sum_le_sum hscore
  rw [sum_sub_distrib, ← mul_sum] at hSum
  linarith only [hSum,hout,hin,hE]

/-- Summation by parts on the actual early tooth gives the lower bound
with coefficient .13. The tooth count ensures there is a last rank. -/
theorem comb_early_cell_weighted_score {D : CombDesign} (hD : D.allowed) (j : ℕ)
    (i : Fin (D.cells j)) (w : Sample (D.n j)) {F : ℝ → ℝ} (hF : F ∈ fits w)
    (hcoarse : ∀ x ∈ Set.Icc (1/10 : ℝ) (9/10), |F x-x| ≤ coarseRadius (D.n j))
    (he : coarseRadius (D.n j) ≤ 1/1000)
    (hfirst : ∀ a, (visitPair (w a).1).1 < 78/100)
    (hend : ∀ a, (visitPair (w a).1).2 ≠ 78/100 ∧ (visitPair (w a).1).2 ≠ 869/1000)
    {r : CombReturnSlabRank (D.n j)}
    (hr : combReturnSlabOrder false 0 (fun a => combReturnLabel D (w a))
      (fun a => (combReturnObserved (w a)).1) r)
    (hcounts : combEarlyCellCounts D j i w) :
    let z := D.center j i
    let d := D.stripWidth j
    let k := combReturnVisitCut w r (z-2*d)
    let m := combReturnVisitCut w r (z-d)
    let P := combPrefixPotential w F ∘ combReturnRankCut w r
    let y := F ∘ combReturnRankVisit w r
    (13/100 : ℝ)*P m-P k ≤
      ∑ a ∈ Ico k m, (1-y a)*(combReturnRankMark w r F a).score (y a) := by
  classical
  intro z d k m P y
  obtain ⟨ha,hu,hab,hb₁,hb₂,hb₃,_⟩ := comb_early_cell_cut_window hD j i
  have hcut₀ : (78:ℝ)/100 ≤ z-2*d := ha.trans hab
  have hcut₁ : z-d ≤ (869:ℝ)/1000 := hb₂.trans (hb₃.trans hu)
  have hN := (comb_early_cell_scale hD j).1
  have hcnt : 0 < combSampleSlabCount w (z-2*d) (z-d) :=
    (div_pos hN (by norm_num)).trans_le hcounts.1.1
  have hcard : ((Ico k m).card : ℝ) = combSampleSlabCount w (z-2*d) (z-d) := by
    rw [comb_return_visit_stretch_card D w hend hr hcut₀ hcut₁]
    unfold combSampleSlabCount
    apply congrArg (fun S : Finset (Fin (D.n j)) => (S.card : ℝ))
    ext a
    simp only [mem_filter,mem_univ,true_and,combReturnSlab,Set.mem_setOf_eq]
  have hkm : k < m := by
    have hh : 0 < ((Ico k m).card : ℝ) := hcard.symm ▸ hcnt
    have hp : 0 < (Ico k m).card := by exact_mod_cast hh
    rw [Nat.card_Ico] at hp
    omega
  have hmr : m ≤ r.1.val := LEANSW.cutCount_le _ _ _
  let p := m-k-1
  have hlast : k+p = m-1 := by dsimp only [p]; omega
  have hm' : k+p < r.1.val := by omega
  have hv := ((comb_return_visit_stretch_mem D w hr (z-2*d) (z-d) (k+p)).1
    (mem_Ico.2 ⟨Nat.le_add_right _ _, by omega⟩)).2
  have hz : z ≤ (69:ℝ)/80 := (comb_early_cell_tests hD j i).2.2
  have hd : 0 ≤ d := (comb_strip_inside_cell hD j i).1.le
  have hv₀ := hcut₀.trans hv.1.le
  have hv₁ := hv.2.trans (sub_le_self _ hd)
  have h95 : combReturnRankVisit w r (k+p) ∈ Set.Icc (1/10 : ℝ) (9/10) :=
    ⟨(by norm_num : (1:ℝ)/10 ≤ 78/100).trans hv₀,
      hv₁.trans (hz.trans (by norm_num))⟩
  have hfit := (abs_le.1 (hcoarse _ h95)).2
  have hupper : y (k+p) ≤ 87/100 := by
    change F (combReturnRankVisit w r (k+p)) ≤ _
    linarith only [hv₁,hz,hfit,he]
  have hinit := (abs_le.1 (hcoarse (78/100) (by constructor <;> norm_num))).1
  have hpos : 0 < F (78/100) := by linarith only [hinit,he]
  have hW := comb_early_fitted_weighted_score D w hF hpos hfirst hend hr hm' hupper
  have hlastCut : k+p+1 = m := by omega
  change (13/100 : ℝ)*P (k+p+1)-P k ≤ _ at hW
  rw [hlastCut] at hW
  have hsum (f : ℕ → ℝ) :
      (∑ a ∈ Finset.range (p+1), f (k+a)) = ∑ a ∈ Ico k m, f a := by
    rw [sum_Ico_eq_sum_range]
    have hmp : m-k = p+1 := by omega
    rw [hmp]
  exact hW.trans_eq (hsum (fun a => (1-y a)*(combReturnRankMark w r F a).score (y a)))

#print axioms comb_early_average_positive
#print axioms comb_early_cell_weighted_score

end

end GW.LEANFULLC
