import GW.LEANFULLC.CombEarlyLikelihood
import GW.LEANFULLC.CombEarlyWeightedScore

/-! The outgoing potential at the end of the early tooth. -/

open Set Finset Function

namespace GW.LEANFULLC

open LEANG1 LEANSW
open private comb_localized_gap from GW.LEANFULLC.CombReturnSlabFit

noncomputable section

/-- The two signed test-score bounds apply to the actual ordinary
likelihood potential when the three consecutive stretches are an
early tooth, its inner gap, and a late tooth. -/
theorem comb_early_fitted_outgoing_bound {n : ℕ} (D : CombDesign) (w : Sample n)
    {F : ℝ → ℝ} (hF : F ∈ fits w) (hpos : 0 < F (78/100))
    (hfirst : ∀ i, (visitPair (w i).1).1 < 78/100)
    (hend : ∀ i, (visitPair (w i).1).2 ≠ 78/100 ∧ (visitPair (w i).1).2 ≠ 869/1000)
    {r : CombReturnSlabRank n}
    (hr : combReturnSlabOrder false 0 (fun j => combReturnLabel D (w j))
      (fun j => (combReturnObserved (w j)).1) r)
    {k m l : ℕ} (hkm : k ≤ m) (hml : m ≤ l) (hl : l ≤ r.1.val)
    {z E L B : ℝ} (hB : 0 ≤ B) (hz : F (78/100) < z) (hz' : z < 1)
    (hE : E-B ≤ ∑ j ∈ Ico k m, (combReturnRankMark w r F j).score z)
    (hL : L-B ≤ -(∑ j ∈ Ico m l, (combReturnRankMark w r F j).score z)) :
    max 0 (min E L)-B ≤ combPrefixPotential w F (combReturnRankCut w r m) := by
  let t := combReturnRankVisit w r
  let P := combPrefixPotential w F ∘ combReturnRankCut w r
  let mark := combReturnRankMark w r F
  let y (j : ℕ) := F (if j < r.1.val then t j else 869/1000)
  have hrows := hr.1.trans (comb_return_likelihood_rows D w hend)
  have hwindow (j : Fin r.1.val) :
      (visitPair (w (r.2 j)).1).2 ∈ combReturnWindow ∧ (w (r.2 j)).2 ≠ 0 :=
    by
      change r.2 j ∈ {j | (visitPair (w j).1).2 ∈ combReturnWindow ∧ (w j).2 ≠ 0}
      rw [← hrows]
      exact mem_range_self j
  have hy : Monotone y := by
    intro i j hij
    apply hF.1.1
    by_cases hj : j < r.1.val
    · have hi := lt_of_le_of_lt hij hj
      simpa only [if_pos hi, if_pos hj, t, combReturnRankVisit, dif_pos hi, dif_pos hj]
        using hr.2.monotone (show (⟨i,hi⟩ : Fin r.1.val) ≤ ⟨j,hj⟩ from hij)
    · rw [if_neg hj]
      by_cases hi : i < r.1.val
      · rw [if_pos hi, show t i = (visitPair (w (r.2 ⟨i,hi⟩)).1).2 from dif_pos hi]
        exact (hwindow ⟨i,hi⟩).1.2.le
      · rw [if_neg hi]
  obtain ⟨hnonneg, hstep, _, _⟩ := comb_return_rank_potential D w hF hpos hfirst hend hr
  have hcompare (j : ℕ) (hj : j < r.1.val) :
      (y j ≤ z → (mark j).score z ≤ (mark j).score (y j)) ∧
      (z ≤ y j → (mark j).score (y j) ≤ (mark j).score z) := by
    let i := r.2 ⟨j,hj⟩
    let o := w i
    have hrow := hwindow ⟨j,hj⟩
    obtain ⟨hsep, hloc⟩ := comb_return_checkpoint_localize F o (hfirst i)
    rw [if_pos (show (visitPair o.1).2 ∈ Set.Ioo (78/100 : ℝ) (869/1000) ∧ o.2 ≠ 0 from hrow)] at hloc
    change (combSwitchObservation o).localize combReturnWindow F =
      some ((visitPair o.1).2, combReturnLikelihoodMark F o) at hloc
    have hf : 0 < (mark j).gap (y j) := by
      rw [show mark j = combReturnLikelihoodMark F o from dif_pos hj,
        show y j = F (visitPair o.1).2 from by simp only [y,if_pos hj,t,combReturnRankVisit,dif_pos hj,i,o],
        ← comb_localized_gap (F := F) (G := F) (fun _ _ => rfl) hsep hloc]
      exact ((LEANH1.fit_log_superlevel hF).1 i).2
    have ht : 0 < (mark j).gap z := by
      rw [show mark j = combReturnLikelihoodMark F o from dif_pos hj]
      unfold combReturnLikelihoodMark
      split_ifs
      · change 0 < z - F (visitPair o.1).1
        exact sub_pos.2 ((hF.1.1 (hfirst i).le).trans_lt hz)
      · exact sub_pos.2 hz'
    have ha := ((mark j).hasDerivAt_logTerm hf).deriv
    have hb := ((mark j).hasDerivAt_logTerm ht).deriv
    have hanti := ((mark j).strictAntiOn_deriv hf ht).antitoneOn
    constructor
    · intro h
      simpa only [ha,hb] using hanti left_mem_uIcc right_mem_uIcc h
    · intro h
      simpa only [ha,hb] using hanti right_mem_uIcc left_mem_uIcc h
  exact comb_early_outgoing_potential P y (fun j => (mark j).score) hkm hml hy
    (fun j hj => by
      have hj' := (mem_Ico.1 hj).2.trans_le hl
      simpa only [y,if_pos hj'] using (hstep j hj').symm)
    (hnonneg k) (hnonneg m) (hnonneg l) hB
    (fun j hj => (hcompare j ((mem_Ico.1 hj).2.trans_le (hml.trans hl))).1)
    (fun j hj => (hcompare j ((mem_Ico.1 hj).2.trans_le hl)).2)
    hE hL

#print axioms comb_early_fitted_outgoing_bound

end

end GW.LEANFULLC
