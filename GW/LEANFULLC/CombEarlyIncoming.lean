import GW.LEANFULLC.CombEarlyLikelihood

/-! The incoming potential is bounded by one oriented prefix at the test
level. The fitted cut itself can serve as the zero-potential endpoint. -/

open Set Finset Function

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANSW
open private comb_localized_gap from GW.LEANFULLC.CombReturnSlabFit

noncomputable section

theorem comb_return_incoming_comparison {n : ℕ} (D : CombDesign) (w : Sample n)
    {F : ℝ → ℝ} (hF : F ∈ fits w) (hpos : 0 < F (78/100))
    (hfirst : ∀ i, (visitPair (w i).1).1 < 78/100)
    (hend : ∀ i, (visitPair (w i).1).2 ≠ 78/100 ∧ (visitPair (w i).1).2 ≠ 869/1000)
    {r : CombReturnSlabRank n}
    (hr : combReturnSlabOrder false 0 (fun j => combReturnLabel D (w j))
      (fun j => (combReturnObserved (w j)).1) r)
    {z : ℝ} (hz₀ : F (78/100) ≤ z) (hz₁ : z < F (869/1000))
    (hgap : ∀ j < r.1.val, 0 < (combReturnRankMark w r F j).gap z)
    {k : ℕ} (hk : k ≤ r.1.val) :
    let t := combReturnRankVisit w r
    let P := combPrefixPotential w F ∘ combReturnRankCut w r
    let score (j : ℕ) := (combReturnRankMark w r F j).score z
    let q := cutCount r.1.val (F ∘ t) z
    P q = 0 ∧
      (q ≤ k → P k ≤ ∑ j ∈ Ico q k, score j) ∧
      (k ≤ q → P k ≤ -(∑ j ∈ Ico k q, score j)) := by
  classical
  intro t P score q
  have hR := hr.1.trans (comb_return_likelihood_rows D w hend)
  have hm : MonotoneOn (F ∘ t) (Set.Iio r.1.val) := by
    intro i hi j hj hij
    change i < r.1.val at hi
    change j < r.1.val at hj
    apply hF.1.1
    have hh := hr.2.monotone (show (⟨i,hi⟩ : Fin r.1.val) ≤ ⟨j,hj⟩ from hij)
    simpa only [t, combReturnRankVisit, dif_pos hi, dif_pos hj] using hh
  have hqn : q ≤ r.1.val := cutCount_le _ _ _
  have hcut (j : ℕ) : (j < r.1.val ∧ F (t j) ≤ z) ↔ j < q := by
    simpa only [mem_filter, Finset.mem_range, Function.comp_apply] using
      Finset.ext_iff.mp (filter_eq_range_cutCount hm z) j
  have hbefore {j : ℕ} (hj : j < q) : F (t j) ≤ z := ((hcut j).2 hj).2
  have hafter {j : ℕ} (hj : j < r.1.val) (hqj : q ≤ j) : z < F (t j) :=
    lt_of_not_ge fun h => (not_le_of_gt ((hcut j).1 ⟨hj,h⟩)) hqj
  obtain ⟨_, hstep, hzero, hlast⟩ := comb_return_rank_potential D w hF hpos hfirst hend hr
  have hqlo : F (combReturnRankCut w r q) ≤ z := by
    by_cases hq : q = 0
    · simpa [combReturnRankCut, hq] using hz₀
    · rw [combReturnRankCut, if_neg hq]
      exact hbefore (by omega : q-1 < q)
  have hz : P q = 0 := by
    rcases lt_or_eq_of_le hqn with hq | hq
    · exact hzero q hq (hqlo.trans_lt (hafter hq le_rfl))
    · exact hq ▸ hlast ((hq ▸ hqlo).trans_lt hz₁)
  let s (j : ℕ) := (combReturnRankMark w r F j).score (F (t j))
  have hsum {a b : ℕ} (hab : a ≤ b) (hb : b ≤ r.1.val) :
      ∑ j ∈ Ico a b, s j = P b-P a := by
    calc
      _ = ∑ j ∈ Ico a b, (P (j+1)-P j) :=
        sum_congr rfl fun j hj => (hstep j ((mem_Ico.1 hj).2.trans_le hb)).symm
      _ = _ := sum_Ico_sub P hab
  have hfitGap (j : ℕ) (hj : j < r.1.val) :
      0 < (combReturnRankMark w r F j).gap (F (t j)) := by
    let i := r.2 ⟨j,hj⟩
    let o := w i
    have ho := mem_range_self (f := r.2) (⟨j,hj⟩ : Fin r.1.val)
    rw [hR] at ho
    obtain ⟨hsep,hrow⟩ := comb_return_checkpoint_localize F o (hfirst i)
    rw [if_pos (show (visitPair o.1).2 ∈ Set.Ioo (78/100 : ℝ) (869/1000) ∧
      o.2 ≠ 0 from ho)] at hrow
    change (combSwitchObservation o).localize combReturnWindow F =
      some ((visitPair o.1).2, combReturnLikelihoodMark F o) at hrow
    rw [show t j = (visitPair o.1).2 from dif_pos hj,
      show combReturnRankMark w r F j = combReturnLikelihoodMark F o from dif_pos hj,
      ← comb_localized_gap (F := F) (G := F) (fun _ _ => rfl) hsep hrow]
    exact ((LEANH1.fit_log_superlevel hF).1 i).2
  have hanti (j : ℕ) (hj : j < r.1.val) :
      (F (t j) ≤ z → score j ≤ s j) ∧ (z ≤ F (t j) → s j ≤ score j) := by
    let mark := combReturnRankMark w r F j
    have ha := mark.hasDerivAt_logTerm (hfitGap j hj)
    have hb := mark.hasDerivAt_logTerm (hgap j hj)
    have hanti := (mark.strictAntiOn_deriv (hfitGap j hj) (hgap j hj)).antitoneOn
    constructor
    · intro h
      have hh := hanti left_mem_uIcc right_mem_uIcc h
      simpa only [ha.deriv, hb.deriv] using hh
    · intro h
      have hh := hanti right_mem_uIcc left_mem_uIcc h
      simpa only [ha.deriv, hb.deriv] using hh
  refine ⟨hz, ?_, ?_⟩
  · intro hqk
    have hh := sum_le_sum (s := Ico q k) (fun j hj => by
      obtain ⟨hqj,hjk⟩ := mem_Ico.1 hj
      have hjn := hjk.trans_le hk
      exact (hanti j hjn).2 (hafter hjn hqj).le)
    simpa [hsum hqk hk, hz] using hh
  · intro hkq
    have hh := sum_le_sum (s := Ico k q) (fun j hj => by
      have hjq := (mem_Ico.1 hj).2
      exact (hanti j (hjq.trans_le hqn)).1 (hbefore hjq))
    rw [hsum hkq hqn, hz, zero_sub] at hh
    linarith only [hh]

#print axioms comb_return_incoming_comparison

end

end GW.LEANFULLC
