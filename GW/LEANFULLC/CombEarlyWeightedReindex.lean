import GW.LEANFULLC.CombEarlyWeightedAssembly
import GW.LEANFULLC.CombEarlyEmpiricalScore

/-! The weighted rank sum is the labelled empirical score of (S10.15). -/

open Finset

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANSW
open private early_cells_time_disjoint early_cell_times_ordered from GW.LEANFULLC.CombEarlyLocalRankRows

noncomputable section

private def earlyWeight (F : ℝ → ℝ) (o : LEANG1.Observation) : ℝ :=
  (1-F (visitPair o.1).2)*(combReturnLikelihoodMark F o).score (F (visitPair o.1).2)

private theorem earlyWeight_on_mark {n : ℕ} {w : Sample n} {F : ℝ → ℝ}
    (hF : F ∈ fits w) (a : Fin n) (hm : (w a).2 ≠ 0) :
    earlyWeight F (w a) =
      if (w a).2 = 1 then
        (1-F (visitPair (w a).1).2)/(F (visitPair (w a).1).2-F (visitPair (w a).1).1)
      else -1 := by
  by_cases h : (w a).2 = 1
  · simp [earlyWeight,combReturnLikelihoodMark,Mark.score,Mark.sign,Mark.gap,h,div_eq_mul_inv]
  · have h₂ : (w a).2 = 2 := by
      have hi := (w a).2.isLt
      exact Fin.ext (by omega)
    have hp : 0 < 1-F (visitPair (w a).1).2 := by
      have H := ((LEANH1.fit_log_superlevel hF).1 a).2
      change 0 < cellMass F (occupied (w a).1 (w a).2) at H
      rw [h₂,show occupied (w a).1 (2:Fin 3) = .inr (.inr ((w a).1.val 1)) from occupied_last (w a).1] at H
      exact H
    simp only [earlyWeight,combReturnLikelihoodMark,h,if_false,Mark.score,Mark.sign,Mark.gap]
    field_simp [hp.ne']

set_option maxHeartbeats 950000 in
theorem comb_early_weighted_sum_eq {D : CombDesign} (hD : D.allowed) (j : ℕ)
    (w : Sample (D.n j)) (r : CombReturnSlabRank (D.n j)) {F : ℝ → ℝ} (hF : F ∈ fits w)
    (hend : ∀ a, (visitPair (w a).1).2 ≠ 78/100 ∧ (visitPair (w a).1).2 ≠ 869/1000)
    (hends : ∀ (i : Fin (D.cells j)) a, (visitPair (w a).1).2 ≠ D.center j i-2*D.stripWidth j)
    (hr : combReturnSlabOrder false 0 (fun a => combReturnLabel D (w a))
      (fun a => (combReturnObserved (w a)).1) r) :
    (∑ i, combEarlyWeightedRankScore D j w r F i) =
      ∑ a, combEarlyWeightedScore D j F (w a) := by
  classical
  let t := combEarlyCellCuts D j
  let c := combReturnVisitCut w r
  let J (i : Fin (D.cells j)) := univ.filter fun a : Fin (D.n j) => w a ∈ combReturnSlab (t i 1) (t i 2)
  have hR := hr.1.trans (comb_return_likelihood_rows D w hend)
  have hex (i : Fin (D.cells j)) : combEarlyWeightedRankScore D j w r F i =
      ∑ a ∈ J i, earlyWeight F (w a) := by
    have hin (p : ℕ) (hp : p ∈ Finset.Ico (c (t i 1)) (c (t i 2))) :=
      (comb_return_visit_stretch_mem D w hr (t i 1) (t i 2) p).1 hp
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := early_cell_times_ordered hD j i
    unfold combEarlyWeightedRankScore
    change (∑ p ∈ Finset.Ico (c (t i 1)) (c (t i 2)),
      (1-F (combReturnRankVisit w r p))*
        (combReturnRankMark w r F p).score (F (combReturnRankVisit w r p))) = _
    refine sum_bij (fun p hp => r.2 ⟨p,(hin p hp).1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      have hp' := (hin p hp).1
      have hz := Set.mem_range_self (f := r.2) (⟨p,hp'⟩ : Fin r.1.val)
      rw [hR] at hz
      have hu := (hin p hp).2
      rw [combReturnRankVisit, dif_pos hp'] at hu
      exact mem_filter.2 ⟨mem_univ _,hu,hz.2⟩
    · intro p hp q hq he
      exact congrArg Fin.val (r.2.injective he)
    · intro a ha
      have hh := (mem_filter.1 ha).2
      obtain ⟨hu,hm⟩ := hh
      have he : a ∈ Set.range r.2 := by
        rw [hR]
        have hu₁ := (h₀.trans h₁).trans_lt hu.1
        have hu₂ := hu.2.trans (h₃.trans (h₄.trans h₅))
        exact ⟨⟨hu₁,lt_of_le_of_ne hu₂ (hend a).2⟩,hm⟩
      obtain ⟨p,rfl⟩ := he
      have hU : combReturnRankVisit w r p.val ∈ Set.Ioc (t i 1) (t i 2) := by
        simpa only [combReturnRankVisit,dif_pos p.isLt] using hu
      exact ⟨p.val,(comb_return_visit_stretch_mem D w hr (t i 1) (t i 2) p.val).2 ⟨p.isLt,hU⟩,rfl⟩
    · intro p hp
      simp only [earlyWeight,combReturnRankVisit, combReturnRankMark, dif_pos (hin p hp).1]
  have hj (i : Fin (D.cells j)) (a : Fin (D.n j)) :
      a ∈ J i ↔ (visitPair (w a).1).2 ∈ Set.Icc (t i 1) (t i 2) ∧ (w a).2 ≠ 0 := by
    have hn : (visitPair (w a).1).2 ≠ t i 1 := hends i a
    change (_ ∈ univ.filter _) ↔ _
    rw [mem_filter]
    simp only [mem_univ,true_and,combReturnSlab,Set.mem_setOf_eq,Set.mem_Ioc,Set.mem_Icc]
    exact and_congr (and_congr ⟨le_of_lt,fun h => lt_of_le_of_ne h (Ne.symm hn)⟩ Iff.rfl) Iff.rfl
  have hdis (a : Fin (D.n j)) {i l : Fin (D.cells j)} (hil : i < l)
      (hi : a ∈ J i) (hl : a ∈ J l) : False := by
    have hi' := ((mem_filter.1 hi).2 : w a ∈ combReturnSlab (t i 1) (t i 2)).1.2
    have hl' := ((mem_filter.1 hl).2 : w a ∈ combReturnSlab (t l 1) (t l 2)).1.1
    have hh := (early_cell_times_ordered hD j i).2.2.2.1.trans
      (early_cell_times_ordered hD j i).2.2.2.2.1
    have hh' := (early_cell_times_ordered hD j l).2.1
    exact (not_lt_of_ge (hi'.trans (hh.trans ((early_cells_time_disjoint hD j hil).trans hh')))) hl'
  simp_rw [hex,J,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases h : ∃ i, a ∈ J i
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single i]
    · have hm := ((hj i a).1 hi).2
      have hu : (visitPair (w a).1).2 ∈ combCurrentEarly D j :=
        Set.mem_iUnion.2 ⟨i,((hj i a).1 hi).1⟩
      rw [if_pos ((mem_filter.1 hi).2), earlyWeight_on_mark hF a hm]
      by_cases h1 : (w a).2 = 1
      · simp [combEarlyWeightedScore,combEarlyMark,h1,hu,show (1:Fin 3) ≠ 2 by decide]
      · have h2 : (w a).2 = 2 := by
          have hlt := (w a).2.isLt
          exact Fin.ext (by omega)
        simp [combEarlyWeightedScore,combEarlyMark,h1,h2,hu,show (2:Fin 3) ≠ 1 by decide]
    · intro l _ hn
      have hno : a ∉ J l := by
        intro hl
        rcases lt_or_gt_of_ne hn with hlt | hgt
        · exact hdis a hlt hl hi
        · exact hdis a hgt hi hl
      exact if_neg (fun hm => hno (mem_filter.2 ⟨mem_univ a,hm⟩))
    · simp
  · push_neg at h
    have hz (i : Fin (D.cells j)) :
        (if w a ∈ combReturnSlab (t i 1) (t i 2) then earlyWeight F (w a) else 0) = 0 :=
      if_neg (fun hm => h i (mem_filter.2 ⟨mem_univ a,hm⟩))
    simp only [hz,sum_const_zero]
    have hno (m : Fin 3) (hm : m ≠ 0) : w a ∉ combEarlyMark D j m := by
      rintro ⟨hmark,hu⟩
      obtain ⟨i,hi⟩ := Set.mem_iUnion.1 hu
      exact h i ((hj i a).2 ⟨hi,hmark ▸ hm⟩)
    simp [combEarlyWeightedScore,hno 1 (by decide),hno 2 (by decide)]

#print axioms comb_early_weighted_sum_eq

end

end GW.LEANFULLC
