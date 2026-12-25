import GW.LEANFULLC.CombEarlyLocalSignedAverage
import GW.LEANFULLC.CombEarlyExteriorSample

/-! The four local stretches are consecutive likelihood rank intervals.
Their sizes equal the original sample counts, and distinct cells have
disjoint rank sets. -/

open Finset Function

namespace GW.LEANFULLC

open LEANG1 LEANSW
open private rankedVisit from GW.LEANFULLC.CombEarlyExteriorSample

noncomputable section

def combEarlyCellCuts (D : CombDesign) (j : ℕ) (i : Fin (D.cells j)) : Fin 5 → ℝ :=
  let z := D.center j i
  let d := D.stripWidth j
  let s := D.spacing j
  ![z-s/2+s/8, z-2*d, z-d, z+d, z+2*d]

def combEarlyCellRanks {n : ℕ} (D : CombDesign) (j : ℕ) (i : Fin (D.cells j))
    (u : Fin n → ℝ) (a : Fin 5) : Fin (n+1) :=
  ⟨cutCount n (rankedVisit u) (combEarlyCellCuts D j i a),
    Nat.lt_succ_of_le (cutCount_le ..)⟩

def combEarlyRowsOfCuts {n : ℕ} (c : Fin 5 → Fin (n+1)) : CombEarlyLocalRows n where
  earlySize := (c 2).val-(c 1).val
  gapSize := (c 3).val-(c 2).val
  lateSize := (c 4).val-(c 3).val
  bufferSize := (c 1).val-(c 0).val
  early := combEarlyRanks (c 1).val (c 2).val (Nat.lt_succ_iff.mp (c 2).isLt) false
  gap := combEarlyRanks (c 2).val (c 3).val (Nat.lt_succ_iff.mp (c 3).isLt) false
  late := combEarlyRanks (c 3).val (c 4).val (Nat.lt_succ_iff.mp (c 4).isLt) false
  buffer := combEarlyRanks (c 0).val (c 1).val (Nat.lt_succ_iff.mp (c 1).isLt) true

theorem comb_early_ranks_mem {n lo hi : ℕ} (hh : hi ≤ n) (dir : Bool) (a : Fin n) :
    a ∈ univ.map (combEarlyRanks lo hi hh dir) ↔ a.val ∈ Ico lo hi := by
  classical
  constructor
  · rintro ha
    obtain ⟨i,_,he⟩ := mem_map.1 ha
    have hi' := i.isLt
    have he' := congrArg Fin.val he
    rw [mem_Ico]
    cases dir
    · change lo+i.val = a.val at he'
      omega
    · change hi-1-i.val = a.val at he'
      omega
  · intro ha
    obtain ⟨hl,hu⟩ := mem_Ico.1 ha
    apply mem_map.2
    cases dir
    · refine ⟨⟨a.val-lo,by omega⟩,mem_univ _,Fin.ext ?_⟩
      change lo+(a.val-lo) = a.val
      omega
    · refine ⟨⟨hi-1-a.val,by omega⟩,mem_univ _,Fin.ext ?_⟩
      change hi-1-(hi-1-a.val) = a.val
      omega

theorem comb_early_cell_ranks_realized {D : CombDesign} (j : ℕ) (i : Fin (D.cells j))
    (w : Sample (D.n j)) (r : CombReturnSlabRank (D.n j)) (a : Fin 5) :
    (combEarlyCellRanks D j i (fun k : Fin r.1.val => combReturnRankVisit w r k.val) a).val =
      combReturnVisitCut w r (combEarlyCellCuts D j i a) := by
  have he : rankedVisit (fun k : Fin r.1.val => combReturnRankVisit w r k.val) =
      combReturnRankVisit w r := by
    funext k
    by_cases hk : k < r.1.val
    · simp only [rankedVisit, dif_pos hk]
    · simp only [rankedVisit, combReturnRankVisit, dif_neg hk]
  simp only [combEarlyCellRanks, combReturnVisitCut, he]

private theorem early_cell_times_ordered {D : CombDesign} (hD : D.allowed) (j : ℕ)
    (i : Fin (D.cells j)) :
    let t := combEarlyCellCuts D j i
    (78/100:ℝ) ≤ t 0 ∧ t 0 ≤ t 1 ∧ t 1 ≤ t 2 ∧ t 2 ≤ t 3 ∧ t 3 ≤ t 4 ∧
      t 4 ≤ (869/1000:ℝ) := by
  obtain ⟨ha,hb,h₀,h₁,h₂,h₃,_⟩ := comb_early_cell_cut_window hD j i
  exact ⟨ha,h₀,h₁,h₂,h₃,hb⟩

private theorem early_cells_time_disjoint {D : CombDesign} (hD : D.allowed) (j : ℕ)
    {i k : Fin (D.cells j)} (hik : i < k) :
    combEarlyCellCuts D j i 4 ≤ combEarlyCellCuts D j k 0 := by
  let s := D.spacing j
  have hs : 0 ≤ s := (div_pos (div_pos (comb_stage_positive hD j).1 (by norm_num))
    (Nat.cast_pos.2 (Nat.zero_lt_of_lt i.isLt))).le
  obtain ⟨_,_,ha,hb,hc,hd,hi⟩ := comb_early_cell_cut_window hD j i
  obtain ⟨_,_,ha',hb',hc',hd',hk⟩ := comb_early_cell_cut_window hD j k
  have hii := (hi ⟨ha.trans (hb.trans (hc.trans hd)),le_rfl⟩).2
  have hkk := (hk ⟨le_rfl,ha'.trans (hb'.trans (hc'.trans hd'))⟩).1
  have h : (i.val:ℝ)+1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt hik
  exact hii.le.trans ((add_le_add_left (mul_le_mul_of_nonneg_right h hs) _).trans hkk.le)

set_option maxHeartbeats 650000 in
theorem comb_early_local_rows_counts {D : CombDesign} (hD : D.allowed) (j : ℕ)
    (w : Sample (D.n j)) (r : CombReturnSlabRank (D.n j))
    (hend : ∀ a, (visitPair (w a).1).2 ≠ 78/100 ∧ (visitPair (w a).1).2 ≠ 869/1000)
    (hr : combReturnSlabOrder false 0 (fun a => combReturnLabel D (w a))
      (fun a => (combReturnObserved (w a)).1) r)
    (i : Fin (D.cells j)) (hcount : combEarlyCellCounts D j i w) :
    let u (a : Fin r.1.val) := combReturnRankVisit w r a.val
    let N := (D.n j:ℝ)*D.a j/D.cells j
    (combEarlyRowsOfCuts (combEarlyCellRanks D j i u)).counts D N := by
  classical
  intro u N
  let t := combEarlyCellCuts D j i
  let c := combEarlyCellRanks D j i u
  let a := combEarlyRowsOfCuts c
  have hc (l : Fin 5) : (c l).val = combReturnVisitCut w r (t l) :=
    comb_early_cell_ranks_realized j i w r l
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := early_cell_times_ordered hD j i
  have card (l k : Fin 5) (hl : (78/100:ℝ) ≤ t l) (hk : t k ≤ (869/1000:ℝ)) :
      (((c k).val-(c l).val : ℕ):ℝ) = combSampleSlabCount w (t l) (t k) := by
    rw [hc k, hc l, ← Nat.card_Ico, comb_return_visit_stretch_card D w hend hr hl hk]
    unfold combSampleSlabCount
    apply congrArg (fun S : Finset (Fin (D.n j)) => (S.card : ℝ))
    ext p
    simp only [mem_filter,mem_univ,true_and,combReturnSlab,Set.mem_setOf_eq]
  have hB := card 0 1 h₀ (h₂.trans (h₃.trans (h₄.trans h₅)))
  have hE := card 1 2 (h₀.trans h₁) (h₃.trans (h₄.trans h₅))
  have hG := card 2 3 (h₀.trans (h₁.trans h₂)) (h₄.trans h₅)
  have hL := card 3 4 (h₀.trans (h₁.trans (h₂.trans h₃))) h₅
  change a.counts D N
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.2
    intro k hek hlk
    have he := (comb_early_ranks_mem (Nat.lt_succ_iff.mp (c 2).isLt) false k).1 hek
    have hl := (comb_early_ranks_mem (Nat.lt_succ_iff.mp (c 4).isLt) false k).1 hlk
    have hmid : (c 2).val ≤ (c 3).val := by
      rw [hc,hc]
      exact comb_return_visit_cut_mono w r h₃
    exact (not_lt_of_ge (hmid.trans (mem_Ico.1 hl).1)) (mem_Ico.1 he).2
  · change N/8 ≤ (((c 2).val-(c 1).val : ℕ):ℝ) ∧ (((c 2).val-(c 1).val : ℕ):ℝ) ≤ N
    rw [hE]
    exact hcount.1
  · change N/8 ≤ (((c 4).val-(c 3).val : ℕ):ℝ) ∧ (((c 4).val-(c 3).val : ℕ):ℝ) ≤ N
    rw [hL]
    exact hcount.2.1
  · change (((c 3).val-(c 2).val : ℕ):ℝ) ≤ _
    rw [hG]
    exact hcount.2.2.1
  · change (((c 1).val-(c 0).val : ℕ):ℝ) ≤ _
    rw [hB]
    exact hcount.2.2.2

set_option maxHeartbeats 600000 in
theorem comb_early_local_rows_disjoint {D : CombDesign} (hD : D.allowed) (j : ℕ)
    (w : Sample (D.n j)) (r : CombReturnSlabRank (D.n j)) :
    let u (a : Fin r.1.val) := combReturnRankVisit w r a.val
    Pairwise (Disjoint on fun i : Fin (D.cells j) => (combEarlyRowsOfCuts (combEarlyCellRanks D j i u)).ranks) := by
  classical
  intro u
  let c (i : Fin (D.cells j)) := combEarlyCellRanks D j i u
  let A (i : Fin (D.cells j)) := (combEarlyRowsOfCuts (c i)).ranks
  have hc i p : (c i p).val = combReturnVisitCut w r (combEarlyCellCuts D j i p) :=
    comb_early_cell_ranks_realized j i w r p
  have hs (i : Fin (D.cells j)) :
      ∀ k ∈ A i, k.val ∈ Ico (c i 0).val (c i 4).val := by
    obtain ⟨_,h₁,h₂,h₃,h₄,_⟩ := early_cell_times_ordered hD j i
    have hu₁ : (c i 0).val ≤ (c i 1).val := by rw [hc,hc]; exact comb_return_visit_cut_mono w r h₁
    have hu₂ : (c i 1).val ≤ (c i 2).val := by rw [hc,hc]; exact comb_return_visit_cut_mono w r h₂
    have hu₃ : (c i 2).val ≤ (c i 3).val := by rw [hc,hc]; exact comb_return_visit_cut_mono w r h₃
    have hu₄ : (c i 3).val ≤ (c i 4).val := by rw [hc,hc]; exact comb_return_visit_cut_mono w r h₄
    intro k hk
    simp only [A,CombEarlyLocalRows.ranks,combEarlyRowsOfCuts,mem_union,comb_early_ranks_mem] at hk
    simp only [mem_Ico] at hk ⊢
    rcases hk with ((h|h)|h)|h <;> omega
  have hh {i l : Fin (D.cells j)} (hil : i < l) : Disjoint (A i) (A l) := by
    apply Finset.disjoint_left.2
    intro k hki hkl
    have hs₀ := (mem_Ico.1 (hs i k hki)).2
    have hs₁ := (mem_Ico.1 (hs l k hkl)).1
    have hmid : (c i 4).val ≤ (c l 0).val := by
      rw [hc,hc]
      exact comb_return_visit_cut_mono w r (early_cells_time_disjoint hD j hil)
    exact (not_lt_of_ge (hmid.trans hs₁)) hs₀
  intro i l hil
  rcases lt_or_gt_of_ne hil with h | h
  · exact hh h
  · exact (hh h).symm

#print axioms comb_early_local_rows_counts
#print axioms comb_early_local_rows_disjoint

end

end GW.LEANFULLC
