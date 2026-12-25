import GW.LEANFULLC.CombEarlyCell

/-! Turn visit-time cuts into consecutive stretches of the likelihood ranks. -/

open Finset

namespace GW.LEANFULLC

open LEANG1 LEANSW

noncomputable section

/-- The number of ranked non-left second visits at or below a cut. -/
def combReturnVisitCut {n : ℕ} (w : Sample n) (r : CombReturnSlabRank n) (x : ℝ) : ℕ :=
  cutCount r.1.val (combReturnRankVisit w r) x

theorem comb_return_rank_visit_mono {n : ℕ} (D : CombDesign) (w : Sample n)
    {r : CombReturnSlabRank n} (hr : combReturnSlabOrder false 0
      (fun j => combReturnLabel D (w j)) (fun j => (combReturnObserved (w j)).1) r) :
    MonotoneOn (combReturnRankVisit w r) (Set.Iio r.1.val) := by
  intro i hi j hj hij
  change i < r.1.val at hi
  change j < r.1.val at hj
  simpa only [combReturnRankVisit, dif_pos hi, dif_pos hj, combReturnSlabKey, Bool.false_eq_true,
    if_false] using hr.2.monotone (show (⟨i,hi⟩ : Fin r.1.val) ≤ ⟨j,hj⟩ from hij)

theorem comb_return_visit_cut_mono {n : ℕ} (w : Sample n) (r : CombReturnSlabRank n) :
    Monotone (combReturnVisitCut w r) := by
  classical
  intro x y hxy
  unfold combReturnVisitCut cutCount
  apply card_le_card
  intro j hj
  obtain ⟨hj, hx⟩ := mem_filter.1 hj
  exact mem_filter.2 ⟨hj,hx.trans hxy⟩

theorem comb_return_visit_cut_mem {n : ℕ} (D : CombDesign) (w : Sample n)
    {r : CombReturnSlabRank n} (hr : combReturnSlabOrder false 0
      (fun j => combReturnLabel D (w j)) (fun j => (combReturnObserved (w j)).1) r)
    {j : ℕ} (hj : j < r.1.val) (x : ℝ) :
    j < combReturnVisitCut w r x ↔ combReturnRankVisit w r j ≤ x := by
  classical
  have he := Finset.ext_iff.mp (filter_eq_range_cutCount (comb_return_rank_visit_mono D w hr) x) j
  simpa only [mem_filter, mem_range, hj, true_and, combReturnVisitCut] using he.symm

theorem comb_return_visit_stretch_mem {n : ℕ} (D : CombDesign) (w : Sample n)
    {r : CombReturnSlabRank n} (hr : combReturnSlabOrder false 0
      (fun j => combReturnLabel D (w j)) (fun j => (combReturnObserved (w j)).1) r)
    (x y : ℝ) (j : ℕ) :
    j ∈ Ico (combReturnVisitCut w r x) (combReturnVisitCut w r y) ↔
      j < r.1.val ∧ combReturnRankVisit w r j ∈ Set.Ioc x y := by
  constructor
  · intro hj
    obtain ⟨hx,hy⟩ := mem_Ico.1 hj
    have hjr := hy.trans_le (cutCount_le _ _ _)
    exact ⟨hjr,lt_of_not_ge (fun h => (not_lt_of_ge hx)
      ((comb_return_visit_cut_mem D w hr hjr x).2 h)),
      (comb_return_visit_cut_mem D w hr hjr y).1 hy⟩
  · rintro ⟨hjr,hx,hy⟩
    exact mem_Ico.2 ⟨le_of_not_gt (fun h => (not_le_of_gt hx)
      ((comb_return_visit_cut_mem D w hr hjr x).1 h)),
      (comb_return_visit_cut_mem D w hr hjr y).2 hy⟩

/-- The likelihood stretch counts the non-left original records on the
same interval. This identifies the rank count with the sampling count. -/
theorem comb_return_visit_stretch_card {n : ℕ} (D : CombDesign) (w : Sample n)
    (hend : ∀ i, (visitPair (w i).1).2 ≠ 78/100 ∧ (visitPair (w i).1).2 ≠ 869/1000)
    {r : CombReturnSlabRank n} (hr : combReturnSlabOrder false 0
      (fun j => combReturnLabel D (w j)) (fun j => (combReturnObserved (w j)).1) r)
    {x y : ℝ} (hx : (78:ℝ)/100 ≤ x) (hy : y ≤ (869:ℝ)/1000) :
    (Ico (combReturnVisitCut w r x) (combReturnVisitCut w r y)).card =
      (univ.filter (fun i => (visitPair (w i).1).2 ∈ Set.Ioc x y ∧ (w i).2 ≠ 0)).card := by
  classical
  have hR := hr.1.trans (comb_return_likelihood_rows D w hend)
  have hin (j : ℕ) (hj : j ∈ Ico (combReturnVisitCut w r x) (combReturnVisitCut w r y)) :=
    (comb_return_visit_stretch_mem D w hr x y j).1 hj
  refine card_bij (fun j hj => r.2 ⟨j,(hin j hj).1⟩) ?_ ?_ ?_
  · intro j hj
    let a : Fin r.1.val := ⟨j,(hin j hj).1⟩
    have ha := Set.mem_range_self (f := r.2) a
    rw [hR] at ha
    have hv := (hin j hj).2
    rw [combReturnRankVisit, dif_pos (hin j hj).1] at hv
    exact mem_filter.2 ⟨mem_univ _,hv,ha.2⟩
  · intro j hj k hk heq
    exact congrArg Fin.val (r.2.injective heq)
  · intro i hi
    obtain ⟨hi,hm⟩ := (mem_filter.1 hi).2
    have hiR : i ∈ Set.range r.2 := by
      rw [hR]
      have hend' := (hend i).2
      exact ⟨⟨hx.trans_lt hi.1, lt_of_le_of_ne (hi.2.trans hy) hend'⟩,hm⟩
    obtain ⟨j,rfl⟩ := hiR
    have hv : combReturnRankVisit w r j.val ∈ Set.Ioc x y := by
      simpa only [combReturnRankVisit, dif_pos j.isLt] using hi
    have hj := (comb_return_visit_stretch_mem D w hr x y j.val).2 ⟨j.isLt,hv⟩
    exact ⟨j.val,hj,rfl⟩

#print axioms comb_return_rank_visit_mono
#print axioms comb_return_visit_cut_mono
#print axioms comb_return_visit_cut_mem
#print axioms comb_return_visit_stretch_mem
#print axioms comb_return_visit_stretch_card

end

end GW.LEANFULLC
