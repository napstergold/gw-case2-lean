import GW.LEANFULLC.CombReturnSlabPrefixOrder
import GW.LEANFULLC.CombReturnSlabSwitch

/-! The likelihood interval and the slab prefix select the same rows. -/

open Set Function Finset

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open LEANSW (cutCount cutCount_le)

noncomputable section

theorem comb_return_slab_likelihood_prefix {n : ℕ} (D : CombDesign) (w : Sample n)
    {F : ℝ → ℝ} (hF : Monotone F) (backward : Bool) (cut y : ℝ)
    {r q : CombReturnSlabRank n}
    (hr : combReturnSlabOrder false 0 (fun j => combReturnLabel D (w j))
      (fun j => (combReturnObserved (w j)).1) r)
    (hq : combReturnSlabOrder backward cut (fun j => combReturnLabel D (w j))
      (fun j => (combReturnObserved (w j)).1) q) :
    let t := combReturnRankVisit w r
    let c := cutCount r.1.val (F ∘ t) y
    let b := cutCount r.1.val t cut
    let J := if backward then Finset.Ico c b else Finset.Ico b c
    ∃ k : Fin (q.1.val+1), ∀ i : Fin n,
      (∃ j : Fin q.1.val, j.val < k.val ∧ q.2 j = i) ↔
        ∃ j : Fin r.1.val, j.val ∈ J ∧ r.2 j = i := by
  intro t c b J
  obtain ⟨k, hk⟩ := comb_return_slab_order_fit_range (y := y) hq hF
  have ht : StrictMonoOn t (Set.Iio r.1.val) := by
    intro i hi j hj hij
    change i < r.1.val at hi
    change j < r.1.val at hj
    have hh := hr.2 (show (⟨i, hi⟩ : Fin r.1.val) < ⟨j, hj⟩ from hij)
    simpa only [t, combReturnRankVisit, dif_pos hi, dif_pos hj] using hh
  have hj (j : Fin r.1.val) : j.val ∈ J ↔
      combReturnSlabSide backward cut (visitPair (w (r.2 j)).1).2 ∧
        (if backward then y < F (visitPair (w (r.2 j)).1).2
          else F (visitPair (w (r.2 j)).1).2 ≤ y) := by
    have he := comb_return_slab_likelihood_interval (j := j.val) ht.monotoneOn hF backward cut y
    change j.val ∈ J ↔ j.val < r.1.val ∧ combReturnSlabSide backward cut (t j.val) ∧ _ at he
    simpa only [t, combReturnRankVisit, dif_pos j.isLt, j.isLt, true_and] using he
  refine ⟨k, fun i => (hk i).trans ?_⟩
  constructor
  · rintro ⟨hrow, hfit⟩
    have hmem : i ∈ range r.2 := by
      rw [hr.1]
      exact ⟨hrow.1, hrow.2.1, by
        have hpoint : (78/100 : ℝ) ≤ (visitPair (w i).1).2 := hrow.2.1.1
        change (0 : ℝ) < (visitPair (w i).1).2
        linarith only [hpoint]⟩
    obtain ⟨j, rfl⟩ := hmem
    exact ⟨j, (hj j).2 ⟨hrow.2.2, hfit⟩, rfl⟩
  · rintro ⟨j, hmem, rfl⟩
    have hrow : r.2 j ∈ combReturnSlabRows false 0 (fun i => combReturnLabel D (w i))
        (fun i => (combReturnObserved (w i)).1) := hr.1 ▸ mem_range_self j
    exact ⟨⟨hrow.1, hrow.2.1, ((hj j).1 hmem).1⟩, ((hj j).1 hmem).2⟩

#print axioms comb_return_slab_likelihood_prefix

end

end GW.LEANFULLC
