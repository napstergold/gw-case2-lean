import GW.LEANFULLC.CombEarlyExterior

/-! Identifying the exterior maxima under the conditional product
with the maxima used at the likelihood cuts in (S10.14). -/

open Finset

namespace GW.LEANFULLC

open LEANG1

noncomputable section

private theorem rank_prefix_map {n lo hi m : ℕ} (hh : hi ≤ n) (hm : m ≤ hi-lo)
    (backward : Bool) :
    let e := combEarlyRanks lo hi hh backward
    let R := (univ : Finset (Fin (hi-lo))).filter (fun a => a.val < m)
    R.map (e.trans Fin.valEmbedding) =
      if backward then Ico (hi-m) hi else Ico lo (lo+m) := by
  intro e R
  ext j
  simp only [R,mem_map,mem_filter,mem_univ,true_and,Function.Embedding.trans_apply,Fin.valEmbedding_apply]
  cases backward
  · simp only [Bool.false_eq_true,if_false,mem_Ico]
    constructor
    · rintro ⟨a,ha,he⟩
      change a.val < m at ha
      change lo+a.val = j at he
      omega
    · intro hj
      refine ⟨⟨j-lo,by omega⟩,?_,?_⟩
      · change j-lo < m
        omega
      · change lo+(j-lo) = j
        omega
  · simp only [if_true,mem_Ico]
    constructor
    · rintro ⟨a,ha,he⟩
      have ha' := a.isLt
      change a.val < m at ha
      change hi-1-a.val = j at he
      omega
    · intro hj
      refine ⟨⟨hi-1-j,by omega⟩,?_,?_⟩
      · change hi-1-j < m
        omega
      · change hi-1-(hi-1-j) = j
        omega

/-- Reindex each score and each discrepancy by the visited prefix in
its natural likelihood ranks. The two directions use the same sums. -/
theorem comb_early_prefix_eq_rank_noise {D : CombDesign} (hD : D.allowed) {n : ℕ}
    (w : Sample n) (r : CombReturnSlabRank n)
    (hu : ∀ a : Fin r.1.val, combReturnRankVisit w r a.val ∈ combCheckpointBand)
    {lo hi m : ℕ} (hh : hi ≤ r.1.val) (hm : m ≤ hi-lo) (backward : Bool) :
    let e := combEarlyRanks lo hi hh backward
    let label a := combEarlyRankLabel D w r (e a).val
    let u a := combReturnRankVisit w r (e a).val
    let z a := (combReturnRankFirst w r (e a).val,combReturnRankMiddle w r (e a).val)
    (∑ i : Option (Fin 3), combReturnPrefixProcess D i label u m z) =
      combEarlyRankNoise D w r (if backward then Ico (hi-m) hi else Ico lo (lo+m)) := by
  classical
  intro e label u z
  let emb := e.trans Fin.valEmbedding
  let R := (univ : Finset (Fin (hi-lo))).filter (fun a => a.val < m)
  have hmap := rank_prefix_map hh hm backward
  change R.map emb = _ at hmap
  rw [← hmap, Fintype.sum_option]
  congr 1
  · unfold combReturnPrefixProcess combReturnPrefix combReturnRankOracle
    rw [sum_map]
    simp only [R, sum_filter]
    rfl
  · apply sum_congr rfl
    intro i _
    simp only [combReturnPrefixProcess,combReturnRankDiscrepancy]
    rw [comb_return_prefix_discrepancy_eq hD i label u m z (fun a => hu (e a))]
    unfold combReturnDiscrepancy
    apply iSup_congr
    intro q
    congr 1
    have heq : (R.map emb).filter (fun p => combEarlyRankLabel D w r p = i) =
        (R.filter (fun a => label a = i)).map emb := by
      ext p
      simp only [mem_filter,mem_map]
      constructor
      · rintro ⟨⟨a,ha,rfl⟩,hb⟩
        exact ⟨a,⟨ha,hb⟩,rfl⟩
      · rintro ⟨a,⟨ha,hb⟩,rfl⟩
        exact ⟨⟨a,ha,rfl⟩,hb⟩
    rw [heq]
    simp only [combReturnCut, sum_map, R, filter_filter]
    rfl

/-- At full horizon the two exterior comparisons start and stop at
the same cuts as in the fitted incoming inequality. -/
theorem comb_early_exterior_eq_rank {D : CombDesign} (hD : D.allowed) {n : ℕ}
    (w : Sample n) (r : CombReturnSlabRank n)
    (hu : ∀ a : Fin r.1.val, combReturnRankVisit w r a.val ∈ combCheckpointBand)
    {b k : ℕ} (hb : b ≤ r.1.val) (hk : k ≤ r.1.val) (d : ℝ) :
    let label (a : Fin r.1.val) := combEarlyRankLabel D w r a.val
    let u (a : Fin r.1.val) := combReturnRankVisit w r a.val
    let z (a : Fin r.1.val) := (combReturnRankFirst w r a.val,combReturnRankMiddle w r a.val)
    let Z := combEarlyRankNoise D w r
    combEarlyExterior D label u b k hb r.1.val d z =
      combEarlyPrefixMax 0 b (fun p => Z (Ico p b)-(b-p : ℕ)*d) +
      combEarlyPrefixMax k r.1.val (fun p => Z (Ico k p)-(p-k : ℕ)*d) := by
  intro label u z Z
  have hl := comb_early_prefix_max_reindex (Nat.zero_le b) (fun p => Z (Ico p b)) true d
  have hr := comb_early_prefix_max_reindex hk (fun p => Z (Ico k p)) false d
  simp only [if_true] at hl
  simp only [Bool.false_eq_true,if_false] at hr
  rw [hl,hr]
  simp only [combEarlyExterior,Pi.add_apply,combEarlyStretch,
    min_eq_left ((Nat.sub_le _ _).trans hb),min_eq_left (Nat.sub_le _ _)]
  apply congrArg₂ (· + ·) <;> unfold combReturnPrefixMax <;> apply iSup_congr <;> intro a
  · have ha : a.val ≤ b-0 := Nat.lt_succ_iff.mp a.isLt
    have h := comb_early_prefix_eq_rank_noise hD w r hu hb ha true
    simp only [if_true] at h
    exact congrArg (fun x => max (x-(a.val:ℝ)*d) 0) h
  · have ha : a.val ≤ r.1.val-k := Nat.lt_succ_iff.mp a.isLt
    have h := comb_early_prefix_eq_rank_noise hD w r hu (lo := k) le_rfl ha false
    simp only [Bool.false_eq_true,if_false] at h
    exact congrArg (fun x => max (x-(a.val:ℝ)*d) 0) h

#print axioms comb_early_prefix_eq_rank_noise
#print axioms comb_early_exterior_eq_rank

end

end GW.LEANFULLC
