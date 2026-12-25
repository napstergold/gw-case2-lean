import GW.LEANFULLC.CombEarlyLocalRankRows

/-! The conditional local score uses the same observed rows as the
potential inequalities. Its discrepancy maxima dominate the complete
tooth and gap discrepancies. -/

open Finset

namespace GW.LEANFULLC

open LEANG1

noncomputable section

private theorem comb_early_rank_oracle_sum_eq {n : ℕ} (w : Sample n)
    (r : CombReturnSlabRank n) {lo hi : ℕ} (hh : hi ≤ r.1.val) (dir : Bool) :
    let u (a : Fin r.1.val) := combReturnRankVisit w r a.val
    let z (a : Fin r.1.val) := (combReturnObserved (w (r.2 a))).2
    combEarlyOracleSum u (univ.map (combEarlyRanks lo hi hh dir)) z =
      combReturnRankOracle w r (Ico lo hi) := by
  classical
  intro u z
  let J := univ.map (combEarlyRanks lo hi hh dir)
  have he : J.map Fin.valEmbedding = Ico lo hi := by
    ext k
    simp only [mem_map, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (comb_early_ranks_mem hh dir a).1 ha
    · intro hk
      have hkn := (mem_Ico.1 hk).2.trans_le hh
      exact ⟨⟨k,hkn⟩,(comb_early_ranks_mem hh dir ⟨k,hkn⟩).2 hk,rfl⟩
  rw [← he]
  unfold combEarlyOracleSum combReturnRankOracle
  simp only [J, sum_map, Fin.valEmbedding_apply]
  apply sum_congr rfl
  intro a _
  have ha := (combEarlyRanks lo hi hh dir a).isLt
  simp only [u,z,combReturnRankMiddle,combReturnRankFirst,dif_pos ha,combReturnObserved]

private theorem comb_early_rank_discrepancy_le {D : CombDesign} (hD : D.allowed) {n : ℕ}
    (w : Sample n) (r : CombReturnSlabRank n)
    (hu : ∀ a : Fin r.1.val, combReturnRankVisit w r a.val ∈ combCheckpointBand)
    {lo hi : ℕ} (hh : hi ≤ r.1.val) (dir : Bool) (i : Fin 3)
    (hlab : ∀ a : Fin r.1.val, a.val ∈ Ico lo hi → combEarlyRankLabel D w r a.val = i) :
    let label (a : Fin r.1.val) := combEarlyRankLabel D w r a.val
    let u (a : Fin r.1.val) := combReturnRankVisit w r a.val
    let z (a : Fin r.1.val) := (combReturnObserved (w (r.2 a))).2
    combReturnRankDiscrepancy D w r (Ico lo hi) i ≤
      combEarlyDiscrepancyMax D label u (combEarlyRanks lo hi hh dir) i z := by
  classical
  intro label u z
  let e := combEarlyRanks lo hi hh dir
  let m := hi-lo
  let P := combReturnPrefixProcess D (some i) (label ∘ e) (u ∘ e)
  have he : univ.map (e.trans Fin.valEmbedding) = Ico lo hi := by
    ext k
    simp only [← map_map, mem_map, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (comb_early_ranks_mem hh dir a).1 (mem_map.2 ha)
    · intro hk
      have hkn := (mem_Ico.1 hk).2.trans_le hh
      exact ⟨⟨k,hkn⟩,mem_map.1 ((comb_early_ranks_mem hh dir ⟨k,hkn⟩).2 hk),rfl⟩
  have hP : P m (z ∘ e) = combReturnRankDiscrepancy D w r (Ico lo hi) i := by
    change combReturnPrefixDiscrepancy D i (label ∘ e) (u ∘ e) m (z ∘ e) = _
    rw [comb_return_prefix_discrepancy_eq hD i (label ∘ e) (u ∘ e) m (z ∘ e)
      (fun a => hu (e a))]
    have hf : (univ.filter fun a : Fin m => a.val < m ∧ (label ∘ e) a = i) = univ := by
      apply filter_eq_self.2
      intro a _
      exact ⟨a.isLt,hlab (e a) ((comb_early_ranks_mem hh dir (e a)).1
        (mem_map.2 ⟨a,mem_univ _,rfl⟩))⟩
    rw [hf, ← he]
    unfold combReturnDiscrepancy combReturnRankDiscrepancy
    apply iSup_congr
    intro q
    unfold combReturnCut
    rw [sum_map]
    congr 1
    apply sum_congr rfl
    intro a _
    simp only [u,z,Function.comp_apply,Function.Embedding.trans_apply,Fin.valEmbedding_apply,
      combReturnObserved,combReturnRankFirst,combReturnRankMiddle,dif_pos (e a).isLt]
  rw [← hP]
  change P m (z ∘ e) ≤ combReturnPrefixMax P m 0 (z ∘ e)
  unfold combReturnPrefixMax
  have h := le_ciSup (Finite.bddAbove_range
    (fun a : Fin (m+1) => max (P a.val (z ∘ e)-(a.val:ℝ)*0) 0)) (Fin.last m)
  exact (le_max_left _ _).trans (by simpa only [Fin.val_last,mul_zero,sub_zero] using h)

private theorem comb_early_rank_buffer_eq {D : CombDesign} (hD : D.allowed) {n : ℕ}
    (w : Sample n) (r : CombReturnSlabRank n)
    (hu : ∀ a : Fin r.1.val, combReturnRankVisit w r a.val ∈ combCheckpointBand)
    {b k : ℕ} (hbk : b ≤ k) (hk : k ≤ r.1.val) :
    let label (a : Fin r.1.val) := combEarlyRankLabel D w r a.val
    let u (a : Fin r.1.val) := combReturnRankVisit w r a.val
    let z (a : Fin r.1.val) := (combReturnObserved (w (r.2 a))).2
    combEarlyStretch D label u (combEarlyRanks b k hk true) (k-b) 0 z =
      combEarlyPrefixMax b k (fun p => combEarlyRankNoise D w r (Ico p k)) := by
  intro label u z
  have h := comb_early_prefix_max_reindex hbk (fun p => combEarlyRankNoise D w r (Ico p k)) true 0
  simp only [if_true,mul_zero,sub_zero] at h
  rw [h]
  unfold combEarlyStretch
  rw [min_self]
  simp only [combReturnPrefixMax,mul_zero,sub_zero]
  apply congrArg (fun f : Fin (k-b+1) → ℝ => ⨆ a, f a)
  funext a
  have h := comb_early_prefix_eq_rank_noise hD w r hu hk (Nat.lt_succ_iff.mp a.isLt) true
  simp only [if_true] at h
  have hz : z = fun a => (combReturnRankFirst w r a.val,combReturnRankMiddle w r a.val) := by
    funext p
    simp only [z,combReturnObserved,combReturnRankFirst,combReturnRankMiddle,dif_pos p.isLt]
  simpa only [label,u,hz,Function.comp_def] using congrArg (fun x => max x 0) h

set_option maxHeartbeats 950000 in
theorem comb_early_local_score_le_rank_score {D : CombDesign} (hD : D.allowed)
    (j : ℕ) (i : Fin (D.cells j)) (w : Sample (D.n j)) (r : CombReturnSlabRank (D.n j))
    (hend : ∀ a, (visitPair (w a).1).2 ≠ 78/100 ∧ (visitPair (w a).1).2 ≠ 869/1000)
    (hends : ∀ a, (visitPair (w a).1).2 ≠ D.center j i-2*D.stripWidth j ∧
      (visitPair (w a).1).2 ≠ D.center j i+D.stripWidth j)
    (hr : combReturnSlabOrder false 0 (fun a => combReturnLabel D (w a))
      (fun a => (combReturnObserved (w a)).1) r)
    (hu : ∀ a : Fin r.1.val, combReturnRankVisit w r a.val ∈ combCheckpointBand) :
    let label (a : Fin r.1.val) := combEarlyRankLabel D w r a.val
    let u (a : Fin r.1.val) := combReturnRankVisit w r a.val
    let z (a : Fin r.1.val) := (combReturnObserved (w (r.2 a))).2
    let c := combEarlyCellRanks D j i u
    let E := Ico (c 1).val (c 2).val
    let G := Ico (c 2).val (c 3).val
    let L := Ico (c 3).val (c 4).val
    let X := combReturnRankOracle w r
    let A := combReturnRankDiscrepancy D w r
    let R := A E 1+A G 0+A L 2
    let W := combEarlyPrefixMax (c 0).val (c 1).val
      (fun p => combEarlyRankNoise D w r (Ico p (c 1).val))
    combEarlyLocalSignedScore D label u (combEarlyRowsOfCuts c) z ≤
      (13/100:ℝ)*(max 0 (min (X E) (-X L))-|X G|-500*D.peakWidth*R)-W := by
  intro label u z c E G L X A R W
  let h (a : Fin 5) : (c a).val ≤ r.1.val := Nat.lt_succ_iff.mp (c a).isLt
  have hc (a : Fin 5) : (c a).val = combReturnVisitCut w r (combEarlyCellCuts D j i a) :=
    comb_early_cell_ranks_realized j i w r a
  have hBk : (c 0).val ≤ (c 1).val := by
    rw [hc,hc]
    exact comb_return_visit_cut_mono w r (comb_early_cell_cut_window hD j i).2.2.1
  obtain ⟨_,hE,hG,hL⟩ := comb_early_cell_rank_profiles hD j i w hend hends hr
  have hlabel (a : Fin r.1.val) (p : Fin 3) (h : combReturnLabel D (w (r.2 a)) = some p) :
      label a = p := by simp only [label,combEarlyRankLabel,dif_pos a.isLt,h,Option.getD_some]
  have hrE := comb_early_rank_discrepancy_le hD w r hu (lo := (c 1).val) (h 2) false 1
    (fun a ha => hlabel a _ (hE a (by simpa only [hc] using ha)))
  have hrG := comb_early_rank_discrepancy_le hD w r hu (lo := (c 2).val) (h 3) false 0
    (fun a ha => hlabel a _ (hG a (by simpa only [hc] using ha)))
  have hrL := comb_early_rank_discrepancy_le hD w r hu (lo := (c 3).val) (h 4) false 2
    (fun a ha => hlabel a _ (hL a (by simpa only [hc] using ha)))
  have hw := comb_early_rank_buffer_eq hD w r hu hBk (h 1)
  simp only [combEarlyLocalSignedScore,combEarlyRowsOfCuts,combEarlyToothMinimum]
  have hxe := comb_early_rank_oracle_sum_eq w r (lo := (c 1).val) (h 2) false
  have hxg := comb_early_rank_oracle_sum_eq w r (lo := (c 2).val) (h 3) false
  have hxl := comb_early_rank_oracle_sum_eq w r (lo := (c 3).val) (h 4) false
  change combEarlyOracleSum u _ z = _ at hxe hxg hxl
  change combEarlyStretch D label u _ _ 0 z = _ at hw
  rw [hxe,hxg,hxl,hw]
  have hs := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hrE hrG) hrL)
    (show 0 ≤ 500*D.peakWidth from mul_nonneg (by norm_num) hD.2.2.2.2.2.1.le)
  change _ ≤ (13/100:ℝ)*(max 0 (min (X E) (-X L))-|X G|-500*D.peakWidth*R)-W
  dsimp only [R,A,X,W,E,G,L]
  linarith only [hs]

#print axioms comb_early_local_score_le_rank_score

end

end GW.LEANFULLC
