import GW.LEANFULLC.CombReturnSlabIdentify
import GW.LEANFULLC.CombReturnSlabFitCover

/-! Transfer the score sign and the slab count from the ordinary
likelihood interval to the prefix in the sample event. -/

open MeasureTheory Set Function
open scoped BigOperators

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open LEANSW (cutCount prefixScore)

noncomputable section

theorem comb_return_slab_likelihood_score {n : ℕ} (D : CombDesign) (w : Sample n)
    {F : ℝ → ℝ} (hF : Monotone F) (backward : Bool) (u x y : ℝ)
    {r q : CombReturnSlabRank n}
    (hr : combReturnSlabOrder false 0 (fun j => combReturnLabel D (w j))
      (fun j => (combReturnObserved (w j)).1) r)
    (hq : combReturnSlabOrder backward (combReturnSlabCut backward u x)
      (fun j => combReturnLabel D (w j)) (fun j => (combReturnObserved (w j)).1) q)
    (hband : Ioc (combReturnSlabLower backward u x) (combReturnSlabUpper backward u x)
      ⊆ combCheckpointBand)
    (hex : if backward then y < F u else F u ≤ y)
    (hmin : ∀ k ≤ r.1.val, prefixScore (fun j => (combReturnRankMark w r F j).score y)
      (cutCount r.1.val (F ∘ combReturnRankVisit w r) y) ≤
        prefixScore (fun j => (combReturnRankMark w r F j).score y) k) :
    ∃ k : Fin (q.1.val+1),
      combReturnSlabCount (combReturnSlabLower backward u x)
        (combReturnSlabUpper backward u x) w ≤ k.val ∧
      0 ≤ (if backward then (1 : ℝ) else -1) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin q.1.val => j.val < k.val),
          combReturnScore (combReturnObserved (w (q.2 j))).2.2 y
            (F (combReturnObserved (w (q.2 j))).2.1) := by
  classical
  let t := combReturnRankVisit w r
  let s (j : ℕ) := (combReturnRankMark w r F j).score y
  let cut := combReturnSlabCut backward u x
  let c := cutCount r.1.val (F ∘ t) y
  let b := cutCount r.1.val t cut
  let I := if backward then Finset.Ico c b else Finset.Ico b c
  let I' := Finset.univ.filter (fun j : Fin r.1.val => j.val ∈ I)
  let J := I'.map r.2
  obtain ⟨k, hk⟩ := comb_return_slab_likelihood_prefix D w hF backward cut y hr hq
  have hkJ (i : Fin n) : i ∈ J ↔ ∃ j : Fin q.1.val, j.val < k.val ∧ q.2 j = i := by
    rw [hk i]
    simp [J, I', I, b, c, t]
  let P := Finset.univ.filter (fun j : Fin q.1.val => j.val < k.val)
  have hPJ : P.map q.2 = J := by
    ext i
    simp [P, hkJ]
  have hcardJ : J.card = k.val :=
    (comb_return_slab_prefix_reindex q.2 (Nat.le_of_lt_succ k.isLt) hkJ).1
  have ht : MonotoneOn t (Set.Iio r.1.val) := by
    intro i hi j hj hij
    change i < r.1.val at hi
    change j < r.1.val at hj
    have hh := hr.2.monotone (show (⟨i, hi⟩ : Fin r.1.val) ≤ ⟨j, hj⟩ from hij)
    simpa only [t, combReturnRankVisit, dif_pos hi, dif_pos hj] using hh
  have hI (j : ℕ) (hj : j ∈ I) : j < r.1.val :=
    ((comb_return_slab_likelihood_interval (j := j) ht hF backward cut y).1 hj).1
  have hmap : I'.map Fin.valEmbedding = I := by
    ext j
    simp only [I', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi, fun hj => ⟨⟨j, hI j hj⟩, hj, rfl⟩⟩
  have hsign :
      0 ≤ (if backward then (1 : ℝ) else -1) * ∑ j ∈ I, s j := by
    cases backward
    · have hh := (comb_return_lower_slab_fit (x := x) hF ht (show F u ≤ y from hex) hmin).1
      change 0 ≤ (-1 : ℝ) * ∑ j ∈ Finset.Ico b c, s j
      rw [neg_one_mul, neg_nonneg]
      exact hh
    · have hh := (comb_return_upper_slab_fit (x := x) hF ht (show y < F u from hex) hmin).1
      change 0 ≤ (1 : ℝ) * ∑ j ∈ Finset.Ico c b, s j
      simpa only [one_mul] using hh
  have hsub :
      Finset.univ.filter (fun i : Fin n => w i ∈ combReturnSlab
        (combReturnSlabLower backward u x) (combReturnSlabUpper backward u x)) ⊆ J := by
    intro i hi
    obtain ⟨hv, hm⟩ := (Finset.mem_filter.1 hi).2
    have hb : (visitPair (w i).1).2 ∈ combCheckpointBand := hband hv
    have hℓ : (combReturnLabel D (w i)).isSome := by
      have hn : combReturnLabel D (w i) ≠ none :=
        fun hn => (comb_return_label_none D (w i)).1 hn ⟨hb, hm⟩
      cases hlabel : combReturnLabel D (w i) with
      | none => exact (hn hlabel).elim
      | some a => rfl
    have hmem : i ∈ range r.2 := by
      rw [hr.1]
      exact ⟨hℓ, hb, show (0 : ℝ) < (visitPair (w i).1).2 by linarith only [hb.1]⟩
    obtain ⟨j, rfl⟩ := hmem
    apply Finset.mem_map.2
    refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have hv' : t j.val = (visitPair (w (r.2 j)).1).2 := dif_pos j.isLt
    cases backward
    · apply (comb_return_lower_slab_fit (x := x) hF ht (show F u ≤ y from hex) hmin).2.2
      · exact j.isLt
      · rwa [hv']
    · apply (comb_return_upper_slab_fit (x := x) hF ht (show y < F u from hex) hmin).2.2
      · exact j.isLt
      · rwa [hv']
  have hcount := Finset.card_le_card hsub
  rw [hcardJ] at hcount
  have hm (j : Fin r.1.val) :
      combReturnScore (combReturnObserved (w (r.2 j))).2.2 y
        (F (combReturnObserved (w (r.2 j))).2.1) = s j.val := by
    rw [show s j.val = (combReturnLikelihoodMark F (w (r.2 j))).score y from by
      simp only [s, combReturnRankMark, dif_pos j.isLt]]
    exact (comb_return_likelihood_mark_score F (w (r.2 j)) y).symm
  refine ⟨k, ?_, ?_⟩
  · unfold combReturnSlabCount
    simp only [Set.indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcount
  · let f (i : Fin n) := combReturnScore (combReturnObserved (w i)).2.2 y
        (F (combReturnObserved (w i)).2.1)
    change 0 ≤ (if backward then (1 : ℝ) else -1) * ∑ j ∈ P, f (q.2 j)
    rw [← Finset.sum_map, hPJ, show J = I'.map r.2 from rfl, Finset.sum_map]
    simp_rw [show ∀ j : Fin r.1.val, f (r.2 j) = s j.val from hm]
    rw [← hmap, Finset.sum_map] at hsign
    exact hsign

#print axioms comb_return_slab_likelihood_score

end

end GW.LEANFULLC
