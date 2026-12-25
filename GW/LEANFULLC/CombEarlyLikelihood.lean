import GW.LEANFULLC.CombLikelihoodPotential
import GW.LEANFULLC.CombReturnSlabSwitch

/-! Restrict the ordinary cumulative potential to the ordered second
visits in the checkpoint window. -/

open Set Finset Function

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANH1 LEANH4
open LEANSW (Mark)

noncomputable section

private theorem comb_row_visits (o : Observation) :
    combCellVisits (reduce o) =
      if o.2 = 0 then {(visitPair o.1).1}
      else if o.2 = 1 then {(visitPair o.1).1, (visitPair o.1).2}
      else {(visitPair o.1).2} := by
  obtain ⟨v,m⟩ := o
  fin_cases m
  · rfl
  · change combCellVisits (reduce (v, (1 : Fin 3))) = {v.val 0, v.val 1}
    rw [show reduce (v, (1 : Fin 3)) = .inr (.inl (v.val 0, v.val 1)) from
      occupied_middle v (0 : Fin 1)]
    rfl
  · change combCellVisits (reduce (v, (2 : Fin 3))) = {v.val 1}
    rw [show reduce (v, (2 : Fin 3)) = .inr (.inr (v.val 1)) from occupied_last v]
    rfl

private theorem comb_prefix_row_sub (o : Observation) {F : ℝ → ℝ} (hF : Monotone F)
    {a b : ℝ} (hab : a ≤ b) (hfirst : (visitPair o.1).1 ≤ a) (hpos : 0 < F a) :
    (cellDerivative (combPrefixDirection F b) (reduce o) -
      cellDerivative (combPrefixDirection F a) (reduce o)) / density F o =
      if (visitPair o.1).2 ∈ Set.Ioc a b ∧ o.2 ≠ 0 then
        (combReturnLikelihoodMark F o).score (F (visitPair o.1).2) else 0 := by
  let t := (visitPair o.1).1
  let u := (visitPair o.1).2
  have ht : combPrefixDirection F b t = combPrefixDirection F a t := by
    have ht₁ : t ≤ a := hfirst
    simp [combPrefixDirection, ht₁, ht₁.trans hab]
  have hu : combPrefixDirection F b u - combPrefixDirection F a u =
      if u ∈ Set.Ioc a b then 1 else 0 := by
    rcases le_or_gt u a with h | h
    · simp [combPrefixDirection, h, h.trans hab, not_lt_of_ge h]
    · have hFu : 0 < F u := hpos.trans_le (hF h.le)
      by_cases hb : u ≤ b <;> simp [combPrefixDirection, not_le_of_gt h, h, hFu, hb]
  obtain ⟨v,m⟩ := o
  change combPrefixDirection F b (v.val 0) = combPrefixDirection F a (v.val 0) at ht
  change combPrefixDirection F b (v.val 1) - combPrefixDirection F a (v.val 1) =
    (if v.val 1 ∈ Set.Ioc a b then 1 else 0) at hu
  fin_cases m
  · simp [reduce, cellDerivative, ht]
  · change (cellDerivative (combPrefixDirection F b) (reduce (v, (1 : Fin 3))) -
      cellDerivative (combPrefixDirection F a) (reduce (v, (1 : Fin 3)))) /
        density F (v, (1 : Fin 3)) =
      if v.val 1 ∈ Set.Ioc a b ∧ (1 : Fin 3) ≠ 0 then
        (combReturnLikelihoodMark F (v, 1)).score (F (v.val 1)) else 0
    have hm : reduce (v, (1 : Fin 3)) = .inr (.inl (v.val 0, v.val 1)) :=
      occupied_middle v (0 : Fin 1)
    simp only [density, hm, cellDerivative, cellMass]
    rw [show combPrefixDirection F b (v.val 1) - combPrefixDirection F b (v.val 0) -
      (combPrefixDirection F a (v.val 1) - combPrefixDirection F a (v.val 0)) =
        combPrefixDirection F b (v.val 1) - combPrefixDirection F a (v.val 1) by rw [ht]; ring,
      hu]
    by_cases h : v.val 1 ∈ Set.Ioc a b <;>
      simp [h, visitPair, combReturnLikelihoodMark, Mark.score, Mark.gap, Mark.sign]
  · change (cellDerivative (combPrefixDirection F b) (reduce (v, (2 : Fin 3))) -
      cellDerivative (combPrefixDirection F a) (reduce (v, (2 : Fin 3)))) /
        density F (v, (2 : Fin 3)) =
      if v.val 1 ∈ Set.Ioc a b ∧ (2 : Fin 3) ≠ 0 then
        (combReturnLikelihoodMark F (v, 2)).score (F (v.val 1)) else 0
    have hm : reduce (v, (2 : Fin 3)) = .inr (.inr (v.val 1)) := occupied_last v
    simp only [density, hm, cellDerivative, cellMass, neg_sub_neg]
    rw [← neg_sub, hu]
    by_cases h : v.val 1 ∈ Set.Ioc a b <;>
      simp [h, visitPair, combReturnLikelihoodMark, Mark.score, Mark.gap, Mark.sign]

private theorem comb_active_visit_in_window {n : ℕ} {w : Sample n} {x : ℝ}
    (hfirst : ∀ i, (visitPair (w i).1).1 < 78/100)
    (hx : x ∈ combActiveVisits w) (hw : x ∈ combReturnWindow) :
    ∃ i : Fin n, x = (visitPair (w i).1).2 ∧ (w i).2 ≠ 0 := by
  classical
  obtain ⟨i, _, hi⟩ := mem_biUnion.1 hx
  rw [comb_row_visits] at hi
  have hf : x ≠ (visitPair (w i).1).1 := by
    intro h
    exact (not_lt_of_ge hw.1.le) (h ▸ hfirst i)
  by_cases hm : (w i).2 = 0
  · exact (hf (by simpa [hm] using hi)).elim
  · refine ⟨i, ?_, hm⟩
    by_cases hm' : (w i).2 = 1 <;> simpa [hm, hm', hf] using hi

/-- On a stretch inside the checkpoints the potential increment is the
sum of the fitted second-visit scores of its non-left observations. -/
theorem comb_return_potential_sub {n : ℕ} (D : CombDesign) (w : Sample n)
    {F : ℝ → ℝ} (hF : Monotone F)
    (hfirst : ∀ i, (visitPair (w i).1).1 < 78/100)
    (hend : ∀ i, (visitPair (w i).1).2 ≠ 78/100 ∧ (visitPair (w i).1).2 ≠ 869/1000)
    {r : CombReturnSlabRank n}
    (hr : combReturnSlabOrder false 0 (fun j => combReturnLabel D (w j))
      (fun j => (combReturnObserved (w j)).1) r)
    {a b : ℝ} (ha : 78/100 ≤ a) (hab : a ≤ b) (hb : b < 869/1000) (hpos : 0 < F a) :
    combPrefixPotential w F b - combPrefixPotential w F a =
      ∑ j : Fin r.1.val, if combReturnRankVisit w r j.val ∈ Set.Ioc a b then
        (combReturnRankMark w r F j.val).score (F (combReturnRankVisit w r j.val)) else 0 := by
  classical
  have hR := hr.1.trans (comb_return_likelihood_rows D w hend)
  let s (i : Fin n) : ℝ := if (visitPair (w i).1).2 ∈ Set.Ioc a b ∧ (w i).2 ≠ 0 then
    (combReturnLikelihoodMark F (w i)).score (F (visitPair (w i).1).2) else 0
  let J := (univ : Finset (Fin r.1.val)).map r.2
  have hout (i : Fin n) (hi : i ∉ J) : s i = 0 := by
    apply if_neg
    rintro ⟨hv, hm⟩
    have hwin : (visitPair (w i).1).2 ∈ combReturnWindow := ⟨ha.trans_lt hv.1, hv.2.trans_lt hb⟩
    have hi' : i ∈ range r.2 := hR ▸ ⟨hwin, hm⟩
    obtain ⟨j, rfl⟩ := hi'
    exact hi (mem_map.2 ⟨j,mem_univ _,rfl⟩)
  have hm (j : Fin r.1.val) : (w (r.2 j)).2 ≠ 0 := by
    have hmem := mem_range_self (f := r.2) j
    rw [hR] at hmem
    exact hmem.2
  unfold combPrefixPotential
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i, s i := sum_congr rfl fun i _ => by
      rw [← sub_div]
      exact comb_prefix_row_sub (w i) hF hab ((hfirst i).le.trans ha) hpos
    _ = ∑ i ∈ J, s i := (sum_subset (subset_univ J) (fun i _ hi => hout i hi)).symm
    _ = _ := by
      rw [show J = univ.map r.2 from rfl, sum_map]
      exact sum_congr rfl fun j _ => by
        simp [s, combReturnRankVisit, combReturnRankMark, j.isLt, hm j]

def combReturnRankCut {n : ℕ} (w : Sample n) (r : CombReturnSlabRank n) (j : ℕ) : ℝ :=
  if j = 0 then 78/100 else combReturnRankVisit w r (j-1)

/-- Every maximizing interpolation supplies the same complementarity
conditions for its own fitted levels and cumulative derivative scores.
At a checkpoint cut the potential vanishes when the checkpoint level
leaves a strict gap to the nearest active level on the other side. -/
theorem comb_return_rank_potential {n : ℕ} (D : CombDesign) (w : Sample n)
    {F : ℝ → ℝ} (hF : F ∈ fits w) (hpos : 0 < F (78/100))
    (hfirst : ∀ i, (visitPair (w i).1).1 < 78/100)
    (hend : ∀ i, (visitPair (w i).1).2 ≠ 78/100 ∧ (visitPair (w i).1).2 ≠ 869/1000)
    {r : CombReturnSlabRank n}
    (hr : combReturnSlabOrder false 0 (fun j => combReturnLabel D (w j))
      (fun j => (combReturnObserved (w j)).1) r) :
    let t := combReturnRankVisit w r
    let c := combReturnRankCut w r
    let P := combPrefixPotential w F ∘ c
    (∀ j, 0 ≤ P j) ∧
    (∀ j < r.1.val, P (j+1)-P j = (combReturnRankMark w r F j).score (F (t j))) ∧
    (∀ j < r.1.val, F (c j) < F (t j) → P j = 0) ∧
    (F (c r.1.val) < F (869/1000) → P r.1.val = 0) := by
  classical
  intro t c P
  let m := r.1.val
  have hR := hr.1.trans (comb_return_likelihood_rows D w hend)
  have ht : StrictMonoOn t (Set.Iio m) := by
    intro i hi j hj hij
    change i < r.1.val at hi
    change j < r.1.val at hj
    have hh := hr.2 (show (⟨i,hi⟩ : Fin m) < ⟨j,hj⟩ from hij)
    simpa only [t, combReturnRankVisit, dif_pos hi, dif_pos hj] using hh
  have hwin (j : ℕ) (hj : j < m) : t j ∈ combReturnWindow := by
    change j < r.1.val at hj
    have hh := mem_range_self (f := r.2) (⟨j,hj⟩ : Fin m)
    rw [hR] at hh
    simpa only [t, combReturnRankVisit, dif_pos hj] using hh.1
  have hprev (j : ℕ) (hj : j ≠ 0) : c j = t (j-1) := if_neg hj
  have hcs (j : ℕ) : c (j+1) = t j := by rw [hprev _ (Nat.succ_ne_zero j)]; rfl
  have hlo (j : ℕ) (hj : j ≤ m) : 78/100 ≤ c j := by
    by_cases hz : j = 0
    · simp [c, combReturnRankCut, hz]
    · rw [hprev j hz]
      exact (hwin _ (by omega)).1.le
  have hbefore (k j : ℕ) (hj : j ≤ m) (hk : k < j) : t k ≤ c j := by
    rw [hprev j (by omega)]
    exact ht.monotoneOn (by omega : k < m) (by omega : j-1 < m) (by omega)
  have hcut (j : ℕ) (hj : j < m) : c j < t j := by
    by_cases hz : j = 0
    · have h := (hwin j hj).1
      simpa [c, combReturnRankCut, hz] using h
    · rw [hprev j hz]
      exact ht (by omega : j-1 < m) hj (by omega)
  have hex (x : ℝ) (hx : x ∈ combActiveVisits w) (hwin' : x ∈ combReturnWindow) :
      ∃ j < m, x = t j := by
    obtain ⟨i, hxi, hmark⟩ := comb_active_visit_in_window hfirst hx hwin'
    have hi : i ∈ range r.2 := hR ▸ ⟨hxi ▸ hwin', hmark⟩
    obtain ⟨j, rfl⟩ := hi
    exact ⟨j.val, j.isLt, by simpa only [t, combReturnRankVisit, dif_pos j.isLt] using hxi⟩
  have hgap (j : ℕ) (hj : j < m) (x : ℝ) (hx : x ∈ combActiveVisits w)
      (hcx : c j < x) : t j ≤ x := by
    apply le_of_not_gt
    intro hxt
    have hwin' : x ∈ combReturnWindow :=
      ⟨(hlo j hj.le).trans_lt hcx, hxt.trans (hwin j hj).2⟩
    obtain ⟨k,hk,rfl⟩ := hex x hx hwin'
    have hkj : k < j := lt_of_not_ge fun h => (not_le_of_gt hxt) (ht.monotoneOn hj hk h)
    exact (not_le_of_gt hcx) (hbefore k j hj.le hkj)
  refine ⟨fun j => comb_prefix_potential_nonneg hF (c j), ?_, ?_, ?_⟩
  · intro j hj
    change combPrefixPotential w F (c (j+1)) - combPrefixPotential w F (c j) = _
    rw [hcs, comb_return_potential_sub D w hF.1.1 hfirst hend hr (hlo j hj.le)
      (hcut j hj).le (hwin j hj).2 (hpos.trans_le (hF.1.1 (hlo j hj.le)))]
    rw [sum_eq_single (⟨j,hj⟩ : Fin m)]
    · exact if_pos ⟨hcut j hj, le_rfl⟩
    · intro k _ hkj
      apply if_neg
      intro hk
      have hne : k.val ≠ j := fun he => hkj (Fin.ext he)
      rcases lt_or_gt_of_ne hne with h | h
      · exact (not_lt_of_ge (hbefore k.val j hj.le h)) hk.1
      · exact (not_le_of_gt (ht hj k.isLt h)) hk.2
    · simp
  · intro j hj hg
    exact comb_prefix_potential_zero hF hg
      ((hF.1.2 _ ⟨by linarith only [(hwin j hj).1], by linarith only [(hwin j hj).2]⟩).2)
      (fun x hx hcx => hF.1.1 (hgap j hj x hx hcx))
  · intro hg
    apply comb_prefix_potential_zero hF hg ((hF.1.2 _ (by norm_num [Set.mem_Ioo])).2)
    intro x hx hcx
    apply hF.1.1
    apply le_of_not_gt
    intro hxb
    obtain ⟨k,hk,rfl⟩ := hex x hx ⟨(hlo m le_rfl).trans_lt hcx, hxb⟩
    exact (not_le_of_gt hcx) (hbefore k m le_rfl hk)

#print axioms comb_return_rank_potential
#print axioms comb_return_potential_sub

end

end GW.LEANFULLC
