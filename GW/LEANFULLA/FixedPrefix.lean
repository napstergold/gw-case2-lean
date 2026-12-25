import GW.LEANFULLA.GrowingPrefix
import GW.LEANFULLA.FixedOracleTrace
import GW.LEANG2.Model

/-! The finite switch and the stochastic bound use the same fixed-window score. -/

open Set

noncomputable section

namespace GW.LEANFULLA

open LEANG1 LEANMIX LEANSW LEANJ4C
open LEANG2 (observations sampleScore)
open private ofCell from GW.LEANG2.Model

private theorem outside_band_of_distance {y b t : ℝ} (h : b ≤ |t-y|) :
    t ∉ Ioo (y-b) (y+b) := by
  intro ht
  exact (not_lt_of_ge h) (abs_lt.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩)

private theorem localize_eq_boundaryMark {l u y b : ℝ} (F : ℝ → ℝ) (c : Cell)
    (hremote : ∀ a d, c = .inr (.inl (a,d)) →
      (a ∈ Icc l u → b ≤ |d-y|) ∧ (d ∈ Icc l u → b ≤ |a-y|))
    (hno : ∀ t, c = .inl t ∨ c = .inr (.inr t) ∨
      (∃ a d, c = .inr (.inl (a,d)) ∧ (t = a ∨ t = d)) → t ≠ l) :
    (ofCell c).localize (Ioo l u) F = boundaryMark F (Ico l u) (Ioo (y-b) (y+b)) c := by
  classical
  have hmem t (ht : t ≠ l) : t ∈ Ioo l u ↔ t ∈ Ico l u :=
    ⟨fun h => Ioo_subset_Ico_self h, fun h => ⟨lt_of_le_of_ne h.1 ht.symm,h.2⟩⟩
  rcases c with t | (⟨a,d⟩ | t)
  · rw [show ofCell (.inl t) = .left t from rfl]
    have he := hmem t (hno t (Or.inl rfl))
    by_cases ht : t ∈ Ico l u
    · simp [Observation.localize,boundaryMark,he.mpr ht,ht]
    · have ht' : t ∉ Ioo l u := fun h => ht (he.mp h)
      simp only [Observation.localize,boundaryMark,if_neg ht',if_neg ht]
  · have ha := hmem a (hno a (Or.inr (Or.inr ⟨a,d,rfl,Or.inl rfl⟩)))
    have hd := hmem d (hno d (Or.inr (Or.inr ⟨a,d,rfl,Or.inr rfl⟩)))
    obtain ⟨hr₁,hr₂⟩ := hremote a d rfl
    rw [show ofCell (.inr (.inl (a,d))) = .middle a d from rfl]
    simp only [Observation.localize,boundaryMark,ha,hd]
    by_cases hau : a ∈ Ico l u
    · simp [hau,outside_band_of_distance (hr₁ (Ico_subset_Icc_self hau))]
    · by_cases hdu : d ∈ Ico l u
      · simp [hau,hdu,outside_band_of_distance (hr₂ (Ico_subset_Icc_self hdu))]
      · simp [hau,hdu]
  · rw [show ofCell (.inr (.inr t)) = .right t from rfl]
    have he := hmem t (hno t (Or.inr (Or.inl rfl)))
    by_cases ht : t ∈ Ico l u
    · simp [Observation.localize,boundaryMark,he.mpr ht,ht]
    · have ht' : t ∉ Ioo l u := fun h => ht (he.mp h)
      simp only [Observation.localize,boundaryMark,if_neg ht',if_neg ht]

private theorem short_prefix_eq_zero_of_remote {n : ℕ} {cells : CellSample n}
    {l u c y b : ℝ} (hc : c ≤ u)
    (hremote : ∀ i a d, cells i = .inr (.inl (a,d)) →
      (a ∈ Icc l u → b ≤ |d-y|) ∧ (d ∈ Icc l u → b ≤ |a-y|)) :
    mixedShortPrefix cells l c y b = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i _
  apply indicator_of_not_mem
  intro hi
  generalize he : cells i = cell at hi
  rcases cell with t | (⟨a,d⟩ | t)
  · have hh := hi.1.1
    simp [taggedCell] at hh
  · have ha : a ∈ Ioc l c := hi.1.2
    have hd : d ∈ Ioo (y-b) (y+b) := hi.2
    exact outside_band_of_distance ((hremote i a d he).1 ⟨ha.1.le,ha.2.trans hc⟩) hd
  · have hh := hi.1.1
    simp [taggedCell] at hh

private theorem sum_filterMap_score {ι : Type*} {β : Type*} {xs : List ι}
    (f : ι → Option β) (g : β → ℝ) :
    ((xs.filterMap f).map g).sum = (xs.map (fun o => ((f o).map g).getD 0)).sum := by
  induction xs with
  | nil => rfl
  | cons t ts ih => cases h : f t <;> simp [h,ih]

private theorem endpoints_of_reduce_avoid {o : LEANG1.Observation} {l : ℝ}
    (h : ∀ j, o.1.val j ≠ l) :
    ∀ t, reduce o = .inl t ∨ reduce o = .inr (.inr t) ∨
      (∃ a d, reduce o = .inr (.inl (a,d)) ∧ (t = a ∨ t = d)) → t ≠ l := by
  obtain ⟨s,k⟩ := o
  intro t ht
  fin_cases k
  · erw [show reduce (s,(0:Fin 3)) = .inl (s.val 0) from occupied_zero s] at ht
    have he : s.val 0 = t := by simpa using ht
    exact he ▸ h 0
  · erw [show reduce (s,(1:Fin 3)) = .inr (.inl (s.val 0,s.val 1)) from occupied_middle s 0] at ht
    have he : t = s.val 0 ∨ t = s.val 1 := by
      simpa [Prod.mk.injEq] using ht
    rcases he with he | he
    · exact he.symm ▸ h 0
    · exact he.symm ▸ h 1
  · erw [show reduce (s,(2:Fin 3)) = .inr (.inr (s.val 1)) from occupied_last s] at ht
    have he : s.val 1 = t := by simpa using ht
    exact he ▸ h 1

set_option maxHeartbeats 1000000 in
/-- On the separation event the raw switch score equals the mixed oracle
plus its retained exterior correction, including the jump at the cut. -/
theorem mixed_fixed_switch_score_eq {n : ℕ} {cells : CellSample n} {s : LEANG1.Sample n}
    (hs : reduce ∘ s = cells) (F : ℝ → ℝ) {y z R p : ℝ}
    (hp : p ≤ R) (hr : 0 < LEANI1.scale n)
    (hlo : y-LEANI1.cutoff (5/12) n < y-LEANI1.scale n*R)
    (hhi : y+LEANI1.scale n*R < y+LEANI1.cutoff (5/12) n)
    (hend : ∀ i j, (s i).1.val j ≠ y-LEANI1.scale n*R ∧
      (s i).1.val j ≠ y+LEANI1.scale n*R)
    (hremote : ∀ i a d, cells i = .inr (.inl (a,d)) →
      (a ∈ Icc (y-LEANI1.scale n*R) (y+LEANI1.scale n*R) → LEANI1.cutoff (5/12) n ≤ |d-y|) ∧
      (d ∈ Icc (y-LEANI1.scale n*R) (y+LEANI1.scale n*R) → LEANI1.cutoff (5/12) n ≤ |a-y|)) :
    let r := LEANI1.scale n
    let b := LEANI1.cutoff (5/12) n
    let x := y+r*z
    sampleScore (observations s) F x y r R p = mixedOracleWindow y (5/12) z R n cells p +
      r*retainedExteriorCorrection cells y b (y-r*R) (y+r*p) F (fun _ => x) := by
  classical
  let r := LEANI1.scale n
  let b := LEANI1.cutoff (5/12) n
  let l := y-r*R
  let u := y+r*R
  let c := y+r*p
  let x := y+r*z
  let W := Ico l u
  let B := Ioo (y-b) (y+b)
  have hrow (i : Fin n) : reduce (s i) = cells i := congrFun hs i
  have hpc : c ≤ u := add_le_add_left (mul_le_mul_of_nonneg_left hp hr.le) y
  have hshort := short_prefix_eq_zero_of_remote hpc hremote
  have hprefix := mixed_growing_prefix_eq hs F (fun _ => x) hr.ne' hlo hhi hpc hend
  rw [hshort,sub_zero] at hprefix
  have hl : y+r*(-R) = l := by dsimp [l]; ring
  change sampleScore (observations s) F x y r R p =
    mixedOracleWindow y (5/12) z R n cells p +
      r*retainedExteriorCorrection cells y b l c F (fun _ => x)
  unfold mixedOracleWindow mixedOracleIncrement
  rw [hl, ← hprefix]
  unfold sampleScore
  rw [sum_filterMap_score]
  simp only [observations,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hloc := localize_eq_boundaryMark F (reduce (s i))
    (fun a d he => hremote i a d ((hrow i).symm.trans he))
    (endpoints_of_reduce_avoid (fun j => (hend i j).1))
  have hnoshort : boundaryShort W B (reduce (s i)) = none := by
    rw [hrow]
    generalize he : cells i = cell
    rcases cell with t | (⟨a,d⟩ | t)
    · rfl
    · by_cases ha : a ∈ W
      · have hd : d ∉ B := outside_band_of_distance ((hremote i a d he).1 (Ico_subset_Icc_self ha))
        simp [boundaryShort,ha,hd]
      · simp [boundaryShort,ha,W]
    · rfl
  change (((ofCell (reduce (s i))).localize (Ioo l u) F).map
    (fun tm => if tm.1 ≤ c then tm.2.score x else 0)).getD 0 =
      (((boundaryMark F W B (reduce (s i))).map
        (fun tm => if tm.1 ≤ c then tm.2.score x else 0)).getD 0 -
        ((boundaryShort W B (reduce (s i))).map (fun t => if t ≤ c then 1/r else 0)).getD 0)
  change (ofCell (reduce (s i))).localize (Ioo l u) F =
    boundaryMark F W B (reduce (s i)) at hloc
  rw [hloc,hnoshort]
  simp only [Option.map,Option.getD,sub_zero]

#print axioms mixed_fixed_switch_score_eq

end GW.LEANFULLA
