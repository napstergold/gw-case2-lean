import GW.LEANFULLB.FixedTruthRemoteCover
import GW.LEANFULLB.FixedTruthTracking

/-! Decompose the true middle score at the short-gap cutoff in S15.3. -/

open MeasureTheory Set
open Finset (range)

namespace GW.LEANFULLB

open LEANMIX (Cell cellMass)
open LEANFULLA (legalCells taggedCell)

def fixedTruthRetainedEvent (a b s : ℝ) (upper : Bool) :
    Set (Fin 3 × (ℝ × ℝ)) :=
  {p | p.1 = 1 ∧ (if upper then p.2.2 else p.2.1) ∈ Ico a b ∧
    (if upper then p.2.1 else p.2.2) ∈ Icc 0 1 ∧
    s ≤ remoteShellDistance a b upper p.2}

noncomputable def fixedTruthMiddleWeight (upper : Bool) (p : Fin 3 × (ℝ × ℝ)) : ℝ :=
  if upper then 1/(p.2.2-p.2.1) else 1/(p.2.1-p.2.2)

noncomputable def fixedTruthTrueTailScore (a b : ℝ) (c : Cell) : ℝ :=
  match c with
  | .inr (.inl _) => 0
  | _ => blockRowScore (Ico a b) id c

/-- The half-open shells carry each retained tagged row exactly once. -/
theorem fixed_truth_retained_shell_partition {a b s : ℝ} (hs : 0 < s)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (upper : Bool) :
    ∃ (k : ℕ) (hwidth : ∀ j ∈ range k, s*2^j ≤ remoteShellReach a b upper),
      ∀ (w : (Fin 3 × (ℝ × ℝ)) → ℝ) (p : Fin 3 × (ℝ × ℝ)),
        (∑ j ∈ (range k).attach, (fixedTruthRemoteRectangle ha hb
          (show 0 < s*2^j.1 by positivity) upper (hwidth j.1 j.2)).event.indicator w p) =
          (fixedTruthRetainedEvent a b s upper).indicator w p := by
  classical
  obtain ⟨k,hwidth,hcover,hdisj⟩ := fixed_truth_remote_cut_cover hs ha hb upper
  refine ⟨k,hwidth,?_⟩
  intro w p
  let R (j : {j // j ∈ range k}) :=
    fixedTruthRemoteRectangle ha hb (show 0 < s*2^j.1 by positivity) upper (hwidth j.1 j.2)
  change (∑ j ∈ (range k).attach, (R j).event.indicator w p) = _
  have htag (j) : (R j).tag = 1 := by cases upper <;> rfl
  have hsub (j) (hp : p ∈ (R j).event) : p ∈ fixedTruthRetainedEvent a b s upper := by
    obtain ⟨hx,hv,hd⟩ := (fixed_truth_remote_rectangle_region ha hb _ upper _ p.2).mp hp.2
    have hs' : s ≤ s*2^j.1 := le_mul_of_one_le_right hs.le (one_le_pow₀ (by norm_num))
    exact ⟨by simpa only [mem_singleton_iff, htag] using hp.1, hx, hv, hs'.trans hd.1⟩
  by_cases hp : p ∈ fixedTruthRetainedEvent a b s upper
  · rw [indicator_of_mem hp]
    obtain ⟨j,hj,hregion⟩ := hcover p.2 hp.2.1 hp.2.2.1 hp.2.2.2
    let i : {j // j ∈ range k} := ⟨j,hj⟩
    have hi : p ∈ (R i).event := ⟨by simpa only [mem_singleton_iff, htag] using hp.1, hregion⟩
    rw [Finset.sum_eq_single i, indicator_of_mem hi]
    · intro l _ hli
      apply indicator_of_not_mem
      exact fun hl => Set.disjoint_left.mp (hdisj l.1 l.2 i.1 i.2
        (fun h => hli (Subtype.ext h))) hl.2 hi.2
    · exact fun h => (h (Finset.mem_attach _ i)).elim
  · rw [indicator_of_not_mem hp, Finset.sum_eq_zero]
    exact fun j _ => indicator_of_not_mem (fun hj => hp (hsub j hj)) _

/-- A middle row that hits the block contributes its full true score
if its true gap is greater than the cutoff plus the block width. -/
theorem fixed_truth_true_row_score_retained {a b s : ℝ} (hs : 0 < s)
    {c : Cell} (hc : c ∈ legalCells)
    (hgap : ∀ p : ℝ × ℝ, c = .inr (.inl p) →
      (p.1 ∈ Ico a b ∨ p.2 ∈ Ico a b) → s+(b-a) < p.2-p.1) :
    blockRowScore (Ico a b) id c = fixedTruthTrueTailScore a b c +
      (fixedTruthRetainedEvent a b s true).indicator (fixedTruthMiddleWeight true) (taggedCell c) +
      (fixedTruthRetainedEvent a b s false).indicator (fixedTruthMiddleWeight false) (taggedCell c) := by
  classical
  rcases c with x | ⟨t,u⟩ | x
  · simp [fixedTruthTrueTailScore, fixedTruthRetainedEvent, taggedCell, indicator_apply]
  · change (t,u) ∈ LEANG1.orderedTriangle 0 1 at hc
    have htag : taggedCell (.inr (.inl (t,u))) = (1,(t,u)) := rfl
    have ht₀ : 0 ≤ t ∧ t ≤ 1 := Ioo_subset_Icc_self hc.1
    have hu₀ : 0 ≤ u ∧ u ≤ 1 := Ioo_subset_Icc_self hc.2.1
    have hsign : t-u = -(u-t) := by ring
    by_cases ht : t ∈ Ico a b
    · have hg := hgap (t,u) rfl (Or.inl ht)
      have hs' : s ≤ u-b := by linarith [ht.1]
      have hu : u ∉ Ico a b := fun hu => (not_lt_of_ge (by linarith [hu.2] : b ≤ u)) hu.2
      have ht' : a ≤ t ∧ t < b := ht
      have hu' : ¬ (a ≤ u ∧ u < b) := hu
      simp [htag, fixedTruthTrueTailScore, fixedTruthRetainedEvent, fixedTruthMiddleWeight,
        remoteShellDistance, indicator_apply, blockRowScore, blockDirection, cellSlope,
        cellMass, ht, hu, ht', hu', hu₀, hs']
      rw [hsign, inv_neg, neg_div, one_div]
    · have ht' : ¬ (a ≤ t ∧ t < b) := ht
      by_cases hu : u ∈ Ico a b
      · have hg := hgap (t,u) rfl (Or.inr hu)
        have hs' : s ≤ a-t := by linarith [hu.2]
        have hu' : a ≤ u ∧ u < b := hu
        simp [htag, fixedTruthTrueTailScore, fixedTruthRetainedEvent, fixedTruthMiddleWeight,
          remoteShellDistance, indicator_apply, blockRowScore, blockDirection, cellSlope,
          cellMass, ht, hu, ht', hu', ht₀, hs']
      · have hu' : ¬ (a ≤ u ∧ u < b) := hu
        simp [htag, fixedTruthTrueTailScore, fixedTruthRetainedEvent, indicator_apply,
          blockRowScore, blockDirection, cellSlope, ht, hu, ht', hu']
  · simp [fixedTruthTrueTailScore, fixedTruthRetainedEvent, taggedCell, indicator_apply]

/-- On the short-gap event, removing the population strip does not
remove any observed middle score across the block. -/
theorem fixed_truth_true_block_score_retained {n : ℕ} {row : Rows Cell n} {a b y ρ δ : ℝ}
    (hδ : 0 < δ) (hw : b-a ≤ δ)
    (hA : Ico a b ⊆ Icc (y-ρ) (y+ρ))
    (hlegal : ∀ i, row i ∈ legalCells)
    (hshort : ∀ i, row i ∉ fixedTruthShortCells y ρ (4*δ)) :
    (∑ i, blockRowScore (Ico a b) id (row i)) = (∑ i, fixedTruthTrueTailScore a b (row i)) +
      (∑ i, (fixedTruthRetainedEvent a b (2*δ) true).indicator
        (fixedTruthMiddleWeight true) (taggedCell (row i))) +
      (∑ i, (fixedTruthRetainedEvent a b (2*δ) false).indicator
        (fixedTruthMiddleWeight false) (taggedCell (row i))) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  refine fixed_truth_true_row_score_retained (by positivity) (hlegal i) ?_
  intro p hp hhit
  have htriangle : p ∈ LEANG1.orderedTriangle 0 1 := by simpa only [hp] using hlegal i
  have hg : 4*δ < p.2-p.1 := by
    by_contra! hle
    apply hshort i
    rw [hp]
    exact ⟨Sum.inl p, ⟨p, ⟨⟨sub_nonneg.mpr htriangle.2.2.le,hle⟩,hhit.imp (fun hx => hA hx) (fun hx => hA hx)⟩,rfl⟩,rfl⟩
  linarith

#print axioms fixed_truth_retained_shell_partition
#print axioms fixed_truth_true_row_score_retained
#print axioms fixed_truth_true_block_score_retained

end GW.LEANFULLB
