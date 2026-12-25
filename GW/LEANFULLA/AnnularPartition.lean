import GW.LEANFULLA.Rectangles
import GW.LEANANN2.Parents

/-! The compact parent partition applied to each legal occupied cell. -/

open Set

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANK1B LEANANN2

open private visitPair_range from GW.LEANG1.Design
open private rectangle closed openLeft openRight from GW.LEANANN2.Parents

private theorem legal_cell_has_two_visit_representation {c : Cell} (hc : c ∈ legalCells) :
    ∃ o : LEANG1.Observation, LEANG1.reduce o = c := by
  have pair {x v : ℝ} (hx : x ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) (h : x < v) :
      ∃ q : Schedule 1, q.val 0 = x ∧ q.val 1 = v := by
    have hm : (x,v) ∈ Set.range LEANG1.visitPair := by
      rw [visitPair_range]
      exact ⟨hx,hv,h⟩
    obtain ⟨q, hq⟩ := hm
    exact ⟨q, congrArg Prod.fst hq, congrArg Prod.snd hq⟩
  rcases c with t | (⟨t,v⟩ | v)
  · have ht : t ∈ Ioo (0 : ℝ) 1 := hc
    obtain ⟨q, hq, _⟩ := pair ht (v := (t+1)/2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (by linarith [ht.2])
    exact ⟨(q,0), congrArg Sum.inl hq⟩
  · have htv : (t,v) ∈ LEANG1.orderedTriangle 0 1 := hc
    obtain ⟨q, ht, hv⟩ := pair htv.1 htv.2.1 htv.2.2
    refine ⟨(q,1), ?_⟩
    change occupied q (0 : Fin 1).castSucc.succ = _
    rw [occupied_middle]
    simp only [show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl,
      show (0 : Fin 1).succ = (1 : Fin 2) from rfl, ht, hv]
  · have hv : v ∈ Ioo (0 : ℝ) 1 := hc
    obtain ⟨q, _, hq⟩ := pair (x := v/2) ⟨by linarith [hv.1], by linarith [hv.2]⟩ hv
      (by linarith [hv.1])
    refine ⟨(q,2), ?_⟩
    change occupied q (Fin.last 1).succ = _
    rw [occupied_last]
    exact congrArg (fun x => Sum.inr (Sum.inr x)) hq

private theorem parent_score_eq_on_reduction
    {y s b D : ℝ} {k m : ℕ} (w : AnnularWindow y s D)
    (hsb : 8*s ≤ b) (hbD : b ≤ D) (S : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (o : LEANG1.Observation) (i : ParentIndex k m) :
    let P := annularParent w hsb hbD i
    let val := fun p : Fin 3 × (ℝ × ℝ) => parentWeight S p.1 (F p.2.1) (F p.2.2)
    P.event.indicator val (taggedCell (LEANG1.reduce o)) =
      P.event.indicator val (LEANC3.taggedObservation o) := by
  classical
  rcases o with ⟨q,j⟩
  have ht : q.val 0 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (q.property.2 0)
  have hv : q.val 1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (q.property.2 1)
  have hmid : occupied q (1 : Fin 3) = .inr (.inl (q.val 0,q.val 1)) := occupied_middle q 0
  have hlast : occupied q (2 : Fin 3) = .inr (.inr (q.val 1)) := occupied_last q
  have hmidTag : taggedCell (LEANG1.reduce (q, (1 : Fin 3))) =
      LEANC3.taggedObservation (q, (1 : Fin 3)) := congrArg taggedCell hmid
  fin_cases j
  case mk.«1» =>
    exact congrArg ((annularParent w hsb hbD i).event.indicator
      (fun p => parentWeight S p.1 (F p.2.1) (F p.2.2))) hmidTag
  all_goals
    rcases i with i | ((i | i) | (i | i))
    · fin_cases i <;>
        simp [LEANG1.reduce, hlast, taggedCell, LEANC3.taggedObservation, annularParent,
          fixedParent, rectangle, closed, openLeft, openRight, LEANEMP2.TaggedRectangle.event,
          indicator_apply, parentWeight, ht, hv]
    all_goals
      simp [LEANG1.reduce, hlast, taggedCell, LEANC3.taggedObservation, annularParent,
        dyadicParent, bandParent, rectangle, closed, openLeft, openRight,
        LEANEMP2.TaggedRectangle.event, indicator_apply]

/-- The annular parent score sum remains exact when each tail stores only
its informative visit. The two-visit representative is used pointwise. -/
theorem mixed_annular_parent_decomposition
    {y s b D : ℝ} {k m : ℕ} (w : AnnularWindow y s D)
    (hsb : 8*s ≤ b) (hbD : b ≤ D) (hk : b ≤ (8*s)*2^k) (hm : D ≤ b*2^m)
    {F : ℝ → ℝ} {S : ℝ → ℝ → ℝ}
    (hleft : ∀ t, t ∉ Icc (y-3*s) (y+3*s) → S 0 (F t) = 0)
    (hright : ∀ t, t ∉ Icc (y-3*s) (y+3*s) → S (F t) 1 = 0)
    (hmid : ∀ t v, t ∉ Icc (y-3*s) (y+3*s) → v ∉ Icc (y-3*s) (y+3*s) →
      S (F t) (F v) = 0)
    {c : Cell} (hc : c ∈ legalCells) :
    weakScore S F c = ∑ i : ParentIndex k m, (annularParent w hsb hbD i).event.indicator
      (fun p => parentWeight S p.1 (F p.2.1) (F p.2.2)) (taggedCell c) := by
  obtain ⟨o, ho⟩ := legal_cell_has_two_visit_representation hc
  rw [← ho, annular_parent_decomposition w hsb hbD hk hm hleft hright hmid o]
  exact Finset.sum_congr rfl (fun i _ => (parent_score_eq_on_reduction w hsb hbD S F o i).symm)

#print axioms mixed_annular_parent_decomposition

end GW.LEANFULLA
