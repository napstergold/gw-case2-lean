import GW.LEANPEEL2.Penalty
import GW.LEANFBALL2.Handoff
import GW.LEANJ6.Boundary

/-! Fit-independent derivative envelopes for the two terminal comparisons. -/

open Set MeasureTheory Finset
open scoped ENNReal BigOperators

namespace GW.LEANTERM

open LEANG1 LEANMIX LEANJ4C LEANPEEL2 LEANSW
open private boundaryMark_mem from GW.LEANPEEL2.Buckets
open private retained_charge tailCharge hit from GW.LEANJ6.Boundary

noncomputable section

/-- With exactly one visit inside the cutoff, the farther radius is the
partner radius. Clamping at the cutoff gives a bounded inverse on all rows. -/
def rowGap (y b D q : ℝ) (o : LEANG1.Observation) : ℝ :=
  if o.2 = 1 then
    D/2 * max b (max |(visitPair o.1).1-y| |(visitPair o.1).2-y|)
  else q

/-- This is the deterministic mark envelope passed to the growing crossing. -/
def rowEnvelope (y b D q : ℝ) (o : LEANG1.Observation) (_ : ℝ) : ℝ :=
  (rowGap y b D q o ^ 2)⁻¹

private theorem rowGap_floor {y b D q : ℝ} (hD : 0 ≤ D) (o : LEANG1.Observation) :
    min q (D/2*b) ≤ rowGap y b D q o := by
  unfold rowGap
  split_ifs
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  · exact min_le_left _ _

private theorem rowGap_middle {y b D t v : ℝ} {o : LEANG1.Observation} (q : ℝ)
    (ht : t ∈ Ioo (y-b) (y+b)) (hv : v ∉ Ioo (y-b) (y+b)) (hm : o.2 = 1)
    (hp : visitPair o.1 = (t,v) ∨ visitPair o.1 = (v,t)) :
    rowGap y b D q o = D/2 * |v-y| := by
  have htr : |t-y| ≤ b := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hvr : b ≤ |v-y| := le_of_not_gt fun h => hv
    ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
  unfold rowGap
  rw [if_pos hm]
  rcases hp with hp | hp
  · simp only [hp, max_eq_right (htr.trans hvr), max_eq_right hvr]
  · simp only [hp, max_eq_left (htr.trans hvr), max_eq_right hvr]

private theorem partner_mem_unit {o : LEANG1.Observation} {t v : ℝ}
    (hp : visitPair o.1 = (t,v) ∨ visitPair o.1 = (v,t)) : v ∈ Ioo (0 : ℝ) 1 := by
  rcases hp with hp | hp
  · have h := congrArg Prod.snd hp
    change o.1.val 1 = v at h
    exact h ▸ o.1.property.2 1
  · have h := congrArg Prod.fst hp
    change o.1.val 0 = v at h
    exact h ▸ o.1.property.2 0

/-- Every retained derivative has a positive gap on the entire segment.
The envelope uses only the observed row and works even for partners
outside the local fitting ball. -/
theorem retained_row_gap_of_buffers {F : ℝ → ℝ} (hF : Monotone F)
    {W : Set ℝ} {y b D q a : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hb : 0 < b) (hbD : b ≤ D) (hD : D ≤ 1) (hq : 0 < q)
    (hW : W ⊆ Ioo (y-b) (y+b))
    (hupper : ∀ d ∈ Icc b D, a + |F (y+d)-(y+d)| ≤ d/2)
    (hlower : ∀ d ∈ Icc b D, a + |F (y-d)-(y-d)| ≤ d/2)
    {o : LEANG1.Observation} {t z : ℝ} {mark : Mark}
    (hm : boundaryMark F W (Ioo (y-b) (y+b)) (reduce o) = some (t,mark))
    (hz : |z-y| ≤ a) (hzq : z ∈ Icc q (1-q)) :
    0 < rowGap y b D q o ∧ rowGap y b D q o ≤ mark.gap z := by
  have ht := hW (boundaryMark_mem hm)
  refine ⟨(lt_min hq (by have := hb.trans_le hbD; positivity)).trans_le
    (rowGap_floor (hb.le.trans hbD) o), ?_⟩
  rcases retained_charge o hm ht with ⟨hmark,hcharge⟩ | ⟨v,hmark,hout,htag,hpair⟩
  · have htag : o.2 ≠ 1 := by
      intro ho
      simp [tailCharge, hit, LEANH1.marked, indicator_apply, ho] at hcharge
    rw [rowGap, if_neg htag]
    rcases hmark with rfl | rfl
    · exact hzq.1
    · change q ≤ 1-z
      linarith [hzq.2]
  · rw [rowGap_middle q ht hout htag hpair]
    have hv := partner_mem_unit hpair
    have hdist : |v-y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.2,hv.1], by linarith [hy.1,hv.2]⟩
    have hord := o.1.property.1 (by decide : (0 : Fin 2) < 1)
    change (visitPair o.1).1 < (visitPair o.1).2 at hord
    have hside : (mark = .upperPartner (F v) ∧ y+b ≤ v) ∨
        (mark = .lowerPartner (F v) ∧ v ≤ y-b) := by
      have hlo : y-b < t := ht.1
      have hhi : t < y+b := ht.2
      rcases hpair with hp | hp
      · rw [hp] at hord
        change t < v at hord
        have hv' : y+b ≤ v := le_of_not_gt fun hh => hout ⟨hlo.trans hord,hh⟩
        have hcell : reduce o = .inr (.inl (t,v)) := by
          obtain ⟨s,i⟩ := o
          change i = 1 at htag
          subst i
          simpa [← hp] using (occupied_middle s (0 : Fin 1))
        rw [hcell] at hm
        simp [boundaryMark, boundaryMark_mem hm, hout] at hm
        exact Or.inl ⟨hm.symm, hv'⟩
      · rw [hp] at hord
        change v < t at hord
        have hv' : v ≤ y-b := le_of_not_gt fun hh => hout ⟨hh,hord.trans hhi⟩
        have hcell : reduce o = .inr (.inl (v,t)) := by
          obtain ⟨s,i⟩ := o
          change i = 1 at htag
          subst i
          simpa [← hp] using (occupied_middle s (0 : Fin 1))
        rw [hcell] at hm
        have hvW : v ∉ W := fun hvW => hout (hW hvW)
        have htW := boundaryMark_mem hm
        simp [boundaryMark, hvW, htW, hout] at hm
        exact Or.inr ⟨hm.symm, hv'⟩
    have hclip {c : ℝ} (hc : b ≤ c) (hc₁ : c ≤ 1) :
        min c D ∈ Icc b D ∧ D*c ≤ min c D :=
      ⟨⟨le_min hc hbD,min_le_right _ _⟩, le_min
        (by simpa using mul_le_mul_of_nonneg_right hD (hb.le.trans hc))
        (by simpa using mul_le_mul_of_nonneg_left hc₁ (hb.le.trans hbD))⟩
    rcases hside with ⟨rfl,hv'⟩ | ⟨rfl,hv'⟩
    · rw [abs_of_nonneg (show 0 ≤ v-y by linarith)] at hdist ⊢
      let d := min (v-y) D
      obtain ⟨hd, hdc⟩ := hclip (show b ≤ v-y by linarith) hdist
      have h := hupper d hd
      have ht := hF (show y+d ≤ v by dsimp [d]; linarith [min_le_left (v-y) D])
      change D/2*(v-y) ≤ F v-z
      linarith only [h,ht,hdc,(abs_le.mp hz).2, neg_abs_le (F (y+d)-(y+d))]
    · rw [abs_sub_comm,abs_of_nonneg (show 0 ≤ y-v by linarith)] at hdist ⊢
      let d := min (y-v) D
      obtain ⟨hd, hdc⟩ := hclip (show b ≤ y-v by linarith) hdist
      have h := hlower d hd
      have ht := hF (show v ≤ y-d by dsimp [d]; linarith [min_le_left (y-v) D])
      change D/2*(y-v) ≤ z-F v
      linarith only [h,ht,hdc,(abs_le.mp hz).1, le_abs_self (F (y-d)-(y-d))]

/-- A single fitting ball suffices for the growing comparison. -/
theorem retained_row_gap {F : ℝ → ℝ} (hF : Monotone F)
    {W : Set ℝ} {y b D q a m : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hb : 0 < b) (hbD : b ≤ D) (hD : D ≤ 1) (hq : 0 < q)
    (hbuf : 2*(a+m) ≤ b) (hW : W ⊆ Ioo (y-b) (y+b))
    (hball : ∀ z, |z-y| ≤ D → |F z-z| ≤ m)
    {o : LEANG1.Observation} {t z : ℝ} {mark : Mark}
    (hm : boundaryMark F W (Ioo (y-b) (y+b)) (reduce o) = some (t,mark))
    (hz : |z-y| ≤ a) (hzq : z ∈ Icc q (1-q)) :
    0 < rowGap y b D q o ∧ rowGap y b D q o ≤ mark.gap z := by
  apply retained_row_gap_of_buffers hF hy hb hbD hD hq hW _ _ hm hz hzq
  · intro d hd
    have he := hball (y+d) (by rw [add_sub_cancel_left,abs_of_nonneg (hb.le.trans hd.1)]; exact hd.2)
    linarith [hd.1]
  · intro d hd
    have he := hball (y-d) (by rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg (hb.le.trans hd.1)]; exact hd.2)
    linarith [hd.1]

/-- The row envelope supplies the actual retained comparison premise of
`strict_right_of_growing_prefixes`. -/
theorem retained_direction_of_row_gap {F : ℝ → ℝ} (hF : Monotone F)
    {W : Set ℝ} {y b D q a m x r η : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hb : 0 < b) (hbD : b ≤ D) (hD : D ≤ 1) (hq : 0 < q)
    (hbuf : 2*(a+m) ≤ b) (hW : W ⊆ Ioo (y-b) (y+b))
    (hball : ∀ z, |z-y| ≤ D → |F z-z| ≤ m)
    {o : LEANG1.Observation} {t w : ℝ} {mark : Mark} (hr : 0 < r) (hη : 0 ≤ η) (hx : x < w)
    (hm : boundaryMark F W (Ioo (y-b) (y+b)) (reduce o) = some (t,mark))
    (hz : ∀ z ∈ uIcc w (F t), |z-y| ≤ a ∧ z ∈ Icc q (1-q)) :
    LeanHalv.psi x r η (F t) * mark.score w -
      r * rowEnvelope y b D q o t * Real.exp (-(w-x)/r) ≤
        LeanHalv.psi x r η (F t) * mark.score (F t) := by
  exact retained_score_of_gap mark hr hη hx
    (retained_row_gap hF hy hb hbD hD hq hbuf hW hball hm
      (hz w left_mem_uIcc).1 (hz w left_mem_uIcc).2).1
    (fun z h => (retained_row_gap hF hy hb hbD hD hq hbuf hW hball hm (hz z h).1 (hz z h).2).2)

#print axioms retained_row_gap_of_buffers
#print axioms retained_row_gap
#print axioms retained_direction_of_row_gap

end
end GW.LEANTERM
