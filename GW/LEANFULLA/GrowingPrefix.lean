import GW.LEANFULLA.ExteriorGrowingShort
import GW.LEANFULLA.ExteriorGrowingModel
import GW.LEANPEEL2.Assembly

/-! The finite likelihood prefix expressed on the original occupied cells. -/

open Set

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANJ4C LEANPEEL2
open LEANG1
open LEANFBALL (movingOracle)
open LEANJ5B (growingMark retainedVisit)
open FG_GWC4 (cellScore visits_false visits_true)
open LEANBRK (eligible)
open LEANPEEL (partnerDistance)

/-- An occupied lower visit contributes one short count on the
likelihood prefix exactly when it contributes to the native prefix. -/
theorem mixed_growing_short_row_eq {l u c y b : ℝ} (hc : c ≤ u)
    (o : LEANG1.Observation) (hend : ∀ j, o.1.val j ≠ l ∧ o.1.val j ≠ u) :
    shortRow (Ico l u) (Ioo (y-b) (y+b)) c o =
      (exteriorMiddleRegion false (Ioc l c) (Ioo (y-b) (y+b))).indicator
        (fun _ => 1) (reduce o) := by
  classical
  obtain ⟨v,i⟩ := o
  let a := v.val 0
  let d := v.val 1
  have hcut : (a ∈ Ico l u ∧ a ≤ c) ↔ a ∈ Ioc l c :=
    ⟨fun h => ⟨lt_of_le_of_ne h.1.1 (hend 0).1.symm,h.2⟩,
      fun h => ⟨⟨h.1.le,lt_of_le_of_ne (h.2.trans hc) (hend 0).2⟩,h.2⟩⟩
  fin_cases i
  · change shortRow _ _ _ (v,0) = _
    simp [shortRow, show reduce (v,(0:Fin 3)) = .inl a from occupied_zero v,
      boundaryShort, exteriorMiddleRegion, taggedCell, indicator_apply]
  · change shortRow _ _ _ (v,1) = _
    have hm : reduce (v,(1:Fin 3)) = .inr (.inl (a,d)) := occupied_middle v 0
    change ((boundaryShort (Ico l u) (Ioo (y-b) (y+b)) (reduce (v,1))).map
      (fun t => if t ≤ c then 1 else 0)).getD 0 =
        (exteriorMiddleRegion false (Ioc l c) (Ioo (y-b) (y+b))).indicator
          (fun _ => 1) (reduce (v,1))
    rw [hm]
    have hr : (.inr (.inl (a,d)) : Cell) ∈
        exteriorMiddleRegion false (Ioc l c) (Ioo (y-b) (y+b)) ↔
          a ∈ Ioc l c ∧ d ∈ Ioo (y-b) (y+b) := by
      simp [exteriorMiddleRegion, exteriorLocalVisit, exteriorPartnerVisit, taggedCell]
    by_cases h : a ∈ Ico l u ∧ d ∈ Ioo (y-b) (y+b)
    · simp only [boundaryShort, if_pos h, Option.map_some, Option.getD_some, indicator_apply,
        hr, ← hcut, h.1, h.2, true_and, and_true, if_true]
      rfl
    · have ha : ¬ (a ∈ Ioc l c ∧ d ∈ Ioo (y-b) (y+b)) :=
        fun h' => h ⟨(hcut.mpr h'.1).1,h'.2⟩
      simp only [boundaryShort, if_neg h, Option.map_none, Option.getD_none, indicator_apply,
        hr, if_neg ha]
      rfl
  · change shortRow _ _ _ (v,2) = _
    simp [shortRow, show reduce (v,(2:Fin 3)) = .inr (.inr d) from occupied_last v,
      boundaryShort, exteriorMiddleRegion, taggedCell, indicator_apply]

/-- The two-visit score and the native score read the same retained
coordinate and reciprocal gap. -/
theorem mixed_growing_oracle_row_eq {l c y b r : ℝ} (w : ℝ → ℝ)
    (hcut : c < y+b) (o : LEANG1.Observation) :
    growingMark y b r l c w o = r * mixedMovingOracle y b (Ioc l c) w (reduce o) := by
  classical
  obtain ⟨v,i⟩ := o
  let a := v.val 0
  let d := v.val 1
  have hp : visitPair v = (a,d) := rfl
  fin_cases i
  · change growingMark _ _ _ _ _ _ (v,0) = _
    simp [show reduce (v,(0:Fin 3)) = .inl a from occupied_zero v, growingMark,
      retainedVisit, LEANH2.retained, hp, mixedMovingOracle, indicator_apply, div_eq_mul_inv, mul_comm]
  · change growingMark _ _ _ _ _ _ (v,1) = _
    erw [show reduce (v,(1:Fin 3)) = .inr (.inl (a,d)) from occupied_middle v 0]
    by_cases h : y+b ≤ d
    · have hd : ¬ (l < d ∧ d ≤ c) := fun hm => (not_lt_of_ge (h.trans hm.2)) hcut
      simp [growingMark, retainedVisit, LEANH2.retained, hp, mixedMovingOracle, movingOracle,
        h, hd, show (1:Fin 3) ≠ 0 by decide, mul_ite, div_eq_mul_inv, mul_comm]
    · simp [growingMark, retainedVisit, LEANH2.retained, hp, mixedMovingOracle, movingOracle,
        h, show (1:Fin 3) ≠ 0 by decide, mul_ite, div_eq_mul_inv, mul_comm]
  · change growingMark _ _ _ _ _ _ (v,2) = _
    simp [show reduce (v,(2:Fin 3)) = .inr (.inr d) from occupied_last v, growingMark,
      retainedVisit, LEANH2.retained, hp, mixedMovingOracle, indicator_apply,
      show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide, div_eq_mul_inv, mul_comm]

private theorem mixed_growing_exterior_row_eq (upper : Bool) (S : Set ℝ) (F w : ℝ → ℝ)
    (y b : ℝ) (o : LEANG1.Observation) :
    cellScore upper S (if upper then Ioc 0 (y-b) else Ico (y+b) 1) F w o =
      (exteriorMiddleRegion upper S (partnerDistance upper y ⁻¹' Ici b)).indicator
        (fun c => (w (exteriorLocalVisit upper c)-F (exteriorPartnerVisit upper c))⁻¹ -
          (w (exteriorLocalVisit upper c)-exteriorPartnerVisit upper c)⁻¹) (reduce o) := by
  classical
  obtain ⟨v,i⟩ := o
  let a := v.val 0
  let d := v.val 1
  have hp : visitPair v = (a,d) := rfl
  have ha : 0 < a := (v.property.2 0).1
  have hd : d < 1 := (v.property.2 1).2
  have hup : y+b ≤ d ↔ b ≤ d-y := by constructor <;> intro h <;> linarith
  have hlo : a ≤ y-b ↔ b ≤ y-a := by constructor <;> intro h <;> linarith
  have h₀ : reduce (v,(0:Fin 3)) = .inl a := occupied_zero v
  have h₁ : reduce (v,(1:Fin 3)) = .inr (.inl (a,d)) := occupied_middle v 0
  have h₂ : reduce (v,(2:Fin 3)) = .inr (.inr d) := occupied_last v
  fin_cases i
  · change cellScore _ _ _ _ _ (v,0) = _
    cases upper <;> simp [cellScore, eligible, exteriorMiddleRegion, h₀, taggedCell]
  · change cellScore _ _ _ _ _ (v,1) = _
    cases upper <;> simp [cellScore, eligible, visits_false, visits_true, hp, h₁,
      exteriorMiddleRegion, exteriorLocalVisit, exteriorPartnerVisit, taggedCell,
      partnerDistance, indicator_apply, ha, hd, hup, hlo]
  · change cellScore _ _ _ _ _ (v,2) = _
    cases upper <;> simp [cellScore, eligible, exteriorMiddleRegion, h₂, taggedCell]

/-- With the two deterministic cuts avoided, the scaled likelihood prefix
is exactly the occupied-cell oracle plus its exterior correction, less
the discarded count. The moving right cut stays included. -/
theorem mixed_growing_prefix_eq {n : ℕ} {cells : CellSample n} {s : LEANG1.Sample n}
    (hs : reduce ∘ s = cells) (F w : ℝ → ℝ)
    {y b l u c r : ℝ} (hr : r ≠ 0) (hl : y-b < l) (hu : u < y+b)
    (hc : c ≤ u) (hend : ∀ i j, (s i).1.val j ≠ l ∧ (s i).1.val j ≠ u) :
    r * boundaryPrefix s F w (Ico l u) (Ioo (y-b) (y+b)) r c =
      (∑ i, r*mixedMovingOracle y b (Ioc l c) w (cells i)) +
        r*retainedExteriorCorrection cells y b l c F w - mixedShortPrefix cells l c y b := by
  rw [scaled_boundaryPrefix_split s F w hr hl hu hc hend]
  have hrow (i : Fin n) : reduce (s i) = cells i := congrFun hs i
  have hleft i := mixed_growing_exterior_row_eq false (Ioc l c) F w y b (s i)
  have hright i := mixed_growing_exterior_row_eq true (Ioc l c) F w y b (s i)
  simp only [Bool.false_eq_true, if_false, if_true] at hleft hright
  simp_rw [mixed_growing_oracle_row_eq w (hc.trans_lt hu), mixed_growing_short_row_eq hc _ (hend _),
    exteriorCorrection, hleft, hright, hrow, Finset.sum_add_distrib]
  rfl

#print axioms mixed_growing_prefix_eq
#print axioms mixed_growing_short_row_eq
#print axioms mixed_growing_oracle_row_eq

end GW.LEANFULLA
