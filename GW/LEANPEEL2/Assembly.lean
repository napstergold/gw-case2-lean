import GW.LEANPEEL.Assembly
import GW.LEANJ4C.Prefix
import GW.FG_GWC4.Rows

/-! Concrete retained prefixes on the occupied-cell sample. -/

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace GW.LEANPEEL2

open LEANG1 LEANMIX LEANJ4C LEANJ5B FG_GWC4 LEANBRK

noncomputable section

/-- The scaled, retained fitted contribution before the short-count correction. -/
def fittedRow (F w : ℝ → ℝ) (W B : Set ℝ) (r t : ℝ) (o : Observation) : ℝ := by
  classical
  exact r * ((boundaryMark F W B (reduce o)).map fun (v,m) =>
    if v ≤ t then m.score (w v) else 0).getD 0

/-- The count subtracted from the scaled prefix is independent of the fit. -/
def shortRow (W B : Set ℝ) (t : ℝ) (o : Observation) : ℝ := by
  classical
  exact ((boundaryShort W B (reduce o)).map fun v => if v ≤ t then 1 else 0).getD 0

/-- The retained fitted mark splits into the moving oracle and the two
oriented cell corrections on the exact cut. Deterministic window endpoints
can be excluded, so the likelihood and oracle use the same rows. -/
theorem fittedRow_eq_oracle_add_cells (F w : ℝ → ℝ) {y b l u t r : ℝ}
    (hlo : y-b < l) (hhi : u < y+b) (ht : t ≤ u)
    (o : Observation)
    (hend : ∀ j, o.1.val j ≠ l ∧ o.1.val j ≠ u) :
    fittedRow F w (Ico l u) (Ioo (y-b) (y+b)) r t o =
      growingMark y b r l t w o +
        r * (cellScore false (Ioc l t) (Ico (y+b) 1) F w o +
          cellScore true (Ioc l t) (Ioc 0 (y-b)) F w o) := by
  classical
  obtain ⟨v, i⟩ := o
  let a := v.val 0
  let c := v.val 1
  have hac : a < c := visitPair_lt v
  have hunit := visitPair_mem_Ioo v
  change a ∈ Ioo (0 : ℝ) 1 ∧ c ∈ Ioo (0 : ℝ) 1 at hunit
  have hcut (j : Fin 2) : (v.val j ∈ Ico l u ∧ v.val j ≤ t) ↔ v.val j ∈ Ioc l t := by
    have h := hend j
    constructor
    · exact fun h' => ⟨lt_of_le_of_ne h'.1.1 h.1.symm, h'.2⟩
    · exact fun h' => ⟨⟨h'.1.le, lt_of_le_of_ne (h'.2.trans ht) h.2⟩, h'.2⟩
  have hupper : (a ∈ Ico l u ∧ c ∉ Ioo (y-b) (y+b)) ↔
      a ∈ Ico l u ∧ y+b ≤ c := by
    apply and_congr_right
    intro ha
    have h : y-b < c := hlo.trans_le (ha.1.trans hac.le)
    simp [h]
  have hlower : (c ∈ Ico l u ∧ a ∉ Ioo (y-b) (y+b)) ↔
      c ∈ Ico l u ∧ a ≤ y-b := by
    apply and_congr_right
    intro hc
    have h : a < y+b := hac.trans (hc.2.trans hhi)
    simp [h]
  have hpair : visitPair v = (a,c) := rfl
  have hfirst : occupied v (0 : Fin 3) = .inl a := rfl
  have hlast : occupied v (2 : Fin 3) = .inr (.inr c) :=
    occupied_last v
  have hmiddle : occupied v (1 : Fin 3) = .inr (.inl (a,c)) :=
    occupied_middle v (0 : Fin 1)
  have hcutA : a ∈ Ioc l t ↔ a ∈ Ico l u ∧ a ≤ t := (hcut 0).symm
  have hcutC : c ∈ Ioc l t ↔ c ∈ Ico l u ∧ c ≤ t := (hcut 1).symm
  have hA : a ∈ Ioc 0 (y-b) ↔ a ≤ y-b := and_iff_right hunit.1.1
  have hC : c ∈ Ico (y+b) 1 ↔ y+b ≤ c := and_iff_left hunit.2.2
  have hnotC : y+b ≤ c → c ∉ Ico l u :=
    fun h hc => (not_lt_of_ge (hhi.trans_le h).le) hc.2
  fin_cases i
  · change fittedRow F w (Ico l u) (Ioo (y-b) (y+b)) r t (v,0) = _
    by_cases ha : a ∈ Ico l u <;> by_cases hat : a ≤ t <;>
      simp [fittedRow, reduce, hfirst, boundaryMark, growingMark, retainedVisit, LEANH2.retained,
        cellScore, eligible, hpair, ha, hat, hcutA, LEANSW.Mark.score, LEANSW.Mark.sign,
        LEANSW.Mark.gap, div_eq_mul_inv]
  · change fittedRow F w (Ico l u) (Ioo (y-b) (y+b)) r t (v,1) = _
    simp only [fittedRow, reduce, hmiddle, boundaryMark, growingMark, retainedVisit,
      LEANH2.retained, cellScore, indicator_apply, eligible, mem_setOf_eq,
      visits_false, visits_true, hpair, Prod.fst_swap, Prod.snd_swap, mem_prod,
      Prod.fst, Prod.snd, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true,
      false_or, true_and, hA, hC, hupper, hlower, hcutA, hcutC]
    by_cases hbC : y+b ≤ c
    · have hc := hnotC hbC
      by_cases ha : a ∈ Ico l u <;> by_cases hat : a ≤ t <;>
        simp [ha, hc, hat, hbC, LEANSW.Mark.score, LEANSW.Mark.sign, LEANSW.Mark.gap,
          div_eq_mul_inv]
      all_goals
        rw [show w a - F c = -(F c - w a) by ring, inv_neg]
        ring
    · by_cases hc : c ∈ Ico l u <;> by_cases hct : c ≤ t <;> by_cases hbA : a ≤ y-b <;>
        simp [hc, hct, hbA, hbC, LEANSW.Mark.score, LEANSW.Mark.sign, LEANSW.Mark.gap,
          div_eq_mul_inv]
      all_goals ring
  · change fittedRow F w (Ico l u) (Ioo (y-b) (y+b)) r t (v,2) = _
    by_cases hc : c ∈ Ico l u <;> by_cases hct : c ≤ t <;>
      simp [fittedRow, reduce, hlast, boundaryMark, growingMark, retainedVisit, LEANH2.retained,
        cellScore, eligible, hpair, hc, hct, hcutC, LEANSW.Mark.score, LEANSW.Mark.sign,
        LEANSW.Mark.gap, div_eq_mul_inv]
    all_goals rw [show w c - 1 = -(1 - w c) by ring, inv_neg, mul_neg]

/-- Scaling the corrected likelihood prefix subtracts exactly one per
discarded lower-middle mark. -/
theorem scaled_boundaryPrefix_eq {n : ℕ} (s : Sample n) (F w : ℝ → ℝ)
    (W B : Set ℝ) {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    r * boundaryPrefix s F w W B r t =
      ∑ i, (fittedRow F w W B r t (s i) - shortRow W B t (s i)) := by
  classical
  rw [boundaryPrefix, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_sub]
  simp only [fittedRow, shortRow]
  congr 1
  cases h : boundaryShort W B (reduce (s i)) with
  | none => simp
  | some v =>
    by_cases hv : v ≤ t <;> simp [hv, hr]

/-- The same signed exterior correction enters the fixed window and the
growing fitted prefix. -/
def exteriorCorrection {n : ℕ} (s : Sample n) (F w : ℝ → ℝ)
    (S : Set ℝ) (y b : ℝ) : ℝ :=
  ∑ i, (cellScore false S (Ico (y+b) 1) F w (s i) +
    cellScore true S (Ioc 0 (y-b)) F w (s i))

/-- The actual corrected boundary prefix equals the oracle plus the signed
exterior term, less the fit-free short count. -/
theorem scaled_boundaryPrefix_split {n : ℕ} (s : Sample n) (F w : ℝ → ℝ)
    {y b l u t r : ℝ} (hr : r ≠ 0) (hlo : y-b < l) (hhi : u < y+b) (ht : t ≤ u)
    (hend : ∀ i j, (s i).1.val j ≠ l ∧ (s i).1.val j ≠ u) :
    r * boundaryPrefix s F w (Ico l u) (Ioo (y-b) (y+b)) r t =
      (∑ i, growingMark y b r l t w (s i)) +
        r * exteriorCorrection s F w (Ioc l t) y b -
          ∑ i, shortRow (Ico l u) (Ioo (y-b) (y+b)) t (s i) := by
  rw [scaled_boundaryPrefix_eq _ _ _ _ _ hr, exteriorCorrection, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [fittedRow_eq_oracle_add_cells F w hlo hhi ht (s i) (hend i)]

/-- A lower bound using the same sample for the fitted and oracle prefixes.
The count is kept separate from the centered exterior term. -/
theorem boundaryPrefix_lower_of_exterior {n : ℕ} (s : Sample n) (F w : ℝ → ℝ)
    {y b l u t r δ N : ℝ} (hr : 0 < r) (hlo : y-b < l) (hhi : u < y+b) (ht : t ≤ u)
    (hend : ∀ i j, (s i).1.val j ≠ l ∧ (s i).1.val j ≠ u)
    (hδ : |r * exteriorCorrection s F w (Ioc l t) y b| ≤ δ)
    (hN : (∑ i, shortRow (Ico l u) (Ioo (y-b) (y+b)) t (s i)) ≤ N) :
    (∑ i, growingMark y b r l t w (s i)) - δ - N ≤
      r * boundaryPrefix s F w (Ico l u) (Ioo (y-b) (y+b)) r t := by
  rw [scaled_boundaryPrefix_split s F w hr.ne' hlo hhi ht hend]
  linarith only [(abs_le.mp hδ).1, hN]

/-- Fixed-window cuts use the same half-open prefix as the growing-window
score, with clipping at the right endpoint. -/
theorem fixed_prefixSlab_eq (y r R s : ℝ) :
    LEANPEEL.prefixSlab y r R s = Ioc (y-r*R) (min (y+r*R) (y+r*s)) := by
  ext v
  simp only [LEANPEEL.prefixSlab, mem_inter_iff, mem_Ioc, le_min_iff]
  tauto

#print axioms fittedRow_eq_oracle_add_cells
#print axioms scaled_boundaryPrefix_eq
#print axioms scaled_boundaryPrefix_split
#print axioms boundaryPrefix_lower_of_exterior
#print axioms fixed_prefixSlab_eq

end
end GW.LEANPEEL2
