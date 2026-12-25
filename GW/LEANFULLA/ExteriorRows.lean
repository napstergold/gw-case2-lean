import GW.LEANFULLA.AnnularMass
import GW.FG_GWC4.Rows

/-! The mixed rectangle event in the coordinates of the centered exterior score. -/

open Function MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANG1 LEANMIX LEANBRK FG_GWC4
open private visitPair_range from GW.LEANG1.Design
open private law_le_cellBase from GW.LEANFULLA.Rectangles

private def defaultSchedule : Schedule 1 :=
  ⟨![1/3, 2/3], by
    rw [Fin.strictMono_iff_lt_succ, Fin.forall_fin_one, Fin.forall_fin_two]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]⟩

private def decodePair : ℝ × ℝ → Schedule 1 :=
  Function.extend visitPair id (fun _ => defaultSchedule)

private theorem measurable_decodePair : Measurable decodePair :=
  visitPair_embedding.measurable_extend measurable_id measurable_const

private theorem visitPair_decodePair {p : ℝ × ℝ} (hp : p ∈ orderedTriangle 0 1) :
    visitPair (decodePair p) = p := by
  rw [← visitPair_range] at hp
  obtain ⟨s,rfl⟩ := hp
  simp [decodePair, visitPair_embedding.injective.extend_apply]

/-- A two-visit representation of a legal occupied cell. The additional
tail visit is determined by the observed endpoint. -/
def exteriorRow : Cell → LEANG1.Observation :=
  Sum.elim (fun t => (decodePair (t,(t+1)/2),0))
    (Sum.elim (fun p => (decodePair p,1)) (fun v => (decodePair (v/2,v),2)))

theorem measurable_exteriorRow : Measurable exteriorRow := by
  have hl : Measurable (fun t : ℝ => (decodePair (t,(t+1)/2), (0 : Fin 3))) :=
    Measurable.prodMk
      (measurable_decodePair.comp (measurable_id.prodMk ((measurable_id.add_const 1).div_const 2)))
      measurable_const
  have hm : Measurable (fun p => (decodePair p, (1 : Fin 3))) :=
    measurable_decodePair.prodMk measurable_const
  have hr : Measurable (fun v : ℝ => (decodePair (v/2,v), (2 : Fin 3))) :=
    (measurable_decodePair.comp ((measurable_id.div_const 2).prodMk measurable_id)).prodMk
      measurable_const
  exact hl.sumElim (hm.sumElim hr)

theorem reduce_exteriorRow {c : Cell} (hc : c ∈ legalCells) :
    reduce (exteriorRow c) = c := by
  rcases c with t | (⟨t,v⟩ | v)
  · have ht : t ∈ Ioo (0:ℝ) 1 := hc
    have hp : (t,(t+1)/2) ∈ orderedTriangle (0:ℝ) 1 :=
      ⟨ht, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith [ht.2]⟩
    exact congrArg (fun p : ℝ × ℝ => Sum.inl p.1) (visitPair_decodePair hp)
  · have hp : (t,v) ∈ orderedTriangle (0:ℝ) 1 := hc
    change occupied (decodePair (t,v)) (0 : Fin 1).castSucc.succ = _
    rw [occupied_middle]
    exact congrArg (fun p : ℝ × ℝ => Sum.inr (Sum.inl p)) (visitPair_decodePair hp)
  · have hv : v ∈ Ioo (0:ℝ) 1 := hc
    have hp : (v/2,v) ∈ orderedTriangle (0:ℝ) 1 :=
      ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, hv, by linarith [hv.1]⟩
    change occupied (decodePair (v/2,v)) (Fin.last 1).succ = _
    rw [occupied_last]
    exact congrArg (fun p : ℝ × ℝ => Sum.inr (Sum.inr p.2)) (visitPair_decodePair hp)

/-- For a middle rectangle the tag and both coordinates are inherited
from the occupied cell. Tail coordinates never enter its count. -/
theorem middle_rectangle_iff (A : Set (ℝ × ℝ)) (o : LEANG1.Observation) :
    LEANJ4A.tagged o ∈ ({(1 : Fin 3)} : Set (Fin 3)) ×ˢ A ↔
      taggedCell (reduce o) ∈ ({(1 : Fin 3)} : Set (Fin 3)) ×ˢ A := by
  obtain ⟨s,j⟩ := o
  have hmid : occupied s (1 : Fin 3) = Sum.inr (Sum.inl (visitPair s)) := occupied_middle s 0
  have hlast : occupied s (2 : Fin 3) = Sum.inr (Sum.inr (s.val 1)) := occupied_last s
  fin_cases j <;> simp [LEANJ4A.tagged, reduce, occupied_zero, hmid, hlast, taggedCell]

def exteriorLaw (μ : Design) : Measure LEANG1.Observation :=
  (cellLaw μ).map exteriorRow

instance exteriorLaw_finite (μ : Design) [IsFiniteMeasure (cellLaw μ)] :
    IsFiniteMeasure (exteriorLaw μ) := by
  unfold exteriorLaw
  infer_instance

/-- The middle masses on the lifted law are exactly the measured mixed
middle masses. This holds for every measurable region of the two visits. -/
theorem exteriorLaw_middle_mass (μ : Design) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    ((exteriorLaw μ).map LEANJ4A.tagged).real ({(1 : Fin 3)} ×ˢ A) =
      ((cellLaw μ).map taggedCell).real ({(1 : Fin 3)} ×ˢ A) := by
  let R := ({(1 : Fin 3)} : Set (Fin 3)) ×ˢ A
  have hR : MeasurableSet R := (measurableSet_singleton _).prod hA
  have ht : Measurable LEANJ4A.tagged :=
    measurable_snd.prodMk (visitPair_embedding.measurable.comp measurable_fst)
  change ((exteriorLaw μ).map LEANJ4A.tagged).real R = ((cellLaw μ).map taggedCell).real R
  rw [map_measureReal_apply ht hR, exteriorLaw,
    map_measureReal_apply measurable_exteriorRow (ht hR),
    map_measureReal_apply measurable_taggedCell hR, measureReal_def, measureReal_def]
  congr 1
  have hlegal : ∀ᵐ c ∂cellLaw μ, c ∈ legalCells := ae_mono (law_le_cellBase μ) (ae_legalCells μ)
  refine measure_congr (hlegal.mono ?_)
  intro c hc
  apply propext
  change LEANJ4A.tagged (exteriorRow c) ∈ R ↔ taggedCell c ∈ R
  simpa only [reduce_exteriorRow hc] using middle_rectangle_iff A (exteriorRow c)

/-- On the original common rectangle event, the mixed rows satisfy the
count hypotheses of the compact centered-score estimates. -/
theorem mixed_exterior_eligible_counts {μ : Design} {n : ℕ} {row : CellSample n}
    (hrect : RectangleCounts μ row) {s : LEANG1.Sample n} (hs : reduce ∘ s = row) :
    EligibleCounts (exteriorLaw μ) s (20 * Real.log ((n:ℝ)+1)) := by
  classical
  intro upper X Y hX hY
  let A := if upper then (Y ∩ Icc (0:ℝ) 1) ×ˢ (X ∩ Icc (0:ℝ) 1)
    else (X ∩ Icc (0:ℝ) 1) ×ˢ (Y ∩ Icc (0:ℝ) 1)
  obtain ⟨R, hR⟩ : ∃ R : LEANEMP2.TaggedRectangle 3, R.event = {(1 : Fin 3)} ×ˢ A := by
    have hx := hX.inter (ordConnected_Icc (a := (0:ℝ)) (b := 1))
    have hy := hY.inter (ordConnected_Icc (a := (0:ℝ)) (b := 1))
    cases upper
    · exact exists_taggedRectangle hx hy inter_subset_right inter_subset_right 1
    · exact exists_taggedRectangle hy hx inter_subset_right inter_subset_right 1
  have hA : MeasurableSet A := by
    cases upper
    · exact (hX.measurableSet.inter measurableSet_Icc).prod (hY.measurableSet.inter measurableSet_Icc)
    · exact (hY.measurableSet.inter measurableSet_Icc).prod (hX.measurableSet.inter measurableSet_Icc)
  let R' : Set (Fin 3 × (ℝ × ℝ)) := {(1 : Fin 3)} ×ˢ A
  let P := exteriorLaw μ
  have ht : Measurable LEANJ4A.tagged :=
    measurable_snd.prodMk (visitPair_embedding.measurable.comp measurable_fst)
  have hp : LEANJ4A.tagged ⁻¹' R' = eligible upper X Y :=
    Set.ext fun o => (mem_eligible_iff_tagged upper X Y o).symm
  have hmass : ((cellLaw μ).map taggedCell).real R.event = P.real (eligible upper X Y) := by
    rw [hR, ← exteriorLaw_middle_mass μ hA,
      ← show R' = {(1 : Fin 3)} ×ˢ A from rfl,
      map_measureReal_apply ht ((measurableSet_singleton _).prod hA), hp]
  have hc (i : Fin n) : s i ∈ eligible upper X Y ↔ taggedCell (row i) ∈ R.event := by
    rw [hR, ← hs, comp_apply]
    exact (mem_eligible_iff_tagged upper X Y (s i)).trans (middle_rectangle_iff A (s i))
  have hsum : (∑ i, R.event.indicator (fun _ => (1:ℝ)) (taggedCell (row i))) =
      ∑ i, (eligible upper X Y).indicator (fun _ => (1:ℝ)) (s i) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : s i ∈ eligible upper X Y
    · simp [hi, (hc i).mp hi]
    · simp [hi, mt (hc i).mpr hi]
  have h := hrect R
  rwa [hmass, hsum] at h

#print axioms reduce_exteriorRow
#print axioms exteriorLaw_middle_mass
#print axioms mixed_exterior_eligible_counts

end GW.LEANFULLA
