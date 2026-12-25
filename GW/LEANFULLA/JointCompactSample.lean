import GW.LEANFULLA.JointCompactDesign
import GW.LEANINT10.Selection

/-! The same compact sample in the pair and in the marked schedule experiment. -/

open Filter Function MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open private sigmaMk_embedding leftRank_iff rightRank_iff from GW.LEANFULLA.Experiment

private def compactMark {m : ℕ} (i : Fin (m + 2)) : Fin 3 :=
  if i.val = 0 then 0 else if i.val = 1 then 1 else 2

def compactObservationOfSchedule {a b : ℝ} (o : Observation a b) : CompactObservation :=
  ((o.2.1.val 0, o.2.1.val (Fin.last o.1)), compactMark o.2.2)

theorem measurable_compactObservationOfSchedule {a b : ℝ} :
    Measurable (compactObservationOfSchedule : Observation a b → CompactObservation) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro m
  have h (i : Fin (m + 1)) : Measurable (fun s : OriginalSchedule a b m => s.val i) :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  exact ((((h 0).prodMk (h (Fin.last m))).comp measurable_fst).prodMk
    ((measurable_of_finite (compactMark (m := m))).comp measurable_snd)) hS

private theorem compactObserve_eq {a b : ℝ} (p : OriginalSchedule a b 1 × ℝ) :
    compactObservationOfSchedule (observe ⟨1,p.1⟩ p.2) =
      compactObserve ((p.1.val 0,p.1.val 1),p.2) := by
  let i := observedRank p.1 p.2
  have h0 : i = 0 ↔ p.2 ≤ p.1.val 0 := leftRank_iff p.1 p.2
  have h2 : i = 2 ↔ p.1.val 1 < p.2 := rightRank_iff p.1 p.2
  change ((p.1.val 0,p.1.val 1), compactMark i) =
    ((p.1.val 0,p.1.val 1), if p.2 ≤ p.1.val 0 then 0 else if p.2 ≤ p.1.val 1 then 1 else 2)
  by_cases hleft : p.2 ≤ p.1.val 0
  · simp [compactMark, hleft, h0.mpr hleft]
  have hv0 : i.val ≠ 0 := fun h => hleft (h0.mp (Fin.ext h))
  by_cases hright : p.2 ≤ p.1.val 1
  · have hv2 : i.val ≠ 2 := fun h => (not_lt_of_ge hright) (h2.mp (Fin.ext h))
    have hv1 : i.val = 1 := by have hi := i.isLt; omega
    simp [compactMark, hleft, hright, hv0, hv1]
  · have hi : i = 2 := h2.mpr (lt_of_not_ge hright)
    simp [compactMark, hleft, hright, hi]

def compactRowOfSchedules {a b : ℝ} {n : ℕ} (w : Sample a b n) (i : Fin n) : CompactObservation :=
  compactObservationOfSchedule (w i)

theorem measurable_compactRowOfSchedules {a b : ℝ} {n : ℕ} :
    Measurable (compactRowOfSchedules : Sample a b n → Fin n → CompactObservation) :=
  measurable_pi_lambda _ fun i => measurable_compactObservationOfSchedule.comp (measurable_pi_apply i)

private theorem occupiedCell_eq_compact {a b : ℝ} {o : Observation a b} (ho : o.1 = 1) (F : ℝ → ℝ) :
    LEANMIX.cellMass F (occupiedCell o) =
      if (compactObservationOfSchedule o).2 = 0 then F (compactObservationOfSchedule o).1.1
      else if (compactObservationOfSchedule o).2 = 1 then
        F (compactObservationOfSchedule o).1.2 - F (compactObservationOfSchedule o).1.1
      else 1 - F (compactObservationOfSchedule o).1.2 := by
  rcases o with ⟨m,s,i⟩
  change m = 1 at ho
  subst m
  fin_cases i
  · rfl
  · change LEANMIX.cellMass F (occupiedCell ⟨1,s,(0 : Fin 1).castSucc.succ⟩) =
      F (s.val 1) - F (s.val 0)
    simp only [occupiedCell, Fin.cases_succ, Fin.lastCases_castSucc, LEANMIX.cellMass]
    rfl
  · change LEANMIX.cellMass F (occupiedCell ⟨1,s,(Fin.last 1).succ⟩) = 1 - F (s.val 1)
    simp only [occupiedCell, Fin.cases_succ, Fin.lastCases_last, LEANMIX.cellMass]
    rfl

theorem compact_maximizingFits_of_row {a b : ℝ} {n : ℕ} {w : Sample a b n}
    (h : ∀ i, (w i).1 = 1) :
    maximizingFits compactLikelihood (compactRowOfSchedules w) = maximizingFits likelihood w := by
  have hl (F : ℝ → ℝ) : likelihood w F = compactLikelihood (compactRowOfSchedules w) F := by
    unfold likelihood LEANMIX.reducedLikelihood compactLikelihood
    exact Finset.prod_congr rfl fun i _ => occupiedCell_eq_compact (h i) F
  ext F
  simp only [maximizingFits, mem_setOf_eq, hl]

private def observedTwoVisitRow {a b : ℝ} {n : ℕ}
    (r : Fin n → OriginalSchedule a b 1 × ℝ) : Sample a b n :=
  fun i => observe ⟨1,(r i).1⟩ (r i).2

private theorem sampleLaw_of_twoVisit {a b : ℝ} (ρ : ProbabilityMeasure (OriginalSchedule a b 1))
    (ν : ProbabilityMeasure ℝ) (n : ℕ) :
    sampleLaw (ρ.toMeasure.map (Sigma.mk 1)) ν.toMeasure n =
      (Measure.pi fun _ : Fin n => ρ.toMeasure.prod ν.toMeasure).map observedTwoVisitRow := by
  let lift (p : OriginalSchedule a b 1 × ℝ) : ScheduleDraw a b × ℝ := (⟨1,p.1⟩, p.2)
  have h₁ := (sigmaMk_embedding (X := OriginalSchedule a b) 1).measurable
  have hl : MeasurePreserving lift (ρ.toMeasure.prod ν.toMeasure)
      ((ρ.toMeasure.map (Sigma.mk 1)).prod ν.toMeasure) := by
    refine ⟨(h₁.comp measurable_fst).prodMk measurable_snd, ?_⟩
    change (ρ.toMeasure.prod ν.toMeasure).map (Prod.map (Sigma.mk 1) id) = _
    rw [← Measure.map_prod_map ρ.toMeasure ν.toMeasure h₁ measurable_id, Measure.map_id]
  have hrows := measurePreserving_pi (fun _ : Fin n => ρ.toMeasure.prod ν.toMeasure)
    (fun _ => (ρ.toMeasure.map (Sigma.mk 1)).prod ν.toMeasure) (fun _ => hl)
  have hobs : Measurable (fun (p : Fin n → ScheduleDraw a b × ℝ) i => observe (p i).1 (p i).2) :=
    measurable_pi_lambda _ fun i => measurable_observe.comp (measurable_pi_apply i)
  rw [sampleLaw, ← hrows.map_eq, Measure.map_map hobs hrows.measurable]
  rfl

theorem ae_twoVisit_sample {a b : ℝ} (ρ : ProbabilityMeasure (OriginalSchedule a b 1))
    (ν : ProbabilityMeasure ℝ) (n : ℕ) :
    ∀ᵐ w ∂sampleLaw (ρ.toMeasure.map (Sigma.mk 1)) ν.toMeasure n, ∀ i, (w i).1 = 1 := by
  rw [sampleLaw_of_twoVisit]
  have hm : Measurable (observedTwoVisitRow : (Fin n → OriginalSchedule a b 1 × ℝ) → Sample a b n) :=
    measurable_pi_lambda _ fun i => measurable_observe.comp
      ((((sigmaMk_embedding (X := OriginalSchedule a b) 1).measurable.comp measurable_fst).prodMk
        measurable_snd).comp (measurable_pi_apply i))
  have htag : MeasurableSet {o : Observation a b | o.1 = 1} := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro m
    change MeasurableSet {s : OriginalSchedule a b m × Fin (m + 2) | m = 1}
    by_cases h : m = 1 <;> simp [h]
  have hS : MeasurableSet {w : Sample a b n | ∀ i, (w i).1 = 1} := by
    rw [show {w : Sample a b n | ∀ i, (w i).1 = 1} =
      ⋂ i, (fun w : Sample a b n => w i) ⁻¹' {o : Observation a b | o.1 = 1} by ext; simp]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i htag
  exact (ae_map_iff hm.aemeasurable hS).mpr (ae_of_all _ fun _ _ => rfl)

/-- Dropping the tag from a two-visit sample gives the compact pair law. -/
theorem compactSampleLaw_of_twoVisit {a b : ℝ} (ρ : ProbabilityMeasure (OriginalSchedule a b 1))
    (ν : ProbabilityMeasure ℝ) (n : ℕ) :
    (sampleLaw (ρ.toMeasure.map (Sigma.mk 1)) ν.toMeasure n).map compactRowOfSchedules =
      compactSampleLaw ν.toMeasure (ρ.toMeasure.map (fun s => (s.val 0,s.val 1))) n := by
  let pair (s : OriginalSchedule a b 1) := (s.val 0,s.val 1)
  let pairDraw : OriginalSchedule a b 1 × ℝ → (ℝ × ℝ) × ℝ := Prod.map pair id
  have hp : Measurable pair :=
    ((measurable_pi_apply 0).comp measurable_subtype_coe).prodMk
      ((measurable_pi_apply 1).comp measurable_subtype_coe)
  have hl : MeasurePreserving pairDraw (ρ.toMeasure.prod ν.toMeasure)
      ((ρ.toMeasure.map pair).prod ν.toMeasure) := by
    refine ⟨(hp.comp measurable_fst).prodMk measurable_snd, ?_⟩
    rw [show pairDraw = Prod.map pair id from rfl,
      ← Measure.map_prod_map ρ.toMeasure ν.toMeasure hp measurable_id, Measure.map_id]
  have hrows := measurePreserving_pi (fun _ : Fin n => ρ.toMeasure.prod ν.toMeasure)
    (fun _ => (ρ.toMeasure.map pair).prod ν.toMeasure) (fun _ => hl)
  have hobs : Measurable (fun (p : Fin n → (ℝ × ℝ) × ℝ) i => compactObserve (p i)) :=
    measurable_pi_lambda _ fun i => LEANINT10.measurable_originalObserve.comp (measurable_pi_apply i)
  have hs : Measurable (observedTwoVisitRow : (Fin n → OriginalSchedule a b 1 × ℝ) → Sample a b n) :=
    measurable_pi_lambda _ fun i => measurable_observe.comp
      ((((sigmaMk_embedding (X := OriginalSchedule a b) 1).measurable.comp measurable_fst).prodMk
        measurable_snd).comp (measurable_pi_apply i))
  rw [sampleLaw_of_twoVisit, Measure.map_map measurable_compactRowOfSchedules hs]
  change _ = (Measure.pi fun _ : Fin n => (ρ.toMeasure.map pair).prod ν.toMeasure).map _
  rw [← hrows.map_eq, Measure.map_map hobs hrows.measurable]
  congr 1
  funext p i
  exact compactObserve_eq (p i)

#print axioms compact_maximizingFits_of_row
#print axioms ae_twoVisit_sample
#print axioms compactSampleLaw_of_twoVisit

end GW.LEANFULLA
