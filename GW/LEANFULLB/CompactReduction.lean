import GW.LEANFULLB.Statement
import GW.LEANJ4A.Coarse

/-! Identify the fixed two-visit experiment after occupied-cell reduction. -/

open MeasureTheory
open scoped ENNReal

namespace GW.LEANFULLB

open LEANJ4A (twoVisitDesign twoVisitDesign_at_one twoVisitDesign_at_other)
open LEANG1 (Sample observationLaw observationBase reduce sampleLaw sample_reduction visitPair)
open LEANMIX (Schedule Cell cellBaseAt cellBase cellMass occupied occupied_cell_reduction validCDF_id
  visitMeasure firstMeasure lastMeasure adjacentMeasure measurable_visit)

private theorem two_visit_marked_law (μ : Measure (Schedule 1)) :
    (observationLaw μ id).map reduce =
      (cellBase (twoVisitDesign μ)).withDensity (fun c => ENNReal.ofReal (cellMass id c)) := by
  let R (j : ℕ) : Measure Cell :=
    ((cellBaseAt (twoVisitDesign μ) j).withDensity (fun p => ENNReal.ofReal
      (cellMass id (occupied p.1 p.2)))).map (fun p => occupied p.1 p.2)
  have hzero (j : ℕ) (hj : j ≠ 1) : R j = 0 := by
    simp [R, cellBaseAt, twoVisitDesign_at_other μ hj]
  have hsingle : Measure.sum R = R 1 := by
    ext s hs
    rw [Measure.sum_apply _ hs, tsum_eq_single 1]
    intro j hj
    simp [hzero j hj]
  have h := occupied_cell_reduction (twoVisitDesign μ) (F := id) measurable_id
  change Measure.sum R = _ at h
  rw [hsingle] at h
  simpa only [R, cellBaseAt, twoVisitDesign_at_one, observationLaw, observationBase, reduce] using h

/-- The first `n` observations of the two-visit experiment reduce to
exactly the same law as the mixed experiment on its two-visit stratum. -/
theorem compact_reduced_sample_law (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (n : ℕ) :
    (sampleLaw μ id n).map (fun (s : Sample n) i => reduce (s i)) =
      mixedSamples (twoVisitDesign μ) n := by
  rw [sample_reduction μ validCDF_id n]
  simp only [two_visit_marked_law, mixedSamples]

/-- There is one probability stratum in the two-visit design. -/
theorem compact_design_mass (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] :
    (∑' j, (twoVisitDesign μ j) Set.univ) = 1 := by
  rw [tsum_eq_single 1, twoVisitDesign_at_one, measure_univ]
  intro j hj
  simp [twoVisitDesign_at_other μ hj]

/-- For a two-visit schedule the truncation condition of the mixed
model holds with cutoff two and constant one. -/
theorem compact_visit_truncation (μ : Measure (Schedule 1)) :
    visitMeasure (twoVisitDesign μ) = truncatedVisits (twoVisitDesign μ) 2 := by
  unfold visitMeasure truncatedVisits
  congr 1
  funext j
  by_cases hj : j = 1
  · subst j
    rfl
  · simp [twoVisitDesign_at_other μ hj]

private theorem measure_sum_at_one {α : Type*} [MeasurableSpace α] (m : ℕ → Measure α)
    (hz : ∀ j ≠ 1, m j = 0) : Measure.sum m = m 1 := by
  ext s hs
  rw [Measure.sum_apply _ hs, tsum_eq_single 1]
  intro j hj
  simp [hz j hj]

/-- On the compact two-visit stratum the first and last intensities
are the two pair marginals and the adjacent intensity is the pair law. -/
theorem compact_visit_intensities (μ : Measure (Schedule 1)) :
    let ν := twoVisitDesign μ
    let pairs := μ.map visitPair
    firstMeasure ν = pairs.map Prod.fst ∧ lastMeasure ν = pairs.map Prod.snd ∧ adjacentMeasure ν = pairs := by
  let first j := (twoVisitDesign μ j).map (fun v => v.val 0)
  let last j := (twoVisitDesign μ j).map (fun v => v.val (Fin.last j))
  let adjacent j := ∑ i : Fin j, (twoVisitDesign μ j).map (fun v => (v.val i.castSucc, v.val i.succ))
  have hf := measure_sum_at_one first (fun j hj => by simp [first, twoVisitDesign_at_other μ hj])
  have hl := measure_sum_at_one last (fun j hj => by simp [last, twoVisitDesign_at_other μ hj])
  have hj := measure_sum_at_one adjacent (fun j hj => by simp [adjacent, twoVisitDesign_at_other μ hj])
  have hpair : Measurable visitPair := (measurable_visit 0).prodMk (measurable_visit 1)
  dsimp only
  constructor
  · change Measure.sum first = _
    rw [hf]
    dsimp only [first]
    rw [twoVisitDesign_at_one, Measure.map_map measurable_fst hpair]
    rfl
  constructor
  · change Measure.sum last = _
    rw [hl]
    dsimp only [last]
    rw [twoVisitDesign_at_one, Measure.map_map measurable_snd hpair]
    rfl
  · change Measure.sum adjacent = _
    rw [hj]
    dsimp only [adjacent]
    rw [Fin.sum_univ_one, twoVisitDesign_at_one]
    rfl

#print axioms compact_reduced_sample_law
#print axioms compact_design_mass
#print axioms compact_visit_truncation
#print axioms compact_visit_intensities

end GW.LEANFULLB
