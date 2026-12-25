import GW.LEANG1.Design

/-! Normalize a finite adjacent-pair measure for use in the compact
population identities. The normalization applies only to middle cells. -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANG1 LEANMIX
open private visitPair_range measurableSet_triangle from GW.LEANG1.Design

/-- A finite nonzero adjacent-pair measure is a positive multiple of the
pair law of a two-visit probability experiment. -/
theorem normalize_adjacent_pair_law {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hzero : originalDesign 0 1 J univ ≠ 0) (hfinite : originalDesign 0 1 J univ ≠ ⊤) :
    ∃ scale > (0:ℝ), ∃ ν : Measure (Schedule 1), IsProbabilityMeasure ν ∧
      ν.map visitPair = originalDesign 0 1 (fun p => J p / scale) := by
  let T := orderedTriangle (0:ℝ) 1
  let P := originalDesign 0 1 J
  let mass := P univ
  let Q := mass⁻¹ • P
  let ν := Q.comap visitPair
  let scale := mass.toReal
  have hscale : 0 < scale := ENNReal.toReal_pos hzero hfinite
  have hnorm : Q = originalDesign 0 1 (fun p => J p / scale) := by
    have heq : (ENNReal.ofReal ∘ fun p : ℝ × ℝ => J p / scale) =
        mass⁻¹ • (ENNReal.ofReal ∘ J) := by
      funext p
      change ENNReal.ofReal (J p / scale) = mass⁻¹ * ENNReal.ofReal (J p)
      have hmass : ENNReal.ofReal scale = mass := ENNReal.ofReal_toReal hfinite
      rw [ENNReal.ofReal_div_of_pos hscale, hmass, div_eq_mul_inv, mul_comm]
    change mass⁻¹ • (volume.restrict T).withDensity (ENNReal.ofReal ∘ J) =
      (volume.restrict T).withDensity (ENNReal.ofReal ∘ fun p => J p / scale)
    rw [heq]
    exact (withDensity_smul (μ := volume.restrict T) mass⁻¹
      (show Measurable (ENNReal.ofReal ∘ J) from hJ.ennreal_ofReal)).symm
  have hmap : ν.map visitPair = originalDesign 0 1 (fun p => J p / scale) := by
    rw [show ν = Q.comap visitPair from rfl, visitPair_embedding.map_comap,
      visitPair_range, hnorm, originalDesign, restrict_withDensity (measurableSet_triangle 0 1),
      Measure.restrict_restrict (measurableSet_triangle 0 1), inter_self]
  refine ⟨scale,hscale,ν,⟨?_⟩,hmap⟩
  have hu := Measure.map_apply (μ := ν) visitPair_embedding.measurable MeasurableSet.univ
  rw [preimage_univ, hmap, ← hnorm] at hu
  rw [← hu]
  exact ENNReal.inv_mul_cancel hzero hfinite

#print axioms normalize_adjacent_pair_law

end GW.LEANFULLA
