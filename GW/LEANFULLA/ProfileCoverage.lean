import GW.LEANFULLA.ProfileGrid
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-! From the profile limit law to coverage at its continuity points. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

set_option maxHeartbeats 400000 in
/-- A measurable weak profile limit gives coverage wherever its law
has no atom, including at a cutoff of zero. -/
theorem tendsto_coverage_of_profile_limit {a b t : ℝ} (ht : t ∈ Ioo a b)
    {η : Measure (ScheduleDraw a b)} [IsProbabilityMeasure η]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω)
    (D : Ω → ℝ) (hmD : Measurable D)
    (hlim : Weakly (sampleLaw η ν) Q.toMeasure
      (fun _ w => likelihoodRatio w t (cdf ν t)) (fun ω => (D ω : EReal)))
    {c : ℝ} (h₀ : Q.toMeasure {ω | D ω = c} = 0) :
    Tendsto (fun n => sampleLaw η ν n {w | cdf ν t ∈ confidenceSet w t c})
      atTop (𝓝 (Q.toMeasure {ω | D ω ≤ c})) := by
  let U := Icc (0 : ℝ) 1
  let e : EReal ≃o U := EReal.expOrderIso.trans ENNReal.orderIsoUnitIntervalBirational
  let P (n : ℕ) : ProbabilityMeasure (Sample a b n) := ⟨sampleLaw η ν n,inferInstance⟩
  let F (n : ℕ) (w : Sample a b n) := e (likelihoodRatio w t (cdf ν t))
  let G (w : Ω) := e (D w : EReal)
  have he : Continuous e := e.continuous
  have hF (n : ℕ) : Measurable (F n) :=
    he.measurable.comp (measurable_fixed_likelihoodRatio ht (cdf ν t))
  have hG : Measurable G := he.measurable.comp hmD.coe_real_ereal
  let p (n : ℕ) : ProbabilityMeasure U := (P n).map (hF n).aemeasurable
  let q : ProbabilityMeasure U := Q.map hG.aemeasurable
  have hw : Tendsto p atTop (𝓝 q) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro g
    have hg := hlim (g.compContinuous ⟨e, he⟩)
    simp only [p, q, ProbabilityMeasure.toMeasure_map,
      integral_map (hF _).aemeasurable g.continuous.measurable.aestronglyMeasurable,
      integral_map hG.aemeasurable g.continuous.measurable.aestronglyMeasurable]
    exact hg
  let C := Iic (e (c : EReal))
  have hboundary : (q : Measure U) (frontier C) = 0 := by
    apply measure_mono_null (frontier_Iic_subset _)
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hG (measurableSet_singleton _)]
    have hpre : G ⁻¹' {e (c : EReal)} = {w | D w = c} := by
      ext w
      simp only [G, mem_preimage, mem_singleton_iff, e.injective.eq_iff, EReal.coe_eq_coe_iff, mem_setOf_eq]
    rw [hpre, h₀]
  have hp (n : ℕ) : (p n : Measure U) C =
      sampleLaw η ν n {w | cdf ν t ∈ confidenceSet w t c} := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hF n) measurableSet_Iic]
    have hpre : F n ⁻¹' C = {w | cdf ν t ∈ confidenceSet w t c} := by
      ext w
      simp only [F,C,mem_preimage,mem_Iic,e.le_iff_le,mem_setOf_eq,confidenceSet,mem_Icc,
        cdf_nonneg,cdf_le_one,true_and]
    change sampleLaw η ν n (F n ⁻¹' C) = _
    rw [hpre]
  have hq : (q : Measure U) C = Q.toMeasure {w | D w ≤ c} := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hG measurableSet_Iic]
    congr 1
    ext w
    simp only [G,C,mem_preimage,mem_Iic,e.le_iff_le,EReal.coe_le_coe_iff,mem_setOf_eq]
  have hf : Tendsto (fun n => (p n : Measure U) C) atTop (𝓝 ((q : Measure U) C)) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw hboundary
  simpa only [hp,hq] using hf

#print axioms tendsto_coverage_of_profile_limit

end GW.LEANFULLA
