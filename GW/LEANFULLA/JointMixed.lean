import GW.LEANFULLA.JointRectangles
import GW.LEANFULLA.JointWeak

/-! The joint limit for ordinary CDF maximizers in the mixed experiment. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

set_option maxHeartbeats 550000 in
/-- The mixed-schedule part of Theorem 4. -/
theorem mixed_joint_limit : MixedJointLimit := by
  intro a b ν f η s₀ s₁ J hν hd d t htinj ht hJ
  let H : ℝ → ℝ := cdf ν.toMeasure
  let P := sampleLaw η.toMeasure ν.toMeasure
  let Q : ProbabilityMeasure (Fin d → ℝ) := ⟨ChernoffProduct d, inferInstance⟩
  let dilation (u : Fin d → ℝ) (j : Fin d) := mixedFactor J (H (t j)) * u j
  let v (n : ℕ) (F : ℝ → ℝ) (j : Fin d) := scale n * (F (t j) - H (t j))
  have hrect (z : Fin d → ℝ) := tendsto_mixed_joint_rectangles (z := z) ht htinj hν hd hJ
  refine ⟨?_, hrect⟩
  intro fit hmeas hfit
  let stat (n : ℕ) (w : Sample a b n) := v n (fit n w)
  have hm (n : ℕ) : Measurable (stat n) :=
    measurable_pi_lambda _ fun j => measurable_const.mul ((hmeas n j).sub measurable_const)
  have hdil : Measurable dilation :=
    measurable_pi_lambda _ fun j => measurable_const.mul (measurable_pi_apply j)
  let law (n : ℕ) : ProbabilityMeasure (Fin d → ℝ) := ProbabilityMeasure.map
    (⟨P n, inferInstance⟩ : ProbabilityMeasure (Sample a b n)) (hm n).aemeasurable
  let lim : ProbabilityMeasure (Fin d → ℝ) := ProbabilityMeasure.map Q hdil.aemeasurable
  have hweak : Tendsto law atTop (𝓝 lim) := by
    apply tendsto_of_lower_rectangles
    intro z
    let L : Set (Fin d → ℝ) := {u | ∀ j, u j ≤ z j}
    have hL : MeasurableSet L := by
      rw [show L = ⋂ j, {u | u j ≤ z j} by ext u; simp only [L, mem_setOf_eq, mem_iInter]]
      exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j) measurable_const
    have hmap (n : ℕ) : (law n : Measure (Fin d → ℝ)) L = P n (stat n ⁻¹' L) := by
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hm n) hL]
      rfl
    have hlim : (lim : Measure (Fin d → ℝ)) L = ChernoffProduct d {u | ∀ j, dilation u j ≤ z j} := by
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hdil hL]
      rfl
    have hlo (n : ℕ) : P n {w | ∀ F ∈ maximizingFits likelihood w, ∀ j, v n F j ≤ z j} ≤
        (law n : Measure (Fin d → ℝ)) L := by
      rw [hmap n]
      apply measure_mono_ae
      filter_upwards [hfit n] with w hw hA
      exact hA _ hw
    have hhi (n : ℕ) : (law n : Measure (Fin d → ℝ)) L ≤
        P n {w | ∃ F ∈ maximizingFits likelihood w, ∀ j, v n F j ≤ z j} := by
      rw [hmap n]
      apply measure_mono_ae
      filter_upwards [hfit n] with w hw hs
      exact ⟨_,hw,hs⟩
    have ht : Tendsto (fun n => (law n : Measure (Fin d → ℝ)) L)
        atTop (𝓝 ((lim : Measure (Fin d → ℝ)) L)) := by
      rw [hlim]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hrect z).1 (hrect z).2 hlo hhi
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  intro g
  have hg := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak g
  simp only [law, lim, ProbabilityMeasure.toMeasure_map,
    integral_map (hm _).aemeasurable g.continuous.measurable.aestronglyMeasurable,
    integral_map hdil.aemeasurable g.continuous.measurable.aestronglyMeasurable] at hg
  exact hg

#print axioms mixed_joint_limit

end GW.LEANFULLA
