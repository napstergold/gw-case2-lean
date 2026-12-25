import GW.LEANFULLA.VisitDensity
import GW.LEANFULLA.Rectangles
import GW.LEANFULLB.Statement

/-! The observed endpoints avoid deterministic cuts with probability one. -/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open private law_le_cellBase from GW.LEANFULLA.Rectangles

/-- No occupied endpoint lies in a measurable volume-null set. The
endpoint sum omits the artificial partner in a tail representation. -/
theorem ae_mixed_endpointSum_zero {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {A : Set ℝ} (hA : MeasurableSet A)
    (hA₀ : volume A = 0) :
    ∀ᵐ c ∂cellLaw μ, endpointSum (A.indicator (1 : ℝ → ℝ≥0∞)) c = 0 := by
  obtain ⟨_,hs₀,hs₁,hs₀',hs₁',hJ,hJ',hfirst,hlast,hpair,_⟩ := hμ
  have hrow := (mixed_visit_density μ hfirst hlast hpair hs₀.continuousOn hs₁.continuousOn
    hJ.continuousOn hs₀' hs₁' hJ').2.2
  let f := A.indicator (1 : ℝ → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hA
  have hν : rowMeasure μ A = 0 := by
    rw [hrow, tailDensity, withDensity_apply _ hA, Measure.restrict_restrict hA]
    apply setLIntegral_measure_zero
    exact measure_mono_null inter_subset_left hA₀
  apply ae_mono (law_le_cellBase μ)
  apply (lintegral_eq_zero_iff (measurable_endpointSum hf)).mp
  rw [lintegral_endpointSum μ hf, show f = A.indicator 1 from rfl, lintegral_indicator_one hA, hν]

/-- The avoidance event holds for every cell of a sample and for
any finite collection of deterministic cut points. -/
theorem ae_mixed_sample_avoid_cuts {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    (n : ℕ) (cuts : Finset ℝ) :
    ∀ᵐ row ∂cellSampleLaw μ n, ∀ i : Fin n,
      match row i with
      | .inl t => t ∉ cuts
      | .inr (.inl p) => p.1 ∉ cuts ∧ p.2 ∉ cuts
      | .inr (.inr t) => t ∉ cuts := by
  let A : Set ℝ := ↑cuts
  have hA : MeasurableSet A := cuts.finite_toSet.measurableSet
  have hA₀ : volume A = 0 := cuts.finite_toSet.countable.measure_zero _
  let f := A.indicator (1 : ℝ → ℝ≥0∞)
  have hf : Measurable (endpointSum f) := measurable_endpointSum (measurable_const.indicator hA)
  have hzero (i : Fin n) :
      ∀ᵐ row : CellSample n ∂cellSampleLaw μ n, endpointSum f (row i) = 0 := by
    have hmeas : Measurable (fun row : CellSample n => row i) := measurable_pi_apply i
    have hm : MeasurableSet {c : Cell | endpointSum f c = 0} :=
      hf (measurableSet_singleton (0 : ℝ≥0∞))
    rw [← ae_map_iff hmeas.aemeasurable hm, (cell_sample_iid μ n).2 i]
    exact ae_mixed_endpointSum_zero hμ hA hA₀
  filter_upwards [eventually_all.mpr hzero] with row hrow i
  specialize hrow i
  classical
  rcases hc : row i with t | p | t
  · simpa [hc, endpointSum, f, A, indicator_apply] using hrow
  · rw [hc] at hrow
    change f p.1 + f p.2 = 0 at hrow
    have h₁ : f p.1 ≤ f p.1 + f p.2 := le_self_add
    have h₂ : f p.2 ≤ f p.1 + f p.2 := le_add_self
    have h₀₁ := le_antisymm (h₁.trans_eq hrow) bot_le
    have h₀₂ := le_antisymm (h₂.trans_eq hrow) bot_le
    constructor
    · intro ht
      simp [f, A, ht] at h₀₁
    · intro ht
      simp [f, A, ht] at h₀₂
  · simpa [hc, endpointSum, f, A, indicator_apply] using hrow

#print axioms ae_mixed_endpointSum_zero
#print axioms ae_mixed_sample_avoid_cuts

end GW.LEANFULLA
