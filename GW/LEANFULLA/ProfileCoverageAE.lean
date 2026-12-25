import GW.LEANFULLA.ProfileCoverage
import GW.LEANFULLA.ProfileInterval
import GW.LEANFULLA.ProfileScaleLaw

/-! Coverage depends only on the almost-everywhere Brownian functional. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

/-- A measurable representative suffices for the coverage argument. -/
theorem tendsto_coverage_of_ae_profile_limit {a b t : ℝ} (ht : t ∈ Ioo a b)
    {η : Measure (ScheduleDraw a b)} [IsProbabilityMeasure η]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {Ω : Type*} [MeasurableSpace Ω]
    (Q : ProbabilityMeasure Ω) (D : Ω → ℝ) (hmD : AEMeasurable D Q.toMeasure)
    (hlim : Weakly (sampleLaw η ν) Q.toMeasure
      (fun _ w => likelihoodRatio w t (cdf ν t)) (fun ω => (D ω : EReal)))
    {c : ℝ} (h₀ : Q.toMeasure {ω | D ω = c} = 0) :
    Tendsto (fun n => sampleLaw η ν n {w | cdf ν t ∈ confidenceSet w t c})
      atTop (𝓝 (Q.toMeasure {ω | D ω ≤ c})) := by
  let F := hmD.mk D
  have hF : Measurable F := hmD.measurable_mk
  have hEq : D =ᵐ[Q.toMeasure] F := hmD.ae_eq_mk
  have hlim' : Weakly (sampleLaw η ν) Q.toMeasure
      (fun _ w => likelihoodRatio w t (cdf ν t)) (fun ω => (F ω : EReal)) := by
    intro g
    have he : ∫ ω, g (D ω : EReal) ∂Q.toMeasure = ∫ ω, g (F ω : EReal) ∂Q.toMeasure :=
      integral_congr_ae (hEq.mono fun ω h => by
        change g (D ω : EReal) = g (F ω : EReal)
        rw [h])
    simpa only [he] using hlim g
  have hAtom : Q.toMeasure {ω | F ω = c} = 0 := by
    rw [← h₀]
    exact measure_congr (hEq.mono fun ω h => by
      change (F ω = c) = (D ω = c)
      rw [h])
  have hCover : Q.toMeasure {ω | F ω ≤ c} = Q.toMeasure {ω | D ω ≤ c} :=
    measure_congr (hEq.mono fun ω h => by
      change (F ω ≤ c) = (D ω ≤ c)
      rw [h])
  simpa only [hCover] using tendsto_coverage_of_profile_limit ht Q F hF hlim' hAtom

/-- The remaining identification is entirely a statement about the
standard Brownian path. Once it holds, weak convergence and coverage
give the exact theorem type. -/
theorem mixed_profile_limit_of_brownian_gap_identity
    (hId : standardBrownianGapIntegral =ᵐ[(LEANI1.brownianProbability :
        Measure LEANI1.BrownianPair)] brownianProfile) :
    MixedProfileLimit := by
  intro a b t ν f η s₀ s₁ J hν ht hd hJ
  let Q := LEANI1.brownianProbability
  have hmeas : AEMeasurable brownianProfile Q.toMeasure :=
    aemeasurable_standardBrownianGapIntegral.congr hId
  have hweak := mixed_likelihood_ratio_weakly_standard_gap ht hν hd hJ
  have hw : Weakly (sampleLaw η.toMeasure ν.toMeasure) Q.toMeasure
      (fun _ w => likelihoodRatio w t (cdf ν.toMeasure t))
      (fun ω => (brownianProfile ω : EReal)) := by
    intro g
    have he : (∫ ω, g (standardBrownianGapIntegral ω : EReal) ∂Q.toMeasure) =
        ∫ ω, g (brownianProfile ω : EReal) ∂Q.toMeasure := by
      apply integral_congr_ae
      filter_upwards [hId] with ω hω
      exact congrArg (fun x : ℝ => g (x : EReal)) hω
    change Tendsto _ atTop (𝓝 (∫ ω, g (brownianProfile ω : EReal) ∂Q.toMeasure))
    rw [← he]
    exact hweak g
  refine ⟨hw,fun c hc h₀ => ⟨fun n => ae_of_all _ fun w =>
    confidenceSet_is_nonempty_Icc hν ht w hc,?_⟩⟩
  exact tendsto_coverage_of_ae_profile_limit ht Q brownianProfile hmeas hw h₀

#print axioms mixed_profile_limit_of_brownian_gap_identity
#print axioms tendsto_coverage_of_ae_profile_limit

end GW.LEANFULLA
