import GW.LEANFULLD.CombWitnessFunctions
import GW.LEANFULLD.CombWitnessSequence
import GW.LEANFULLC.CombNormalization
import GW.LEANEXIST.Existence

open Filter MeasureTheory
open scoped Topology

namespace GW.LEANFULLD

open LEANFULLC

noncomputable section

def witnessComb {p : ℝ} (hp : 0 < p) : CombDesign where
  lambda := witnessLambda
  theta := witnessTheta
  peakWidth := witnessPeakWidth
  filler := witnessFiller
  n := witnessSize hp
  a := witnessMass p ∘ witnessSize hp
  bump := witnessBump
  peak := witnessPeak witnessPeakWidth

theorem witnessComb_allowed {p : ℝ} (hp : 0 < p) : (witnessComb hp).allowed := by
  obtain ⟨hLambda, hLambda', hθ, hθ', hθ'', hd, hd', hd'', he, he', he''⟩ := comb_witness_constants
  obtain ⟨hb, hb', hb'', hb₁⟩ := witnessBump_properties
  obtain ⟨hq, hq', hq'', hq₁⟩ := witnessPeak_properties hd
  exact ⟨hLambda, hLambda', hθ, hθ', hθ'', hd, hd', hd'', he, he', he'',
    comb_witness_sequences hp, hb, hb', hb'', hb₁, hq, hq', hq'', hq₁⟩

theorem comb_allowed_threshold_one :
    ∃ D : CombDesign, D.allowed ∧ ∀ j, D.threshold j = 1 := by
  have hp : 0 < (1 / 3 : ℝ) := by norm_num
  refine ⟨witnessComb hp, witnessComb_allowed hp, fun j => ?_⟩
  change witnessMass (1 / 3) (witnessSize hp j) *
    Real.log (witnessSize hp j : ℝ) ^ (1 / 3 : ℝ) = 1
  rw [witness_threshold_eq, sub_self, Real.rpow_zero]

theorem comb_allowed_exists : ∃ D : CombDesign, D.allowed := by
  obtain ⟨D, hD, _⟩ := comb_allowed_threshold_one
  exact ⟨D, hD⟩

theorem comb_allowed_threshold_zero :
    ∃ D : CombDesign, D.allowed ∧ Tendsto D.threshold atTop (𝓝 0) := by
  have hp : 0 < (1 / 2 : ℝ) := by norm_num
  exact ⟨witnessComb hp, witnessComb_allowed hp, witness_threshold_zero hp (by norm_num)⟩

theorem comb_allowed_threshold_infinity :
    ∃ D : CombDesign, D.allowed ∧ Tendsto D.threshold atTop atTop := by
  have hp : 0 < (1 / 4 : ℝ) := by norm_num
  exact ⟨witnessComb hp, witnessComb_allowed hp, witness_threshold_infinity hp (by norm_num)⟩

theorem comb_allowed_selection {D : CombDesign} (hD : D.allowed)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃ chooseFit : FitSelection,
      (∀ n, Measurable (fun p : LEANINT10.OriginalSample n × ℝ => chooseFit n p.1 p.2)) ∧
      MaximizingSelection 0 1 ν D.visitLaw chooseFit := by
  letI : IsProbabilityMeasure (LEANG1.originalDesign 0 1 D.density) := comb_probability_design hD
  exact ⟨LEANEXIST.originalRepresentative zero_lt_one, LEANEXIST.measurable_originalRepresentative _,
    LEANEXIST.originalRepresentative_ae_mem_originalFits zero_lt_one ν D.density⟩

#print axioms witnessComb_allowed
#print axioms comb_allowed_threshold_one
#print axioms comb_allowed_selection
#print axioms comb_allowed_exists
#print axioms comb_allowed_threshold_zero
#print axioms comb_allowed_threshold_infinity

end
end GW.LEANFULLD
