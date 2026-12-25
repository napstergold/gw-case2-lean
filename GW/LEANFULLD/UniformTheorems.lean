import GW.LEANFULLD.ZeroDiagonal
import GW.LEANFULLA.MixedLimit
import GW.LEANFULLA.ProfileSlopeIdentity
import GW.LEANFULLB.SupnormTheorem
import GW.LEANFULLC.RoughVisits

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace GW.LEANFULLD

noncomputable section

theorem uniform_theorem1 {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (choose : LEANFULLC.FitSelection) (hm : ∀ n, Measurable (fun s => choose n s t))
    (hf : LEANFULLC.MaximizingSelection 0 1 uniformEvent uniformVisits choose) :
    LEANFULLC.HasChernoffLimit uniformEvent uniformVisits t (cdf uniformEvent t)
      (LEANFULLC.cherScale 1 2) choose hm :=
  LEANWHIT.compact_design_limit ht contDiffOn_const (fun _ _ => one_pos)
    uniformEvent uniformEvent_density uniformVisitDensity contDiffOn_const
    (fun _ _ _ _ => by norm_num) (by norm_num) choose hm hf

theorem uniform_theorem2 {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (choose : (n : ℕ) → LEANFULLA.Sample 0 1 n → ℝ → ℝ)
    (hm : ∀ n, Measurable (fun s => choose n s t))
    (hf : ∀ n, ∀ᵐ w ∂LEANFULLA.sampleLaw uniformScheduleDraw.toMeasure uniformEvent n,
      choose n w ∈ LEANFULLA.maximizingFits LEANFULLA.likelihood w) :
    LEANFULLA.Weakly (LEANFULLA.sampleLaw uniformScheduleDraw.toMeasure uniformEvent)
      LEANINT3.chernoffLaw.toMeasure
      (fun n w => LEANFULLA.scale n * (choose n w t - cdf uniformEvent t))
      (fun z => LEANFULLA.mixedFactor uniformVisitDensity (cdf uniformEvent t) * z) :=
  LEANFULLA.mixed_inspection_limit uniformEventProbability _ uniformScheduleDraw _ _ _
    uniformEvent_smooth ht uniform_mixed_design_A (by norm_num) choose hm hf

theorem uniform_theorem3_compact {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    LEANFULLB.FixedTruthConclusion
      (fun n => ⟨LEANFULLB.originalSamples uniformEventProbability uniformVisitsProbability n, inferInstance⟩)
      (fun _ => LEANFULLB.originalMaximizers) t (cdf uniformEvent t) 2
      ((6 * (1 : ℝ) ^ 2 / 2) ^ (1 / 3 : ℝ)) :=
  LEANFULLB.fixed_truth_iff.1 uniformEventProbability uniformVisitsProbability _ _
    uniformEvent_density_B uniformVisits_density_B ht uniformVisits_floor

theorem uniform_theorem3_mixed {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    letI : Fact ((∑' j, uniformDesignB j univ) = 1) := ⟨uniform_mixed_design_B.1⟩
    LEANFULLB.FixedTruthConclusion
      (fun n => ⟨LEANFULLB.mixedSamples uniformDesignB n, inferInstance⟩)
      (fun _ => LEANFULLB.mixedOriginalMaximizers 0 1 uniformEventProbability) t
      (cdf uniformEvent t) 2 ((6 / 2 : ℝ) ^ (1 / 3 : ℝ)) := by
  apply LEANFULLB.fixed_truth_iff.2 uniformEventProbability _ uniformDesignB uniformFirst uniformLast
    uniformVisitDensity uniform_mixed_design_B uniformEvent_density_B ht uniform_mixed_floor
  · exact (show ContDiff ℝ 2 uniformFirst by fun_prop).contDiffAt
  · exact (show ContDiff ℝ 2 uniformLast by fun_prop).contDiffAt
  · change 0 < 2 * (1 - cdf uniformEvent t) + 2 * cdf uniformEvent t
    linarith

theorem zero_theorem3_compact {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    LEANFULLB.FixedTruthConclusion
      (fun n => ⟨LEANFULLB.originalSamples uniformEventProbability zeroDiagonalProbability n, inferInstance⟩)
      (fun _ => LEANFULLB.originalMaximizers) t (cdf uniformEvent t) 0 0 := by
  simpa using LEANFULLB.fixed_truth_iff.1 uniformEventProbability zeroDiagonalProbability _ _
    uniformEvent_density_B zeroDiagonal_pairDensity ht zeroDiagonal_visit_floor

theorem zero_theorem3_mixed {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    letI : Fact ((∑' j, zeroDesignB j univ) = 1) := ⟨zero_mixed_design_B.1⟩
    LEANFULLB.FixedTruthConclusion
      (fun n => ⟨LEANFULLB.mixedSamples zeroDesignB n, inferInstance⟩)
      (fun _ => LEANFULLB.mixedOriginalMaximizers 0 1 uniformEventProbability) t
      (cdf uniformEvent t) 0 0 := by
  have hsum : 0 < zeroFirst (cdf uniformEvent t) + zeroLast (cdf uniformEvent t) := by
    rw [uniformEvent_cdf (Ioo_subset_Icc_self ht)]
    change 0 < 3 * (1 - t) ^ 2 + 3 * t ^ 2
    nlinarith [sq_nonneg (t - 1 / 2)]
  have h₀ : ContDiff ℝ 2 zeroFirst := by fun_prop
  have h₁ : ContDiff ℝ 2 zeroLast := by fun_prop
  simpa using LEANFULLB.fixed_truth_iff.2 uniformEventProbability _ zeroDesignB zeroFirst zeroLast
    zeroDiagonalDensity zero_mixed_design_B uniformEvent_density_B ht zero_mixed_visit_floor
    h₀.contDiffAt h₁.contDiffAt hsum

theorem uniform_theorem4_compact {d : ℕ} (t : Fin d → ℝ) (hinj : Function.Injective t)
    (ht : ∀ j, t j ∈ Ioo (0 : ℝ) 1) :
    LEANFULLA.JointConclusion (LEANFULLA.compactSampleLaw uniformEvent uniformVisits)
      (fun _ => LEANFULLA.maximizingFits LEANFULLA.compactLikelihood) (cdf uniformEvent) t
      (fun _ => (6 * (1 : ℝ) ^ 2 / 2) ^ (1 / 3 : ℝ)) :=
  LEANFULLA.joint_chernoff_limit.1 uniformEventProbability _ uniformVisitDensity uniformEvent_smooth
    inferInstance contDiffOn_const (fun _ _ => by norm_num) t hinj ht (fun _ => by norm_num)

theorem uniform_theorem4_mixed {d : ℕ} (t : Fin d → ℝ) (hinj : Function.Injective t)
    (ht : ∀ j, t j ∈ Ioo (0 : ℝ) 1) :
    LEANFULLA.JointConclusion (LEANFULLA.sampleLaw uniformScheduleDraw.toMeasure uniformEvent)
      (fun _ => LEANFULLA.maximizingFits LEANFULLA.likelihood) (cdf uniformEvent) t
      (fun j => LEANFULLA.mixedFactor uniformVisitDensity (cdf uniformEvent (t j))) :=
  LEANFULLA.joint_chernoff_limit.2 uniformEventProbability _ uniformScheduleDraw _ _ _
    uniformEvent_smooth uniform_mixed_design_A t hinj ht (fun _ => by norm_num)

theorem uniform_theorem5_compact {l u : ℝ} (h₀ : 0 < l) (hl : l < u) (h₁ : u < 1) :
    LEANFULLB.SupnormConclusion
      (LEANFULLB.originalSamples uniformEventProbability uniformVisitsProbability)
      (fun _ => LEANFULLB.originalMaximizers) (cdf uniformEvent) (Icc l u) :=
  LEANFULLB.supnorm.1 uniformEventProbability uniformVisitsProbability _ _ uniformEvent_density_B
    uniformVisits_density_B h₀ hl h₁ (fun _ _ => by norm_num)

theorem uniform_theorem5_mixed {l u : ℝ} (h₀ : 0 < l) (hl : l < u) (h₁ : u < 1) :
    LEANFULLB.SupnormConclusion (LEANFULLB.mixedSamples uniformDesignB)
      (fun _ => LEANFULLB.mixedOriginalMaximizers 0 1 uniformEventProbability)
      (cdf uniformEvent) (Icc l u) :=
  LEANFULLB.supnorm.2 uniformEventProbability _ uniformDesignB _ _ _ uniformEvent_density_B
    uniform_mixed_design_B h₀ hl h₁ (fun _ _ => by norm_num)

theorem uniform_theorem6 {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let P := LEANFULLA.sampleLaw uniformScheduleDraw.toMeasure uniformEvent
    let Q := LEANG5.dyadicNoiseMeasure.prod LEANG5.dyadicNoiseMeasure
    LEANFULLA.Weakly P Q (fun _ w => LEANFULLA.likelihoodRatio w t (cdf uniformEvent t))
      (fun ω => (LEANFULLA.brownianProfile ω : EReal)) ∧
    ∀ c : ℝ, 0 ≤ c → Q {ω | LEANFULLA.brownianProfile ω = c} = 0 →
      (∀ n, ∀ᵐ w ∂P n, ∃ l u : ℝ, l ≤ u ∧ LEANFULLA.confidenceSet w t c = Icc l u) ∧
      Tendsto (fun n => P n {w | cdf uniformEvent t ∈ LEANFULLA.confidenceSet w t c}) atTop
        (𝓝 (Q {ω | LEANFULLA.brownianProfile ω ≤ c})) :=
  LEANFULLA.mixed_profile_limit uniformEventProbability _ uniformScheduleDraw _ _ _
    uniformEvent_smooth ht uniform_mixed_design_A (by norm_num)

theorem uniform_theorem9 {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (choose : LEANFULLC.FitSelection) (hm : ∀ n, Measurable (fun s => choose n s t))
    (hf : LEANFULLC.MaximizingSelection 0 1 uniformEvent uniformVisits choose) :
    LEANFULLC.HasChernoffLimit uniformEvent uniformVisits t (cdf uniformEvent t)
      (LEANFULLC.cherScale 1 2) choose hm := by
  apply LEANFULLC.rough_visits ht (fun _ => 1) uniformVisitDensity uniformEvent uniformEvent_density
  · exact ⟨1, one_pos, fun _ _ => le_rfl⟩
  · exact measurable_const.aemeasurable
  · exact fun _ _ => by norm_num
  · norm_num
  · exact Or.inl ⟨⟨0, LipschitzWith.const _ |>.lipschitzOnWith⟩,
      ⟨0, LipschitzWith.const _ |>.lipschitzOnWith⟩⟩
  · exact hf

#print axioms uniform_theorem1
#print axioms uniform_theorem2
#print axioms uniform_theorem3_compact
#print axioms uniform_theorem3_mixed
#print axioms zero_theorem3_compact
#print axioms zero_theorem3_mixed
#print axioms uniform_theorem4_compact
#print axioms uniform_theorem4_mixed
#print axioms uniform_theorem5_compact
#print axioms uniform_theorem5_mixed
#print axioms uniform_theorem6
#print axioms uniform_theorem9

end
end GW.LEANFULLD
