import GW.LEANFULLB.FixedTruthRecordedScore
import GW.LEANFULLA.Fitting
import Mathlib.Probability.Kernel.CondDistrib

/-! The regular conditional law of one truncated score given its
coordinate record, and its support bounds. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ProbabilityTheory

namespace GW.LEANFULLB

open LEANMIX (Cell Design cellMass)
open LEANFULLA (cellLaw)

noncomputable section

def fixedTruthScoreKernel (μ : Design) [IsFiniteMeasure (cellLaw μ)] (W : Set ℝ) (D : ℝ) :
    Kernel (ℝ ⊕ Unit) ℝ :=
  condDistrib (fixedTruthRecordedScore W D) (fixedTruthRecord W) (cellLaw μ)

instance fixedTruthScoreKernel_markov (μ : Design) [IsFiniteMeasure (cellLaw μ)]
    (W : Set ℝ) (D : ℝ) : IsMarkovKernel (fixedTruthScoreKernel μ W D) := by
  unfold fixedTruthScoreKernel
  infer_instance

theorem fixed_truth_score_kernel_disintegrates (μ : Design) [IsFiniteMeasure (cellLaw μ)]
    {W : Set ℝ} (hW : MeasurableSet W) (D : ℝ) :
    (cellLaw μ).map (fixedTruthRecord W) ⊗ₘ fixedTruthScoreKernel μ W D =
      (cellLaw μ).map (fun c => (fixedTruthRecord W c, fixedTruthRecordedScore W D c)) :=
  compProd_map_condDistrib (measurable_fixedTruthRecordedScore hW D).aemeasurable

theorem fixed_truth_score_zero_of_cemetery {W : Set ℝ} {D : ℝ} {c : Cell}
    (hc : fixedTruthRecord W c = .inr ()) : fixedTruthRecordedScore W D c = 0 := by
  classical
  rcases c with t | ⟨t,u⟩ | u
  · by_cases ht : t ∈ W <;>
      simp [fixedTruthRecord, fixedTruthRecordedScore, blockRowScore, blockDirection, cellSlope, ht] at *
  · by_cases ht : t ∈ W <;> by_cases hu : u ∈ W <;>
      simp [fixedTruthRecord, fixedTruthRecordedScore, blockRowScore, blockDirection, cellSlope, ht, hu] at *
  · by_cases hu : u ∈ W <;>
      simp [fixedTruthRecord, fixedTruthRecordedScore, blockRowScore, blockDirection, cellSlope, hu] at *

theorem fixed_truth_recorded_score_abs_le {W : Set ℝ} {D η : ℝ} (hD : 0 < D)
    (hη : 0 < η) (hW : W ⊆ Icc η (1-η)) (c : Cell) :
    |fixedTruthRecordedScore W D c| ≤ max η⁻¹ D⁻¹ := by
  classical
  have hmax : 0 ≤ max η⁻¹ D⁻¹ := (inv_nonneg.mpr hη.le).trans (le_max_left _ _)
  rcases c with x | ⟨t,u⟩ | x
  · by_cases hx : x ∈ W
    · simpa [fixedTruthRecordedScore, blockRowScore, blockDirection, cellSlope, cellMass, hx,
        one_div, abs_of_pos (inv_pos.mpr (hη.trans_le (hW hx).1))] using
        (inv_anti₀ hη (hW hx).1).trans (le_max_left η⁻¹ D⁻¹)
    · simpa [fixedTruthRecordedScore, blockRowScore, blockDirection, cellSlope, hx] using hmax
  · by_cases hg : D < u-t
    · have hinv := inv_anti₀ hD hg.le
      have hp : 0 < u-t := hD.trans hg
      by_cases ht : t ∈ W <;> by_cases hu : u ∈ W <;>
        simp [fixedTruthRecordedScore, blockRowScore, blockDirection, cellSlope, cellMass,
          hg, ht, hu, abs_div, abs_of_pos hp, abs_of_pos (inv_pos.mpr hp), one_div, hmax, hinv]
    · simpa [fixedTruthRecordedScore, hg] using hmax
  · by_cases hx : x ∈ W
    · have hp : η ≤ 1-x := by linarith only [(hW hx).2]
      have hpos := hη.trans_le hp
      simpa [fixedTruthRecordedScore, blockRowScore, blockDirection, cellSlope, cellMass,
        hx, abs_div, abs_of_pos hpos, one_div] using (inv_anti₀ hη hp).trans (le_max_left _ D⁻¹)
    · simpa [fixedTruthRecordedScore, blockRowScore, blockDirection, cellSlope, hx] using hmax

/-- The bound and the zero cemetery score hold almost surely under the
conditional law for almost every coordinate record. -/
theorem fixed_truth_score_kernel_support (μ : Design) [IsFiniteMeasure (cellLaw μ)]
    {W : Set ℝ} {D η : ℝ} (hD : 0 < D) (hη : 0 < η)
    (hmW : MeasurableSet W) (hW : W ⊆ Icc η (1-η)) :
    ∀ᵐ x ∂(cellLaw μ).map (fixedTruthRecord W), ∀ᵐ z ∂fixedTruthScoreKernel μ W D x,
      |z| ≤ max η⁻¹ D⁻¹ ∧ (x = .inr () → z = 0) := by
  refine Measure.ae_ae_of_ae_compProd (κ := fixedTruthScoreKernel μ W D)
    (p := fun p => |p.2| ≤ max η⁻¹ D⁻¹ ∧ (p.1 = .inr () → p.2 = 0)) ?_
  rw [fixed_truth_score_kernel_disintegrates μ hmW D]
  have hm := (measurable_fixedTruthRecord hmW).prodMk (measurable_fixedTruthRecordedScore hmW D)
  have hmp : MeasurableSet {p : (ℝ ⊕ Unit) × ℝ |
      |p.2| ≤ max η⁻¹ D⁻¹ ∧ (p.1 = .inr () → p.2 = 0)} := by
    have hc : MeasurableSet ({Sum.inr ()} : Set (ℝ ⊕ Unit)) := by
      have he : ({Sum.inr ()} : Set (ℝ ⊕ Unit)) = range Sum.inr := by
        ext x
        cases x with
        | inl t => simp
        | inr u => cases u; simp
      rw [he]
      exact measurableSet_range_inr
    simp only [imp_iff_not_or, setOf_and, setOf_or]
    exact (measurableSet_le measurable_snd.abs measurable_const).inter
      ((measurable_fst hc).compl.union (measurable_snd (measurableSet_singleton 0)))
  exact (ae_map_iff hm.aemeasurable hmp).mpr (Eventually.of_forall fun c =>
    ⟨fixed_truth_recorded_score_abs_le hD hη hW c, fixed_truth_score_zero_of_cemetery⟩)

#print axioms fixed_truth_score_kernel_disintegrates
#print axioms fixed_truth_score_zero_of_cemetery
#print axioms fixed_truth_recorded_score_abs_le
#print axioms fixed_truth_score_kernel_support

end
end GW.LEANFULLB
