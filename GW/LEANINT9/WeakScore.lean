import GW.LEANINT9.Sampling
import GW.LEANANCH.ScoreRate

/-! The compact row ball supplies the quadratic error in the anchor's
marked weak-score estimate. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANINT9

open LEANG1 LEANMIX LEANK1B LEANFBALL LEANJ4A

/-- The marked weak-score bound on the exact rectangle event of the
joint assembly. Its quadratic term is the same energy as the fitting
ball, with a factor 3/2 from the mark and visit normalizations. -/
theorem compact_marked_weak_score_of_fitting (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 2 ≤ n) {row : Sample n} (hrect : RectangleCounts μ row)
    {F φ : ℝ → ℝ} (hF : F ∈ fits row) {E T : ℝ}
    (hE : weightedError (twoVisitDesign μ) F ≤ E) (hφ : ContDiff ℝ 3 φ)
    (h₀ : φ 0 = 0) (h₁ : φ 1 = 0) (hT : 0 ≤ T)
    (hder : ∀ j ≤ 3, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv j φ x| ≤ T) :
    |∫ o, (LEANH1.density F o - LEANH1.density id o) *
      weakScore (dividedDifference (deriv φ)) id (reduce o) ∂observationBase μ| ≤
      2571*T*(E^2 + (n:ℝ)^(-1/2:ℝ)*(Real.log n)^(1/2:ℝ)) := by
  let design := twoVisitDesign μ
  letI : IsProbabilityMeasure (design 1) := by
    simpa [design] using (inferInstance : IsProbabilityMeasure μ)
  let vEnergy := ∫ o : Observation, visitEnergy F o.1 ∂observationBase μ
  have hv : 0 ≤ vEnergy := integral_nonneg (fun _ => by unfold visitEnergy; positivity)
  have he := visitEnergy_eq_row_error design (fun _ hj => twoVisitDesign_at_other μ hj) hF.1
  have he' : (2:ℝ≥0∞)*ENNReal.ofReal vEnergy = 3*weightedErrorSq design F := by
    simpa only [design, twoVisitDesign_at_one, vEnergy, weightedErrorSq] using he
  have hreal : 2*vEnergy = 3*(weightedErrorSq design F).toReal := by
    have h := congrArg ENNReal.toReal he'
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hv, ENNReal.toReal_ofNat] using h
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (weightedErrorSq design F).toReal) hE 2
  unfold weightedError at hsq
  rw [Real.sq_sqrt ENNReal.toReal_nonneg] at hsq
  have henergy : vEnergy ≤ (3/2:ℝ)*E^2 := by linarith only [hreal,hsq]
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h := LEANANCH.compact_marked_anchor_score μ hn hF hφ h₀ h₁ hT
    (by norm_num : (0:ℝ) ≤ 3/2) hder
    (by
      dsimp only
      intro R
      rw [mul_div_cancel₀ _ hn₀.ne']
      letI := observationLaw_probability μ validCDF_id
      letI := isProbabilityMeasure_map (μ := observationLaw μ id)
        LEANC3.measurable_taggedObservation.aemeasurable
      have hp : ((observationLaw μ id).map LEANC3.taggedObservation).real R.event ≤ 1 :=
        measureReal_le_one
      have hlog : 0 ≤ 20*Real.log ((n:ℝ)+1) :=
        mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
      have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hp hn₀.le).trans_eq (mul_one _)) hlog)
      exact (hrect R).trans (add_le_add_right (mul_le_mul_of_nonneg_left hs (by norm_num)) _)) henergy
  convert h using 1
  ring

#print axioms compact_marked_weak_score_of_fitting

end GW.LEANINT9
