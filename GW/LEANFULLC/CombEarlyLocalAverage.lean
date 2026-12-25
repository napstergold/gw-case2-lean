import Mathlib.Probability.Variance

/-! The same two-sided fluctuation bound serves the three upper
estimates and the lower estimate for the positive minimum. -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GW.LEANFULLC

theorem comb_early_mean_le_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {M : ℝ} (hM : (∫ w, X w ^ 2 ∂μ) ≤ M) :
    (∫ w, X w ∂μ) ≤ Real.sqrt M := by
  have h := variance_nonneg X μ
  rw [variance_def' hX] at h
  change 0 ≤ (∫ w, X w ^ 2 ∂μ) - (∫ w, X w ∂μ)^2 at h
  have hsq : (∫ w, X w ∂μ)^2 ≤ M := by linarith only [h,hM]
  exact (le_abs_self _).trans (by
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq)

/-- The conditional variance adds over cells. Giving a common second
moment bound avoids computing the individual conditional means. -/
theorem comb_early_local_average_deviation {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (J : Finset ι) (X : ι → Ω → ℝ)
    (hX : ∀ i ∈ J, MemLp (X i) 2 μ)
    (hind : ∀ i ∈ J, ∀ k ∈ J, i ≠ k → IndepFun (X i) (X k) μ)
    {M δ : ℝ} (hM : ∀ i ∈ J, (∫ w, X i w ^ 2 ∂μ) ≤ M) (hδ : 0 < δ) :
    μ {w | δ ≤ |(∑ i ∈ J, X i w) - ∑ i ∈ J, ∫ z, X i z ∂μ|} ≤
      ENNReal.ofReal ((J.card:ℝ)*M/δ^2) := by
  let T := ∑ i ∈ J, X i
  have hT : MemLp T 2 μ := memLp_finset_sum' _ hX
  have hvar := IndepFun.variance_sum (μ := μ) hX hind
  have hV : variance T μ ≤ (J.card:ℝ)*M := by
    change variance T μ = _ at hvar
    rw [hvar]
    calc
      _ ≤ ∑ _i ∈ J, M := sum_le_sum fun i hi =>
        (variance_le_expectation_sq (hX i hi).1).trans (hM i hi)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hmean : (∫ w, T w ∂μ) = ∑ i ∈ J, ∫ z, X i z ∂μ := by
    simp only [T, sum_apply]
    exact integral_finset_sum _ (fun i hi => (hX i hi).integrable one_le_two)
  rw [← hmean]
  simp only [← sum_apply]
  exact (meas_ge_le_variance_div_sq hT hδ).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hV (sq_nonneg _)))

#print axioms comb_early_mean_le_sqrt
#print axioms comb_early_local_average_deviation

end GW.LEANFULLC
