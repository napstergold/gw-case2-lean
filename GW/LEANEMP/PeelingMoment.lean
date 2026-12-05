import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The Laplace transform estimate used by the first, unbounded bracket edge. -/

namespace GW.LEANEMP

/-- The exponential remainder in the Bernstein norm. -/
noncomputable def expRemainder (x : ℝ) : ℝ := Real.exp x - 1 - x

private theorem hasSum_expRemainder (x : ℝ) :
    HasSum (fun j : ℕ => x ^ (j + 2) / ((j + 2).factorial : ℝ)) (expRemainder x) := by
  have h : HasSum (fun j : ℕ => x ^ j / (j.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ x
  convert (hasSum_nat_add_iff' 2).2 h using 1
  simp [expRemainder, Finset.sum_range_succ]
  ring

/-- Quadratic scaling of the exponential remainder for either sign of the argument. -/
theorem expRemainder_scale_le {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    expRemainder (t * x) ≤ t^2 * expRemainder |x| := by
  have hleft := hasSum_expRemainder (t * x)
  have hright := (hasSum_expRemainder |x|).mul_left (t^2)
  rw [← hleft.tsum_eq, ← hright.tsum_eq]
  refine hleft.summable.tsum_le_tsum (fun j => ?_) hright.summable
  have hpow : (t * x)^(j + 2) ≤ t^2 * |x|^(j + 2) := calc
    _ ≤ |(t * x)^(j + 2)| := le_abs_self _
    _ = t^j * (t^2 * |x|^(j + 2)) := by
      rw [abs_pow, abs_mul, abs_of_nonneg ht0, mul_pow, pow_add t j 2, mul_assoc]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht0 ht1)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hpow (by positivity)

/-- The squared width is dominated by the squared Bernstein norm integrand. -/
theorem sq_le_two_expRemainder {x : ℝ} (hx : 0 ≤ x) :
    x^2 ≤ 2 * expRemainder x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  norm_num [Finset.sum_range_succ, expRemainder] at *
  linarith

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Control the centered log-bracket edge using its uncentered Bernstein moment.
This avoids requiring that the edge or its centered version be bounded. -/
theorem centered_mgf_le_of_bernstein_moment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) (hI : Integrable X μ)
    (hMoment : Integrable (fun ω => expRemainder |X ω|) μ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let m := ∫ ω, X ω ∂μ
    Integrable (fun ω => Real.exp (t * (X ω - m))) μ ∧
      mgf (fun ω => X ω - m) μ t ≤
        Real.exp (t ^ 2 * (∫ ω, expRemainder |X ω| ∂μ)) := by
  let m := ∫ ω, X ω ∂μ
  let v := ∫ ω, expRemainder |X ω| ∂μ
  have hpt (ω : Ω) : Real.exp (t * X ω) ≤
      (1 + t * X ω) + t ^ 2 * expRemainder |X ω| := by
    have h := expRemainder_scale_le (x := X ω) ht ht'
    unfold expRemainder at h ⊢
    linarith only [h]
  have hlinear : Integrable (fun ω => 1 + t * X ω) μ :=
    (integrable_const (1 : ℝ)).add (hI.const_mul t)
  have hquad := hMoment.const_mul (t ^ 2)
  have hi : Integrable (fun ω => Real.exp (t * X ω)) μ :=
    (hlinear.add hquad).mono' (hX.const_mul t).exp.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hpt ω)
  have hM : mgf X μ t ≤ Real.exp (t * m + t ^ 2 * v) := by
    calc
      _ ≤ ∫ ω, (1 + t * X ω) + t ^ 2 * expRemainder |X ω| ∂μ :=
        integral_mono hi (hlinear.add hquad) hpt
      _ = 1 + (t * m + t ^ 2 * v) := by
        rw [integral_add (f := fun ω => 1 + t * X ω) hlinear hquad,
          integral_add (f := fun _ => (1 : ℝ)) (integrable_const _) (hI.const_mul t)]
        simp [integral_const_mul, m, v, add_assoc]
      _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (t * m + t ^ 2 * v)
  have hexp (ω : Ω) : Real.exp (t * (X ω - m)) =
      Real.exp (-t * m) * Real.exp (t * X ω) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨(hi.const_mul _).congr (ae_of_all _ fun ω => (hexp ω).symm), ?_⟩
  calc
    _ = Real.exp (-t * m) * mgf X μ t := by
      change (∫ ω, Real.exp (t * (X ω - m)) ∂μ) =
        Real.exp (-t * m) * (∫ ω, Real.exp (t * X ω) ∂μ)
      exact (integral_congr_ae (ae_of_all _ hexp)).trans (integral_const_mul _ _)
    _ ≤ Real.exp (-t * m) * Real.exp (t * m + t ^ 2 * v) :=
      mul_le_mul_of_nonneg_left hM (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Chernoff bound for the initial bracket edge across independent observations,
using only the uncentered exponential remainder of each edge. -/
theorem bernstein_moment_chernoff {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (s : Finset ι) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hI : ∀ i ∈ s, Integrable (X i) μ)
    (hMoment : ∀ i ∈ s, Integrable (fun ω => expRemainder |X i ω|) μ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (y : ℝ) :
    μ.real {ω | y ≤ ∑ i ∈ s, (X i ω - ∫ z, X i z ∂μ)} ≤
      Real.exp (-t * y + t ^ 2 * ∑ i ∈ s, ∫ z, expRemainder |X i z| ∂μ) := by
  let Y (i : ι) (ω : Ω) := X i ω - ∫ z, X i z ∂μ
  have hY (i : ι) : Measurable (Y i) := (hX i).sub_const _
  have hIndY : iIndepFun Y μ :=
    hind.comp (fun i x => x - ∫ z, X i z ∂μ) (fun _ => measurable_id.sub_const _)
  have hmgf (i : ι) (hi : i ∈ s) :=
    centered_mgf_le_of_bernstein_moment (hX i) (hI i hi) (hMoment i hi) ht ht'
  have hi := hIndY.integrable_exp_mul_sum (s := s) hY
    (fun i hi => (hmgf i hi).1)
  calc
    _ ≤ Real.exp (-t * y) * mgf (∑ i ∈ s, Y i) μ t := by
      simpa only [Finset.sum_apply] using measure_ge_le_exp_mul_mgf y ht hi
    _ ≤ Real.exp (-t * y) * Real.exp (t ^ 2 * ∑ i ∈ s, ∫ z, expRemainder |X i z| ∂μ) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      rw [hIndY.mgf_sum hY, Finset.mul_sum, Real.exp_sum]
      exact Finset.prod_le_prod (fun _ _ => mgf_nonneg) (fun i hi => (hmgf i hi).2)
    _ = _ := by rw [← Real.exp_add]

end GW.LEANEMP
