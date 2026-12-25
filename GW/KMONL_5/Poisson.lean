import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Probability.Distributions.Poisson
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Variance
import Mathlib.Tactic

namespace GW.KMONL_5

/-- The two integrands for the mean and variance of the Poisson log likelihood
ratio, with the original intensity factored out. -/
theorem poisson_log_integrands {u : ℝ} (hu : |u| ≤ 1 / 2) :
    0 ≤ (1 + u) * Real.log (1 + u) - u ∧
    (1 + u) * Real.log (1 + u) - u ≤ u ^ 2 ∧
    (1 + u) * Real.log (1 + u) ^ 2 ≤ 6 * u ^ 2 := by
  have hx : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have hlow := Real.one_sub_inv_le_log_of_pos hx
  have hhigh := Real.log_le_sub_one_of_pos hx
  have hlow' : u / (1 + u) ≤ Real.log (1 + u) := by
    convert hlow using 1
    field_simp
  have hl : u ≤ (1 + u) * Real.log (1 + u) := by
    rw [mul_comm]
    exact (div_le_iff₀ hx).mp hlow'
  have hh := mul_le_mul_of_nonneg_left hhigh hx.le
  have habs : |Real.log (1 + u)| ≤ 2 * |u| := by
    apply abs_le.mpr
    constructor
    · apply le_trans _ hlow'
      apply (le_div_iff₀ hx).2
      have hm := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (1 + u) by
        linarith [(abs_le.mp hu).1]) (abs_nonneg u)
      nlinarith [neg_abs_le u]
    · linarith [le_abs_self u, abs_nonneg u]
  refine ⟨by linarith, by nlinarith, ?_⟩
  have hs := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [mul_pow, sq_abs, sq_abs] at hs
  calc
    _ ≤ (3 / 2) * Real.log (1 + u) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hu).2]) (sq_nonneg _)
    _ ≤ _ := by nlinarith

/-- The prefix threshold under the tilted law. Centering an already bounded
left-end prefix at any interior point costs at most a factor of two. -/
theorem recentered_prefix_bound {α : Type*} {counts : α → ℝ} {budget : ℝ}
    (h : ∀ x, |counts x| ≤ budget) (center t : α) :
    |counts t - counts center| ≤ 2 * budget := by
  linarith [(abs_sub _ _).trans (add_le_add (h t) (h center))]

/-- The Poisson maximal bound has the manuscript's denominator after
normalizing a count threshold by (n r^{k+1}). -/
theorem poisson_prefix_budget {k : ℕ} {n r ε C M failure : ℝ}
    (hn : 0 < n) (hr : 0 < r) (he : 0 < ε)
    (hmax : failure ≤ (C * n * M * r) / (n * r ^ (k + 1) * ε) ^ 2) :
    failure ≤ C * M / (n * r ^ (2 * k + 1) * ε ^ 2) := by
  refine hmax.trans_eq ?_
  rw [mul_pow, mul_pow, ← pow_mul, show (k + 1) * 2 = (2 * k + 1) + 1 by omega,
    pow_succ]
  field_simp
  ring

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Doob's bound on a finite grid for compensated counts whose square is a
submartingale. The terminal second moment is the alternate intensity mass. -/
theorem poisson_prefix_grid_maximal {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {𝒢 : Filtration ℕ m}
    {counts : ℕ → Ω → ℝ} {intensity : ℝ} {ε : ℝ≥0} (j : ℕ)
    (hsub : Submartingale (fun i ω => counts i ω ^ 2) 𝒢 P)
    (hsecond : (∫ ω, counts j ω ^ 2 ∂P) ≤ intensity) :
    (ε : ℝ≥0∞) ^ 2 *
      P {ω | ∃ i ≤ j, (ε : ℝ) ≤ |counts i ω|} ≤ ENNReal.ofReal intensity := by
  have h := maximal_ineq hsub (fun _ _ => sq_nonneg _) (ε := ε ^ 2) j
  have hsubsets : {ω | ∃ i ≤ j, (ε : ℝ) ≤ |counts i ω|} ⊆
      {ω | (↑(ε ^ 2) : ℝ) ≤ (Finset.range (j+1)).sup' Finset.nonempty_range_succ
        fun i => counts i ω ^ 2} := by
    rintro ω ⟨i, hi, hcount⟩
    have hsq := pow_le_pow_left₀ ε.coe_nonneg hcount 2
    rw [sq_abs] at hsq
    exact hsq.trans (Finset.le_sup' (fun i => counts i ω ^ 2)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  have hint := setIntegral_le_integral
    (s := {ω | (↑(ε ^ 2) : ℝ) ≤ (Finset.range (j+1)).sup' Finset.nonempty_range_succ
      fun i => counts i ω ^ 2}) (hsub.integrable j)
    (Filter.Eventually.of_forall fun ω => sq_nonneg (counts j ω))
  change (↑(ε ^ 2) : ℝ≥0∞) * _ ≤ _ at h
  rw [ENNReal.coe_pow] at h
  exact (mul_le_mul_left' (measure_mono hsubsets) _).trans
    (h.trans (ENNReal.ofReal_le_ofReal (hint.trans hsecond)))

/-- The fixed-size conditioning cost uses the actual Poisson probability at
its mean. The uniform bound follows from the monotonic Stirling sequence. -/
theorem poisson_at_mean_conditioning (n : ℕ) (hn : 0 < n) :
    (poissonPMFReal (n : ℝ≥0) n)⁻¹ ≤ Real.exp 1 * Real.sqrt (n : ℝ) := by
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
  change Stirling.stirlingSeq (n - 1 + 1) ≤ Stirling.stirlingSeq (0 + 1) at h
  rw [Nat.sub_add_cancel hn, zero_add, Stirling.stirlingSeq_one] at h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have heq : poissonPMFReal (n : ℝ≥0) n =
      ((n : ℝ) / Real.exp 1) ^ n / (Nat.factorial n : ℝ) := by
    unfold poissonPMFReal
    rw [NNReal.coe_natCast, div_pow, ← Real.exp_nat_mul, div_eq_mul_inv (a := (n : ℝ) ^ n),
      ← Real.exp_neg, mul_comm _ (Real.exp _)]
    simp
  rw [heq, inv_div]
  unfold Stirling.stirlingSeq at h
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc] at h
  have hden : 0 < ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hroot : 0 < Real.sqrt 2 := by positivity
  apply (div_le_iff₀ hden).2
  have h' := (div_le_iff₀ (show 0 < Real.sqrt 2 *
    (Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) by positivity)).mp h
  rw [show Real.exp 1 / Real.sqrt 2 *
    (Real.sqrt 2 * (Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n)) =
    (Real.exp 1 * Real.sqrt (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n by
      field_simp
      ring] at h'
  exact h'

/-- Integrate the pointwise likelihood-ratio bounds against the original
intensity measure. The square perturbation integral is the common budget. -/
theorem poisson_log_moment_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {u : Ω → ℝ} {budget : ℝ}
    (hu : ∀ᵐ ω ∂μ, |u ω| ≤ 1 / 2)
    (hInt : Integrable (fun ω => u ω ^ 2) μ)
    (hBudget : (∫ ω, u ω ^ 2 ∂μ) ≤ budget) :
    (∫ ω, (1 + u ω) * Real.log (1 + u ω) - u ω ∂μ) ≤ budget ∧
    (∫ ω, (1 + u ω) * Real.log (1 + u ω) ^ 2 ∂μ) ≤ 6 * budget := by
  constructor
  · refine (integral_mono_of_nonneg ?_ hInt ?_).trans hBudget
    · filter_upwards [hu] with ω hw using (poisson_log_integrands hw).1
    · filter_upwards [hu] with ω hw using (poisson_log_integrands hw).2.1
  · have h := integral_mono_of_nonneg
      (f := fun ω => (1 + u ω) * Real.log (1 + u ω) ^ 2) ?_ (hInt.const_mul 6) ?_
    · rw [integral_const_mul] at h
      exact h.trans (mul_le_mul_of_nonneg_left hBudget (by norm_num))
    · filter_upwards [hu] with ω hw
      exact mul_nonneg (by linarith [(abs_le.mp hw).1]) (sq_nonneg _)
    · filter_upwards [hu] with ω hw using (poisson_log_integrands hw).2.2

/-- A change of measure on a successful event with a bounded log
likelihood ratio. The Radon–Nikodym representation is an input. -/
theorem likelihood_transfer {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    {L : Ω → ℝ} {success good : Set Ω} {B : ℝ}
    (hchange : P = Q.withDensity (fun ω => ENNReal.ofReal (Real.exp (-L ω))))
    (hgood : MeasurableSet good) (hsub : good ⊆ success)
    (hmass : (1 / 2 : ℝ≥0∞) ≤ Q good) (hL : ∀ ω ∈ good, L ω ≤ B) :
    ENNReal.ofReal (Real.exp (-B)) * (1 / 2) ≤ P success := by
  refine (mul_le_mul_left' hmass _).trans ?_
  rw [← setLIntegral_const]
  refine le_trans ?_ (measure_mono hsub)
  rw [hchange, withDensity_apply _ hgood]
  apply setLIntegral_mono' hgood
  intro ω hω
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (hL ω hω)))

/-- The likelihood-ratio cutoff loses at most the Chebyshev budget.
This is applied under the alternate law. -/
theorem likelihood_cutoff_budget {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsFiniteMeasure Q] {L : Ω → ℝ} {meanBound varBound A : ℝ}
    (hL : MemLp L 2 Q) (hA : 0 < A)
    (hmean : (∫ ω, L ω ∂Q) ≤ meanBound)
    (hvar : variance L Q ≤ varBound) :
    Q {ω | meanBound + A < L ω} ≤ ENNReal.ofReal (varBound / A ^ 2) := by
  refine (measure_mono (t := {ω | A ≤ |L ω - ∫ z, L z ∂Q|}) ?_).trans
    ((meas_ge_le_variance_div_sq hL hA).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hvar (sq_nonneg _))))
  intro ω hω
  have hω' : meanBound + A < L ω := hω
  exact (show A ≤ L ω - ∫ z, L z ∂Q by linarith).trans (le_abs_self _)

/-- Independent failed windows have exponentially small joint probability. -/
theorem independent_windows_all_fail {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (failed : ι → Set Ω) (s : Finset ι) {p : ℝ}
    (hp : p ≤ 1) (hMeas : ∀ i, MeasurableSet (failed i)) (hIndep : iIndepSet failed P)
    (hProb : ∀ i ∈ s, P (failed i) ≤ ENNReal.ofReal (1 - p)) :
    P (⋂ i ∈ s, failed i) ≤ ENNReal.ofReal (Real.exp (-(s.card : ℝ) * p)) := by
  classical
  rw [(iIndepSet_iff_meas_biInter hMeas).mp hIndep s]
  calc
    _ ≤ ∏ _i ∈ s, ENNReal.ofReal (1 - p) := Finset.prod_le_prod'
      (fun i hi => hProb i hi)
    _ = ENNReal.ofReal ((1 - p) ^ s.card) := by
      rw [Finset.prod_const, ENNReal.ofReal_pow (sub_nonneg.mpr hp)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
      apply pow_le_pow_left₀ (sub_nonneg.mpr hp)
      linarith [Real.add_one_le_exp (-p)]

/-- Intersecting with the sample-size event before renormalizing loses at
most the inverse Poisson mass at its mean. -/
theorem condition_failure_on_count {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {failure size : Set Ω} {n : ℕ}
    (hn : 0 < n) (hcount : P.real size = poissonPMFReal (n : ℝ≥0) n) :
    P.real (failure ∩ size) / P.real size ≤
      (Real.exp 1 * Real.sqrt (n : ℝ)) * P.real failure := by
  rw [hcount, div_eq_mul_inv, mul_comm]
  exact mul_le_mul (poisson_at_mean_conditioning n hn)
    (measureReal_mono Set.inter_subset_left) ENNReal.toReal_nonneg (by positivity)

#print axioms poisson_log_integrands
#print axioms recentered_prefix_bound
#print axioms poisson_prefix_budget
#print axioms poisson_prefix_grid_maximal
#print axioms poisson_at_mean_conditioning
#print axioms poisson_log_moment_bounds
#print axioms likelihood_transfer
#print axioms likelihood_cutoff_budget
#print axioms independent_windows_all_fail
#print axioms condition_failure_on_count

end GW.KMONL_5
