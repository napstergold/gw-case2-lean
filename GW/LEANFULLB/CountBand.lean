import GW.LEANFULLB.CountCoupling
import GW.KMONL_5B.Moments

/-! The count in the common sample stays in the deterministic band
with the Poisson second-moment bound. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLB

open GW.KMONL_5B
open private measurable_common_fun from GW.LEANFULLB.CountCoupling

variable {α : Type*} [MeasurableSpace α]

/-- The count is a sum with constant mark. Its variance is exactly the
Poisson intensity mass, so a band of radius `a` costs at most `n/a²`. -/
theorem common_count_band_failure (P : Measure α) [IsProbabilityMeasure P]
    (n hi : ℕ) {a : ℝ} (ha : 0 < a) :
    commonCountLaw P (n : ℝ≥0) hi {w | a ≤ |(w.1 : ℝ) - n|} ≤
      ENNReal.ofReal ((n : ℝ) / a ^ 2) := by
  let ρ := (n : ℝ≥0∞) • P
  letI : IsFiniteMeasure ρ := P.smul_finite (by simp [ρ])
  have hlaw : intensityPoisson ρ = markedPoisson (n : ℝ≥0) P := by
    simpa [ρ] using intensityPoisson_eq_marked (n : ℝ≥0) P
  have hproj : Measurable (@commonPoissonRow α hi) := measurable_common_fun fun m =>
    (measurable_configuration_mk m).comp (measurable_pi_lambda _ fun i =>
      measurable_pi_apply (Fin.castLE (le_max_right hi m) i))
  have hcount : markSum (fun _ : α => (1 : ℝ)) = fun w => (w.1 : ℝ) := by
    funext w
    simp [markSum]
  obtain ⟨hLp, hmean, hvar⟩ := intensityPoisson_markSum_moments ρ
    (measurable_const (a := (1 : ℝ))) (B := 1) (by simp)
  have hmass : ρ.real univ = (n : ℝ) := by simp [ρ, Measure.real_def]
  simp only [integral_const, smul_eq_mul, mul_one, one_pow, hmass] at hmean hvar
  have htail := meas_ge_le_variance_div_sq hLp ha
  rw [hmean, hvar, hcount, hlaw] at htail
  let s : Set (Configuration α) := {w | a ≤ |(w.1 : ℝ) - n|}
  have hcast : Measurable (fun k : ℕ => (k : ℝ)) := measurable_of_countable _
  have hs : MeasurableSet s := measurableSet_le measurable_const
    ((hcast.comp measurable_configuration_count).sub_const _).abs
  change commonCountLaw P (n : ℝ≥0) hi (commonPoissonRow ⁻¹' s) ≤ _
  rw [← Measure.map_apply hproj hs, (commonCountLaw_marginals P (n : ℝ≥0) hi).2]
  exact htail

/-- The paper's count cutoff, before rounding outward to integer endpoints. -/
theorem common_count_sqrt_log_failure (P : Measure α) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 < n) (hi : ℕ) :
    commonCountLaw P (n : ℝ≥0) hi {w | Real.sqrt n * Real.log n ≤ |(w.1 : ℝ) - n|} ≤
      ENNReal.ofReal ((Real.log n)⁻¹ ^ 2) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hL := Real.log_pos hn'
  have ha : 0 < Real.sqrt n * Real.log n := by positivity
  refine (common_count_band_failure P n hi ha).trans_eq ?_
  congr 1
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), inv_pow]
  field_simp

#print axioms common_count_band_failure
#print axioms common_count_sqrt_log_failure

end GW.LEANFULLB
