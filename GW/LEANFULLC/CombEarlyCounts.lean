import GW.LEANFULLC.CombEarlySlabMass

/-! Bernstein bounds for counts of non-left rows in the actual sample. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX

noncomputable section

/-- Count the original records whose second visit enters the likelihood
on the given half-open slab. -/
def combSampleSlabCount {n : ℕ} (w : Sample n) (a b : ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun i => w i ∈ combReturnSlab a b)).card : ℝ)

theorem comb_sample_slab_count_eq_sum {n : ℕ} (w : Sample n) (a b : ℝ) :
    combSampleSlabCount w a b =
    ∑ i : Fin n, (combReturnSlab a b).indicator (fun _ => (1 : ℝ)) (w i) := by
  classical
  simp only [combSampleSlabCount, Set.indicator, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]

/-- If the expected slab count is at most `B`, a deviation of `B/12`
has probability at most `2 exp (-B/1024)`. -/
theorem comb_sample_slab_count_deviation (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    (n : ℕ) (a b : ℝ) {B : ℝ} (hB : 0 < B)
    (hmean : (n : ℝ)*(observationLaw μ id).real (combReturnSlab a b) ≤ B) :
    sampleLaw μ id n {w | B/12 ≤ |combSampleSlabCount w a b -
      (n : ℝ)*(observationLaw μ id).real (combReturnSlab a b)|} ≤
      ENNReal.ofReal (2*Real.exp (-B/1024)) := by
  letI := observationLaw_probability μ validCDF_id
  letI := sampleLaw_probability μ validCDF_id n
  let A := combReturnSlab a b
  let p := (observationLaw μ id).real A
  let C : Set (Sample n) := {w | B/12 ≤ |combSampleSlabCount w a b-(n : ℝ)*p|}
  have hp₀ : 0 ≤ p := ENNReal.toReal_nonneg
  have hp₁ : p ≤ 1 := by
    simpa [p] using (measureReal_mono (μ := observationLaw μ id) (subset_univ A))
  have hp (i : Fin n) : (sampleLaw μ id n).real ((fun w : Sample n => w i) ⁻¹' A) = p := by
    rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_combReturnSlab a b),
      (LEANH1.sample_iid μ n).2 i]
    rfl
  have hu : 0 < B/1024 := by positivity
  have ht := GW.LEANEMP.bernstein_count (μ := sampleLaw μ id n) Finset.univ
    (fun i => measurable_pi_apply i) (LEANH1.sample_iid μ n).1 (measurableSet_combReturnSlab a b)
    p hp₀ hp₁ (fun i _ => hp i) hu
  simp only [Finset.card_univ,Fintype.card_fin] at ht
  have hroot : Real.sqrt ((n : ℝ)*p*(B/1024)) ≤ B/32 := by
    calc
      _ ≤ Real.sqrt (B*(B/1024)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmean hu.le)
      _ = _ := by rw [show B*(B/1024) = (B/32)^2 by ring,Real.sqrt_sq (by positivity)]
  change sampleLaw μ id n C ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top (sampleLaw μ id n) C)]
  apply ENNReal.ofReal_le_ofReal
  rw [neg_div]
  refine (measureReal_mono (μ := sampleLaw μ id n) ?_ (measure_ne_top _ _)).trans ht
  intro w hw
  have hthreshold : 2*Real.sqrt ((n : ℝ)*p*(B/1024))+2*(B/1024) ≤ B/12 := by
    linarith only [hroot,hB]
  simpa only [Set.mem_setOf_eq, ← comb_sample_slab_count_eq_sum w a b] using hthreshold.trans hw

#print axioms comb_sample_slab_count_eq_sum
#print axioms comb_sample_slab_count_deviation

end

end GW.LEANFULLC
