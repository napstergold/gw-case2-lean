import GW.LEANFULLD.UniformSchedules
import GW.LEANFULLB.FixedTruthTheorem

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Topology

namespace GW.LEANFULLD

open LEANG1 (originalDesign)
open private tailDensity_congr_unit from GW.LEANFULLA.Marginals

noncomputable section

def zeroDiagonalDensity (x : ℝ × ℝ) : ℝ := 6 * (x.2 - x.1)
abbrev zeroDiagonalVisits := originalDesign 0 1 zeroDiagonalDensity
abbrev zeroFirst : ℝ → ℝ := fun t => 3 * (1 - t) ^ 2
abbrev zeroLast : ℝ → ℝ := fun t => 3 * t ^ 2

theorem zeroDiagonal_smooth : ContDiff ℝ 2 zeroDiagonalDensity := by
  unfold zeroDiagonalDensity
  fun_prop

theorem zeroDiagonal_nonneg (q : ℝ × ℝ) (hq : q.1 ≤ q.2) : 0 ≤ zeroDiagonalDensity q := by
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr hq)

@[simp] theorem zeroDiagonal_diag (t : ℝ) : zeroDiagonalDensity (t, t) = 0 := by
  simp [zeroDiagonalDensity]

theorem zeroDiagonal_marginals :
    zeroDiagonalVisits.map Prod.fst = LEANFULLA.tailDensity zeroFirst ∧
    zeroDiagonalVisits.map Prod.snd = LEANFULLA.tailDensity zeroLast := by
  obtain ⟨h₀, h₁⟩ := LEANFULLA.adjacent_marginals_of_continuous
    (J := zeroDiagonalDensity) zeroDiagonal_smooth.continuous.continuousOn
    (fun p hp => zeroDiagonal_nonneg p hp.2.2)
  constructor
  · rw [h₀]
    apply tailDensity_congr_unit
    intro t ht
    rw [LEANANC.upperMass_as_intervalIntegral _ (Ioo_subset_Icc_self ht)]
    calc
      _ = ∫ u in t..1, 6 * (u - t) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ht.2.le]
        intro u hu
        simp [LEANQR.symmetricRow, zeroDiagonalDensity, min_eq_left hu.1, max_eq_right hu.1]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun _ => t)
          (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
          integral_id, intervalIntegral.integral_const]
        change 6 * ((1 ^ 2 - t ^ 2) / 2 - (1 - t) • t) = 3 * (1 - t) ^ 2
        simp only [smul_eq_mul]
        ring
  · rw [h₁]
    apply tailDensity_congr_unit
    intro t ht
    rw [LEANANC.lowerMass_as_intervalIntegral _ (Ioo_subset_Icc_self ht)]
    calc
      _ = ∫ u in (0 : ℝ)..t, 6 * (t - u) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ht.1.le]
        intro u hu
        simp [LEANQR.symmetricRow, zeroDiagonalDensity, min_eq_right hu.2, max_eq_left hu.2]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (f := fun _ => t) (g := fun x : ℝ => x)
          (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
          intervalIntegral.integral_const, integral_id]
        change 6 * ((t - 0) • t - (t ^ 2 - 0 ^ 2) / 2) = 3 * t ^ 2
        simp only [smul_eq_mul]
        ring

instance zeroDiagonal_probability : IsProbabilityMeasure zeroDiagonalVisits := by
  constructor
  have he := Measure.map_apply (μ := zeroDiagonalVisits) measurable_snd MeasurableSet.univ
  rw [preimage_univ, zeroDiagonal_marginals.2] at he
  rw [← he, LEANFULLA.tailDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hi : IntegrableOn zeroLast (Ioo 0 1) := by
    have hc : Continuous zeroLast := by fun_prop
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  change (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (zeroLast t)) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity),
    restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num

def zeroDiagonalProbability : ProbabilityMeasure (ℝ × ℝ) := ⟨zeroDiagonalVisits, inferInstance⟩

theorem zeroDiagonal_pairDensity :
    LEANFULLB.PairDensity 0 1 zeroDiagonalProbability zeroDiagonalDensity :=
  ⟨zeroDiagonal_smooth.contDiffOn, fun q hq => zeroDiagonal_nonneg q hq.2.2, rfl⟩

private theorem zeroVisits_sum :
    zeroDiagonalVisits.map Prod.fst + zeroDiagonalVisits.map Prod.snd =
      LEANFULLA.tailDensity (zeroFirst + zeroLast) := by
  rw [zeroDiagonal_marginals.1, zeroDiagonal_marginals.2,
    tailDensity_add (by fun_prop) (fun _ _ => by positivity) (fun _ _ => by positivity)]

private theorem zeroTail_floor : LEANFULLB.VisitsBoundedBelow
    (LEANFULLA.tailDensity (zeroFirst + zeroLast)) := by
  refine ⟨zeroFirst + zeroLast, ⟨3 / 2, by norm_num, fun x _ => ?_⟩, rfl⟩
  change 3 / 2 ≤ 3 * (1 - x) ^ 2 + 3 * x ^ 2
  nlinarith [sq_nonneg (x - 1 / 2)]

theorem zeroDiagonal_visit_floor : LEANFULLB.VisitsBoundedBelow
    ((zeroDiagonalVisits.map Prod.fst + zeroDiagonalVisits.map Prod.snd).map (cdf uniformEvent)) := by
  rw [zeroVisits_sum, uniform_cdf_map_of_supported _]
  · exact zeroTail_floor
  · exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

abbrev zeroDesignB := LEANJ4A.twoVisitDesign (scheduleFromPair zeroDiagonalDensity)

theorem zero_mixed_design_B : LEANFULLB.MixedSmooth zeroDesignB zeroFirst zeroLast zeroDiagonalDensity := by
  obtain ⟨h₀, h₁, hJ⟩ := LEANFULLB.compact_visit_intensities (scheduleFromPair zeroDiagonalDensity)
  rw [scheduleFromPair_map, zeroDiagonal_marginals.1] at h₀
  rw [scheduleFromPair_map, zeroDiagonal_marginals.2] at h₁
  rw [scheduleFromPair_map] at hJ
  refine ⟨LEANFULLB.compact_design_mass _, by fun_prop, by fun_prop,
    fun _ _ => by positivity, fun _ _ => by positivity,
    zeroDiagonal_smooth.contDiffOn, fun q hq => zeroDiagonal_nonneg q hq.2.2,
    h₀, h₁, hJ, Or.inl ⟨1, 2, ?_⟩⟩
  simp [LEANFULLB.compact_visit_truncation]

theorem zero_mixed_visit_floor : LEANFULLB.VisitsBoundedBelow (LEANMIX.visitMeasure zeroDesignB) := by
  rw [two_visit_measure, scheduleFromPair_map, zeroVisits_sum]
  exact zeroTail_floor

theorem zero_compact_selection {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ choose, LEANFULLB.IsSelection
      (LEANFULLB.originalSamples uniformEventProbability zeroDiagonalProbability)
      (fun _ => LEANFULLB.originalMaximizers) choose t :=
  LEANFULLB.compact_original_selection ht _ _ uniformEvent_density_B zeroDiagonal_pairDensity

theorem zero_mixed_selection (t : ℝ) :
    ∃ choose, LEANFULLB.IsSelection (LEANFULLB.mixedSamples zeroDesignB)
      (fun _ => LEANFULLB.mixedOriginalMaximizers 0 1 uniformEventProbability) choose t :=
  LEANFULLB.exists_mixed_original_selection zero_lt_one _ uniformEvent_density_B _
    zero_mixed_design_B.1 t

#print axioms zeroDiagonal_probability
#print axioms zeroDiagonal_visit_floor
#print axioms zero_mixed_design_B
#print axioms zero_mixed_visit_floor
#print axioms zeroDiagonal_diag
#print axioms zero_compact_selection
#print axioms zero_mixed_selection

end
end GW.LEANFULLD
