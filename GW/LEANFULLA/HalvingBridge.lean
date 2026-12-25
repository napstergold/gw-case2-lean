import GW.LEANFULLA.Coarse
import GW.LEANFULLB.Statement
import GW.LEANFBALL.FittingBalls

/-! Identify the model, occupied law and maximizing sets on the two tracks. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLA

open LEANMIX (Design cellBase reducedLikelihood)
open private sigmaMk_embedding sum_strata from GW.LEANFULLA.Experiment
open private bounded_design from GW.LEANFULLA.Coarse

/-- The two definitions of a CDF describe exactly the same functions. -/
theorem mixed_isCDF_iff {F : ℝ → ℝ} : IsCDF F ↔ LEANFULLB.IsCDF F := by
  constructor
  · intro hF
    let G : StieltjesFunction := ⟨F, hF.1, hF.2.1⟩
    have hbot : Tendsto G atBot (𝓝 0) := hF.2.2.1
    have htop : Tendsto G atTop (𝓝 1) := hF.2.2.2
    have hprob : IsProbabilityMeasure G.measure :=
      ⟨by rw [G.measure_univ hbot htop, sub_zero, ENNReal.ofReal_one]⟩
    exact ⟨G.measure, hprob, congrArg (fun g : StieltjesFunction => (g : ℝ → ℝ))
      (cdf_measure_stieltjesFunction G hbot htop).symm⟩
  · rintro ⟨ν, _, rfl⟩
    exact ⟨monotone_cdf ν, (cdf ν).right_continuous, tendsto_cdf_atBot ν, tendsto_cdf_atTop ν⟩

/-- Both quantile likelihoods maximize the same product over the same CDFs. -/
theorem mixed_maximizingCDFs_eq {n : ℕ} (row : CellSample n) :
    maximizingFits reducedLikelihood row = LEANFULLB.maximizingCDFs row := by
  ext F
  simp only [maximizingFits, LEANFULLB.maximizingCDFs, mem_setOf_eq, mixed_isCDF_iff]

/-- Both probability laws sample the same occupied-cell density. -/
theorem mixed_samples_eq (μ : Design) (n : ℕ) :
    cellSampleLaw μ n = LEANFULLB.mixedSamples μ n := by
  unfold cellSampleLaw cellLaw LEANFULLB.mixedSamples
  rw [withDensity_eq_occupied]

/-- The schedule law in Theorem 2 supplies the quantile design used by
the mixed halving theorem. -/
theorem mixed_smooth_for_halving {a b : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a b)} [IsProbabilityMeasure η]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) :
    LEANFULLB.MixedSmooth (transformDesign η hH hI) s₀ s₁ J := by
  let μ := transformDesign η hH hI
  have htotal : (∑' m, μ m univ) = 1 := by
    have hsum := congrArg (fun ν : Measure (ScheduleDraw a b) => ν univ) (sum_strata η)
    change (Measure.sum fun m => (stratum η m).map (Sigma.mk m)) univ = η univ at hsum
    rw [Measure.sum_apply _ MeasurableSet.univ, measure_univ] at hsum
    convert hsum using 1
    apply tsum_congr
    intro m
    change ((stratum η m).map (transformSchedule hH hI)) univ =
      ((stratum η m).map (Sigma.mk m)) univ
    rw [Measure.map_apply (measurable_transformSchedule hm hH hI) MeasurableSet.univ,
      Measure.map_apply (sigmaMk_embedding m).measurable MeasurableSet.univ, preimage_univ, preimage_univ]
  obtain ⟨hf, hl, hp, hv, ht⟩ := intensities_transform η hm hH hI
  obtain ⟨hs₀, hs₁, hJ, hn₀, hn₁, hnJ, hf₀, hl₀, hp₀, hdom⟩ := hd
  refine ⟨htotal, hs₀, hs₁, hn₀, hn₁, hJ, hnJ, hf.trans hf₀, hl.trans hl₀, hp.trans hp₀, ?_⟩
  rw [hv]
  rcases hdom with ⟨C, N, hC⟩ | ⟨C, hC⟩
  · left
    refine ⟨C, N, ?_⟩
    have heq : LEANMIX.truncVisitMeasure μ N = LEANFULLB.truncatedVisits μ N := by
      unfold LEANMIX.truncVisitMeasure LEANMIX.visitMeasure LEANFULLB.truncatedVisits
      congr 1
      funext m
      split <;> simp [*]
    rw [← heq, ht N]
    exact hC
  · exact Or.inr ⟨C, hC⟩

open LEANG1 (orderedTriangle)

/-- Finite base mass and probability normalization follow from the
original schedule law and the three bounded densities. -/
theorem mixed_cellLaw_instances {a b : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a b)} [IsProbabilityMeasure η]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) :
    let μ := transformDesign η hH hI
    IsFiniteMeasure (cellBase μ) ∧ IsProbabilityMeasure (cellLaw μ) := by
  let μ := transformDesign η hH hI
  have hbase := occupied_base_of_mixed_design hm hH hI hd
  obtain ⟨M, _, hm₀, hm₁, hmJ⟩ :=
    bounded_design hd.1.continuousOn hd.2.1.continuousOn hd.2.2.1.continuousOn
  have hs₀ := hd.1.continuousOn.mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1))
  have hs₁ := hd.2.1.continuousOn.mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1))
  have hJ : ContinuousOn J (orderedTriangle 0 1) :=
    hd.2.2.1.continuousOn.mono fun _ hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩
  refine ⟨⟨(cellBase_mass_le μ hbase hs₀ hs₁ hJ hm₀ hm₁ hmJ).trans_lt
    (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)⟩, ⟨?_⟩⟩
  change (cellLaw μ) univ = 1
  rw [cellLaw, withDensity_eq_occupied, LEANMIX.reduced_mass_univ μ LEANMIX.validCDF_id]
  exact (mixed_smooth_for_halving hm hH hI hd).1

/-- The squared fitting ball used by halving gives the preliminary
radius used by the population estimates. -/
theorem mixed_weighted_error_of_halving_ball {μ : Design} {F : ℝ → ℝ}
    {n : ℕ} (hn : 1 ≤ n) {K : ℝ≥0∞} (hK : K < ∞) {B : ℝ} (hB : 0 ≤ B)
    (hfit : LEANFBALL.weightedErrorSq μ F ≤ K*16*ENNReal.ofReal (LEANJ4A.preliminaryRadius B n ^ 2)) :
    LEANFBALL.weightedError μ F ≤ LEANJ4A.preliminaryRadius (Real.sqrt (K.toReal*16)*B) n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 0 ≤ LEANJ4A.preliminaryRadius B n := by
    unfold LEANJ4A.preliminaryRadius
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_nonneg hn₁) _)
  have hfinite : K*16*ENNReal.ofReal (LEANJ4A.preliminaryRadius B n ^ 2) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hK.ne (by norm_num)) ENNReal.ofReal_ne_top
  have hraw := ENNReal.toReal_mono hfinite hfit
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (sq_nonneg _)] at hraw
  calc
    _ ≤ Real.sqrt ((K.toReal*16) * LEANJ4A.preliminaryRadius B n ^ 2) := Real.sqrt_le_sqrt hraw
    _ = Real.sqrt (K.toReal*16)*LEANJ4A.preliminaryRadius B n := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hb]
    _ = _ := by simp only [LEANJ4A.preliminaryRadius, mul_assoc]

#print axioms mixed_isCDF_iff
#print axioms mixed_maximizingCDFs_eq
#print axioms mixed_samples_eq
#print axioms mixed_smooth_for_halving
#print axioms mixed_cellLaw_instances
#print axioms mixed_weighted_error_of_halving_ball

end GW.LEANFULLA
