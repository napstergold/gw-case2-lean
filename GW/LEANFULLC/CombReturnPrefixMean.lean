import GW.LEANFULLC.CombReturnScoreCrossing
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Integrating the maximal bound for the signed prefixes used in
the discrepancy symmetrization. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

/-- For unit sub-Gaussian increments bounded in absolute value by one,
the expected absolute prefix maximum is at most three times the square
root of the horizon. This applies to any sublist of independent signs. -/
theorem comb_return_signed_prefix_mean {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (ν : Fin n → Measure Ω) [∀ j, IsProbabilityMeasure (ν j)]
    {X : Fin n → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    (hE : ∀ j, HasSubgaussianMGF (X j) 1 (ν j)) (hb : ∀ j x, |X j x| ≤ 1)
    {H : ℝ} (hH : (n : ℝ) ≤ H) (hH0 : 0 < H) :
    (∫ w, ⨆ m : Fin (n+1), |combReturnPrefix X m w| ∂Measure.pi ν) ≤ 3*Real.sqrt H := by
  let μ := Measure.pi ν
  let M (w : Fin n → Ω) := ⨆ m : Fin (n+1), |combReturnPrefix X m w|
  let b : ℝ := 1/(2*H)
  have hb0 : 0 < b := by dsimp [b]; positivity
  have hM : Measurable M :=
    Measurable.iSup fun m => (measurable_combReturnPrefix hX m).abs
  have he (w : Fin n → Ω) : ∃ m : Fin (n+1), |combReturnPrefix X m w| = M w :=
    exists_eq_ciSup_of_finite
  have hm0 (w : Fin n → Ω) : 0 ≤ M w := by
    obtain ⟨m, hm⟩ := he w
    exact hm ▸ abs_nonneg _
  have hm1 (w : Fin n → Ω) : M w ≤ n := by
    obtain ⟨m, hm⟩ := he w
    rw [← hm]
    unfold combReturnPrefix
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        split_ifs
        · exact hb j (w j)
        · simp
      _ = _ := by simp
  have hiM : Integrable M μ :=
    (integrable_const (n : ℝ)).mono' hM.aestronglyMeasurable
      (ae_of_all _ fun w => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hm0 w)] using hm1 w)
  have htail (v : ℝ) (hv : 0 ≤ v) :
      μ {w | v ≤ M w} ≤ 2 * ENNReal.ofReal (Real.exp (-b*v^2)) := by
    have hs : {w | v ≤ M w} ⊆ {w | ∃ m : Fin (n+1), v ≤ |combReturnPrefix X m w|} := by
      intro w hw
      obtain ⟨m, hm⟩ := he w
      exact ⟨m, hm ▸ hw⟩
    refine (measure_mono hs).trans ?_
    rw [show -b*v^2 = -(v^2/(2*H)) by dsimp [b]; ring]
    simpa only [NNReal.coe_one, mul_one] using
      comb_return_score_crossing ν hX (by norm_num) hE hH hH0 hv
  have hiG : IntegrableOn (fun v : ℝ => 2*Real.exp (-b*v^2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq hb0).integrableOn.const_mul _
  change (∫ w, M w ∂μ) ≤ _
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  calc
    _ = ∫⁻ v in Ioi 0, μ {w | v ≤ M w} := by
      rw [ofReal_integral_eq_lintegral_ofReal hiM (ae_of_all _ hm0),
        lintegral_eq_lintegral_meas_le μ (ae_of_all _ hm0) hM.aemeasurable]
    _ ≤ ∫⁻ v in Ioi 0, ENNReal.ofReal (2*Real.exp (-b*v^2)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = 2 by norm_num]
      exact htail v (le_of_lt hv)
    _ = ENNReal.ofReal (Real.sqrt (Real.pi/b)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hiG (ae_of_all _ fun _ => by positivity),
        integral_const_mul, integral_gaussian_Ioi]
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ Real.sqrt (9*H) := by
          apply Real.sqrt_le_sqrt
          dsimp [b]
          rw [div_div_eq_mul_div, div_one]
          exact (mul_le_mul_of_nonneg_right Real.pi_le_four (by positivity)).trans (by linarith)
        _ = _ := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 9 = 3 by norm_num]

#print axioms comb_return_signed_prefix_mean

end GW.LEANFULLC
