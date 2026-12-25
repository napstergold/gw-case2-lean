import GW.LEANFULLB.StripeGeometry
import Mathlib.MeasureTheory.Measure.Real

/-! A divergent density gives an infinite two-sided CDF derivative. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

/-- The density can take any value at the target itself. The bound on
the difference quotient integrates the lower bound off that null point. -/
theorem cdf_secants_tendsto_atTop_of_density {m : ℝ → ℝ} {y : ℝ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ = volume.withDensity (ENNReal.ofReal ∘ m))
    (hm : Tendsto m (𝓝[≠] y) atTop) :
    Tendsto (fun x => (μ.real (Iic x) - μ.real (Iic y)) / (x - y)) (𝓝[≠] y) atTop := by
  apply tendsto_atTop.mpr
  intro B
  let C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  obtain ⟨δ, hδ, hlower⟩ := Metric.mem_nhdsWithin_iff.mp (hm.eventually_ge_atTop C)
  have hinterval {u v : ℝ} (hu : u ∈ Metric.ball y δ) (hv : v ∈ Metric.ball y δ)
      (huv : u ≤ v) : C * (v-u) ≤ μ.real (Ioc u v) := by
    have hnull : ∀ᵐ z : ℝ ∂volume, z ∉ ({y} : Set ℝ) :=
      compl_mem_ae_iff.mpr (measure_singleton y)
    have hlow : ∀ᵐ z ∂volume.restrict (Ioc u v), ENNReal.ofReal C ≤ ENNReal.ofReal (m z) := by
      filter_upwards [ae_restrict_of_ae hnull, ae_restrict_mem (μ := volume) measurableSet_Ioc]
        with z hz hI
      rw [Real.ball_eq_Ioo] at hu hv
      have hball : z ∈ Metric.ball y δ := by
        rw [Real.ball_eq_Ioo]
        exact ⟨hu.1.trans hI.1, hI.2.trans_lt hv.2⟩
      exact ENNReal.ofReal_le_ofReal (hlower ⟨hball, hz⟩)
    have hmass : ENNReal.ofReal (C * (v-u)) ≤ μ (Ioc u v) := by
      rw [hμ, withDensity_apply _ measurableSet_Ioc, ENNReal.ofReal_mul hC]
      have hint : (∫⁻ _ in Ioc u v, ENNReal.ofReal C) ≤
          ∫⁻ z in Ioc u v, ENNReal.ofReal (m z) := lintegral_mono_ae hlow
      rwa [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc] at hint
    have hreal := ENNReal.toReal_mono (measure_ne_top μ _) hmass
    rwa [ENNReal.toReal_ofReal (mul_nonneg hC (sub_nonneg.mpr huv))] at hreal
  have hdiff {u v : ℝ} (huv : u ≤ v) :
      μ.real (Ioc u v) = μ.real (Iic v) - μ.real (Iic u) := by
    rw [← Iic_diff_Iic, measureReal_diff (Iic_subset_Iic.mpr huv) measurableSet_Iic]
  have hy : y ∈ Metric.ball y δ := Metric.mem_ball_self hδ
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ), self_mem_nhdsWithin]
    with x hx hne
  apply (le_max_left B 0).trans
  rcases lt_or_gt_of_ne (show x ≠ y from hne) with hxy | hyx
  · have h := hinterval hx hy hxy.le
    rw [hdiff hxy.le] at h
    apply (le_div_iff_of_neg (sub_neg.mpr hxy)).mpr
    linarith
  · have h := hinterval hy hx hyx.le
    rw [hdiff hyx.le] at h
    exact (le_div_iff₀ (sub_pos.mpr hyx)).mpr h

/-- The first-visit CDF of the proposition has infinite derivative from
both sides at the target. -/
theorem stripe_first_cdf_derivative :
    Tendsto (fun t =>
      ((LEANCEX2.mixture.map Prod.fst).real (Iic t) -
        (LEANCEX2.mixture.map Prod.fst).real (Iic (1 / 2))) / (t - 1 / 2))
      (𝓝[≠] (1 / 2 : ℝ)) atTop := by
  letI : IsProbabilityMeasure LEANCEX2.mixture := LEANCEX2.mixture_probability
  letI : IsFiniteMeasure (LEANCEX2.mixture.map Prod.fst) := Measure.isFiniteMeasure_map _ _
  apply cdf_secants_tendsto_atTop_of_density LEANCEX2.mixture_first_density
  let w (t : ℝ) := |t - 1 / 2| ^ (9 / 10 : ℝ)
  have hwc : Continuous w :=
    (Real.continuous_rpow_const (by norm_num)).comp (continuous_id.sub continuous_const).abs
  have hw₀ : w (1 / 2) = 0 := by
    simp [w, Real.zero_rpow (by norm_num : (9 / 10 : ℝ) ≠ 0)]
  have hwpos : ∀ᶠ t : ℝ in 𝓝[≠] (1 / 2 : ℝ), 0 < w t := by
    filter_upwards [self_mem_nhdsWithin (s := ({1 / 2} : Set ℝ)ᶜ)] with t ht
    exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr ht)) _
  have hwlim : Tendsto w (𝓝[≠] (1 / 2 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hwpos⟩
    rw [← hw₀]
    exact hwc.continuousAt.continuousWithinAt
  have hc : 0 < (2 / 3 : ℝ) / (∫ t, LEANCEX.stripeWeight LEANCEX.localBump t) :=
    div_pos (by norm_num) LEANCEX2.stripe_normalizer_pos
  have h := LEANCEX2.mixture_first_density_asymptotic.pos_mul_atTop hc
    hwlim.inv_tendsto_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [hwpos] with t ht
  change w t * LEANCEX2.mixtureFirstDensity t * (w t)⁻¹ = LEANCEX2.mixtureFirstDensity t
  rw [mul_comm (w t), mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]

#print axioms cdf_secants_tendsto_atTop_of_density
#print axioms stripe_first_cdf_derivative

end GW.LEANFULLB
