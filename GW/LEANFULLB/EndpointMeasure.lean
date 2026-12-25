import GW.LEANFULLB.PoissonPrefix
import GW.LEANFULLB.WindowPrefix
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A signed score in endpoint order, represented by two finite measures. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

noncomputable section

variable {α : Type*} [MeasurableSpace α]

private def positiveEndpoint (ρ : Measure α) (e g : α → ℝ) : Measure ℝ :=
  (ρ.withDensity (fun x => ENNReal.ofReal (g x))).map e

private theorem finite_positiveEndpoint (ρ : Measure α) [IsFiniteMeasure ρ]
    {e g : α → ℝ} {B : ℝ} (hg : ∀ x, |g x| ≤ B) :
    IsFiniteMeasure (positiveEndpoint ρ e g) := by
  have hdom : ρ.withDensity (fun x => ENNReal.ofReal (g x)) ≤ ENNReal.ofReal B • ρ := by
    rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hg x)))
  letI : IsFiniteMeasure (ENNReal.ofReal B • ρ) := ρ.smul_finite ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure (ρ.withDensity (fun x => ENNReal.ofReal (g x))) :=
    isFiniteMeasure_of_le _ hdom
  unfold positiveEndpoint
  exact Measure.isFiniteMeasure_map _ e

private theorem integral_positiveEndpoint (ρ : Measure α) {e g : α → ℝ}
    (he : Measurable e) (hg : Measurable g) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂positiveEndpoint ρ e g) = ∫ x, max 0 (g x) * f (e x) ∂ρ := by
  unfold positiveEndpoint
  rw [integral_map he.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  congr 1
  funext x
  rw [max_comm (g x) 0]

private theorem integral_signedEndpoint (ρ : Measure α) [IsFiniteMeasure ρ] {e g : α → ℝ}
    (he : Measurable e) (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x, |g x| ≤ B)
    {f : ℝ → ℝ} (hf : Measurable f) {A : ℝ} (hfbound : ∀ x, |f x| ≤ A) :
    (∫ x, f x ∂positiveEndpoint ρ e g) - (∫ x, f x ∂positiveEndpoint ρ e (-g)) =
      ∫ x, g x * f (e x) ∂ρ := by
  have hnegm : Measurable (-g) := hg.neg
  rw [integral_positiveEndpoint ρ he hg hf, integral_positiveEndpoint ρ he hnegm hf]
  have hint (w : α → ℝ) (hw : Measurable w) (hwbound : ∀ x, |w x| ≤ B) :
      Integrable (fun x => max 0 (w x) * f (e x)) ρ := by
    refine (integrable_const (B*A)).mono' ((measurable_const.max hw).mul (hf.comp he)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_left _ _)]
    exact mul_le_mul (max_le hB ((le_abs_self _).trans (hwbound x))) (hfbound _) (abs_nonneg _) hB
  rw [← integral_sub (hint g hg hbound) (hint (-g) hnegm (fun x => by simpa using hbound x))]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only [Pi.neg_apply]
    rw [← sub_mul, max_comm 0 (g x), max_comm 0 (-g x), max_zero_sub_eq_self]

/-- A uniform prefix bound for the signed difference of two weighted
endpoint measures controls the score in any fitted tent direction. -/
theorem signed_endpoint_fitted_tent_bound (ρ σ : Measure α)
    [IsFiniteMeasure ρ] [IsFiniteMeasure σ] {e g : α → ℝ} (he : Measurable e)
    (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x, |g x| ≤ B)
    {l r a h A : ℝ} (hlr : l ≤ r) (hh : 0 ≤ h) {F : ℝ → ℝ} (hF : Monotone F)
    (hzero : ∀ x, e x ∉ Ioc l r → g x = 0)
    (hp : ∀ t ∈ Icc l r,
      |(∫ x in e ⁻¹' Icc l t, g x ∂ρ) - ∫ x in e ⁻¹' Icc l t, g x ∂σ| ≤ A) :
    |(∫ x, g x * windowBump a h (F (e x)) ∂ρ) -
      ∫ x, g x * windowBump a h (F (e x)) ∂σ| ≤ h*A := by
  let μ := positiveEndpoint ρ e g + positiveEndpoint σ e (-g)
  let ν := positiveEndpoint ρ e (-g) + positiveEndpoint σ e g
  have hneg (x : α) : |(-g) x| ≤ B := by simpa using hbound x
  letI := finite_positiveEndpoint ρ (e := e) hbound
  letI := finite_positiveEndpoint ρ (e := e) hneg
  letI := finite_positiveEndpoint σ (e := e) hbound
  letI := finite_positiveEndpoint σ (e := e) hneg
  letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  letI : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have hpair {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ}
      (hfbound : ∀ x, |f x| ≤ M) :
      (∫ x, f x ∂μ) - (∫ x, f x ∂ν) =
        (∫ x, g x * f (e x) ∂ρ) - (∫ x, g x * f (e x) ∂σ) := by
    have hint (τ : Measure ℝ) [IsFiniteMeasure τ] : Integrable f τ :=
      (integrable_const M).mono' hf.aestronglyMeasurable
        (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hfbound x)
    dsimp only [μ, ν]
    rw [integral_add_measure (hint _) (hint _), integral_add_measure (hint _) (hint _),
      ← integral_signedEndpoint ρ he hg hB hbound hf hfbound,
      ← integral_signedEndpoint σ he hg hB hbound hf hfbound]
    ring
  have hprefix (t : ℝ) (ht : t ∈ Icc l r) :
      |μ.real (Ioc l t) - ν.real (Ioc l t)| ≤ A := by
    let f : ℝ → ℝ := (Ioc l t).indicator (fun _ => 1)
    have hf : Measurable f := measurable_const.indicator measurableSet_Ioc
    have hb (x : ℝ) : |f x| ≤ 1 := by
      by_cases hx : x ∈ Ioc l t <;> simp [f, hx]
    have hre (τ : Measure ℝ) : (∫ x, f x ∂τ) = τ.real (Ioc l t) := by
      simp [f, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul]
    have hcut (τ : Measure α) : (∫ x, g x * f (e x) ∂τ) = ∫ x in e ⁻¹' Icc l t, g x ∂τ := by
      rw [← integral_indicator (he measurableSet_Icc)]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        by_cases hx : e x ∈ Ioc l r
        · have heq : e x ∈ Ioc l t ↔ e x ∈ Icc l t := by
            simp only [mem_Ioc, mem_Icc, hx.1, hx.1.le, true_and]
          by_cases hm : e x ∈ Ioc l t
          · have hm' := heq.mp hm
            simp [f, hm, hm']
          · have hm' := mt heq.mpr hm
            simp [f, hm, hm']
        · change g x * f (e x) = _
          rw [hzero x hx, zero_mul]
          by_cases hm : x ∈ e ⁻¹' Icc l t
          · rw [indicator_of_mem hm, hzero x hx]
          · rw [indicator_of_not_mem hm]
    rw [← hre μ, ← hre ν, hpair hf hb, hcut ρ, hcut σ]
    exact hp t ht
  have htent := fitted_tent_prefix_bound μ ν (a := a) hlr hh hF hprefix
  let f : ℝ → ℝ := (Ioc l r).indicator (windowBump a h ∘ F)
  have hf : Measurable f := ((windowBump_lipschitz a h).continuous.measurable.comp hF.measurable).indicator
    measurableSet_Ioc
  have hfbound (x : ℝ) : |f x| ≤ h/2 := by
    by_cases hx : x ∈ Ioc l r
    · rw [show f x = windowBump a h (F x) by simp [f, hx], abs_of_nonneg (le_max_left _ _)]
      exact max_le (by positivity) (sub_le_self _ (abs_nonneg _))
    · simpa [f, hx] using (show 0 ≤ h/2 by positivity)
  have hfull (τ : Measure α) :
      (∫ x, g x * f (e x) ∂τ) = ∫ x, g x * windowBump a h (F (e x)) ∂τ :=
    integral_congr_ae (ae_of_all _ fun x => by
      by_cases hx : e x ∈ Ioc l r
      · simp [f, hx]
      · simp [hzero x hx])
  rw [← hfull ρ, ← hfull σ, ← hpair hf hfbound]
  simpa only [f, integral_indicator measurableSet_Ioc, Function.comp_apply] using htent

#print axioms signed_endpoint_fitted_tent_bound

end
end GW.LEANFULLB
