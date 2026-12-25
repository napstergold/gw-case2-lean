import GW.LEANFULLC.CombPopulationLink
import GW.LEANANCH2.Fubini

/-! Apply (R3) to smooth tests using the same visit-law score as (S10.5). -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANJ4A LEANK1B LEANFBALL LEANINT9

open private marked_to_triangle triangle_measurable from GW.LEANANCH2.Fubini

private theorem comb_marked_score_eq (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hJ₀ : ∀ z, 0 ≤ J z)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {F φ : ℝ → ℝ} (hF : ValidCDF F) (hφ : ContDiff ℝ 1 φ)
    (h₀ : φ 0 = 0) (h₁ : φ 1 = 0) {M : ℝ}
    (hb : ∀ x ∈ Icc (0:ℝ) 1, |deriv φ x| ≤ M) :
    (∫ o, (LEANH1.density F o - LEANH1.density id o) *
      weakScore (dividedDifference (deriv φ)) id (reduce o) ∂observationBase μ) =
      ∫ z, combVisitScore (fun x => F x-x) φ z ∂originalDesign 0 1 J := by
  have hg : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  rw [marked_to_triangle μ hJ hJ₀ hμ hF hg hb, originalDesign,
    integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp hJ)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply setIntegral_congr_fun triangle_measurable
  intro z hz
  have hx : z.1 ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hz.1
  have hy : z.2 ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hz.2.1
  have hs {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb' : b ∈ Icc (0:ℝ) 1)
      (hne : b-a ≠ 0) : dividedDifference (deriv φ) a b = (φ b-φ a)/(b-a) :=
    (eq_div_iff hne).2 (by rw [mul_comm]; exact (dividedDifference_secant hg
      (fun x _ => (hφ.differentiable (by norm_num) x).hasDerivAt) ha hb').symm)
  dsimp only [Function.comp_apply]
  rw [hs (by simp) hx (by simpa using hz.1.1.ne'),hs hx hy (sub_ne_zero.mpr hz.2.2.ne'),
    hs hy (by simp) (sub_ne_zero.mpr hz.2.1.2.ne'),h₀,h₁]
  simp only [sub_zero,zero_sub,smul_eq_mul,ENNReal.toReal_ofReal (hJ₀ z),
    combVisitScore,combLinearLinkScore,div_eq_mul_inv]
  ring

/-- The weak score estimate from the ordinary likelihood, expressed as
a population integral over the ordered visit pairs. -/
theorem comb_visit_score_r3 (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hJ₀ : ∀ z, 0 ≤ J z)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {n : ℕ} (hn : 2 ≤ n) {row : Sample n} (hrect : RectangleCounts μ row)
    {F φ : ℝ → ℝ} (hF : F ∈ fits row) {E T : ℝ}
    (hE : weightedError (twoVisitDesign μ) F ≤ E) (hφ : ContDiff ℝ 3 φ)
    (h₀ : φ 0 = 0) (h₁ : φ 1 = 0) (hT : 0 ≤ T)
    (hder : ∀ j ≤ 3, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv j φ x| ≤ T) :
    |∫ z, combVisitScore (fun x => F x-x) φ z ∂originalDesign 0 1 J| ≤
      2571*T*(E^2 + (n:ℝ)^(-1/2:ℝ)*(Real.log n)^(1/2:ℝ)) := by
  have hb (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |deriv φ x| ≤ T := by
    simpa only [iteratedDeriv_one] using hder 1 (by norm_num) x hx
  rw [← comb_marked_score_eq μ hJ hJ₀ hμ hF.1 (hφ.of_le (by norm_num)) h₀ h₁ hb]
  exact compact_marked_weak_score_of_fitting μ hn hrect hF hE hφ h₀ h₁ hT hder

end GW.LEANFULLC
