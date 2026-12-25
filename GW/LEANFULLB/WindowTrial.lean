import GW.LEANFULLB.TiltedPrefix
import GW.LEANFULLB.WindowScales

/-! The probability of a successful window on the scales in ESM S8. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace GW.LEANFULLB

open GW.KMONL_5B

/-- The two model variance estimates and a bound on the log tilt give a
uniform success probability for a retained Poisson window. -/
theorem eventually_window_trial_success {α : Type*} [MeasurableSpace α]
    {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (C₀ C₁ : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let h := ε * cubeRate n
      let L := Real.log n
      let H := (n : ℝ) * h ^ 3 * L
      let cut := κ * n * h ^ 2 * L
      ∀ (μ : Measure α) [IsFiniteMeasure μ] {e g ℓ : α → ℝ},
        Measurable e → Measurable g → Measurable ℓ → (∀ x, |ℓ x| ≤ 1/4) →
        ∀ {B : ℝ}, 0 ≤ B → (∀ x, |g x| ≤ B) → ∀ {a b : ℝ}, a ≤ b →
        (∫ x, ℓ x ^ 2 ∂μ) ≤ C₀ * H →
        let ν := μ.withDensity (fun x => ENNReal.ofReal (Real.exp (ℓ x)))
        (∫ x in e ⁻¹' Icc a b, g x ^ 2 ∂ν) ≤ C₁ * n * h * L →
        ENNReal.ofReal (Real.exp (-((4*C₀+1)*ε^3) * L)) * (1/2) ≤
          intensityPoisson μ {w | ∀ t ∈ Icc a b, |weightedPrefix ν e g a t w| ≤ cut} := by
  filter_upwards [eventually_window_quarter_budgets hε hκ C₀ C₁, eventually_gt_atTop (0 : ℕ)]
    with n hbud hn
  dsimp only at hbud ⊢
  let h := ε * cubeRate n
  let H := (n : ℝ) * h ^ 3 * Real.log n
  let cut := κ * n * h ^ 2 * Real.log n
  obtain ⟨hH, hcut, hbudget₀, hbudget₁⟩ := hbud
  let cut' : ℝ≥0 := ⟨cut, hcut.le⟩
  have hcut' : cut' ≠ 0 := fun he => hcut.ne' (congrArg NNReal.toReal he)
  intro μ inst e g ℓ he hg hℓ hsmall B hB hbound a b hab hv₀ hv₁
  have hsuccess := exponential_tilt_weighted_prefix_success μ he hg hℓ hsmall hB hbound
    hab (ε := cut') hcut' hv₀ hH hbudget₀ (by
      dsimp only
      rw [ENNReal.coe_nnreal_eq cut']
      exact (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hv₁) _).trans hbudget₁)
  have hEq : -(4 * (C₀ * H) + H) = -((4*C₀+1)*ε^3) * Real.log n := by
    dsimp only [H, h]
    rw [window_cube_normalization hn]
    ring
  change ENNReal.ofReal (Real.exp (-(4 * (C₀ * H) + H))) * (1/2) ≤ _ at hsuccess
  rwa [hEq] at hsuccess

#print axioms eventually_window_trial_success

end GW.LEANFULLB
