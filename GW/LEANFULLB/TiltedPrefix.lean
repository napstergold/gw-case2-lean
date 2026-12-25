import GW.LEANFULLB.PoissonPrefix
import GW.LEANFULLB.WindowSuccess

/-! A tilted prefix event has a lower probability under the original
marked Poisson law when the two variance budgets hold. -/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GW.LEANFULLB

open GW.KMONL_5B

variable {α : Type*} [MeasurableSpace α]

/-- Combine the weighted prefix maximal inequality with the exponential
likelihood cutoff. The event uses tilted centering under both measures. -/
theorem exponential_tilt_weighted_prefix_success (μ : Measure α) [IsFiniteMeasure μ]
    {e g ℓ : α → ℝ} (he : Measurable e) (hg : Measurable g) (hℓ : Measurable ℓ)
    (hsmall : ∀ x, |ℓ x| ≤ 1/4) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x, |g x| ≤ B)
    {a b : ℝ} (hab : a ≤ b) {ε : ℝ≥0} (hε : ε ≠ 0) {S A : ℝ}
    (hS : (∫ x, ℓ x ^ 2 ∂μ) ≤ S) (hA : 0 < A)
    (hcut : ENNReal.ofReal (24*S / A^2) ≤ 1/4)
    (hprefix : let ν := μ.withDensity (fun x => ENNReal.ofReal (Real.exp (ℓ x)))
      ENNReal.ofReal (∫ x in e ⁻¹' Icc a b, g x ^ 2 ∂ν) / (ε : ℝ≥0∞)^2 ≤ 1/4) :
    let ν := μ.withDensity (fun x => ENNReal.ofReal (Real.exp (ℓ x)))
    ENNReal.ofReal (Real.exp (-(4*S + A))) * (1/2) ≤
      intensityPoisson μ {w | ∀ t ∈ Icc a b, |weightedPrefix ν e g a t w| ≤ ε} := by
  dsimp only at hprefix ⊢
  let ν := μ.withDensity (fun x => ENNReal.ofReal (Real.exp (ℓ x)))
  have hν : ν ≤ ENNReal.ofReal (Real.exp (1/4)) • μ := by
    rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (hsmall x))))
  letI : IsFiniteMeasure (ENNReal.ofReal (Real.exp (1/4)) • μ) :=
    μ.smul_finite ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hν
  let failure := {w | ∃ t ∈ Icc a b, (ε : ℝ) < |weightedPrefix ν e g a t w|}
  have hmeas : MeasurableSet failure := measurableSet_weightedPrefix_failure ν he hg hB hbound hab ε
  have hfail : intensityPoisson ν failure ≤ 1/4 :=
    (weightedPrefix_maximal ν he hg hB hbound hab hε).trans hprefix
  have hsuccess := exponential_tilt_window_success μ hℓ hsmall hmeas.compl hS hA hcut
    (by simpa only [compl_compl] using hfail)
  have heq : failureᶜ = {w | ∀ t ∈ Icc a b, |weightedPrefix ν e g a t w| ≤ ε} := by
    ext w
    simp only [failure, mem_compl_iff, mem_setOf_eq, not_exists, not_and, not_lt]
  simpa only [heq] using hsuccess

#print axioms exponential_tilt_weighted_prefix_success

end GW.LEANFULLB
