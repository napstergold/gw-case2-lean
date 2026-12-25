import GW.LEANANN.Population
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! The logarithmic coefficient of the annular score under a local
Hölder modulus. -/

open MeasureTheory Set
open scoped Interval

namespace GW.LEANFULLC

/-- The diagonal row replacement has a bounded integral because
the density increment divided by the distance is integrable. -/
theorem frozen_log_coefficient_holder {k : ℝ → ℝ} {j s D A γ : ℝ}
    (hs : 0 < s) (hD : 8 * s ≤ D) (hA : 0 ≤ A) (hγ : 0 < γ)
    (hk : IntervalIntegrable (fun d => k d / d) volume (8 * s) D)
    (hrow : ∀ d ∈ Icc (8 * s) D, |k d - 2 * j| ≤ A * d ^ γ) :
    |LEANTILT.radialTilt k D (8 * s) - 2 * j * Real.log (1 / s)| ≤
      A * (D ^ γ / γ) + |2 * j * Real.log (D / 8)| := by
  have hs₈ : 0 < 8 * s := by positivity
  have hD₀ : 0 < D := hs₈.trans_le hD
  have hc : ContinuousOn (fun d : ℝ => d⁻¹) (Icc (8 * s) D) :=
    continuousOn_id.inv₀ fun _ hd => (hs₈.trans_le hd.1).ne'
  have hconstant : IntervalIntegrable (fun d : ℝ => 2 * j * d⁻¹) volume (8 * s) D :=
    (hc.intervalIntegrable_of_Icc hD).const_mul (2 * j)
  have hp : ContinuousOn (fun d : ℝ => d ^ (γ - 1)) (Icc (8 * s) D) :=
    continuousOn_id.rpow_const fun _ hd => Or.inl (hs₈.trans_le hd.1).ne'
  have hnorm : |∫ d in (8 * s)..D, k d / d - 2 * j * d⁻¹| ≤
      ∫ d in (8 * s)..D, A * d ^ (γ - 1) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hD).trans ?_
    apply intervalIntegral.integral_mono_on hD (hk.sub hconstant).norm
      ((hp.intervalIntegrable_of_Icc hD).const_mul A)
    intro d hd
    have hd₀ := hs₈.trans_le hd.1
    rw [Real.norm_eq_abs, show k d / d - 2 * j * d⁻¹ = (k d - 2 * j) / d by ring,
      abs_div, abs_of_pos hd₀]
    calc
      _ ≤ (A * d ^ γ) / d := div_le_div_of_nonneg_right (hrow d hd) hd₀.le
      _ = A * d ^ (γ - 1) := by rw [mul_div_assoc, Real.rpow_sub_one hd₀.ne']
  have hpower : (∫ d in (8 * s)..D, A * d ^ (γ - 1)) ≤ A * (D ^ γ / γ) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg hs₈.le _)) hγ.le) hA
  have hlog : Real.log (D / (8 * s)) = Real.log (D / 8) + Real.log (1 / s) := by
    rw [show D / (8 * s) = (D / 8) * (1 / s) by ring]
    exact Real.log_mul (by positivity : D / 8 ≠ 0) (by positivity : 1 / s ≠ 0)
  have hsplit : LEANTILT.radialTilt k D (8 * s) - 2 * j * Real.log (1 / s) =
      (∫ d in (8 * s)..D, k d / d - 2 * j * d⁻¹) + 2 * j * Real.log (D / 8) := by
    rw [intervalIntegral.integral_sub hk hconstant, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hs₈ hD₀, hlog]
    unfold LEANTILT.radialTilt
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add_right (hnorm.trans hpower) _)

open private frozen_side from GW.LEANANN.Population

/-- The normalization of the frozen charts needs a bound on the integrated
coefficient. A Hölder bound on the two rows suffices for that bound. -/
theorem folded_frozen_annular_score_holder
    (window : Set ℝ) {φ e k₁ k₂ e₁ e₂ : ℝ → ℝ} {s D j A γ M Δ : ℝ}
    (hs : 0 < s) (hD : 8 * s ≤ D) (hA : 0 ≤ A) (hγ : 0 < γ)
    (hφ : IntegrableOn φ window) (heφ : IntegrableOn (fun t => e t * φ t) window)
    (hnorm : ∫ t in window, φ t = s)
    (havg : |(∫ t in window, e t * φ t) / s| ≤ Δ)
    (hk₁ : IntervalIntegrable (fun d => k₁ d / d) volume (8 * s) D)
    (hk₂ : IntervalIntegrable (fun d => k₂ d / d) volume (8 * s) D)
    (he₁ : IntervalIntegrable (fun d => (k₁ d / d) * e₁ d) volume (8 * s) D)
    (he₂ : IntervalIntegrable (fun d => (k₂ d / d) * e₂ d) volume (8 * s) D)
    (hcut : IntervalIntegrable (fun d => (k₁ d * e₁ d + k₂ d * e₂ d) / d) volume s (8 * s))
    (hcutBound : ∀ d ∈ Icc s (8 * s), |k₁ d * e₁ d + k₂ d * e₂ d| ≤ M)
    (hrow : ∀ d ∈ Icc (8 * s) D, |k₁ d + k₂ d - 2 * j| ≤ A * d ^ γ) :
    let avg := (∫ t in window, e t * φ t) / s
    let frozen := ((∫ t in window, ∫ d in Ioc (8 * s) D, (k₁ d / d) * (e t - e₁ d) * φ t) +
      (∫ t in window, ∫ d in Ioc (8 * s) D, (k₂ d / d) * (e t - e₂ d) * φ t)) / s
    |2 * j * Real.log (1 / s) * avg -
      LEANTILT.radialTilt (fun d => k₁ d * e₁ d + k₂ d * e₂ d) D s - frozen| ≤
      (A * (D ^ γ / γ) + |2 * j * Real.log (D / 8)|) * Δ + M * Real.log 8 := by
  intro avg frozen
  let k := fun d => k₁ d + k₂ d
  let q := fun d => k₁ d * e₁ d + k₂ d * e₂ d
  have hk_eq (d : ℝ) : k d / d = k₁ d / d + k₂ d / d := add_div _ _ _
  have hq_eq (d : ℝ) : q d / d = (k₁ d / d) * e₁ d + (k₂ d / d) * e₂ d := by
    dsimp [q]
    ring
  have hk : IntervalIntegrable (fun d => k d / d) volume (8 * s) D := by
    simp_rw [hk_eq]
    exact hk₁.add hk₂
  have hq : IntervalIntegrable (fun d => q d / d) volume (8 * s) D := by
    simp_rw [hq_eq]
    exact he₁.add he₂
  have hfactor₁ := frozen_side hφ heφ hk₁.1 he₁.1 hnorm hs.ne'
  have hfactor₂ := frozen_side hφ heφ hk₂.1 he₂.1 hnorm hs.ne'
  have hfrozen : frozen = avg * LEANTILT.radialTilt k D (8 * s) - LEANTILT.radialTilt q D (8 * s) := by
    unfold frozen LEANTILT.radialTilt
    rw [add_div, hfactor₁, hfactor₂]
    simp_rw [hk_eq, hq_eq]
    rw [intervalIntegral.integral_add hk₁ hk₂, intervalIntegral.integral_add he₁ he₂]
    simp only [intervalIntegral.integral_of_le hD, avg]
    ring
  have hcoeff := frozen_log_coefficient_holder hs hD hA hγ hk hrow
  have hband := LEANTILT2.annular_cutoff_error hs hcut hq hcutBound
  change |2 * j * Real.log (1 / s) * avg - LEANTILT.radialTilt q D s - frozen| ≤ _
  rw [hfrozen, show 2 * j * Real.log (1 / s) * avg - LEANTILT.radialTilt q D s -
      (avg * LEANTILT.radialTilt k D (8 * s) - LEANTILT.radialTilt q D (8 * s)) =
      (2 * j * Real.log (1 / s) - LEANTILT.radialTilt k D (8 * s)) * avg +
      (LEANTILT.radialTilt q D (8 * s) - LEANTILT.radialTilt q D s) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ hband)
  rw [abs_mul, abs_sub_comm]
  exact mul_le_mul hcoeff havg (abs_nonneg _) ((abs_nonneg _).trans hcoeff)

/-- Assemble equation (S.10) once the actual score has been split into
the complementary term and the two oriented charts. The integrated
Hölder coefficient replaces the smooth diagonal estimate. -/
theorem equation10_of_holder_chart_bounds
    (W : Set ℝ) {φ e k₁ k₂ e₁ e₂ : ℝ → ℝ}
    {s D j A γ M Δ pop residual fit₁ fit₂ Bpop Bnear B₁ B₂ : ℝ}
    (hs : 0 < s) (hD : 8 * s ≤ D) (hA : 0 ≤ A) (hγ : 0 < γ)
    (hφ : IntegrableOn φ W) (heφ : IntegrableOn (fun t => e t * φ t) W)
    (hnorm : ∫ t in W, φ t = s)
    (havg : |(∫ t in W, e t * φ t) / s| ≤ Δ)
    (hk₁ : IntervalIntegrable (fun d => k₁ d / d) volume (8 * s) D)
    (hk₂ : IntervalIntegrable (fun d => k₂ d / d) volume (8 * s) D)
    (he₁ : IntervalIntegrable (fun d => (k₁ d / d) * e₁ d) volume (8 * s) D)
    (he₂ : IntervalIntegrable (fun d => (k₂ d / d) * e₂ d) volume (8 * s) D)
    (hcut : IntervalIntegrable (fun d => (k₁ d * e₁ d + k₂ d * e₂ d) / d) volume s (8 * s))
    (hcutBound : ∀ d ∈ Icc s (8 * s), |k₁ d * e₁ d + k₂ d * e₂ d| ≤ M)
    (hrow : ∀ d ∈ Icc (8 * s) D, |k₁ d + k₂ d - 2 * j| ≤ A * d ^ γ)
    (hdecomp : pop = residual + (fit₁ + fit₂))
    (hpop : |pop / s| ≤ Bpop) (hresidual : |residual / s| ≤ Bnear)
    (hR : |(fit₁ - ∫ t in W, ∫ d in Ioc (8 * s) D, (k₁ d / d) * (e t - e₁ d) * φ t) / s| ≤ B₁)
    (hL : |(fit₂ - ∫ t in W, ∫ d in Ioc (8 * s) D, (k₂ d / d) * (e t - e₂ d) * φ t) / s| ≤ B₂) :
    |2 * j * Real.log (1 / s) * ((∫ t in W, e t * φ t) / s) -
      LEANTILT.radialTilt (fun d => k₁ d * e₁ d + k₂ d * e₂ d) D s| ≤
      Bpop + Bnear + B₁ + B₂ +
        ((A * (D ^ γ / γ) + |2 * j * Real.log (D / 8)|) * Δ + M * Real.log 8) := by
  let avg := (∫ t in W, e t * φ t) / s
  let f₁ := ∫ t in W, ∫ d in Ioc (8 * s) D, (k₁ d / d) * (e t - e₁ d) * φ t
  let f₂ := ∫ t in W, ∫ d in Ioc (8 * s) D, (k₂ d / d) * (e t - e₂ d) * φ t
  let target := 2 * j * Real.log (1 / s) * avg -
    LEANTILT.radialTilt (fun d => k₁ d * e₁ d + k₂ d * e₂ d) D s
  have hfrozen := folded_frozen_annular_score_holder W hs hD hA hγ hφ heφ hnorm havg
    hk₁ hk₂ he₁ he₂ hcut hcutBound hrow
  change |target - (f₁ + f₂) / s| ≤ _ at hfrozen
  have hR' : |(f₁ - fit₁) / s| ≤ B₁ := by rwa [← neg_sub, neg_div, abs_neg]
  have hL' : |(f₂ - fit₂) / s| ≤ B₂ := by rwa [← neg_sub, neg_div, abs_neg]
  have hres' : |-residual / s| ≤ Bnear := by rwa [neg_div, abs_neg]
  change |target| ≤ _
  rw [show target = ((pop / s + (-residual / s)) + (f₁ - fit₁) / s) +
      (f₂ - fit₂) / s + (target - (f₁ + f₂) / s) by rw [hdecomp]; ring]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add hpop hres')) hR')) hL')) hfrozen)

#print axioms frozen_log_coefficient_holder
#print axioms folded_frozen_annular_score_holder
#print axioms equation10_of_holder_chart_bounds

end GW.LEANFULLC
