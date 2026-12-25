import GW.LEANTILT.Population

/-! Integrating a Hölder row increment in the annular transport. -/

open MeasureTheory Set

namespace GW.LEANFULLC

open LEANTILT
open private intervalIntegrable_quotient from GW.LEANTILT.Population

/-- Dividing a Hölder row increment by the radius leaves an integrable
power even when the lower cutoff tends to zero. -/
theorem holder_radial_row_integral {q e : ℝ → ℝ} {s S A Δ γ j : ℝ}
    (hs : 0 < s) (hsS : s ≤ S) (hA : 0 ≤ A) (hΔ : 0 ≤ Δ) (hγ : 0 < γ)
    (hq : IntervalIntegrable (fun d => q d / d) volume s S)
    (he : IntervalIntegrable (fun d => e d / d) volume s S)
    (hrow : ∀ d ∈ Icc s S, |q d - j * e d| ≤ A * Δ * d ^ γ) :
    |(∫ d in s..S, q d / d) - j * (∫ d in s..S, e d / d)| ≤
      A * Δ * (S ^ γ / γ) := by
  have hp : ContinuousOn (fun d : ℝ => d ^ (γ - 1)) (Icc s S) :=
    continuousOn_id.rpow_const fun _ hd => Or.inl (hs.trans_le hd.1).ne'
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hq (he.const_mul j),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hsS).trans ?_
  calc
    _ ≤ ∫ d in s..S, (A * Δ) * d ^ (γ - 1) := by
      apply intervalIntegral.integral_mono_on hsS (hq.sub (he.const_mul j)).norm
        ((hp.intervalIntegrable_of_Icc hsS).const_mul _)
      intro d hd
      have hd₀ := hs.trans_le hd.1
      rw [Real.norm_eq_abs, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hd₀]
      calc
        _ ≤ (A * Δ * d ^ γ) / d := div_le_div_of_nonneg_right (hrow d hd) hd₀.le
        _ = _ := by rw [mul_div_assoc, Real.rpow_sub_one hd₀.ne']
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), sub_add_cancel]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg hs.le _)) hγ.le)
        (mul_nonneg hA hΔ)

/-- Compare the sharp moment of the actual density with the integrated
annular average. First freeze the row, then apply the sharp cutoff
comparison to the frozen kernel. -/
theorem holder_sharp_radial_transport {φ e q : ℝ → ℝ} {s S D M N Δ A γ j : ℝ}
    (hs : 0 < s) (hsS : s ≤ S) (hSD : 2 * S ≤ D)
    (hφ : LEANANN.RadialBump φ) (he : Measurable e) (hq : Measurable q)
    (hM : ∀ d ∈ Icc (0 : ℝ) D, |e d| ≤ M)
    (hN : ∀ d ∈ Icc (0 : ℝ) D, |q d| ≤ N)
    (hΔ : 0 ≤ Δ) (hA : 0 ≤ A) (hγ : 0 < γ)
    (heloc : ∀ d ∈ Icc s (2 * S), |e d| ≤ Δ)
    (hrow : ∀ d ∈ Icc s S, |q d - j * e d| ≤ A * Δ * d ^ γ) :
    |radialTilt q D s - radialTilt q D S -
      2 * j * (∫ u in s..S, annularAverage φ e D u / u)| ≤
      A * Δ * (S ^ γ / γ) + |j| * (2 * Δ * Real.log 2) := by
  let q₀ (d : ℝ) := j * e d
  have hS := hs.trans_le hsS
  have hD : S ≤ D := by linarith
  have hq₀ : Measurable q₀ := he.const_mul j
  have hN₀ (d : ℝ) (hd : d ∈ Icc (0 : ℝ) D) : |q₀ d| ≤ |j| * M := by
    rw [show q₀ d = j * e d from rfl, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM d hd) (abs_nonneg _)
  have hqint := intervalIntegrable_quotient hq hN hs hsS hD
  have heint := intervalIntegrable_quotient he hM hs hsS hD
  have hsplit {p : ℝ → ℝ} {B : ℝ} (hp : Measurable p)
      (hB : ∀ d ∈ Icc (0 : ℝ) D, |p d| ≤ B) :
      radialTilt p D s - radialTilt p D S = ∫ d in s..S, p d / d := by
    unfold radialTilt
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_quotient hp hB hs hsS hD)
      (intervalIntegrable_quotient hp hB hS hD le_rfl), add_sub_cancel_right]
  have hfreeze := holder_radial_row_integral hs hsS hA hΔ hγ hqint heint hrow
  have hsplit₀ : radialTilt q₀ D s - radialTilt q₀ D S = j * ∫ d in s..S, e d / d := by
    rw [hsplit hq₀ hN₀, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun d _ => mul_div_assoc _ _ _
  have hcut := sharp_radial_transport (J₀ := j) (K := 0) hs hsS hSD hφ he hq₀ hM hN₀ hΔ
    le_rfl heloc (fun d _ => by simp [q₀])
  simp only [zero_mul, zero_add] at hcut
  rw [show radialTilt q D s - radialTilt q D S -
      2 * j * (∫ u in s..S, annularAverage φ e D u / u) =
      ((radialTilt q D s - radialTilt q D S) -
        (radialTilt q₀ D s - radialTilt q₀ D S)) +
      (radialTilt q₀ D s - radialTilt q₀ D S -
        2 * j * (∫ u in s..S, annularAverage φ e D u / u)) by ring]
  have hfirst :
      |(radialTilt q D s - radialTilt q D S) -
        (radialTilt q₀ D s - radialTilt q₀ D S)| ≤ A * Δ * (S ^ γ / γ) := by
    rw [hsplit hq hN, hsplit₀]
    exact hfreeze
  exact (abs_add_le _ _).trans (add_le_add hfirst hcut)

#print axioms holder_radial_row_integral
#print axioms holder_sharp_radial_transport

end GW.LEANFULLC
