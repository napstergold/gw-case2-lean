import GW.LEANFULLC.HolderTransport
import GW.LEANFULLC.SignedVolterra

/-! Carry the signed starting integral through the annular interval and
down to the smaller cutoffs of (R4). -/

open MeasureTheory Set

namespace GW.LEANFULLC

open LEANTILT
open private continuousOn_annularAverage continuousOn_clampedTilt intervalIntegrable_quotient from GW.LEANTILT.Population

/-- Propagation across the annular scales with an explicit signed anchor
and a Hölder bound on the radial row replacement. -/
theorem holder_signed_tilt_at_log_radius {φ e q : ℝ → ℝ}
    {a t D M N Δ A γ j T Banchor Bscore : ℝ}
    (ha : 0 < a) (hat : a ≤ t)
    (hSD : 2 * Real.exp (-a) ≤ D) (hj : j ≠ 0)
    (hφ : LEANANN.RadialBump φ) (he : Measurable e) (hq : Measurable q)
    (hM : ∀ d ∈ Icc (0 : ℝ) D, |e d| ≤ M)
    (hN : ∀ d ∈ Icc (0 : ℝ) D, |q d| ≤ N)
    (hΔ : 0 ≤ Δ) (hA : 0 ≤ A) (hγ : 0 < γ) (hB : 0 ≤ Bscore)
    (heloc : ∀ d ∈ Icc (Real.exp (-t)) (2 * Real.exp (-a)), |e d| ≤ Δ)
    (hrow : ∀ d ∈ Icc (Real.exp (-t)) (Real.exp (-a)),
      |q d - j * e d| ≤ A * Δ * d ^ γ)
    (hanchor : |radialTilt q D (Real.exp (-a)) - T| ≤ Banchor)
    (hscore : ∀ u ∈ Icc (Real.exp (-t)) (Real.exp (-a)),
      |2 * j * Real.log (1 / u) * annularAverage φ e D u - radialTilt q D u| ≤ Bscore) :
    let R := A * Δ * ((Real.exp (-a)) ^ γ / γ) + |j| * (2 * Δ * Real.log 2)
    |radialTilt q D (Real.exp (-t)) - t * (T / a)| ≤
      (Banchor + Bscore + R) * (2 * t / a - 1) := by
  intro R
  let S := Real.exp (-a)
  let r := Real.exp (-t)
  let Q (v : ℝ) := radialTilt q D (max r (min (Real.exp (-v)) D))
  let G (v : ℝ) := annularAverage φ e D (Real.exp (-v))
  have hrS : r ≤ S := Real.exp_le_exp.mpr (neg_le_neg hat)
  have hS : 0 < S := Real.exp_pos _
  have hr : 0 < r := Real.exp_pos _
  have hSD' : S ≤ D := by linarith
  have hR : 0 ≤ R := by
    dsimp [R]
    exact add_nonneg (by positivity)
      (mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))))
  have hBanchor : 0 ≤ Banchor := (abs_nonneg _).trans hanchor
  have hf : Continuous (fun v : ℝ => Real.exp (-v)) := Real.continuous_exp.comp continuous_neg
  have hfpos : MapsTo (fun v : ℝ => Real.exp (-v)) (Icc a t) (Ioi 0) :=
    fun v _ => Real.exp_pos (-v)
  have hQ : ContinuousOn Q (Icc a t) :=
    (continuousOn_clampedTilt hr (hrS.trans hSD') hq hN).comp hf.continuousOn hfpos
  have hg := continuousOn_annularAverage (hS.le.trans hSD') hφ he hM
  have hG : ContinuousOn G (Icc a t) := hg.comp hf.continuousOn hfpos
  have hfband (v : ℝ) (hv : v ∈ Icc a t) : Real.exp (-v) ∈ Icc r S :=
    ⟨Real.exp_le_exp.mpr (neg_le_neg hv.2), Real.exp_le_exp.mpr (neg_le_neg hv.1)⟩
  have hQeq (v : ℝ) (hv : v ∈ Icc a t) : Q v = radialTilt q D (Real.exp (-v)) := by
    obtain ⟨hl,hu⟩ := hfband v hv
    unfold Q
    rw [min_eq_left (hu.trans hSD'), max_eq_right hl]
  have hQa := hQeq a ⟨le_rfl,hat⟩
  have hQt := hQeq t ⟨hat,le_rfl⟩
  have hbase : |Q a - T| ≤ Banchor + Bscore + R - R := by rw [hQa]; linarith
  have hsc (v : ℝ) (hv : v ∈ Icc a t) : |2 * j * v * G v - Q v| ≤ Bscore := by
    rw [hQeq v hv]
    simpa only [G, one_div, Real.log_inv, Real.log_exp, neg_neg] using
      hscore _ (hfband v hv)
  have htr (v : ℝ) (hv : v ∈ Icc a t) :
      |Q v - Q a - ∫ w in a..v, 2 * j * G w| ≤ R := by
    rw [hQeq v hv, hQa, intervalIntegral.integral_const_mul,
      ← LEANANN.log_radius_substitution hg]
    have hv' := hfband v hv
    exact holder_sharp_radial_transport (hr.trans_le hv'.1) hv'.2 hSD hφ he hq hM hN hΔ hA hγ
      (fun d hd => heloc d ⟨hv'.1.trans hd.1, hd.2⟩)
      (fun d hd => hrow d ⟨hv'.1.trans hd.1, hd.2⟩)
  have h := signed_annular_propagation ha hat hj hQ hG hbase
    (show Bscore ≤ Banchor + Bscore + R by linarith) hsc htr t ⟨hat,le_rfl⟩
  rw [hQt] at h
  exact h

/-- Extend a signed annular estimate over the factor of at most `L^7`
between the last annular radius and the smaller prefix cutoff. -/
theorem signed_retained_radius_extension {q : ℝ → ℝ} {u D Δ L M N a T U : ℝ}
    (hΔ : 0 < Δ) (hL : 1 ≤ L) (ha : 0 < a) (hu : Δ/L ≤ u)
    (hus : u ≤ Δ*L^6) (hsD : Δ*L^6 ≤ D)
    (hM : 0 ≤ M) (hq : Measurable q)
    (hN : ∀ d ∈ Icc (0 : ℝ) D, |q d| ≤ N)
    (hshort : ∀ d ∈ Icc u (Δ*L^6), |q d| ≤ M)
    (hscore : |radialTilt q D (Δ*L^6) - Real.log (1/(Δ*L^6))*(T/a)| ≤ U) :
    |radialTilt q D u - Real.log (1/u)*(T/a)| ≤
      U + 7*M*Real.log L + 7 * |T| * Real.log L / a := by
  let s := Δ*L^6
  have hLp : 0 < L := by linarith
  have hu₀ : 0 < u := (div_pos hΔ hLp).trans_le hu
  have hs₀ : 0 < s := hu₀.trans_le hus
  have hsplit : radialTilt q D u - radialTilt q D s = ∫ d in u..s, q d/d := by
    unfold radialTilt
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_quotient hq hN hu₀ hus hsD)
      (intervalIntegrable_quotient hq hN hs₀ hsD le_rfl), add_sub_cancel_right]
  have hband := LEANANN.retained_radius_extension hΔ hL hu hus hM hshort
  have hratio : s/u ≤ L^7 := by
    apply (div_le_iff₀ hu₀).2
    calc
      s = L^7*(Δ/L) := by dsimp [s]; field_simp; ring
      _ ≤ L^7*u := mul_le_mul_of_nonneg_left hu (by positivity)
  have hlog := Real.log_le_log (div_pos hs₀ hu₀) hratio
  rw [Real.log_pow] at hlog
  have hdiff : Real.log (1/u) - Real.log (1/s) = Real.log (s/u) := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_div hs₀.ne' hu₀.ne']
    ring
  have hres : |(Real.log (1/u) - Real.log (1/s))*(T/a)| ≤ 7 * |T| * Real.log L / a := by
    rw [abs_mul, hdiff, abs_of_nonneg (Real.log_nonneg ((one_le_div hu₀).2 hus)),
      abs_div, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_right hlog (div_nonneg (abs_nonneg _) ha.le)).trans_eq (by ring)
  rw [show radialTilt q D u - Real.log (1/u)*(T/a) =
    (radialTilt q D s - Real.log (1/s)*(T/a)) + (radialTilt q D u - radialTilt q D s) -
      (Real.log (1/u) - Real.log (1/s))*(T/a) by ring, hsplit]
  exact (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hscore hband)) hres)

#print axioms holder_signed_tilt_at_log_radius
#print axioms signed_retained_radius_extension

end GW.LEANFULLC
