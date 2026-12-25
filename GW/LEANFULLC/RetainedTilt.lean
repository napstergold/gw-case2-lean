import GW.LEANFULLC.HolderPropagation

/-! The deterministic bound in (R4) in terms of its score and anchor
errors. -/

open MeasureTheory Set

namespace GW.LEANFULLC

open LEANTILT

theorem holder_signed_retained_tilt {φ e q : ℝ → ℝ}
    {θ L u D M N Δ U A γ j T Banchor Bscore Kq : ℝ}
    (hθ : 0 < θ) (hL : 1 ≤ L) (hΔ : 0 < Δ) (hj : j ≠ 0)
    (hU : 0 ≤ U) (hA : 0 ≤ A) (hγ : 0 < γ) (hB : 0 ≤ Bscore) (hKq : 0 ≤ Kq)
    (hu : Δ/L ≤ u) (hus : u ≤ Δ*L^6)
    (hsS : Δ*L^6 ≤ Real.exp (-(θ*L))) (hSD : 2*Real.exp (-(θ*L)) ≤ D)
    (hclock : -Real.log (Δ*L^6) ≤ L)
    (hφ : LEANANN.RadialBump φ) (he : Measurable e) (hq : Measurable q)
    (hM : ∀ d ∈ Icc (0 : ℝ) D, |e d| ≤ M)
    (hN : ∀ d ∈ Icc (0 : ℝ) D, |q d| ≤ N)
    (heloc : ∀ d ∈ Icc (Δ*L^6) (2*Real.exp (-(θ*L))), |e d| ≤ U)
    (hrow : ∀ d ∈ Icc (Δ*L^6) (Real.exp (-(θ*L))), |q d - j*e d| ≤ A*U*d^γ)
    (hshort : ∀ d ∈ Icc u (Δ*L^6), |q d| ≤ Kq*Δ)
    (hanchor : |radialTilt q D (Real.exp (-(θ*L))) - T| ≤ Banchor)
    (hscore : ∀ s ∈ Icc (Δ*L^6) (Real.exp (-(θ*L))),
      |2*j*Real.log (1/s)*annularAverage φ e D s - radialTilt q D s| ≤ Bscore) :
    let R := A*U*((Real.exp (-(θ*L)))^γ/γ) + |j| *(2*U*Real.log 2)
    |radialTilt q D u - Real.log (1/u)*(T/(θ*L))| ≤
      2*(Banchor+Bscore+R)/θ + 7*(Kq*Δ)*Real.log L + 7 * |T| * Real.log L / (θ*L) := by
  intro R
  let a := θ*L
  let s := Δ*L^6
  let t := -Real.log s
  have hLp := zero_lt_one.trans_le hL
  have ha : 0 < a := mul_pos hθ hLp
  have hs : 0 < s := by dsimp [s]; positivity
  have hexp : Real.exp (-t) = s := by dsimp [t]; rw [neg_neg, Real.exp_log hs]
  have hat : a ≤ t := by
    have hle : Real.exp (-t) ≤ Real.exp (-a) := by rwa [hexp]
    exact neg_le_neg_iff.mp (Real.exp_le_exp.mp hle)
  have hsD : s ≤ D := hsS.trans
    ((show Real.exp (-(θ*L)) ≤ 2*Real.exp (-(θ*L)) by
      linarith [Real.exp_pos (-(θ*L))]).trans hSD)
  have hR : 0 ≤ R := by
    dsimp [R]
    exact add_nonneg (by positivity)
      (mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))))
  have hba : 0 ≤ Banchor := (abs_nonneg _).trans hanchor
  have hp := holder_signed_tilt_at_log_radius ha hat hSD hj hφ he hq hM hN hU hA hγ hB
    (by simpa only [hexp] using heloc) (by simpa only [hexp] using hrow)
    hanchor (by simpa only [hexp] using hscore)
  dsimp only at hp
  rw [hexp] at hp
  have hterm : |radialTilt q D s - Real.log (1/s)*(T/a)| ≤ 2*(Banchor+Bscore+R)/θ := by
    rw [one_div, Real.log_inv]
    exact hp.trans (LEANANN.uniform_clock_bound (add_nonneg (add_nonneg hba hB) hR) hθ hLp hclock)
  exact signed_retained_radius_extension hΔ hL ha hu hus hsD (mul_nonneg hKq hΔ.le)
    hq hN hshort hterm

#print axioms holder_signed_retained_tilt

end GW.LEANFULLC
