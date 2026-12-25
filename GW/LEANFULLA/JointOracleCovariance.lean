import GW.LEANFULLA.JointOracleMoment

/-! Covariance between increments at distinct fixed targets vanishes on
the row scale of the joint Gaussian limit. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open private scale_pos from GW.LEANJ2.SecondMoment
open private mixed_density_caps from GW.LEANFULLB.MixedBand

/-- The distinct-target covariance tends to zero after multiplication
by the sample size. The checked signed mean limits are enough for centering. -/
theorem tendsto_mixed_distinct_window_covariance {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {y y' : ℝ}
    (hy : y ∈ Ioo 0 1) (hy' : y' ∈ Ioo 0 1) (hyy' : y < y')
    {α : ℝ} (hα : 1/3 < α) (hα' : α < 1)
    {s t u v : ℝ} (hst : s ≤ t) (huv : u ≤ v) (z z' : ℝ) :
    let A := mixedOracleIncrement y α z s t
    let B := mixedOracleIncrement y' α z' u v
    Tendsto (fun n : ℕ => (n : ℝ) * ((∫ c, A n c * B n c ∂cellLaw μ) -
        (∫ c, A n c ∂cellLaw μ) * (∫ c, B n c ∂cellLaw μ))) atTop (𝓝 0) := by
  intro A B
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hμ.1]⟩
  obtain ⟨M, hM, _, _, hcap⟩ := mixed_density_caps hμ
  let d := (y' - y) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr hyy')
  let r := LEANI1.scale
  have hr : Tendsto r atTop (𝓝 0) := by
    have hn := tendsto_natCast_atTop_atTop (R := ℝ)
    exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp
      (hn.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp hn))).inv_tendsto_atTop
  have hsmall (e : ℝ) : ∀ᶠ n : ℕ in atTop, r n * e < d := by
    have h := hr.mul_const e
    rw [zero_mul] at h
    exact h.eventually_lt_const hd
  let K := (1/d)^2 * M * (t-s) * (v-u)
  have hraw : Tendsto (fun n : ℕ => (n : ℝ) * ∫ c, A n c * B n c ∂cellLaw μ) atTop (𝓝 0) := by
    have hrate := LEANG4.centering_scale_vanish.const_mul K
    rw [mul_zero] at hrate
    refine squeeze_zero_norm' ?_ hrate
    filter_upwards [hsmall (t-u), hsmall (z-u), hsmall (t-z'),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1]
      with n horder hx hx' hn
    have hrn : 0 ≤ r n := (scale_pos hn).le
    let a := y + r n * s
    let b := y + r n * t
    let l := y' + r n * u
    let q := y' + r n * v
    let X := mixedMovingOracle y (LEANI1.cutoff α n) (Ioc a b) (fun _ => y + r n * z)
    let Y := mixedMovingOracle y' (LEANI1.cutoff α n) (Ioc l q) (fun _ => y' + r n * z')
    have hab : a ≤ b := add_le_add_left (mul_le_mul_of_nonneg_left hst hrn) _
    have hlq : l ≤ q := add_le_add_left (mul_le_mul_of_nonneg_left huv hrn) _
    dsimp [d] at horder hx hx'
    have hbl : b ≤ l := by
      dsimp [b, l]
      linarith
    have hdx : d ≤ l - (y + r n * z) := by
      dsimp [l, d]
      linarith
    have hdx' : d ≤ y' + r n * z' - b := by
      dsimp [b, d]
      linarith
    have hmoment : (∫ c, |X c * Y c| ∂cellLaw μ) ≤ (1/d)^2 * (M*(b-a)*(q-l)) :=
      mixed_oracle_cross_window_moment hμ hab hlq hbl hd hdx hdx' hM hcap
    have hprod : (fun c => A n c * B n c) = fun c => (r n)^2 * (X c * Y c) := by
      funext c
      change (r n * X c) * (r n * Y c) = _
      ring
    change ‖(n : ℝ) * (∫ c, A n c * B n c ∂cellLaw μ)‖ ≤ K * ((n : ℝ) * (r n)^4)
    rw [hprod, integral_const_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
      abs_mul, abs_of_nonneg (sq_nonneg (r n))]
    calc
      _ ≤ (n : ℝ) * ((r n)^2 * ((1/d)^2 * (M*(b-a)*(q-l)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans hmoment) (sq_nonneg _))
          (Nat.cast_nonneg n)
      _ = _ := by dsimp [K, a, b, l, q]; ring
  have hmean {w : ℝ} (hw : w ∈ Ioo 0 1) {a b : ℝ} (hab : a ≤ b) (z : ℝ) :
      Tendsto (fun n : ℕ => (n : ℝ) * ∫ c, mixedOracleIncrement w α z a b n c ∂cellLaw μ)
        atTop (𝓝 ((2*J (w,w)/3)/2*((b-z)^2-(a-z)^2))) := by
    simpa only [mixedOracleIncrement, integral_const_mul, mul_assoc] using
      tendsto_mixed_retained_oracle_mean hμ hw hα hα' hab z
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hcenter := (((hmean hy hst z).mul (hmean hy' huv z')).mul hinv)
  rw [mul_zero] at hcenter
  have hcen : Tendsto (fun n : ℕ => (n : ℝ) *
      ((∫ c, A n c ∂cellLaw μ) * (∫ c, B n c ∂cellLaw μ))) atTop (𝓝 0) := by
    refine hcenter.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp [A,B]
    field_simp [hn₀]
    ring
  simpa only [mul_sub, sub_zero] using hraw.sub hcen

#print axioms tendsto_mixed_distinct_window_covariance

end GW.LEANFULLA
