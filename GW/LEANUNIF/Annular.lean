import GW.LEANUNIF.Exterior
import GW.LEANANN3.FromBalls

/-! The physical annular score boxes and the folded Volterra estimate
use the same even weight and the same signed population correction. -/

open Set MeasureTheory
open scoped ENNReal

namespace GW.LEANUNIF

open LEANG1 LEANMIX LEANQR LEANTILT

noncomputable section

/-- Restrict the even bump to the chart used by equation (10). Both
forms of the normalized annular average agree for all measurable fits. -/
theorem annularAverage_eq_score_box {F φ : ℝ → ℝ} {y D s M : ℝ}
    (hφ : LEANANN.RadialBump φ) (hF : Measurable F) (hs : 0 < s) (hD : 3*s ≤ D)
    (hM : ∀ v, |v-y| ≤ D → |F v-v| ≤ M) :
    annularAverage φ (foldedError F y) D s =
      (∫ v in Icc (y-3*s) (y+3*s), (F v-v)*φ (|v-y|/s))/s := by
  have hs₀ : 0 ≤ 3*s := by positivity
  let g (d : ℝ) := foldedError F y d * φ (d/s)
  have heq : (∫ d in (0:ℝ)..D, g d) = ∫ d in (0:ℝ)..3*s, g d := by
    rw [intervalIntegral.integral_of_le (hs₀.trans hD), intervalIntegral.integral_of_le hs₀,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    apply ae_of_all
    intro d
    by_cases hd : d ∈ Ioc (0:ℝ) (3*s)
    · have hdD : d ∈ Ioc (0:ℝ) D := ⟨hd.1,hd.2.trans hD⟩
      rw [indicator_of_mem hd, indicator_of_mem hdD]
    · rw [indicator_of_not_mem hd]
      by_cases hdD : d ∈ Ioc (0:ℝ) D
      · rw [indicator_of_mem hdD]
        have hd' : 3*s < d := lt_of_not_ge fun h => hd ⟨hdD.1,h⟩
        have hb : 2 ≤ d/s := (le_div_iff₀ hs).mpr (by linarith)
        simp only [g, hφ.zero_off_band _ (Or.inr hb), mul_zero]
      · rw [indicator_of_not_mem hdD]
  have havg : annularAverage φ (foldedError F y) D s = annularAverage φ (foldedError F y) (3*s) s :=
    congrArg (fun a : ℝ => a/s) heq
  rw [havg, annularAverage_eq_window hφ hF hs₀ (fun v hv => hM v (hv.trans hD)),
    intervalIntegral.integral_of_le (by linarith : y-3*s ≤ y+3*s),
    Measure.restrict_congr_set (Ioc_ae_eq_Icc : Ioc (y-3*s) (y+3*s) =ᵐ[volume] Icc (y-3*s) (y+3*s))]

/-- Feed the physical form of LEANANN3's equation (10) to the anchored
Volterra estimate. The normalized signed result is the population input
of the uniform sampling theorem. The anchor and the equation (10)
bound are required on the specified full range of radii. -/
theorem normalized_tilt_of_anchored_score_boxes {F φ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    {y θ L r b D Δ E K Kq C₀ BLoc B₁ : ℝ}
    (hF : Measurable F) (hJ : Measurable J) (hφ : LEANANN.RadialBump φ)
    (hθ : 0 < θ) (hL : 1 ≤ L) (hr : 0 < r) (hΔ : 0 < Δ) (hE : 0 ≤ E)
    (hK : 0 ≤ K) (hKq : 0 ≤ Kq) (hC₀ : 0 ≤ C₀)
    (hb₀ : Δ / L ≤ b) (hb₁ : b ≤ Δ * L^6) (hsep : Δ*L^6 ≤ Real.exp (-(θ*L)))
    (hD : 3*Real.exp (-(θ*L)) ≤ D) (hclock : -Real.log (Δ*L^6) ≤ L)
    {M : ℝ} (hM : ∀ v, |v-y| ≤ D → |F v-v| ≤ M)
    (hLocal : ∀ v, |v-y| ≤ 2*Real.exp (-(θ*L)) → |F v-v| ≤ Δ)
    (hCap : ∀ v, |v-y| ≤ D → |symmetricRow J y v| ≤ Kq)
    (hrow : ∀ v, |v-y| ≤ D → |symmetricRow J y v - J (y,y)| ≤ K*|v-y|)
    (hBLoc : Δ ≤ BLoc * r * L ^ (1/3 : ℝ))
    (hB₁ : E ≤ B₁ * r * L ^ (1/2 : ℝ))
    (hanchor :
      |radialTilt (foldedRow (symmetricRow J) F y) D (Real.exp (-(θ*L)))| ≤ C₀*(Δ+E))
    (hEq10 : ∀ s ∈ Icc (Δ*L^6) (Real.exp (-(θ*L))),
      |2*J (y,y)*Real.log (1/s)*((∫ v in Icc (y-3*s) (y+3*s), (F v-v)*φ (|v-y|/s))/s) -
        radialTilt (fun d => J (y,y+d)*(F (y+d)-(y+d)) + J (y-d,y)*(F (y-d)-(y-d))) D s| ≤
          C₀*(Δ+E)) :
    |radialTilt (foldedRow (symmetricRow J) F y) D b/(r*L)| ≤
      (2*(C₀+2*K+4*Kq*Real.log 2)/θ+14*Kq) *
        (B₁*L^(-1/2 : ℝ)+BLoc*L^(-2/3 : ℝ)*(1+Real.log L)) := by
  have hy : symmetricRow J y y = J (y,y) := by simp [symmetricRow]
  have hM₁ : Measurable (symmetricRow J y) :=
    hJ.comp ((measurable_const.min measurable_id).prodMk (measurable_const.max measurable_id))
  have hD' : 2*Real.exp (-(θ*L)) ≤ D := by linarith [Real.exp_pos (-(θ*L))]
  have hJyy : |symmetricRow J y y| ≤ Kq := hCap y (by
    rw [sub_self,abs_zero]
    linarith [Real.exp_pos (-(θ*L))])
  apply normalized_fitted_population_tilt hθ hL hr hΔ hE hK hKq hC₀ hJyy
    (show C₀*(Δ+E) ≤ C₀*(Δ+E) from le_rfl) hBLoc hB₁
  apply fitted_population_tilt hF hM₁ hθ hL hΔ hK hKq (by positivity)
    hb₀ hb₁ hsep hD' hclock hφ hM hCap hLocal (fun v hv => by rw [hy]; exact hrow v hv) hanchor
  intro s hs
  have hs₀ : 0 < s := (mul_pos hΔ (pow_pos (zero_lt_one.trans_le hL) _)).trans_le hs.1
  have hsD : 3*s ≤ D := (mul_le_mul_of_nonneg_left hs.2 (by norm_num)).trans hD
  have hsD' : s ≤ D := by linarith
  rw [hy, annularAverage_eq_score_box hφ hF hs₀ hsD hM, folded_tilt_eq_annular J F hs₀.le hsD']
  exact hEq10 s hs

#print axioms annularAverage_eq_score_box
#print axioms normalized_tilt_of_anchored_score_boxes

end
end GW.LEANUNIF
