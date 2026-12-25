import GW.LEANFULLC.DistantRows

/-! A local marginal floor converts the weighted fitting ball into the
two radial energy bounds used by the annular score. -/

open MeasureTheory Set

namespace GW.LEANFULLC

open LEANFBALL LEANG1 LEANJ4A LEANMIX LEANUNIF

/-- The unweighted energy bound only needs a marginal floor on the
interval being integrated. -/
theorem interval_energy_of_local_floor
    (μ : Measure (Schedule 1)) {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J) {K E c l u : ℝ} (hK : 0 ≤ K)
    (hcap : ∀ p ∈ closedTriangle, J p ≤ K)
    {F : ℝ → ℝ} (hF : ValidCDF F) (hE : weightedError (twoVisitDesign μ) F ≤ E)
    (hc : 0 < c) (hlu : l ≤ u) (hinside : Ioc l u ⊆ Ioo 0 1)
    (hfloor : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioc l u), c ≤ visitWeight J x) :
    Real.sqrt (∫ x in l..u, (F x - x)^2) ≤ E / Real.sqrt c := by
  let V := (volume : Measure ℝ).restrict (Ioo 0 1)
  let U := (volume : Measure ℝ).restrict (Ioc l u)
  let e (x : ℝ) := F x - x
  let w (x : ℝ) := e x * Real.sqrt (visitWeight J x)
  have hUV : U ≤ V := Measure.restrict_mono hinside le_rfl
  obtain ⟨hw, hnorm⟩ := remote_energy_of_weighted_ball μ hJ hμ hK hcap hF hE
  change MemLp w 2 V at hw
  change Real.sqrt (∫ x, w x ^ 2 ∂V) ≤ E at hnorm
  have hw₂ : Integrable (fun x => w x ^ 2) V :=
    (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).1 hw
  have he₂ : Integrable (fun x => e x ^ 2) U := by
    haveI : IsFiniteMeasure U := ⟨by
      change (volume.restrict (Ioc l u)) univ < ⊤
      rw [Measure.restrict_apply_univ]
      exact measure_Ioc_lt_top⟩
    refine (integrable_const (1 : ℝ)).mono'
      (((hF.1.measurable.sub measurable_id).pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := l) (b := u))]
      with x hx
    have hx' := hinside hx
    have he : |e x| ≤ 1 := abs_le.2
      ⟨by dsimp [e]; linarith [(hF.2 x hx').1, hx'.2],
       by dsimp [e]; linarith [(hF.2 x hx').2, hx'.1]⟩
    simpa only [Real.norm_of_nonneg (sq_nonneg (e x)), sq_abs, one_pow] using
      pow_le_pow_left₀ (abs_nonneg (e x)) he 2
  have hmono : ∫ x, c * e x ^ 2 ∂U ≤ ∫ x, w x ^ 2 ∂U := by
    apply integral_mono_ae (he₂.const_mul c) (hw₂.mono_measure hUV)
    filter_upwards [hfloor] with x hx
    simpa only [w, mul_pow, Real.sq_sqrt (hc.le.trans hx), mul_comm] using
      mul_le_mul_of_nonneg_right hx (sq_nonneg (e x))
  have hcap₂ : (∫ x, w x ^ 2 ∂U) ≤ ∫ x, w x ^ 2 ∂V :=
    integral_mono_measure hUV (ae_of_all _ fun x => sq_nonneg (w x)) hw₂
  have hsq := hmono.trans hcap₂
  rw [integral_const_mul] at hsq
  have h := (Real.sqrt_le_sqrt hsq).trans hnorm
  rw [Real.sqrt_mul hc.le] at h
  rw [intervalIntegral.integral_of_le hlu, le_div_iff₀ (Real.sqrt_pos.2 hc), mul_comm]
  exact h

/-- Translate and reflect the local weighted bound to the two radial
coordinates of the annular charts. -/
theorem directional_energy_of_local_floor
    (μ : Measure (Schedule 1)) {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J) {K E c y b D : ℝ} (hK : 0 ≤ K)
    (hcap : ∀ p ∈ closedTriangle, J p ≤ K)
    {F : ℝ → ℝ} (hF : ValidCDF F) (hE : weightedError (twoVisitDesign μ) F ≤ E)
    (hc : 0 < c) (hb : 0 ≤ b) (hbD : b ≤ D) (hy₀ : 0 < y-D) (hy₁ : y+D < 1)
    (hfloor : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc (y-D) (y+D)),
      c ≤ visitWeight J x) :
    Real.sqrt (∫ d in b..D, (F (y+d) - (y+d))^2) ≤ E / Real.sqrt c ∧
      Real.sqrt (∫ d in b..D, (F (y-d) - (y-d))^2) ≤ E / Real.sqrt c := by
  have hfloor' {l u : ℝ} (h : Ioc l u ⊆ Icc (y-D) (y+D)) :
      ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioc l u), c ≤ visitWeight J x :=
    ae_mono (Measure.restrict_mono h le_rfl) hfloor
  have hP : Ioc (y+b) (y+D) ⊆ Icc (y-D) (y+D) := fun _ hx =>
    ⟨by linarith [hx.1], hx.2⟩
  have hM : Ioc (y-D) (y-b) ⊆ Icc (y-D) (y+D) := fun _ hx =>
    ⟨hx.1.le, by linarith [hx.2]⟩
  have hI : Icc (y-D) (y+D) ⊆ Ioo 0 1 := fun _ hx =>
    ⟨hy₀.trans_le hx.1, hx.2.trans_lt hy₁⟩
  constructor
  · rw [intervalIntegral.integral_comp_add_left (f := fun x : ℝ => (F x - x)^2) y]
    exact interval_energy_of_local_floor μ hJ hμ hK hcap hF hE hc
      (by linarith) (hP.trans hI) (hfloor' hP)
  · rw [intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => (F x - x)^2) y]
    exact interval_energy_of_local_floor μ hJ hμ hK hcap hF hE hc
      (by linarith) (hM.trans hI) (hfloor' hM)

#print axioms interval_energy_of_local_floor
#print axioms directional_energy_of_local_floor

end GW.LEANFULLC
