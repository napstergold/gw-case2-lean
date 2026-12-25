import GW.LEANFULLC.CombEarlyFutureLaw
import GW.LEANFULLC.CombRegularizedBounds

/-! The return coefficient of a nonnegative inverse solution inherits
its lower bound. Its upper and Lipschitz bounds use only its integral. -/

open MeasureTheory Set

namespace GW.LEANFULLC

noncomputable section

private theorem early_link_integrable {D : CombDesign} (hD : D.allowed)
    {v : ℝ → ℝ} (hv : Continuous v) {u : ℝ} (hu : u ∈ Icc (4/5 : ℝ) (69/80)) :
    Integrable (fun x => D.peakAt 1 x*v x/(u-x)) (combCoreLaw 1) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc,_,_,_⟩ := hD
  have hq : Continuous (D.peakAt 1) := hc.continuous.comp (continuous_id.sub continuous_const)
  refine ((hq.mul hv).continuousOn.div (continuous_const.sub continuous_id).continuousOn ?_).integrableOn_Icc
  intro x hx
  have hh := (comb_core_range (i := 1) hx).2
  change u-x ≠ 0
  exact ne_of_gt (by linarith only [hu.1,hh])

theorem comb_early_link_test_lower {D : CombDesign} (hD : D.allowed)
    {v : ℝ → ℝ} (hv : Continuous v) {m : ℝ} (hm : 0 ≤ m)
    (hmin : ∀ x ∈ core 1, m ≤ v x) {u : ℝ} (hu : u ∈ Icc (4/5 : ℝ) (69/80)) :
    m ≤ combLinkTest (combCoreLaw 1) (D.peakAt 1) v u := by
  have hcopy := hD
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc,_,hq,_⟩ := hcopy
  have hpeak := (comb_link_profiles_normalized hD 1).1
  have hqI : Integrable (D.peakAt 1) (combCoreLaw 1) :=
    (hc.continuous.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_Icc
  rw [show m = ∫ x, m*D.peakAt 1 x ∂combCoreLaw 1 by rw [integral_const_mul,hpeak,mul_one]]
  refine integral_mono_ae (hqI.const_mul _) (early_link_integrable hD hv hu) ?_
  filter_upwards [comb_core_ae 1] with x hx
  have h := comb_core_range hx
  have hg : 0 < u-x := by linarith only [hu.1,h.2]
  have h₁ : u-x ≤ 1 := by linarith only [hu.2,h.1]
  have hq₀ : 0 ≤ D.peakAt 1 x := (hq _).1
  have hv₀ := hm.trans (hmin x hx)
  calc
    _ ≤ D.peakAt 1 x*v x := by
      rw [mul_comm m]
      exact mul_le_mul_of_nonneg_left (hmin x hx) hq₀
    _ ≤ _ := (le_div_iff₀ hg).2 (mul_le_of_le_one_right (mul_nonneg hq₀ hv₀) h₁)

set_option maxHeartbeats 700000 in
theorem comb_early_link_test_lipschitz {D : CombDesign} (hD : D.allowed)
    {v : ℝ → ℝ} (hv : Continuous v) {u z : ℝ}
    (hu : u ∈ Icc (4/5 : ℝ) (69/80)) (hz : z ∈ Icc (4/5 : ℝ) (69/80)) :
    let Ψ := combLinkTest (combCoreLaw 1) (D.peakAt 1) v
    |Ψ u-Ψ z| ≤ (25*(2/D.peakWidth))*(∫ x, |v x| ∂combCoreLaw 1)*|u-z| := by
  intro Ψ
  have hw := hD.2.2.2.2.2.1
  have hcopy := hD
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hq,_⟩ := hcopy
  let M := 25*(2/D.peakWidth)*|u-z|
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hI := early_link_integrable hD hv hu
  have hJ := early_link_integrable hD hv hz
  have hIv : Integrable (fun x => |v x|) (combCoreLaw 1) := hv.abs.continuousOn.integrableOn_Icc
  change |(∫ x, D.peakAt 1 x*v x/(u-x) ∂combCoreLaw 1) -
    (∫ x, D.peakAt 1 x*v x/(z-x) ∂combCoreLaw 1)| ≤ _
  rw [← integral_sub hI hJ]
  refine abs_integral_le_integral_abs.trans ?_
  have he : (∫ x, M*|v x| ∂combCoreLaw 1) =
      25*(2/D.peakWidth)*(∫ x, |v x| ∂combCoreLaw 1)*|u-z| := by
    rw [integral_const_mul]
    dsimp only [M]
    ring
  rw [← he]
  refine integral_mono_ae (hI.sub hJ).abs (hIv.const_mul M) ?_
  filter_upwards [comb_core_ae 1] with x hx
  have hr := comb_core_range hx
  have hgu : (1/5:ℝ) ≤ u-x := by linarith only [hu.1,hr.2]
  have hgz : (1/5:ℝ) ≤ z-x := by linarith only [hz.1,hr.2]
  have hpu : 0 < u-x := by linarith only [hgu]
  have hpz : 0 < z-x := by linarith only [hgz]
  have hgap := mul_le_mul hgu hgz (by norm_num : (0:ℝ) ≤ 1/5) hpu.le
  have hq₀ : 0 ≤ D.peakAt 1 x := (hq _).1
  have hq₁ : D.peakAt 1 x ≤ 2/D.peakWidth := (hq _).2
  change |D.peakAt 1 x*v x/(u-x)-D.peakAt 1 x*v x/(z-x)| ≤ M*|v x|
  rw [show D.peakAt 1 x*v x/(u-x)-D.peakAt 1 x*v x/(z-x) =
    (D.peakAt 1 x*v x*(z-u))/((u-x)*(z-x)) by field_simp [hpu.ne',hpz.ne']; ring,
    abs_div,abs_mul,abs_mul,abs_of_nonneg hq₀,abs_sub_comm z u,abs_of_pos (mul_pos hpu hpz)]
  apply (div_le_iff₀ (mul_pos hpu hpz)).2
  have htop := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hq₁ (abs_nonneg (v x))) (abs_nonneg (u-z))
  have hbot := mul_le_mul_of_nonneg_left hgap (mul_nonneg hM (abs_nonneg (v x)))
  dsimp only [M] at hbot ⊢
  linarith only [htop,hbot]

#print axioms comb_early_link_test_lower
#print axioms comb_early_link_test_lipschitz

end

end GW.LEANFULLC
