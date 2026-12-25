import GW.LEANFULLC.CombEarlyLinkBounds
import GW.LEANFULLC.CombEarlyFrozenScore

/-! Freeze the return coefficient on the current strips and bound
the future strips by their mass. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANMIX
open private measurableSet_combCurrentEarly from GW.LEANFULLC.CombEarlyRectangles
open private comb_link_test_mass_bound from GW.LEANFULLC.CombReturnForcing

noncomputable section

set_option maxHeartbeats 950000 in
theorem comb_early_retained_pairing_bound {D : CombDesign} (hD : D.allowed) (j : ℕ)
    {F v : ℝ → ℝ} (hF : ValidCDF F) (hv : Continuous v) :
    let Q := combEarlyStripLaw D j
    let Γ := combEarlyRetainedLaw D j
    let Ψ := combLinkTest (combCoreLaw 1) (D.peakAt 1) v
    let m := (25*(2/D.peakWidth))*(∫ x, |v x| ∂combCoreLaw 1)
    let e := fun u => F u-u
    (∫ u, e u*Ψ u ∂Γ) ≤ Ψ (combEarlyStageCentre D j)*(∫ u, e u ∂Q) +
      m*(D.length j*(∫ u, |e u| ∂Q)+(D.n j:ℝ)^(-(2:ℤ))/2) := by
  intro Q Γ Ψ m e
  let R := combEarlyFutureLaw D j
  let z := combEarlyStageCentre D j
  letI := comb_profile_finite hD 1
  letI : IsFiniteMeasure Q := by dsimp only [Q,combEarlyStripLaw]; infer_instance
  letI : IsFiniteMeasure Γ := by dsimp only [Γ,combEarlyRetainedLaw]; infer_instance
  letI : IsFiniteMeasure R := by dsimp only [R,combEarlyFutureLaw,combEarlyRetainedLaw]; infer_instance
  have hΓ : ∀ᵐ u ∂Γ, u ∈ Icc (4/5:ℝ) (69/80) := comb_early_retained_range_ae hD j
  have hR : ∀ᵐ u ∂ R, u ∈ Icc (4/5:ℝ) (69/80) := hΓ.filter_mono (ae_mono Measure.restrict_le_self)
  have hQ : ∀ᵐ u ∂Q, u ∈ combCurrentEarly D j := ae_restrict_mem (measurableSet_combCurrentEarly D j)
  have hQ' : ∀ᵐ u ∂Q, u ∈ Icc (4/5:ℝ) (69/80) :=
    hQ.mono fun _ hu => comb_current_early_range hD j hu
  have hm : 0 ≤ m := by
    have hw := hD.2.2.2.2.2.1
    dsimp only [m]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)
  have hb (u : ℝ) (hu : u ∈ Icc (4/5:ℝ) (69/80)) : |Ψ u| ≤ m := by
    refine (comb_link_test_mass_bound hD 1 hv
      (Icc_subset_Icc (by norm_num) (by norm_num) hu)).trans ?_
    have hw := hD.2.2.2.2.2.1
    apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => abs_nonneg _)
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have he (u : ℝ) (hu : u ∈ Icc (4/5:ℝ) (69/80)) : |e u| ≤ 1 := by
    have h := hF.2 u (Icc_subset_Ioo (by norm_num) (by norm_num) hu)
    exact abs_le.2 ⟨by dsimp only [e]; linarith only [h.1,hu.2],
      by dsimp only [e]; linarith only [h.2,hu.1]⟩
  have hΨ : Measurable Ψ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc,_,_,_⟩ := hD
    exact comb_link_test_measurable 1
      (hc.continuous.comp (continuous_id.sub continuous_const)).measurable hv.measurable
  have heM : Measurable e := hF.1.measurable.sub measurable_id
  have hI (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ u ∂μ, u ∈ Icc (4/5:ℝ) (69/80)) :
      Integrable (fun u => e u*Ψ u) μ := by
    refine (integrable_const m).mono' (heM.mul hΨ).aestronglyMeasurable ?_
    filter_upwards [hμ] with u hu
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (he u hu)).trans (hb u hu)
  have heI : Integrable e Q := (integrable_const (1:ℝ)).mono' heM.aestronglyMeasurable
    (hQ'.mono fun u hu => by simpa only [Real.norm_eq_abs] using he u hu)
  have hCur : (∫ u, e u*Ψ u ∂Q) ≤ Ψ z*(∫ u, e u ∂Q)+m*(D.length j*(∫ u, |e u| ∂Q)) := by
    rw [← mul_assoc m, ← integral_const_mul, ← integral_const_mul, ← integral_add
      (heI.const_mul _) (heI.abs.const_mul _)]
    refine integral_mono_ae (hI Q hQ') ((heI.const_mul _).add (heI.abs.const_mul _)) ?_
    filter_upwards [hQ] with u hu
    have hh := comb_current_early_subset_stage hD j hu
    have hpos : |u-z| ≤ D.length j := by
      change |u-(D.start j+D.length j/2)| ≤ D.length j
      exact abs_le.2 ⟨by linarith only [hh.1,hh.2], by linarith only [hh.1,hh.2]⟩
    have hLip : |Ψ u-Ψ z| ≤ m*D.length j :=
      (comb_early_link_test_lipschitz hD hv (comb_current_early_range hD j hu)
        (comb_early_stage_centre_range hD j)).trans (mul_le_mul_of_nonneg_left hpos hm)
    have he := (le_abs_self ((Ψ u-Ψ z)*e u)).trans
      (show |(Ψ u-Ψ z)*e u| ≤ m*D.length j*|e u| by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hLip (abs_nonneg _))
    change e u*Ψ u ≤ Ψ z*e u+m*D.length j*|e u|
    linarith only [he]
  have hFut : (∫ u, e u*Ψ u ∂ R) ≤ m*((D.n j:ℝ)^(-(2:ℤ))/2) := by
    refine (integral_mono_ae (hI R hR) (integrable_const m) ?_).trans ?_
    · filter_upwards [hR] with u hu
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (he u hu)).trans (hb u hu)
    · have hn := (comb_stage_positive hD j).2
      have hZ : 0 ≤ (D.n j:ℝ)^(-(2:ℤ))/2 := by positivity
      have hmass : R.real univ ≤ (D.n j:ℝ)^(-(2:ℤ))/2 := by
        rw [← ENNReal.toReal_ofReal hZ]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (comb_early_future_mass hD j)
      rw [integral_const,smul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left hmass hm
  rw [show Γ = Q+R from comb_early_retained_law_split hD j,
    integral_add_measure (hI Q hQ') (hI R hR)]
  linarith only [hCur,hFut]

#print axioms comb_early_retained_pairing_bound

end

end GW.LEANFULLC
