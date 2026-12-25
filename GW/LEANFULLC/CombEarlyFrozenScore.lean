import GW.LEANFULLC.CombEarlyLinearScore
import GW.LEANFULLC.CombReturnSlabRate

/-! Freeze the linear score coefficient at the current stage centre.
The first-visit correction is controlled by the forcing bound of
(S10.11). -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANMIX
open private measurableSet_combCurrentEarly from GW.LEANFULLC.CombEarlyRectangles

noncomputable section

def combEarlyStageCentre (D : CombDesign) (j : ℕ) : ℝ :=
  D.start j+D.length j/2

theorem comb_early_stage_centre_range {D : CombDesign} (hD : D.allowed) (j : ℕ) :
    combEarlyStageCentre D j ∈ Icc (4/5 : ℝ) (69/80) := by
  have hℓ : 0 < D.length j := div_pos (comb_stage_positive hD j).1 (by norm_num)
  obtain ⟨h₁,h₂,h₃⟩ := comb_stage_locations hD j
  change 4/5 ≤ D.start j+D.length j/2 ∧ D.start j+D.length j/2 ≤ 69/80
  exact ⟨by linarith only [h₁,hℓ],by linarith only [h₂,h₃,hℓ]⟩

theorem comb_early_current_abs_error {D : CombDesign} (hD : D.allowed) (j : ℕ)
    {F : ℝ → ℝ} (hF : ValidCDF F) :
    (∫ u, |F u-u| ∂combEarlyStripLaw D j) ≤
      ∑ i : Fin 3, ∫ u, |F u-u| ∂(D.profileLink i).restrict (Icc (D.start j) (combReturnEnd D)) := by
  let V := Icc (D.start j) (combReturnEnd D)
  have hS : combCurrentEarly D j ⊆ V := by
    intro u hu
    have hm := comb_current_early_subset_stage hD j hu
    have hloc := (comb_stage_locations hD j).2.1
    have hr := (comb_return_end_bounds hD).1 (j+1)
    exact ⟨hm.1.le,hm.2.le.trans (hloc.le.trans hr)⟩
  let ξ (i : Fin 3) := (D.profileLink i).restrict V
  have hI : Integrable (fun u => |F u-u|) (ξ 1) := by
    letI := comb_profile_finite hD 1
    refine (integrable_const (1:ℝ)).mono' (hF.1.measurable.sub measurable_id).abs.aestronglyMeasurable ?_
    filter_upwards [(comb_profile_ae hD 1).filter_mono (ae_mono Measure.restrict_le_self)] with u hu
    have hU : u ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
    have hb := hF.2 u hU
    rw [Real.norm_eq_abs,abs_abs]
    exact abs_le.2 ⟨by linarith only [hb.1,hU.2],by linarith only [hb.2,hU.1]⟩
  refine (integral_mono_measure (Measure.restrict_mono hS le_rfl)
    (ae_of_all _ fun _ => abs_nonneg _) hI).trans ?_
  exact Finset.single_le_sum (f := fun i => ∫ u, |F u-u| ∂ξ i)
    (fun _ _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ (1:Fin 3))

set_option maxHeartbeats 950000 in
theorem comb_early_linear_score_frozen {D : CombDesign} (hD : D.allowed) (j : ℕ)
    {F : ℝ → ℝ} (hF : ValidCDF F) {B : ℝ}
    (hforcing : ∀ u ∈ Icc (4/5 : ℝ) (69/80),
      |∫ x, (F x-x)*combReturnForcing D 1 u u x ∂combCoreLaw 1| ≤ B) :
    let P := combEarlyPeakLaw D
    let Q := combEarlyStripLaw D j
    let c := combEarlyCoefficient D (combEarlyStageCentre D j)
    (∫ p, combEarlyLinearScore F p ∂P.prod Q) ≤
      -c*(∫ u, F u-u ∂Q)+6*D.length j*(∫ u, |F u-u| ∂Q)+B*(D.a j/2) := by
  intro P Q c
  letI : IsProbabilityMeasure P := ⟨comb_early_peak_law_mass hD⟩
  letI : IsFiniteMeasure Q := ⟨by
    dsimp only [Q]
    rw [comb_early_strip_law_mass hD j]
    exact ENNReal.ofReal_lt_top⟩
  let e u := F u-u
  let v := combEarlyStageCentre D j
  let A u := -combEarlyCoefficient D u*e u+(1-u)*combEarlyFirstError D F u
  let T u := -c*e u+6*D.length j*|e u|
  have hQ : ∀ᵐ u ∂Q, u ∈ combCurrentEarly D j :=
    ae_restrict_mem (measurableSet_combCurrentEarly D j)
  have hR (u : ℝ) (hu : u ∈ combCurrentEarly D j) : u ∈ Icc (4/5:ℝ) (69/80) :=
    comb_current_early_range hD j hu
  have huv (u : ℝ) (hu : u ∈ combCurrentEarly D j) : |u-v| ≤ D.length j := by
    have hp := comb_current_early_subset_stage hD j hu
    change |u-(D.start j+D.length j/2)| ≤ D.length j
    exact abs_le.2 ⟨by linarith only [hp.1,hp.2],by linarith only [hp.1,hp.2]⟩
  have heM : Measurable e := hF.1.measurable.sub measurable_id
  have he (u : ℝ) (hu : u ∈ combCurrentEarly D j) : |e u| ≤ 1 := by
    have hp := hR u hu
    have hu' := hF.2 u (Icc_subset_Ioo (by norm_num) (by norm_num) hp)
    exact abs_le.2 ⟨by dsimp only [e]; linarith only [hu'.1,hp.2],
      by dsimp only [e]; linarith only [hu'.2,hp.1]⟩
  have heI : Integrable e Q := (integrable_const (1:ℝ)).mono' heM.aestronglyMeasurable
    (hQ.mono fun u hu => by simpa only [Real.norm_eq_abs] using he u hu)
  have hJ {f : ℝ → ℝ} (hf : Measurable f) :
      Measurable (fun u => ∫ x, f x/(u-x) ∂P) := by
    have h : Measurable (fun p : ℝ × ℝ => f p.1/(p.2-p.1)) :=
      (hf.comp measurable_fst).div (measurable_snd.sub measurable_fst)
    exact (h.stronglyMeasurable.integral_prod_left' (μ := P)).measurable
  have hA : Measurable A :=
    (((hJ (f := fun x => 1-x) (measurable_const.sub measurable_id)).neg.mul heM).add
      ((measurable_const.sub measurable_id).mul (hJ heM)))
  have hI : Integrable A Q := by
    refine (integrable_const (3+B)).mono' hA.aestronglyMeasurable ?_
    filter_upwards [hQ] with u hu
    have hp := hR u hu
    have hx := comb_early_coefficient_bounds hD hp
    have hF' := hforcing u hp
    rw [← comb_early_first_error_eq hD F u] at hF'
    rw [Real.norm_eq_abs]
    change |-combEarlyCoefficient D u*e u+(1-u)*combEarlyFirstError D F u| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (by linarith only [hx.1]),
      abs_of_nonneg (by linarith only [hp.2] : 0 ≤ 1-u)]
    have hc₀ : 0 ≤ combEarlyCoefficient D u := by linarith only [hx.1]
    have h₁ := (mul_le_of_le_one_right hc₀ (he u hu)).trans hx.2
    have h₂ := (mul_le_of_le_one_left (abs_nonneg (combEarlyFirstError D F u))
      (show 1-u ≤ 1 by linarith only [hp.1])).trans hF'
    linarith only [h₁,h₂]
  have hT : Integrable T Q := (heI.const_mul _).add (heI.abs.const_mul _)
  have hupper : ∀ᵐ u ∂Q, A u ≤ T u+B := by
    filter_upwards [hQ] with u hu
    have hp := hR u hu
    have hl := (comb_early_coefficient_lipschitz hD hp (comb_early_stage_centre_range hD j)).trans
      (mul_le_mul_of_nonneg_left (huv u hu) (by norm_num))
    have h₁ : (c-combEarlyCoefficient D u)*e u ≤ 6*D.length j*|e u| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_sub_comm]
      exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
    have hF' := hforcing u hp
    rw [← comb_early_first_error_eq hD F u] at hF'
    have h₂ : (1-u)*combEarlyFirstError D F u ≤ B := by
      have h₀ : 0 ≤ 1-u := by linarith only [hp.2]
      refine (mul_le_mul_of_nonneg_left (le_abs_self _) h₀).trans ?_
      exact (mul_le_of_le_one_left (abs_nonneg _) (show 1-u ≤ 1 by linarith only [hp.1])).trans hF'
    dsimp only [T,A]
    linarith only [h₁,h₂]
  rw [comb_early_linear_score_split hD j hF]
  change (∫ u, A u ∂Q) ≤ _
  refine (integral_mono_ae hI (hT.add (integrable_const B)) hupper).trans_eq ?_
  change (∫ u, T u+B ∂Q) = _
  rw [integral_add (f := T) (g := fun _ : ℝ => B) hT (integrable_const B)]
  change (∫ u, -c*e u+6*D.length j*|e u| ∂Q)+(∫ _ : ℝ, B ∂Q) = _
  rw [integral_add (heI.const_mul _) (heI.abs.const_mul _), integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul, show Q.real univ = D.a j/2 by
      rw [Measure.real,show Q univ = _ from comb_early_strip_law_mass hD j,
        ENNReal.toReal_ofReal (by have := (comb_stage_positive hD j).1; positivity)]]
  ring

#print axioms comb_early_current_abs_error
#print axioms comb_early_linear_score_frozen

end

end GW.LEANFULLC
