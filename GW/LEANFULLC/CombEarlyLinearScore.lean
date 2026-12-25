import GW.LEANFULLC.CombEarlyPopulationScore
import Mathlib.MeasureTheory.Integral.Prod

/-! Separate the linearized score into the second-visit error and the
first-visit forcing term. On the early strips the first coefficient
has a uniform lower bound and is Lipschitz. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANMIX

noncomputable section

def combEarlyCoefficient (D : CombDesign) (u : ℝ) : ℝ :=
  ∫ x, (1-x)/(u-x) ∂combEarlyPeakLaw D

def combEarlyFirstError (D : CombDesign) (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ x, (F x-x)/(u-x) ∂combEarlyPeakLaw D

theorem comb_early_peak_ae {D : CombDesign} (hD : D.allowed) :
    ∀ᵐ x ∂combEarlyPeakLaw D, x ∈ Icc (345/1000 : ℝ) (355/1000) := by
  obtain ⟨_,_,_,_,_,_,hw,_,_,_,_,_,_,_,_,_,hc,_,_,_⟩ := show D.allowed from hD
  have hm : Measurable (ENNReal.ofReal ∘ D.peakAt 1) :=
    (hc.continuous.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  rw [combEarlyPeakLaw, ae_withDensity_iff hm]
  refine ae_of_all _ fun x hx => ?_
  have hs := comb_peak_interval_contains hD (1:Fin 3) (x := x) (fun h => by
    exact hx (by simp [Function.comp_apply,h]))
  change coreStart 1+1/20-D.peakWidth/2 ≤ x ∧
    x ≤ coreStart 1+1/20+D.peakWidth/2 at hs
  norm_num [coreStart] at hs
  exact ⟨by linarith only [hs.1, hw],by linarith only [hs.2, hw]⟩

private theorem early_support_gap {x u : ℝ} (hx : x ∈ Icc (345/1000 : ℝ) (355/1000))
    (hu : u ∈ Icc (4/5 : ℝ) (69/80)) : (43/100:ℝ) ≤ u-x ∧ u-x ≤ 1 :=
  ⟨by linarith only [hx.2,hu.1],by linarith only [hx.1,hu.2]⟩

theorem comb_early_peak_integrable {D : CombDesign} (hD : D.allowed)
    {u : ℝ} (hu : u ∈ Icc (4/5 : ℝ) (69/80)) {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x ∈ Icc (345/1000 : ℝ) (355/1000), |f x| ≤ M) :
    Integrable (fun x => f x/(u-x)) (combEarlyPeakLaw D) := by
  letI : IsProbabilityMeasure (combEarlyPeakLaw D) := ⟨comb_early_peak_law_mass hD⟩
  refine (integrable_const (M/(43/100:ℝ))).mono'
    (hf.div (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
  filter_upwards [comb_early_peak_ae hD] with x hx
  have hg := (early_support_gap hx hu).1
  change |f x/(u-x)| ≤ M/(43/100:ℝ)
  rw [abs_div, abs_of_nonneg (by linarith only [hg] : 0 ≤ u-x)]
  exact (div_le_div_of_nonneg_right (hM _ hx) (by linarith only [hg])).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans (hM _ hx)) (by norm_num) hg)

theorem comb_early_coefficient_bounds {D : CombDesign} (hD : D.allowed)
    {u : ℝ} (hu : u ∈ Icc (4/5 : ℝ) (69/80)) :
    combEarlyCoefficient D u ∈ Icc (1/2 : ℝ) 3 := by
  letI : IsProbabilityMeasure (combEarlyPeakLaw D) := ⟨comb_early_peak_law_mass hD⟩
  have hi := comb_early_peak_integrable hD hu (f := fun x => 1-x)
    (measurable_const.sub measurable_id) (M := 1)
      (fun x hx => by
        change |1-x| ≤ 1
        rw [abs_of_nonneg (by linarith only [hx.2] : 0 ≤ 1-x)]
        linarith only [hx.1])
  have h : ∀ᵐ x ∂combEarlyPeakLaw D, (1/2:ℝ) ≤ (1-x)/(u-x) ∧ (1-x)/(u-x) ≤ 3 := by
    filter_upwards [comb_early_peak_ae hD] with x hx
    have hg := early_support_gap hx hu
    have hg₀ : 0 < u-x := by linarith only [hg.1]
    constructor
    · apply (le_div_iff₀ hg₀).2
      linarith only [hx.2,hg.2]
    · apply (div_le_iff₀ hg₀).2
      linarith only [hx.1,hg.1]
  refine ⟨?_,?_⟩
  · have he := integral_mono_ae (integrable_const (1/2:ℝ)) hi (h.mono fun _ hx => hx.1)
    simpa only [integral_const,measureReal_univ_eq_one,one_smul,combEarlyCoefficient] using he
  · have he := integral_mono_ae hi (integrable_const (3:ℝ)) (h.mono fun _ hx => hx.2)
    simpa only [integral_const,measureReal_univ_eq_one,one_smul,combEarlyCoefficient] using he

theorem comb_early_coefficient_lipschitz {D : CombDesign} (hD : D.allowed)
    {u v : ℝ} (hu : u ∈ Icc (4/5 : ℝ) (69/80)) (hv : v ∈ Icc (4/5 : ℝ) (69/80)) :
    |combEarlyCoefficient D u-combEarlyCoefficient D v| ≤ 6*|u-v| := by
  letI : IsProbabilityMeasure (combEarlyPeakLaw D) := ⟨comb_early_peak_law_mass hD⟩
  have hi (t : ℝ) (ht : t ∈ Icc (4/5 : ℝ) (69/80)) := comb_early_peak_integrable hD ht
    (f := fun x => 1-x) (measurable_const.sub measurable_id) (M := 1)
      (fun x hx => by
        change |1-x| ≤ 1
        rw [abs_of_nonneg (by linarith only [hx.2] : 0 ≤ 1-x)]
        linarith only [hx.1])
  unfold combEarlyCoefficient
  rw [← integral_sub (hi u hu) (hi v hv)]
  refine abs_integral_le_integral_abs.trans ?_
  have he := integral_mono_ae ((hi u hu).sub (hi v hv)).abs (integrable_const (6*|u-v|))
    (show ∀ᵐ x ∂combEarlyPeakLaw D, |(1-x)/(u-x)-(1-x)/(v-x)| ≤ 6*|u-v| by
      filter_upwards [comb_early_peak_ae hD] with x hx
      have hgu := (early_support_gap hx hu).1
      have hgv := (early_support_gap hx hv).1
      have hdu : 0 < u-x := by linarith only [hgu]
      have hdv : 0 < v-x := by linarith only [hgv]
      rw [show (1-x)/(u-x)-(1-x)/(v-x) = ((1-x)*(v-u))/((u-x)*(v-x)) by
        field_simp [hdu.ne',hdv.ne']; ring, abs_div, abs_mul,
        abs_of_nonneg (by linarith only [hx.2] : 0 ≤ 1-x), abs_sub_comm v u,
        abs_of_pos (mul_pos hdu hdv)]
      apply (div_le_iff₀ (mul_pos hdu hdv)).2
      have hmin := mul_le_mul hgu hgv (by norm_num : (0:ℝ) ≤ 43/100) hdu.le
      have hmax := mul_le_of_le_one_left (abs_nonneg (u-v)) (show 1-x ≤ 1 by linarith only [hx.1])
      have hprod := mul_le_mul_of_nonneg_left hmin (show 0 ≤ 6*|u-v| by positivity)
      linarith only [hprod,hmax,abs_nonneg (u-v)])
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using he

theorem comb_early_first_error_eq {D : CombDesign} (hD : D.allowed) (F : ℝ → ℝ) (u : ℝ) :
    combEarlyFirstError D F u =
      ∫ x, (F x-x)*combReturnForcing D 1 u u x ∂combCoreLaw 1 := by
  have hcopy := hD
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc,_,hq,_⟩ := hcopy
  have hm : Measurable (ENNReal.ofReal ∘ D.peakAt 1) :=
    (hc.continuous.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  rw [combEarlyFirstError, combEarlyPeakLaw,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have hnn : 0 ≤ D.peakAt 1 x := (hq _).1
  change (ENNReal.ofReal (D.peakAt 1 x)).toReal • ((F x-x)/(u-x)) =
    (F x-x)*combReturnForcing D 1 u u x
  rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, combReturnForcing]
  by_cases h : u-x = 0
  · simp [h]
  · field_simp [h]
    ring

set_option maxHeartbeats 850000 in
theorem comb_early_linear_score_split {D : CombDesign} (hD : D.allowed) (j : ℕ)
    {F : ℝ → ℝ} (hF : ValidCDF F) :
    let P := combEarlyPeakLaw D
    let Q := combEarlyStripLaw D j
    (∫ p, combEarlyLinearScore F p ∂P.prod Q) =
      ∫ u, -combEarlyCoefficient D u*(F u-u)+(1-u)*combEarlyFirstError D F u ∂Q := by
  intro P Q
  letI : IsProbabilityMeasure P := ⟨comb_early_peak_law_mass hD⟩
  letI : IsFiniteMeasure Q := ⟨by
    dsimp only [Q]
    rw [comb_early_strip_law_mass hD j]
    exact ENNReal.ofReal_lt_top⟩
  have hf (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : |F x-x| ≤ 1 := by
    have hv := hF.2 x hx
    exact abs_le.2 ⟨by linarith only [hv.1,hx.2],by linarith only [hv.2,hx.1]⟩
  have hL : Measurable (combEarlyLinearScore F) := by
    have hx : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
    have hu : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
    exact (((measurable_const.sub hx).neg.mul ((hF.1.measurable.comp hu).sub hu)).add
      ((measurable_const.sub hu).mul ((hF.1.measurable.comp hx).sub hx))).div (hu.sub hx)
  have hI : Integrable (combEarlyLinearScore F) (P.prod Q) := by
    refine (integrable_const (5:ℝ)).mono' hL.aestronglyMeasurable ?_
    filter_upwards [comb_early_pair_ae hD j] with p hp
    have h₀ := hf p.1 (Icc_subset_Ioo (by norm_num) (by norm_num) hp.1)
    have h₁ := hf p.2 (Icc_subset_Ioo (by norm_num) (by norm_num) hp.2)
    have hg := (early_support_gap hp.1 hp.2).1
    have hpos : 0 < p.2-p.1 := by linarith only [hg]
    rw [Real.norm_eq_abs,combEarlyLinearScore,abs_div,abs_of_pos hpos]
    apply (div_le_iff₀ hpos).2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (by linarith only [hp.1.2] : 0 ≤ 1-p.1),
      abs_of_nonneg (by linarith only [hp.2.2] : 0 ≤ 1-p.2)]
    have hX := mul_le_of_le_one_left (abs_nonneg (F p.2-p.2)) (show 1-p.1 ≤ 1 by linarith only [hp.1.1])
    have hY := mul_le_of_le_one_left (abs_nonneg (F p.1-p.1)) (show 1-p.2 ≤ 1 by linarith only [hp.2.1])
    linarith only [hX,hY,h₀,h₁,hg]
  rw [integral_prod_symm _ hI]
  apply integral_congr_ae
  have hQ : ∀ᵐ u ∂Q, u ∈ Icc (4/5 : ℝ) (69/80) :=
    (ae_restrict_mem (show MeasurableSet (combCurrentEarly D j) from
      MeasurableSet.iUnion fun _ => measurableSet_Icc)).mono fun _ hu => comb_current_early_range hD j hu
  filter_upwards [hQ] with u hu
  have hC := comb_early_peak_integrable hD hu (f := fun x => 1-x)
    (measurable_const.sub measurable_id) (M := 1)
      (fun x hx => by
        change |1-x| ≤ 1
        rw [abs_of_nonneg (by linarith only [hx.2] : 0 ≤ 1-x)]
        linarith only [hx.1])
  have hE := comb_early_peak_integrable hD hu (f := fun x => F x-x)
    (hF.1.measurable.sub measurable_id) (M := 1)
      (fun x hx => hf x (Icc_subset_Ioo (by norm_num) (by norm_num) hx))
  calc
    _ = ∫ x, (-(F u-u))*((1-x)/(u-x))+(1-u)*((F x-x)/(u-x)) ∂P := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by unfold combEarlyLinearScore; ring
    _ = _ := by
      rw [integral_add (hC.const_mul _) (hE.const_mul _), integral_const_mul, integral_const_mul]
      dsimp only [combEarlyCoefficient,combEarlyFirstError,P]
      ring

#print axioms comb_early_coefficient_bounds
#print axioms comb_early_coefficient_lipschitz
#print axioms comb_early_first_error_eq
#print axioms comb_early_linear_score_split

end

end GW.LEANFULLC
