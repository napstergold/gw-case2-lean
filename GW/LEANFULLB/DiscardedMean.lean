import GW.LEANFULLB.ScoreCentering
import GW.LEANFULLB.ScoreSplit

/-! Removing short middle gaps costs order `h² b` in one-record
population score. Here the mark density cancels the true reciprocal. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open private windowBump_bounds measurable_retainedCellEndpoint from GW.LEANFULLB.MixedTrial
open private validCDF_of_isCDF from GW.LEANFULLB.ScoreCentering
open private measurePreserving_first_gap measurePreserving_second_gap from GW.LEANFULLB.MarkedIntensity

noncomputable section

theorem measurable_discardedOracleScore (a h b : ℝ) {F : ℝ → ℝ} (hF : Measurable F) :
    Measurable (discardedOracleScore a h b F) := by
  let g := fittedWindowDirection a h F
  have hg : Measurable g := (windowBump_lipschitz a h).continuous.measurable.comp hF
  have hd : Measurable (fun p : ℝ × ℝ => p.2-p.1) := measurable_snd.sub measurable_fst
  exact measurable_const.sumElim
    ((((hg.comp measurable_snd).sub (hg.comp measurable_fst)).div hd).indicator
      (measurableSet_lt hd measurable_const) |>.sumElim measurable_const)

/-- After multiplying by the true gap, the absolute discarded score
costs at most the tent height over the short-gap portion of the two
endpoint charts. -/
theorem mixed_discarded_oracle_lintegral {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {a h b C : ℝ} (hh : 0 ≤ h) (hC : 0 ≤ C)
    (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ C)
    {F : ℝ → ℝ} (hF : Measurable F)
    (hoff : ∀ t ∉ Ioc (a-2*h) (a+2*h), windowBump a h (F t) = 0) :
    (∫⁻ x, ENNReal.ofReal |discardedOracleScore a h b F x| ∂(cellBase μ).withDensity
      (fun x => ENNReal.ofReal (cellMass id x))) ≤ ENNReal.ofReal (4*C*h^2*b) := by
  classical
  let T := orderedTriangle (0 : ℝ) 1
  let I := Ioc (a-2*h) (a+2*h)
  let B := {p : ℝ × ℝ | p.2-p.1 < b}
  let R := I ×ˢ Icc (0 : ℝ) b
  let g := fittedWindowDirection a h F
  let S := B.indicator (fun p => (g p.2-g p.1)/(p.2-p.1))
  let f : ℝ × ℝ → ℝ≥0∞ := R.indicator (fun _ => ENNReal.ofReal (C*(h/2)))
  have hR : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Icc
  have hf : Measurable f := measurable_const.indicator hR
  have hT : MeasurableSet T := (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hsub : T ⊆ closedTriangle 0 1 := fun _ hp =>
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩
  have hdens : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (J p * (p.2-p.1))) (volume.restrict T) :=
    (((hμ.2.2.2.2.2.1.continuousOn.mono hsub).mul
      (continuous_snd.sub continuous_fst).continuousOn).aemeasurable hT).ennreal_ofReal
  have hg : Measurable g := (windowBump_lipschitz a h).continuous.measurable.comp hF
  have hd : Measurable (fun p : ℝ × ℝ => p.2-p.1) := measurable_snd.sub measurable_fst
  have hS : Measurable S := (((hg.comp measurable_snd).sub (hg.comp measurable_fst)).div hd).indicator
    (measurableSet_lt hd measurable_const)
  have hweight : (fun x => ENNReal.ofReal |discardedOracleScore a h b F x|) =
      Sum.elim (fun _ => 0) (Sum.elim (fun p => ENNReal.ofReal |S p|) (fun _ => 0)) := by
    funext x
    rcases x with t | p | t
    · simp [discardedOracleScore]
    · rfl
    · simp [discardedOracleScore]
  rw [hweight, mixed_middle_lintegral hμ hS.abs.ennreal_ofReal,
    lintegral_withDensity_eq_lintegral_mul₀ hdens hS.abs.ennreal_ofReal.aemeasurable]
  calc
    _ ≤ ∫⁻ p, f (p.1,p.2-p.1) + f (p.2,p.2-p.1) ∂volume.restrict T := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hT (μ := volume)] with p hp
      by_cases hs : p ∈ B
      · have hgap : 0 < p.2-p.1 := sub_pos.mpr hp.2.2
        have hb' : p.2-p.1 ∈ Icc 0 b := ⟨hgap.le, (show p.2-p.1 < b from hs).le⟩
        have hlocal (t : ℝ) : g t ∈ Icc 0 (h/2) := windowBump_bounds hh (F t)
        have hheight : |g p.2-g p.1| ≤ h/2 := abs_le.mpr
          ⟨by linarith [(hlocal p.1).2, (hlocal p.2).1],
            by linarith [(hlocal p.2).2, (hlocal p.1).1]⟩
        change ENNReal.ofReal _ * ENNReal.ofReal |S p| ≤ _
        rw [show S p = (g p.2-g p.1)/(p.2-p.1) from indicator_of_mem hs _,
          abs_div, abs_of_pos hgap]
        have hbound : ENNReal.ofReal (J p * (p.2-p.1)) *
              ENNReal.ofReal (|g p.2-g p.1|/(p.2-p.1)) ≤ ENNReal.ofReal (C*(h/2)) := by
          calc
            _ ≤ ENNReal.ofReal (C*(p.2-p.1)) * ENNReal.ofReal ((h/2)/(p.2-p.1)) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hcap p hp) hgap.le))
                (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hheight hgap.le))
            _ = _ := by
              rw [← ENNReal.ofReal_mul (mul_nonneg hC hgap.le)]
              congr 1
              field_simp
              ring
        by_cases h₁ : p.1 ∈ I
        · rw [show f (p.1,p.2-p.1) = ENNReal.ofReal (C*(h/2)) from
            indicator_of_mem (show (p.1,p.2-p.1) ∈ R from ⟨h₁, hb'⟩) _]
          exact hbound.trans le_self_add
        · by_cases h₂ : p.2 ∈ I
          · rw [show f (p.2,p.2-p.1) = ENNReal.ofReal (C*(h/2)) from
              indicator_of_mem (show (p.2,p.2-p.1) ∈ R from ⟨h₂, hb'⟩) _]
            exact hbound.trans le_add_self
          · rw [show g p.1 = 0 from hoff p.1 h₁, show g p.2 = 0 from hoff p.2 h₂]
            simp
      · change ENNReal.ofReal _ * ENNReal.ofReal |S p| ≤ _
        rw [show S p = 0 from indicator_of_not_mem hs _, abs_zero, ENNReal.ofReal_zero, mul_zero]
        exact zero_le _
    _ ≤ ∫⁻ p, f (p.1,p.2-p.1) + f (p.2,p.2-p.1) ∂volume :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = 2 * (∫⁻ p, f p ∂volume) := by
      have hl : Measurable (fun p : ℝ × ℝ => f (p.1,p.2-p.1)) :=
        hf.comp measurePreserving_first_gap.measurable
      rw [lintegral_add_left hl, measurePreserving_first_gap.lintegral_comp hf,
        measurePreserving_second_gap.lintegral_comp hf, two_mul]
    _ = _ := by
      rw [show f = R.indicator (fun _ => ENNReal.ofReal (C*(h/2))) from rfl,
        lintegral_indicator hR, lintegral_const, Measure.restrict_apply_univ]
      change 2 * (ENNReal.ofReal (C*(h/2)) * ((volume : Measure ℝ).prod volume) R) = _
      rw [show R = I ×ˢ Icc (0 : ℝ) b from rfl, Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc,
        sub_zero, ← ENNReal.ofReal_mul (show 0 ≤ (a+2*h)-(a-2*h) by linarith),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ C*(h/2)), ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

/-- The true retained mean can be negative only by the amount lost
when the short-gap oracle terms are removed. -/
theorem mixed_retained_oracle_mean_lower {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {a h b d C : ℝ}
    (hh : 0 ≤ h) (hb : 0 < b) (hw : 4*h < b) (hbd : b ≤ d)
    (hl : d ≤ a-2*h) (hr : a+2*h ≤ 1-d)
    (hC : 0 ≤ C) (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ C)
    {F : ℝ → ℝ} (hF : IsCDF F) (h₀ : windowBump a h 0 = 0) (h₁ : windowBump a h 1 = 0)
    (hoff : ∀ t ∉ Ioc (a-2*h) (a+2*h), windowBump a h (F t) = 0) :
    let P := (cellBase μ).withDensity (fun x => ENNReal.ofReal (cellMass id x))
    (-(4*C*h^2*b) ≤ ∫ x, fullRetainedWeight a h b x *
      windowBump a h (F (retainedCellEndpoint a h x)) ∂P) := by
  dsimp only
  let P := (cellBase μ).withDensity (fun x => ENNReal.ofReal (cellMass id x))
  letI : IsProbabilityMeasure P := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  let f := fun x => fullRetainedWeight a h b x * windowBump a h (F (retainedCellEndpoint a h x))
  let g := discardedOracleScore a h b F
  have hFm := (validCDF_of_isCDF hF).1.measurable
  have hf : Measurable f := (measurable_fullRetainedWeight _ _ _).mul
    ((windowBump_lipschitz a h).continuous.measurable.comp
      (hFm.comp (measurable_retainedCellEndpoint a h)))
  have hg : Measurable g := measurable_discardedOracleScore a h b hFm
  have hIf : Integrable f P := (integrable_const ((1/b)*(h/2))).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by
      have hx := windowBump_bounds (a := a) hh (F (retainedCellEndpoint a h x))
      change ‖fullRetainedWeight a h b x * windowBump a h (F (retainedCellEndpoint a h x))‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1]
      exact mul_le_mul (abs_fullRetainedWeight_le hb hbd hl hr _) hx.2 hx.1 (one_div_pos.mpr hb).le)
  have hlin : (∫⁻ x, ENNReal.ofReal |g x| ∂P) ≤ ENNReal.ofReal (4*C*h^2*b) :=
    mixed_discarded_oracle_lintegral hμ hh hC hcap hFm hoff
  have hIg : Integrable g P := by
    refine ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_norm g).mpr ?_⟩
    simpa only [Real.norm_eq_abs] using hlin.trans_lt ENNReal.ofReal_lt_top
  have hreal : (∫ x, |g x| ∂P) ≤ 4*C*h^2*b := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) hg.abs.aestronglyMeasurable,
      ← ENNReal.toReal_ofReal (show 0 ≤ 4*C*h^2*b by positivity)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  have hzero := mixed_tent_oracle_mean_zero hμ hF h₀ h₁
  change (∫ x, cellSlope (fittedWindowDirection a h F) x / cellMass id x ∂P) = 0 at hzero
  have hlegal : ∀ᵐ x ∂P, x ∈ LEANFULLA.legalCells :=
    (withDensity_absolutelyContinuous _ _).ae_le (LEANFULLA.ae_legalCells μ)
  have heq : (fun x => cellSlope (fittedWindowDirection a h F) x / cellMass id x) =ᵐ[P]
      fun x => f x + g x :=
    hlegal.mono (fun x hx => window_oracle_score_split hw hoff x hx)
  rw [integral_congr_ae heq, integral_add hIf hIg] at hzero
  have hgb : (∫ x, g x ∂P) ≤ 4*C*h^2*b :=
    (le_abs_self _).trans (abs_integral_le_integral_abs.trans hreal)
  change _ ≤ ∫ x, f x ∂P
  linarith only [hzero, hgb]

#print axioms measurable_discardedOracleScore
#print axioms mixed_discarded_oracle_lintegral
#print axioms mixed_retained_oracle_mean_lower

end
end GW.LEANFULLB
