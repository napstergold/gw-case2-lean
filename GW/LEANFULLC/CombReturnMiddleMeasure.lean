import GW.LEANFULLC.CombReturnConditioning
import GW.LEANFULLC.CombReturnForcing

/-! The first-visit subprobability for the middle mark and its
half-line and score integrals in (S10.9). -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

noncomputable section

def combPeakInterval (D : CombDesign) (i : Fin 3) : Set ℝ :=
  Icc (coreStart i+1/20-D.peakWidth/2) (coreStart i+1/20+D.peakWidth/2)

theorem comb_peak_interval_contains {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {x : ℝ} (hx : D.peakAt i x ≠ 0) : x ∈ combPeakInterval D i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hs,_,_⟩ := h
  have hshift := hs (subset_closure (show x-coreStart i ∈ Function.support D.peak from hx))
  exact ⟨by linarith only [hshift.1], by linarith only [hshift.2]⟩

theorem comb_peak_interval_range {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    combPeakInterval D i ⊆ Icc (145/1000 : ℝ) (555/1000) := by
  obtain ⟨_,_,_,_,_,_,hw,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := h
  have hi₀ : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
  have hi₂ : ((i:ℕ):ℝ) ≤ 2 := by exact_mod_cast (show (i:ℕ) ≤ 2 by omega)
  intro x hx
  change coreStart i+1/20-D.peakWidth/2 ≤ x ∧
    x ≤ coreStart i+1/20+D.peakWidth/2 at hx
  unfold coreStart at hx
  exact ⟨by linarith only [hx.1, hw, hi₀], by linarith only [hx.2, hw, hi₂]⟩

def combMiddleFirst (D : CombDesign) (i : Fin 3) (u : ℝ) : Measure ℝ :=
  (combNonLeftFirst D i).withDensity (fun x => ENNReal.ofReal (combMiddleGivenNonLeft x u))

private theorem measurable_middle_given_nonLeft (u : ℝ) :
    Measurable (fun x => ENNReal.ofReal (combMiddleGivenNonLeft x u)) := by
  unfold combMiddleGivenNonLeft
  fun_prop

theorem comb_non_left_first_ae_peak {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    ∀ᵐ x ∂combNonLeftFirst D i, x ∈ combPeakInterval D i := by
  have hall := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc,_,_,_⟩ := h
  have hqC : Continuous (D.peakAt i) := hc.continuous.comp (continuous_id.sub continuous_const)
  have hw : Measurable (fun x => ENNReal.ofReal (D.peakAt i x*(1-x)/combNonLeftMass D i)) :=
    ((hqC.mul (continuous_const.sub continuous_id)).div_const _).measurable.ennreal_ofReal
  rw [combNonLeftFirst, ae_withDensity_iff hw]
  refine ae_of_all _ fun x hx => comb_peak_interval_contains hall i ?_
  intro hzero
  simp [hzero] at hx

theorem comb_middle_first_ae_peak {D : CombDesign} (h : D.allowed) (i : Fin 3) (u : ℝ) :
    ∀ᵐ x ∂combMiddleFirst D i u, x ∈ combPeakInterval D i :=
  (withDensity_absolutelyContinuous _ _).ae_le (comb_non_left_first_ae_peak h i)

private theorem comb_middle_first_weight {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {u : ℝ} (hu : u ∈ Icc (78/100 : ℝ) (869/1000)) :
    ∀ᵐ x ∂combNonLeftFirst D i, combMiddleGivenNonLeft x u ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [comb_non_left_first_ae_peak h i] with x hx
  have hrange := comb_peak_interval_range h i hx
  exact (comb_non_left_weights (by linarith only [hrange.2, hu.1])
    (by linarith only [hu.2])).1

theorem comb_middle_first_le {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {u : ℝ} (hu : u ∈ Icc (78/100 : ℝ) (869/1000)) :
    combMiddleFirst D i u ≤ combNonLeftFirst D i := by
  have hb : (fun x => ENNReal.ofReal (combMiddleGivenNonLeft x u)) ≤ᵐ[combNonLeftFirst D i] 1 := by
    filter_upwards [comb_middle_first_weight h i hu] with x hx
    simpa using ENNReal.ofReal_le_ofReal hx.2
  simpa only [combMiddleFirst, withDensity_one] using withDensity_mono hb

theorem comb_middle_first_finite {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {u : ℝ} (hu : u ∈ Icc (78/100 : ℝ) (869/1000)) :
    IsFiniteMeasure (combMiddleFirst D i u) := by
  letI := comb_non_left_first_probability h i
  exact isFiniteMeasure_of_le _ (comb_middle_first_le h i hu)

theorem comb_middle_first_integral {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {u : ℝ} (hu : u ∈ Icc (78/100 : ℝ) (869/1000)) (f : ℝ → ℝ) :
    (∫ x, f x ∂combMiddleFirst D i u) =
      (∫ x, f x*(D.peakAt i x*(u-x)) ∂combCoreLaw i)/combNonLeftMass D i := by
  rw [combMiddleFirst, integral_withDensity_eq_integral_toReal_smul
    (measurable_middle_given_nonLeft u) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← comb_profile_middle_expectation h i u f]
  apply integral_congr_ae
  filter_upwards [comb_middle_first_weight h i hu] with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal hx.1, mul_comm]

theorem comb_middle_first_halfline {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {u : ℝ} (hu : u ∈ Icc (78/100 : ℝ) (869/1000)) (q : ℝ) :
    (combMiddleFirst D i u).real (Iic q) =
      (∫ x in Iic q, D.peakAt i x*(u-x) ∂combCoreLaw i)/combNonLeftMass D i := by
  have heq := comb_middle_first_integral h i hu ((Iic q).indicator (fun _ => (1 : ℝ)))
  rw [integral_indicator measurableSet_Iic, integral_const, smul_eq_mul, mul_one,
    measureReal_def, Measure.restrict_apply_univ, ← measureReal_def] at heq
  rw [heq]
  congr 1
  rw [← integral_indicator measurableSet_Iic]
  congr 1
  funext x
  by_cases hx : x ∈ Iic q <;> simp [hx]

theorem comb_middle_first_score {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {u : ℝ} (hu : u ∈ Icc (78/100 : ℝ) (869/1000)) (F : ℝ → ℝ) (y : ℝ) :
    (∫ x, (F x-x)/(y-x)^2 ∂combMiddleFirst D i u) =
      (∫ x, (F x-x)*combReturnForcing D i u y x ∂combCoreLaw i)/combNonLeftMass D i := by
  rw [comb_middle_first_integral h i hu]
  congr 1
  congr 1
  funext x
  simp only [combReturnForcing, div_eq_mul_inv]
  ring

#print axioms comb_peak_interval_range
#print axioms comb_non_left_first_ae_peak
#print axioms comb_middle_first_le
#print axioms comb_middle_first_halfline
#print axioms comb_middle_first_score

end

end GW.LEANFULLC
