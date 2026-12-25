import GW.LEANFULLC.CombReturnKernel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The oracle increment and the half-line indicator under the
conditional law at an actual second visit. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open private markWeight returnMark returnMark_markov conditionalWeight returnMark_weights
  from GW.LEANFULLC.CombReturnKernel

noncomputable section

theorem comb_return_row_ae_peak {D : CombDesign} (h : D.allowed) (i : Fin 3) (u : ℝ) :
    ∀ᵐ z ∂combReturnRowKernel D i u, z.1 ∈ combPeakInterval D i := by
  letI := comb_non_left_first_probability h i
  letI := returnMark_markov
  unfold combReturnRowKernel
  apply Kernel.ae_compProd_of_ae_ae (measurable_fst measurableSet_Icc)
  rw [Kernel.const_apply]
  exact (comb_non_left_first_ae_peak h i).mono fun _ hx => Filter.Eventually.of_forall fun _ => hx

theorem comb_return_row_score_bound {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {u : ℝ} (hu : u ∈ combCheckpointBand) :
    ∀ᵐ z ∂combReturnRowKernel D i u, |combReturnScore z.2 u z.1| ≤ 14 :=
  (comb_return_row_ae_peak h i u).mono fun _ hz =>
    (comb_return_score_moments (comb_peak_interval_range h i hz) hu).2.2.2 _

theorem measurable_combReturnScore (u : ℝ) :
    Measurable (fun z : ℝ × Bool => combReturnScore z.2 u z.1) := by
  unfold combReturnScore
  exact Measurable.ite (measurable_snd (measurableSet_singleton true))
    (by fun_prop) measurable_const

theorem comb_return_row_score_integrable {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {u : ℝ} (hu : u ∈ combCheckpointBand) :
    Integrable (fun z : ℝ × Bool => combReturnScore z.2 u z.1) (combReturnRowKernel D i u) := by
  letI := comb_return_row_markov h i
  exact (integrable_const (14 : ℝ)).mono' (measurable_combReturnScore u).aestronglyMeasurable
    ((comb_return_row_score_bound h i hu).mono fun _ hz => by simpa [Real.norm_eq_abs] using hz)

theorem comb_return_row_score_centered {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {u : ℝ} (hu : u ∈ combCheckpointBand) :
    (∫ z : ℝ × Bool, combReturnScore z.2 u z.1 ∂combReturnRowKernel D i u) = 0 := by
  letI := comb_non_left_first_probability h i
  letI := returnMark_markov
  have hI := comb_return_row_score_integrable h i hu
  unfold combReturnRowKernel at hI ⊢
  rw [ProbabilityTheory.integral_compProd hI, Kernel.const_apply, ← integral_zero]
  apply integral_congr_ae
  filter_upwards [comb_non_left_first_ae_peak h i] with x hx
  have hr := comb_peak_interval_range h i hx
  have H := returnMark_weights hr hu
  have hp : markWeight (u,x) ≤ 1 := min_le_left _ _
  have hq : 1-markWeight (u,x) ≤ 1 := tsub_le_self
  have hI' (b : Bool) (c : ℝ≥0∞) (hc : c ≤ 1) :
      Integrable (fun m => combReturnScore m u x) (c • Measure.dirac b) :=
    integrable_dirac.smul_measure (ne_top_of_le_ne_top ENNReal.one_ne_top hc)
  unfold returnMark
  rw [Kernel.coe_mk, integral_add_measure (hI' true _ hp) (hI' false _ hq)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  rw [H.2, H.1]
  have hu₀ : (78/100:ℝ) ≤ u := hu.1
  have hu₁ : u ≤ (869/1000:ℝ) := hu.2
  have hp' := (comb_non_left_weights (show x ≤ u by linarith only [hr.2,hu₀])
    (show u < 1 by linarith only [hu₁])).1
  simp only [conditionalWeight, if_true, Bool.false_eq_true, if_false,
    ENNReal.toReal_ofReal hp'.1, ENNReal.toReal_ofReal (sub_nonneg.2 hp'.2)]
  exact (comb_return_score_moments hr hu).1

/-- The conditional probability of the middle half-line event is
the term subtracted in the discrepancy in S10.3. -/
theorem comb_return_row_middle_halfline {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {u : ℝ} (hu : u ∈ combCheckpointBand) (q : ℝ) :
    (combReturnRowKernel D i u).real (Iic q ×ˢ {true}) =
      (∫ x in Iic q, D.peakAt i x*(u-x) ∂combCoreLaw i)/combNonLeftMass D i := by
  have htrue : (fun x : ℝ => (x,true)) ⁻¹' (Iic q ×ˢ {true}) = Iic q := by
    ext; simp
  have hfalse : (fun x : ℝ => (x,false)) ⁻¹' (Iic q ×ˢ {true}) = ∅ := by
    ext; simp
  rw [measureReal_def, comb_return_row_apply h i hu (measurableSet_Iic.prod (measurableSet_singleton _)),
    htrue, hfalse, Measure.restrict_empty, lintegral_zero_measure, add_zero,
    ← withDensity_apply _ measurableSet_Iic, ← measureReal_def]
  exact comb_middle_first_halfline h i hu q

#print axioms comb_return_row_ae_peak
#print axioms comb_return_row_score_bound
#print axioms comb_return_row_score_centered
#print axioms comb_return_row_middle_halfline

end

end GW.LEANFULLC
