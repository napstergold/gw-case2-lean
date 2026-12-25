import GW.LEANFULLC.CombReturnSample
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Conditional first visits and marks for a retained row in S10.3. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX

noncomputable section

private def markWeight (z : ℝ × ℝ) : ℝ≥0∞ :=
  min 1 (ENNReal.ofReal (combMiddleGivenNonLeft z.2 z.1))

private theorem measurable_markWeight : Measurable markWeight := by
  unfold markWeight combMiddleGivenNonLeft
  fun_prop

private def returnMark : Kernel (ℝ × ℝ) Bool where
  toFun z := markWeight z • Measure.dirac true + (1-markWeight z) • Measure.dirac false
  measurable' := by
    apply Measure.measurable_measure.2
    intro s hs
    simpa only [Measure.add_apply, Measure.smul_apply, smul_eq_mul] using
      (measurable_markWeight.mul (measurable_const (a := Measure.dirac true s))).add
        ((measurable_const.sub measurable_markWeight).mul
          (measurable_const (a := Measure.dirac false s)))

private theorem returnMark_markov : IsMarkovKernel returnMark := by
  constructor
  intro z
  constructor
  have hp : markWeight z ≤ 1 := min_le_left _ _
  change (markWeight z • Measure.dirac true +
    (1-markWeight z) • Measure.dirac false) univ = 1
  simpa only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem
    (mem_univ _), mul_one, add_comm] using tsub_add_cancel_of_le hp

private theorem returnMark_apply (z : ℝ × ℝ) {s : Set Bool} (hs : MeasurableSet s) :
    returnMark z s =
      s.indicator (fun _ => markWeight z) true +
      s.indicator (fun _ => 1-markWeight z) false := by
  simp only [returnMark, Kernel.coe_mk, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ hs]
  congr 1
  · by_cases ht : true ∈ s <;> simp [ht]
  · by_cases hf : false ∈ s <;> simp [hf]

/-- For a labelled non-left row, first draw from the tilted first-visit
law. Then draw the middle mark using the observed second visit. -/
def combReturnRowKernel (D : CombDesign) (i : Fin 3) : Kernel ℝ (ℝ × Bool) := by
  letI : IsMarkovKernel returnMark := returnMark_markov
  exact Kernel.const ℝ (combNonLeftFirst D i) ⊗ₖ returnMark

theorem comb_return_row_markov {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    IsMarkovKernel (combReturnRowKernel D i) := by
  letI := comb_non_left_first_probability h i
  letI := returnMark_markov
  unfold combReturnRowKernel
  infer_instance

private def conditionalWeight (b : Bool) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal <| if b then combMiddleGivenNonLeft z.1 z.2
    else 1-combMiddleGivenNonLeft z.1 z.2

private theorem measurable_conditionalWeight (b : Bool) : Measurable (conditionalWeight b) := by
  cases b <;> unfold conditionalWeight combMiddleGivenNonLeft <;> simp only
    [Bool.false_eq_true, if_false, if_true] <;> fun_prop

private theorem returnMark_weights {u x : ℝ} (hx : x ∈ Icc (145/1000:ℝ) (555/1000))
    (hu : u ∈ combCheckpointBand) :
    markWeight (u,x) = conditionalWeight true (x,u) ∧
      1-markWeight (u,x) = conditionalWeight false (x,u) := by
  have hlo : (78/100:ℝ) ≤ u := hu.1
  have hhi : u ≤ (869/1000:ℝ) := hu.2
  have hp := (comb_non_left_weights (show x ≤ u by linarith only [hx.2,hlo])
    (show u < 1 by linarith only [hhi])).1
  have hp' : ENNReal.ofReal (combMiddleGivenNonLeft x u) ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal hp.2
  simp [markWeight, conditionalWeight, min_eq_right hp', ENNReal.ofReal_sub _ hp.1]

/-- Integrating out the first visit and the mark gives the two
mark-weighted sections of any measurable set of latent row values. -/
theorem comb_return_row_apply {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {u : ℝ} (hu : u ∈ combCheckpointBand) {s : Set (ℝ × Bool)} (hs : MeasurableSet s) :
    combReturnRowKernel D i u s =
      (∫⁻ x in (fun x => (x,true)) ⁻¹' s, conditionalWeight true (x,u)
        ∂combNonLeftFirst D i) +
      (∫⁻ x in (fun x => (x,false)) ⁻¹' s, conditionalWeight false (x,u)
        ∂combNonLeftFirst D i) := by
  letI := comb_non_left_first_probability h i
  letI := returnMark_markov
  rw [combReturnRowKernel, Kernel.compProd_apply hs, Kernel.const_apply]
  have hm (b : Bool) : Measurable (fun x : ℝ => (x,b)) :=
    measurable_id.prodMk measurable_const
  have hi : Measurable (fun x : ℝ => (x,u)) :=
    measurable_id.prodMk measurable_const
  have hw : Measurable (fun x => conditionalWeight true (x,u)) :=
    (measurable_conditionalWeight true).comp hi
  rw [← lintegral_indicator (hm true hs), ← lintegral_indicator (hm false hs),
    ← lintegral_add_left (hw.indicator (hm true hs))]
  apply lintegral_congr_ae
  filter_upwards [comb_non_left_first_ae_peak h i] with x hx
  rw [returnMark_apply _ (measurable_prodMk_left hs)]
  have H := returnMark_weights (comb_peak_interval_range h i hx) hu
  rw [H.2, H.1]
  rfl

#print axioms comb_return_row_markov
#print axioms comb_return_row_apply

end

end GW.LEANFULLC
