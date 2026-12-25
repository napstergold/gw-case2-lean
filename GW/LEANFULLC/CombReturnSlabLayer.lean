import GW.LEANFULLC.CombReturnSlabMean

/-! Integration of fitted excursions on a single sample, with no
measurability assumption on the choice of fit. -/

open MeasureTheory Set Filter
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1

/-- For every retained second visit, the radii between the lower cutoff
and the excess fitted error are covered by the common sample event.
Integrating their length gives the first bound in (S10.11). -/
theorem comb_return_slab_layer {D : CombDesign} (hD : D.allowed) {n : ℕ}
    (w : Sample n) (ν : Measure ℝ) [IsFiniteMeasure ν] {V : Set ℝ} (hV : MeasurableSet V)
    {e : ℝ → ℝ} (he : Measurable e) {h R B : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B)
    (hcap : ∀ u ∈ V, |e u| ≤ R)
    (hcover : ∀ u ∈ V, ∀ x ∈ Ioc h R, 3*B+x < |e u| →
      w ∈ combReturnBothSlabFailures D u x) :
    ENNReal.ofReal (∫ u, |e u| ∂ν.restrict V) ≤
      ENNReal.ofReal (3*B+h)*ν V + combReturnSlabIntegral D (ν.restrict V) h R w := by
  let E : Set (ℝ × ℝ) := {p | w ∈ combReturnBothSlabFailures D p.1 p.2}
  let η := (volume : Measure ℝ).restrict (Ioc h R)
  have hE : MeasurableSet E :=
    measurableSet_combReturnBothSlabFailures_preimage hD measurable_fst measurable_snd
      measurable_const
  have heI : Integrable (fun u => |e u|) (ν.restrict V) := by
    apply (integrable_const R).mono' he.abs.aestronglyMeasurable
    exact (ae_restrict_mem hV).mono fun u hu => by simpa using hcap u hu
  rw [ofReal_integral_eq_lintegral_ofReal heI (Eventually.of_forall fun _ => abs_nonneg _)]
  change _ ≤ _ + ∫⁻ p, E.indicator 1 p ∂(ν.restrict V).prod η
  have hconst := lintegral_const (μ := ν.restrict V) (ENNReal.ofReal (3*B+h))
  rw [Measure.restrict_apply_univ] at hconst
  rw [lintegral_prod _ (measurable_one.indicator hE).aemeasurable, ← hconst,
    ← lintegral_add_left measurable_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hV] with u hu
  change ENNReal.ofReal |e u| ≤ ENNReal.ofReal (3*B+h) + ∫⁻ x, E.indicator 1 (u,x) ∂η
  let top := |e u|-3*B
  let J := Ioo h top
  have hJ : J ⊆ Ioc h R := fun x hx => ⟨hx.1, by
    have hx' : x < |e u|-3*B := hx.2
    linarith only [hx',hcap u hu,hB]⟩
  have hind : ∀ x : ℝ, J.indicator (1 : ℝ → ℝ≥0∞) x ≤ E.indicator 1 (u,x) := by
    intro x
    by_cases hx : x ∈ J
    · have hmem : (u,x) ∈ E :=
        hcover u hu x (hJ hx) (by linarith only [show x < |e u|-3*B from hx.2])
      rw [indicator_of_mem hx, indicator_of_mem hmem]
      exact le_rfl
    · rw [indicator_of_not_mem hx]
      exact zero_le _
  have hlen := lintegral_mono (μ := η) hind
  rw [lintegral_indicator_one measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr hJ, Real.volume_Ioo] at hlen
  by_cases hsmall : |e u| ≤ 3*B+h
  · exact (ENNReal.ofReal_le_ofReal hsmall).trans le_self_add
  · have hpos : 0 ≤ top-h := by
      dsimp [top]
      linarith only [lt_of_not_ge hsmall]
    have heq : |e u| = (3*B+h)+(top-h) := by dsimp [top]; ring
    rw [heq, ENNReal.ofReal_add (by positivity) hpos]
    exact add_le_add_left hlen _

#print axioms comb_return_slab_layer

end GW.LEANFULLC
