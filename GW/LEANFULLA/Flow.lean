import GW.LEANFULLA.Bridge
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Visit balance at the level of measures identifies the continuous
row weights also at the endpoints of the quantile interval. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLA

open LEANMIX

private theorem tailDensity_add {f g : ℝ → ℝ} (hg : Measurable g)
    (hf₀ : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f x) (hg₀ : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ g x) :
    tailDensity (fun x => f x + g x) = tailDensity f + tailDensity g := by
  have hm : Measurable (ENNReal.ofReal ∘ g) := hg.ennreal_ofReal
  unfold tailDensity
  rw [← withDensity_add_right _ hm]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
    with x hx
  exact ENNReal.ofReal_add (hf₀ x hx) (hg₀ x hx)

private theorem eqOn_of_tailDensity_eq {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f x) (hg₀ : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ g x)
    (hfc : ContinuousOn f (Icc 0 1)) (hgc : ContinuousOn g (Icc 0 1))
    (h : tailDensity f = tailDensity g) : EqOn f g (Icc 0 1) := by
  let ν := (volume : Measure ℝ).restrict (Ioo 0 1)
  have hmf : AEMeasurable (ENNReal.ofReal ∘ f) ν := hf.ennreal_ofReal.aemeasurable
  have hmg : AEMeasurable (ENNReal.ofReal ∘ g) ν := hg.ennreal_ofReal.aemeasurable
  have halmost := (withDensity_eq_iff_of_sigmaFinite hmf hmg).mp h
  have he : f =ᵐ[ν] g := by
    filter_upwards [halmost, ae_restrict_mem (μ := volume)
      (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with x hx hxU
    exact (ENNReal.ofReal_eq_ofReal_iff (hf₀ x hxU) (hg₀ x hxU)).mp hx
  have heq : ν = volume.restrict (Icc (0 : ℝ) 1) := Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [heq] at he
  exact Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) zero_ne_one he hfc hgc

/-- Once the two pair marginals are expressed by their row densities,
visit balance gives the analytic flow equation on the whole closed
interval. The endpoints follow from continuity of the two row weights. -/
theorem mixed_flow_of_density_marginals (μ : Design) {s₀ s₁ lo up : ℝ → ℝ}
    (hfirst : firstMeasure μ = tailDensity s₀) (hlast : lastMeasure μ = tailDensity s₁)
    (hlo : (adjacentMeasure μ).map Prod.snd = tailDensity lo)
    (hup : (adjacentMeasure μ).map Prod.fst = tailDensity up)
    (hs₀ : Measurable s₀) (hs₁ : Measurable s₁) (hmlo : Measurable lo) (hmup : Measurable up)
    (h₀ : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ s₀ x) (h₁ : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ s₁ x)
    (hl : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ lo x) (hu : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ up x)
    (hc₀ : ContinuousOn (fun x => s₀ x + lo x) (Icc 0 1))
    (hc₁ : ContinuousOn (fun x => s₁ x + up x) (Icc 0 1)) :
    EqOn (fun x => s₀ x + lo x) (fun x => s₁ x + up x) (Icc 0 1) := by
  obtain ⟨hleft, hright⟩ := LEANMIX.visit_balance μ
  apply eqOn_of_tailDensity_eq (hs₀.add hmlo) (hs₁.add hmup)
    (fun x hx => add_nonneg (h₀ x hx) (hl x hx))
    (fun x hx => add_nonneg (h₁ x hx) (hu x hx)) hc₀ hc₁
  rw [tailDensity_add hmlo h₀ hl, tailDensity_add hmup h₁ hu,
    ← hfirst, ← hlast, ← hlo, ← hup, hleft, hright]

#print axioms mixed_flow_of_density_marginals

end GW.LEANFULLA
