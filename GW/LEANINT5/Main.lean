import GW.LEANJ1.Drift
import GW.LEANJ2.SecondMoment
import GW.LEANJ3.Mesh
import GW.LEANH4.Representative

/-! Assemble the checked round-J oracle estimates on the same finite sample law. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANINT5

open LEANG1 LEANG5 LEANINT2 LEANINT3

/-- Compact-design convergence with the retained oracle obligations discharged. -/
theorem compact_design_of_analytic_budgets
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)]
    (hk : ContinuousOn k {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2})
    (hkpos : 0 < k (t₀, t₀)) (d : Observation)
    (chooseFit : (n : ℕ) → Sample n → ℝ → ℝ)
    (hvalue : ∀ n, Measurable (fun s => chooseFit n s (cdf ν t₀))) :
    let y := cdf ν t₀
    let μ := compactScheduleLaw a b k (cdf ν)
    let hμ := LEANINT4.compact_schedule_probability ht hf hpos ν hν k
    letI : IsProbabilityMeasure μ := hμ
    let P := rowProbability d μ hμ
    let α : ℝ := 5 / 12
    (∀ n, ∀ᵐ s ∂sampleLaw μ id n, chooseFit n s ∈ fits s) →
    LEANI2.AnalyticBudgets P y (retainedOracle y α) →
    let scaled := fun (n : ℕ) s => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) *
      (chooseFit n s y - y)
    let dilation := fun x : ℝ => (6 * f t₀ ^ 2 / k (t₀, t₀)) ^ (1 / 3 : ℝ) * x
    Tendsto (fun n => ProbabilityMeasure.map
      (⟨sampleLaw μ id n, sampleLaw_probability μ LEANMIX.validCDF_id n⟩ :
        ProbabilityMeasure (Sample n))
          (measurable_const.mul ((hvalue n).sub measurable_const) :
            Measurable (scaled n)).aemeasurable) atTop
      (𝓝 (chernoffLaw.map (measurable_const.mul measurable_id :
        Measurable dilation).aemeasurable)) := by
  intro y μ hμ P α hfit hbudgets
  refine LEANINT4.compact_design_of_sample_estimates ht hf hpos ν hν k hk hkpos d
    chooseFit hvalue hfit (LEANJ1.compact_signed_cell_mean ht hf hpos ν hν k hk hkpos)
    ?_ (LEANJ3.compact_design_mesh ht hf hpos ν hν k hk hkpos d) hbudgets
  intro z R s t _ hst _
  exact LEANJ2.compact_design_cell_second_moment ht hf hpos ν hν k hk hkpos
    (by norm_num : (0 : ℝ) < 5 / 12) (z := z) hst

/-- The existing measurable representative supplies both estimator premises. -/
theorem compact_representative_of_analytic_budgets
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)]
    (hk : ContinuousOn k {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2})
    (hkpos : 0 < k (t₀, t₀)) (d : Observation) :
    let y := cdf ν t₀
    let μ := compactScheduleLaw a b k (cdf ν)
    let hμ := LEANINT4.compact_schedule_probability ht hf hpos ν hν k
    letI : IsProbabilityMeasure μ := hμ
    let P := rowProbability d μ hμ
    let α : ℝ := 5 / 12
    LEANI2.AnalyticBudgets P y (retainedOracle y α) →
    let hvalue (n : ℕ) : Measurable (fun s : Sample n => LEANH4.representative s y) :=
      LEANH4.measurable_representative.comp (measurable_id.prodMk measurable_const)
    let scaled := fun (n : ℕ) s => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) *
      (LEANH4.representative s y - y)
    let dilation := fun x : ℝ => (6 * f t₀ ^ 2 / k (t₀, t₀)) ^ (1 / 3 : ℝ) * x
    Tendsto (fun n => ProbabilityMeasure.map
      (⟨sampleLaw μ id n, sampleLaw_probability μ LEANMIX.validCDF_id n⟩ :
        ProbabilityMeasure (Sample n))
          (measurable_const.mul ((hvalue n).sub measurable_const) :
            Measurable (scaled n)).aemeasurable) atTop
      (𝓝 (chernoffLaw.map (measurable_const.mul measurable_id :
        Measurable dilation).aemeasurable)) := by
  intro y μ hμ P α hbudgets
  exact compact_design_of_analytic_budgets ht hf hpos ν hν k hk hkpos d
    (fun _ => LEANH4.representative)
    (fun _ => LEANH4.measurable_representative.comp (measurable_id.prodMk measurable_const))
    (fun _ => Filter.Eventually.of_forall LEANH4.representative_mem_fits)
    hbudgets

#print axioms compact_design_of_analytic_budgets
#print axioms compact_representative_of_analytic_budgets

end GW.LEANINT5
