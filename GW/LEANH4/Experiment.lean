import GW.LEANH4.Representative
import GW.LEANINT2.Experiment

/-! The compact sampling endpoint with the selected ordinary NPMLE. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANH4

open LEANINT2

variable {Θ : Type*} [MeasurableSpace Θ]

private theorem measurable_sample_fit (n : ℕ) (y : ℝ) :
    Measurable (fun ω => representative (samplePrefix n ω) y) :=
  measurable_representative.comp ((measurable_prefix n).prodMk measurable_const)

/-- The compact-design convergence statement for the explicit representative,
whose measurability and likelihood maximality require no sampling assumptions. -/
theorem compact_design_with_representative
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (LEANG1.originalDesign a b k)]
    (hk : 0 < k (t₀, t₀)) (d : LEANG1.Observation)
    (H : Measure Θ) [IsProbabilityMeasure H]
    (B : ℝ≥0 → Θ → ℝ) (hm : ∀ t, Measurable (B t))
    (hi : LEANBM2.FiniteIndependentIncrements B H)
    (hl : ∀ s t : ℝ≥0, s ≤ t → H.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s))
    (hc : ∀ᵐ ω ∂H, Continuous (B · ω))
    {σ : ℝ} (hσ : 0 < σ) (hvar : σ ^ 2 = 2 * (k (t₀, t₀) / f t₀ ^ 2) / 3)
    (oracle : ℝ → ℕ → ℕ → Outcomes → ℝ → ℝ) :
    let y := cdf ν t₀
    let μ := LEANG1.compactScheduleLaw a b k (cdf ν)
    ∀ hμ : IsProbabilityMeasure μ,
      let P := rowProbability d μ hμ
      (∀ z R, 0 < R →
        WindowLimit P ⟨H.prod H, inferInstance⟩ R (LEANG5.oracleScore (B := B) σ z) (oracle z R)) →
      (∀ z ε, 0 < ε → ∀ᶠ R : ℕ in atTop,
        ∀ δ ξ : ℝ, 0 < δ → δ < (R : ℝ) → 0 < ξ → ∀ᶠ n in atTop,
          LEANG3.Except (P n : Measure Outcomes) (ENNReal.ofReal ε)
            (fun ω => SwitchReady (samplePrefix n ω) y z R δ ξ (oracle z R n ω))) →
      let Z : ProbabilityMeasure ℝ :=
        ProbabilityMeasure.map (⟨H.prod H, inferInstance⟩ : ProbabilityMeasure (Θ × Θ))
          (LEANBM.measurable_chernoff (fun q => LEANBM.measurable_twoSided hm q)).aemeasurable
      let scaled := fun (n : ℕ) ω => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) * (representative (samplePrefix n ω) y - y)
      let dilation := fun x : ℝ => (6 * f t₀ ^ 2 / k (t₀, t₀)) ^ (1 / 3 : ℝ) * x
      Tendsto (fun n => (P n).map
        (measurable_const.mul ((measurable_sample_fit n y).sub measurable_const) :
          Measurable (scaled n)).aemeasurable) atTop
        (𝓝 (Z.map (measurable_const.mul measurable_id : Measurable dilation).aemeasurable)) := by
  intro y μ hμ
  exact compact_design_from_sampling ht hcont hpos ν hν k hk d H B hm hi hl hc hσ hvar
    (fun n ω => representative (samplePrefix n ω)) (fun n => measurable_sample_fit n y)
    oracle hμ (fun n => Eventually.of_forall fun ω =>
      representative_mem_fits (samplePrefix n ω))

#print axioms compact_design_with_representative

end GW.LEANH4
