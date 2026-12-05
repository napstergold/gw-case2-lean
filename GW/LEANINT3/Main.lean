import GW.LEANH2.Oracle
import GW.LEANH3.Chernoff
import GW.LEANH4.Experiment

/-! The compact GW assembly with the constructed Brownian process,
the selected NPMLE, and the retained true-exterior sample oracle. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANINT3

open LEANINT2 LEANH3 LEANG5

/-- The left-anchored retained oracle with the manuscript's window cutoff. -/
noncomputable def retainedOracle (y α z : ℝ) (R n : ℕ) (ω : Outcomes) (s : ℝ) : ℝ :=
  let r := (((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ))⁻¹
  LEANH2.oracle y (r * Real.log n ^ α) r (LEANINT.testLevel y z n) R
    (samplePrefix n ω) s

/-- The standard Chernoff law from two independent copies of the constructed
half-line Brownian motion. -/
noncomputable def chernoffLaw : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map
    (⟨dyadicNoiseMeasure.prod dyadicNoiseMeasure, inferInstance⟩ :
      ProbabilityMeasure (DyadicNoise × DyadicNoise))
    (LEANBM.measurable_chernoff
      (fun q => LEANBM.measurable_twoSided measurable_continuousDyadic q)).aemeasurable

private theorem measurable_fitValue (n : ℕ) (y : ℝ) :
    Measurable (fun ω => LEANH4.representative (samplePrefix n ω) y) :=
  LEANH4.measurable_representative.comp ((measurable_prefix n).prodMk measurable_const)

/-- Conditional compact-design convergence. The model-level oracle window
limit and the common switch exception are the remaining statistical inputs. -/
theorem compact_design_of_retained_estimates
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (LEANG1.originalDesign a b k)]
    (hk : 0 < k (t₀, t₀)) (d : LEANG1.Observation) (α : ℝ) :
    let y := cdf ν t₀
    let μ := LEANG1.compactScheduleLaw a b k (cdf ν)
    let σ := Real.sqrt (2 * (k (t₀, t₀) / f t₀ ^ 2) / 3)
    ∀ hμ : IsProbabilityMeasure μ,
      let P := rowProbability d μ hμ
      (∀ z R, 0 < R →
        WindowLimit P ⟨dyadicNoiseMeasure.prod dyadicNoiseMeasure, inferInstance⟩
          R (oracleScore (B := continuousDyadic) σ z) (retainedOracle y α z R)) →
      (∀ z ε, 0 < ε → ∀ᶠ R : ℕ in atTop,
        ∀ δ ξ : ℝ, 0 < δ → δ < (R : ℝ) → 0 < ξ → ∀ᶠ n in atTop,
          LEANG3.Except (P n : Measure Outcomes) (ENNReal.ofReal ε)
            (fun ω => SwitchReady (samplePrefix n ω) y z R δ ξ
              (retainedOracle y α z R n ω))) →
      let scaled := fun (n : ℕ) ω =>
        ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) *
          (LEANH4.representative (samplePrefix n ω) y - y)
      let dilation := fun x : ℝ => (6 * f t₀ ^ 2 / k (t₀, t₀)) ^ (1 / 3 : ℝ) * x
      Tendsto (fun n => (P n).map
        (measurable_const.mul ((measurable_fitValue n y).sub measurable_const) :
          Measurable (scaled n)).aemeasurable) atTop
        (𝓝 (chernoffLaw.map
          (measurable_const.mul measurable_id : Measurable dilation).aemeasurable)) := by
  intro y μ σ hμ P hwindow hswitch
  have hf := hpos t₀ (Ioo_subset_Icc_self ht)
  have hvar : 0 < 2 * (k (t₀, t₀) / f t₀ ^ 2) / 3 := by positivity
  exact LEANH4.compact_design_with_representative ht hcont hpos ν hν k hk d
    dyadicNoiseMeasure continuousDyadic measurable_continuousDyadic
    continuousDyadic_finiteIndependentIncrements (fun _ _ => continuousDyadic_increment_law)
    ae_continuous_continuousDyadic (Real.sqrt_pos.2 hvar) (Real.sq_sqrt hvar.le)
    (retainedOracle y α) hμ hwindow hswitch

#print axioms compact_design_of_retained_estimates
#print axioms dyadic_chernoff_noAtoms
#print axioms dyadic_oracle_whole_law
#print axioms LEANH4.compact_design_with_representative
#print axioms LEANINT2.compact_design_from_sampling

end GW.LEANINT3
