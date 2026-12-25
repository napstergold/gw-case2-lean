import GW.LEANFULLC.AnchorMoment
import GW.LEANFULLC.Statement

/-! The second half of Theorem 8 and the signed cutoff estimate it uses. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLD

open LEANG1 LEANINT3 LEANINT10 LEANFULLC LEANMIX
open LEANQR (symmetricRow)

noncomputable section

/-- (S10.16), with the radius and cutoff functions of (S10.12) held
fixed. The coefficient is chosen before the exception budget. The same
event works for every maximizer and every centre in the neighbourhood. -/
def S10_16 (D : CombDesign) (t d₀ : ℝ) (χ ω : ℝ → ℝ)
    (μ : Measure (Schedule 1)) : Prop :=
  ∃ c₅ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
    let n := D.n j
    let h := (n : ℝ) ^ (-(1 / 3 : ℝ))
    let S := (n : ℝ) ^ (-(1 / 1000 : ℝ))
    LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
      ∀ F ∈ fits row, ∀ y, |y - t| ≤ d₀ →
        cutoffMoment (fun p => symmetricRow D.density p.1 p.2) χ ω F y S ≤
          -(c₅ * Real.log n * D.a j * h))

/-- Sufficiency in (S10.2), on the original marked law at all sample sizes. -/
def CombSufficiency (D : CombDesign) [IsProbabilityMeasure D.visitLaw]
    (t : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] : Prop :=
  Tendsto D.threshold atTop (𝓝 0) →
    ∀ (chooseFit : FitSelection) (hvalue : ∀ n, Measurable (fun s => chooseFit n s t)),
      MaximizingSelection 0 1 ν D.visitLaw chooseFit →
        HasChernoffLimit ν D.visitLaw t t (cherScale 1 D.kappa) chooseFit hvalue

/-- (S10.3) on the original marked law. The bound uses the whole
maximizing set, and its shift coefficient is independent of the
subsequence, the threshold lower bound and the test level. -/
def CombOneSided (D : CombDesign) (t : ℝ) (ν : Measure ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ (indices : ℕ → ℕ), StrictMono indices →
    ∀ d > (0 : ℝ), (∀ j, d ≤ D.threshold (indices j)) →
      ∀ z : ℝ,
        (chernoffLaw : Measure ℝ) {u | cherScale 1 D.kappa * u ≤ z + c * d} ≤
          liminf (fun j =>
            originalSampleLaw ν D.visitLaw (D.n (indices j))
              {s | highestScaledFit t s ≤ z}) atTop

/-- The final statement uses exactly Track C's design and target. -/
abbrev CombThresholdTarget : Prop := CombThresholdStatement

end

end GW.LEANFULLD
