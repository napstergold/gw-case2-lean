import GW.LEANINT10.Selection
import GW.LEANFULLC.VisitMarginals
import GW.LEANINT3.Main
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.MetricSpace.Holder

/-! Statement targets from the ready manuscript. The two propositions at the
end of the two sections state the targets for this track. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ContDiff

namespace GW.LEANFULLC

open LEANG1 LEANINT3 LEANINT10

noncomputable section

def positiveHolderOn {X : Type*} [PseudoEMetricSpace X] (f : X → ℝ) (s : Set X) : Prop :=
  ∃ exponent constant : ℝ≥0, 0 < exponent ∧ HolderOnWith constant exponent f s

def LipschitzOn {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) (s : Set X) : Prop :=
  ∃ constant : ℝ≥0, LipschitzOnWith constant f s

def boundedOn {X : Type*} (f : X → ℝ) (s : Set X) : Prop :=
  ∃ bound : ℝ, ∀ x ∈ s, |f x| ≤ bound

def firstSectionVariation (a b width : ℝ) (k : ℝ × ℝ → ℝ) (u : ℝ) : ℝ≥0∞ :=
  eVariationOn (fun t => k (t,u)) (Icc a b ∩ Iio (u - width))

def secondSectionVariation (a b width : ℝ) (k : ℝ × ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  eVariationOn (fun u => k (t,u)) (Icc a b ∩ Ioi (t + width))

def finiteOuterSectionVariation (a b width : ℝ) (k : ℝ × ℝ → ℝ) : Prop :=
  AEMeasurable (firstSectionVariation a b width k) (volume.restrict (Icc a b)) ∧
  AEMeasurable (secondSectionVariation a b width k) (volume.restrict (Icc a b)) ∧
  (∫⁻ u in Icc a b, firstSectionVariation a b width k u) +
    (∫⁻ t in Icc a b, secondSectionVariation a b width k t) < ⊤

abbrev FitSelection := (n : ℕ) → OriginalSample n → ℝ → ℝ

def MaximizingSelection (a b : ℝ) (ν : Measure ℝ) (η : Measure (ℝ × ℝ))
    (chooseFit : FitSelection) : Prop :=
  ∀ n, ∀ᵐ s ∂originalSampleLaw ν η n, chooseFit n s ∈ originalFits a b s

def cherScale (fAtTarget kAtTarget : ℝ) : ℝ :=
  (6 * fAtTarget ^ 2 / kAtTarget) ^ (1 / 3 : ℝ)

def scaledError (center : ℝ) (n : ℕ) (value : ℝ) : ℝ :=
  ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) * (value - center)

def HasChernoffLimit (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (η : Measure (ℝ × ℝ)) [IsProbabilityMeasure η]
    (target center scale : ℝ) (chooseFit : FitSelection)
    (hvalue : ∀ n, Measurable (fun s => chooseFit n s target)) : Prop :=
  Tendsto (fun n => ProbabilityMeasure.map
    (⟨originalSampleLaw ν η n, inferInstance⟩ : ProbabilityMeasure (OriginalSample n))
    (measurable_const.mul ((hvalue n).sub measurable_const) :
      Measurable (fun s => scaledError center n (chooseFit n s target))).aemeasurable)
    atTop (𝓝 (chernoffLaw.map
      (measurable_const.mul measurable_id : Measurable (fun z : ℝ => scale * z)).aemeasurable))

/-- Theorem 9. The pooled floor is required in the two Hölder cases. The
Lipschitz case allows zero marginal density away from the target. -/
def RoughVisitsStatement : Prop :=
  ∀ {a b target : ℝ}, target ∈ Ioo a b →
    ∀ (f : ℝ → ℝ) (k : ℝ × ℝ → ℝ) (ν : Measure ℝ)
      [IsProbabilityMeasure ν] [IsProbabilityMeasure (originalDesign a b k)],
    ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f) →
    (∃ c > (0 : ℝ), ∀ x ∈ Icc a b, c ≤ f x) →
    AEMeasurable k (volume.restrict (orderedTriangle a b)) →
    (∀ p ∈ closedOrdered a b, 0 ≤ k p) →
    0 < k (target,target) →
    ((LipschitzOn f (Icc a b) ∧ LipschitzOn k (closedOrdered a b)) ∨
      (pooledFloor a b k ∧ positiveHolderOn f (Icc a b) ∧
        (positiveHolderOn k (closedOrdered a b) ∨
          (boundedOn k (closedOrdered a b) ∧
            ∃ width > (0 : ℝ), positiveHolderOn k (orderedStrip a b width) ∧
              finiteOuterSectionVariation a b width k)))) →
    ∀ (chooseFit : FitSelection) (hvalue : ∀ n, Measurable (fun s => chooseFit n s target)),
      MaximizingSelection a b ν (originalDesign a b k) chooseFit →
      HasChernoffLimit ν (originalDesign a b k) target (cdf ν target)
        (cherScale (f target) (k (target,target))) chooseFit hvalue

/-! Theorem 8. Coordinates are in physical units on [0,1]. Sequence index
0 is the paper's index 1. The parameters describe one fixed visit law. -/

structure CombDesign where
  lambda : ℝ
  theta : ℝ
  peakWidth : ℝ
  filler : ℝ
  n : ℕ → ℕ
  a : ℕ → ℝ
  bump : ℝ → ℝ
  peak : ℝ → ℝ

def coreStart (i : Fin 3) : ℝ := (1 / 10 : ℝ) + (i : ℕ) / 5

def core (i : Fin 3) : Set ℝ := Icc (coreStart i) (coreStart i + 1 / 10)

def returnBand (i : Fin 3) : Set ℝ :=
  Icc ((68 : ℝ) / 100 + (i : ℕ) / 50) ((70 : ℝ) / 100 + (i : ℕ) / 50)

def CombDesign.allowed (D : CombDesign) : Prop :=
  8 ≤ D.lambda ∧ (2 * 10^8 : ℝ) / D.lambda ≤ (1 / 1000 : ℝ) / 256 ∧
  0 < D.theta ∧ D.theta ≤ 1 / 8 ∧ 410 * D.theta * D.lambda ≤ (1 / 1000 : ℝ) / 16 ∧
  0 < D.peakWidth ∧ D.peakWidth ≤ 1 / 100 ∧
  500 * D.peakWidth * 1400 ≤ (1 / 1000 : ℝ) / 16 ∧
  0 < D.filler ∧ D.filler ≤ 1 / 100 ∧
  1028 * Real.sqrt D.filler + 205 * D.filler * D.lambda / 4 ≤ (1 / 1000 : ℝ) / 128 ∧
  (∀ j, ((D.n j : ℝ) ^ (-(1 / 1000 : ℝ))) ≤ D.a j ∧
    D.a j ≤ (2 : ℝ) ^ (-(j : ℝ) - 4) ∧
    D.a (j + 1) ≤ ((D.n j : ℝ) ^ (-(2 : ℤ))) / 2 ∧
    D.n j < D.n (j + 1) ∧ 2 * D.n j ≤ D.n (j + 1) ∧
    4 ≤ D.a j * (D.n j : ℝ) ^ (1 / 3 : ℝ) / (4 * D.lambda) ^ (2 / 3 : ℝ)) ∧
  ContDiff ℝ ∞ D.bump ∧
  tsupport D.bump ⊆ Ioo 0 (1 / 10 : ℝ) ∧
  (∀ x, 0 ≤ D.bump x ∧ D.bump x ≤ 1) ∧ (∀ x ∈ Icc (1 / 40 : ℝ) (3 / 40), D.bump x = 1) ∧
  ContDiff ℝ ∞ D.peak ∧
  tsupport D.peak ⊆ Icc ((1 / 20 : ℝ) - D.peakWidth / 2) (1 / 20 + D.peakWidth / 2) ∧
  (∀ x, 0 ≤ D.peak x ∧ D.peak x ≤ 2 / D.peakWidth) ∧ (∫ x, D.peak x) = 1

def CombDesign.bumpAt (D : CombDesign) (i : Fin 3) (x : ℝ) : ℝ :=
  D.bump (x - coreStart i)

def CombDesign.peakAt (D : CombDesign) (i : Fin 3) (x : ℝ) : ℝ :=
  D.peak (x - coreStart i)

def CombDesign.length (D : CombDesign) (j : ℕ) : ℝ := D.a j / 4

def CombDesign.start (D : CombDesign) (j : ℕ) : ℝ :=
  4 / 5 + ∑ i ∈ Finset.range j, 2 * D.length i

def CombDesign.cells (D : CombDesign) (j : ℕ) : ℕ :=
  ⌊(D.length j / D.lambda) ^ (2 / 3 : ℝ) *
    ((D.n j : ℝ) * D.a j) ^ (1 / 3 : ℝ)⌋₊

def CombDesign.spacing (D : CombDesign) (j : ℕ) : ℝ :=
  D.length j / D.cells j

def CombDesign.center (D : CombDesign) (j : ℕ) (i : Fin (D.cells j)) : ℝ :=
  D.start j + ((i : ℕ) + (1 / 2 : ℝ)) * D.spacing j

def CombDesign.stripWidth (D : CombDesign) (j : ℕ) : ℝ :=
  D.theta * D.spacing j / 4

def CombDesign.earlyReturns (D : CombDesign) : Set ℝ :=
  ⋃ j, ⋃ i : Fin (D.cells j),
    Icc (D.center j i - 2 * D.stripWidth j) (D.center j i - D.stripWidth j)

def CombDesign.lateReturns (D : CombDesign) : Set ℝ :=
  ⋃ j, ⋃ i : Fin (D.cells j),
    Icc (D.center j i + D.stripWidth j) (D.center j i + 2 * D.stripWidth j)

def CombDesign.kappa (D : CombDesign) : ℝ :=
  let mass := ∑' j, D.a j
  (1 - (567 / 10000 : ℝ) - mass - D.filler * (12 / 100 - D.theta * mass / 8)) /
    (3 * (∫ x, D.bump x) ^ 2 / 2)

def CombDesign.density (D : CombDesign) (p : ℝ × ℝ) : ℝ :=
  (closedOrdered 0 1).indicator (fun p =>
    D.kappa * (∑ i : Fin 3, D.bumpAt i p.1 * D.bumpAt i p.2) +
      (∑ i : Fin 3, (core i ×ˢ returnBand i).indicator (fun _ => (1 : ℝ)) p) +
      D.earlyReturns.indicator (fun _ => (8 / D.theta) * D.peakAt 1 p.1) p.2 +
      D.lateReturns.indicator (fun _ => (8 / D.theta) * D.peakAt 2 p.1) p.2 +
      ((Icc (75 / 100 : ℝ) (87 / 100)) \ (D.earlyReturns ∪ D.lateReturns)).indicator
        (fun _ => D.filler * D.peakAt 0 p.1) p.2 +
      (((Icc 0 (68 / 100 : ℝ) \ ⋃ i : Fin 3, core i) ∪ Icc (74 / 100) (75 / 100)) ×ˢ
        Icc (87 / 100) 1).indicator (fun _ => (1 : ℝ)) p) p

def CombDesign.visitLaw (D : CombDesign) : Measure (ℝ × ℝ) :=
  originalDesign 0 1 D.density

def CombDesign.threshold (D : CombDesign) (j : ℕ) : ℝ :=
  D.a j * Real.log (D.n j) ^ (1 / 3 : ℝ)

def highestScaledFit {n : ℕ} (target : ℝ) (sample : OriginalSample n) : ℝ :=
  sSup ((fun F : ℝ → ℝ => scaledError target n (F target)) '' originalFits 0 1 sample)

def EscapesLeft (ν : Measure ℝ) (η : Measure (ℝ × ℝ))
    (target : ℝ) (sizes : ℕ → ℕ) : Prop :=
  ∀ z : ℝ, Tendsto (fun j =>
    originalSampleLaw ν η (sizes j) {s | z < highestScaledFit target s}) atTop (𝓝 0)

/-- Theorem 8, including the asserted properties of the design and the
escape of the upper envelope along each indicated subsequence. The
probability instance for the visit law is an objective of the theorem. -/
def CombThresholdStatement : Prop :=
  ∀ (D : CombDesign), D.allowed →
    (∃ strip > (0 : ℝ), ContDiffOn ℝ ∞ D.density (orderedStrip 0 1 strip)) ∧
    boundedOn D.density (closedOrdered 0 1) ∧ pooledFloor 0 1 D.density ∧
    ∃ inst : IsProbabilityMeasure D.visitLaw,
      ∀ target ∈ Ioo (325 / 1000 : ℝ) (375 / 1000),
        0 < D.kappa ∧ D.density (target,target) = D.kappa ∧
        (∃ s : Set ℝ, IsOpen s ∧ target ∈ s ∧
          ContDiffOn ℝ ∞ (firstVisitDensity 1 D.density) s ∧
          ContDiffOn ℝ ∞ (secondVisitDensity 0 D.density) s ∧
          (∀ x ∈ s, 0 < firstVisitDensity 1 D.density x ∧
            0 < secondVisitDensity 0 D.density x)) ∧
        ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν = volume.restrict (Icc 0 1) →
          (∀ (chooseFit : FitSelection) (hvalue : ∀ n, Measurable (fun s => chooseFit n s target)),
            MaximizingSelection 0 1 ν D.visitLaw chooseFit →
            (@HasChernoffLimit ν _ D.visitLaw inst target target (cherScale 1 D.kappa)
              chooseFit hvalue ↔ Tendsto D.threshold atTop (𝓝 0))) ∧
          ∀ indices : ℕ → ℕ, StrictMono indices →
            Tendsto (D.threshold ∘ indices) atTop atTop →
            EscapesLeft ν D.visitLaw target (D.n ∘ indices)

end

end GW.LEANFULLC
