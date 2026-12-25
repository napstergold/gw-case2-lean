import GW.LEANMIX.Hellinger
import GW.LEANINT3.Main
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Statement targets for Theorems 2, 4 and 6. The targets are propositions. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace GW.LEANFULLA

abbrev OriginalSchedule (a b : ℝ) (m : ℕ) :=
  {v : Fin (m + 1) → ℝ // StrictMono v ∧ ∀ i, v i ∈ Ioo a b}

abbrev ScheduleDraw (a b : ℝ) := Σ m : ℕ, OriginalSchedule a b m
abbrev Observation (a b : ℝ) := Σ m : ℕ, OriginalSchedule a b m × Fin (m + 2)
abbrev Sample (a b : ℝ) (n : ℕ) := Fin n → Observation a b

/-- An event on a visit belongs to the cell on its left. -/
def observe {a b : ℝ} (s : ScheduleDraw a b) (x : ℝ) : Observation a b :=
  ⟨s.1, s.2, ⟨(Finset.univ.filter fun i => s.2.val i < x).card,
    (Finset.card_le_univ _).trans_lt (by simp)⟩⟩

/-- The product experiment draws independent schedules and event times. -/
def sampleLaw {a b : ℝ} (η : Measure (ScheduleDraw a b)) (ν : Measure ℝ)
    (n : ℕ) : Measure (Sample a b n) :=
  (Measure.pi fun _ : Fin n => η.prod ν).map fun x i => observe (x i).1 (x i).2

/-- The schedules of length `m + 1`, with their original mixing mass. -/
def stratum {a b : ℝ} (η : Measure (ScheduleDraw a b)) (m : ℕ) :
    Measure (OriginalSchedule a b m) := η.comap (Sigma.mk m)

def visitIntensity {a b : ℝ} (η : Measure (ScheduleDraw a b)) (H : ℝ → ℝ) : Measure ℝ :=
  Measure.sum fun m => ∑ i : Fin (m + 1), ((stratum η m).map fun s => H (s.val i))

def truncatedVisitIntensity {a b : ℝ} (η : Measure (ScheduleDraw a b)) (H : ℝ → ℝ)
    (N : ℕ) : Measure ℝ :=
  Measure.sum fun m => if m + 1 ≤ N then
    ∑ i : Fin (m + 1), ((stratum η m).map fun s => H (s.val i)) else 0

def firstIntensity {a b : ℝ} (η : Measure (ScheduleDraw a b)) (H : ℝ → ℝ) : Measure ℝ :=
  Measure.sum fun m => (stratum η m).map fun s => H (s.val 0)

def lastIntensity {a b : ℝ} (η : Measure (ScheduleDraw a b)) (H : ℝ → ℝ) : Measure ℝ :=
  Measure.sum fun m => (stratum η m).map fun s => H (s.val (Fin.last m))

def adjacentIntensity {a b : ℝ} (η : Measure (ScheduleDraw a b)) (H : ℝ → ℝ) :
    Measure (ℝ × ℝ) :=
  Measure.sum fun m => ∑ i : Fin m,
    ((stratum η m).map fun s => (H (s.val i.castSucc), H (s.val i.succ)))

def closedTriangle (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2}

def tailDensity (s : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 1)).withDensity (ENNReal.ofReal ∘ s)

def SmoothEventLaw (a b : ℝ) (ν : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 f (Icc a b) ∧ (∀ t ∈ Icc a b, 0 < f t) ∧
    ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f)

def SmoothMixedDesign {a b : ℝ} (η : Measure (ScheduleDraw a b)) (H : ℝ → ℝ)
    (s₀ s₁ : ℝ → ℝ) (J : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 s₀ (Icc 0 1) ∧ ContDiffOn ℝ 1 s₁ (Icc 0 1) ∧
  ContDiffOn ℝ 2 J (closedTriangle 0 1) ∧
  (∀ t ∈ Icc 0 1, 0 ≤ s₀ t) ∧ (∀ t ∈ Icc 0 1, 0 ≤ s₁ t) ∧
  (∀ p ∈ closedTriangle 0 1, 0 ≤ J p) ∧
  firstIntensity η H = tailDensity s₀ ∧ lastIntensity η H = tailDensity s₁ ∧
  adjacentIntensity η H = LEANG1.originalDesign 0 1 J ∧
  ((∃ (C : ℝ≥0) (N : ℕ), visitIntensity η H ≤ (C : ℝ≥0∞) • truncatedVisitIntensity η H N) ∨
   (∃ C : ℝ≥0, visitIntensity η H ≤ (C : ℝ≥0∞) • tailDensity (fun v => s₀ v + s₁ v)))

/-- Distribution functions used in both the ordinary and pinned likelihoods. -/
def IsCDF (F : ℝ → ℝ) : Prop :=
  Monotone F ∧ (∀ t, ContinuousWithinAt F (Ici t) t) ∧
    Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1)

def occupiedCell {a b : ℝ} (o : Observation a b) : LEANMIX.Cell :=
  Fin.cases (.inl (o.2.1.val 0))
    (Fin.lastCases (.inr (.inr (o.2.1.val (Fin.last o.1))))
      (fun i => .inr (.inl (o.2.1.val i.castSucc, o.2.1.val i.succ)))) o.2.2

def likelihood {a b : ℝ} {n : ℕ} (w : Sample a b n) (F : ℝ → ℝ) : ℝ :=
  LEANMIX.reducedLikelihood (occupiedCell ∘ w) F

def maximizingFits {X : Type*} (lik : X → (ℝ → ℝ) → ℝ) (w : X) : Set (ℝ → ℝ) :=
  {F | IsCDF F ∧ ∀ G, IsCDF G → lik w G ≤ lik w F}

def scale (n : ℕ) : ℝ := ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ)

def mixedFactor (J : ℝ × ℝ → ℝ) (y : ℝ) : ℝ := (6 / J (y, y)) ^ (1 / 3 : ℝ)

/-- Weak convergence tested by bounded continuous functions. This also
allows sample spaces that depend on the sample size. -/
def Weakly {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] {Ω Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [TopologicalSpace Y]
    (P : ∀ n, Measure (X n)) (Q : Measure Ω) (stat : ∀ n, X n → Y) (limit : Ω → Y) : Prop :=
  ∀ g : BoundedContinuousFunction Y ℝ, Tendsto (fun n => ∫ w, g (stat n w) ∂P n) atTop (𝓝 (∫ u, g (limit u) ∂Q))

/-- Theorem 2 on the original marked schedules. In quantile coordinates,
`6 / J(y,y)` is `6 f₀(t)² / k(t,t)`. -/
def MixedInspectionLimit : Prop :=
  ∀ {a b t : ℝ} (ν : ProbabilityMeasure ℝ) (f : ℝ → ℝ)
    (η : ProbabilityMeasure (ScheduleDraw a b)) (s₀ s₁ : ℝ → ℝ) (J : ℝ × ℝ → ℝ),
    SmoothEventLaw a b ν.toMeasure f → t ∈ Ioo a b →
    SmoothMixedDesign η.toMeasure (cdf ν.toMeasure) s₀ s₁ J → 0 < J (cdf ν.toMeasure t, cdf ν.toMeasure t) →
    ∀ fit : ∀ n, Sample a b n → ℝ → ℝ,
      (∀ n, Measurable fun w => fit n w t) →
      (∀ n, ∀ᵐ w ∂sampleLaw η.toMeasure ν.toMeasure n, fit n w ∈ maximizingFits likelihood w) →
      Weakly (sampleLaw η.toMeasure ν.toMeasure) LEANINT3.chernoffLaw.toMeasure
        (fun n w => scale n * (fit n w t - cdf ν.toMeasure t)) (fun z => mixedFactor J (cdf ν.toMeasure t) * z)

/-- The joint law and both events in the last sentence of Theorem 4. -/
def JointConclusion {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] {d : ℕ}
    (P : ∀ n, Measure (X n)) (fits : ∀ n, X n → Set (ℝ → ℝ))
    (H : ℝ → ℝ) (t factor : Fin d → ℝ) : Prop :=
  let Q := Measure.pi fun _ : Fin d => LEANINT3.chernoffLaw.toMeasure
  let limit := fun z j => factor j * z j
  let value := fun (n : ℕ) (F : ℝ → ℝ) (j : Fin d) => scale n * (F (t j) - H (t j))
  (∀ chooseFit : ∀ n, X n → ℝ → ℝ,
    (∀ n j, Measurable fun w => chooseFit n w (t j)) →
    (∀ n, ∀ᵐ w ∂P n, chooseFit n w ∈ fits n w) →
    Weakly P Q (fun n w => value n (chooseFit n w)) limit) ∧
  ∀ threshold : Fin d → ℝ,
    let p := Q {z | ∀ j, limit z j ≤ threshold j}
    Tendsto (fun n => P n {w | ∀ F ∈ fits n w, ∀ j, value n F j ≤ threshold j}) atTop (𝓝 p) ∧
    Tendsto (fun n => P n {w | ∃ F ∈ fits n w, ∀ j, value n F j ≤ threshold j}) atTop (𝓝 p)

def MixedJointLimit : Prop :=
  ∀ {a b : ℝ} (ν : ProbabilityMeasure ℝ) (f : ℝ → ℝ)
    (η : ProbabilityMeasure (ScheduleDraw a b)) (s₀ s₁ : ℝ → ℝ) (J : ℝ × ℝ → ℝ),
    SmoothEventLaw a b ν.toMeasure f → SmoothMixedDesign η.toMeasure (cdf ν.toMeasure) s₀ s₁ J →
    ∀ {d : ℕ} (t : Fin d → ℝ), Injective t → (∀ j, t j ∈ Ioo a b) →
      (∀ j, 0 < J (cdf ν.toMeasure (t j), cdf ν.toMeasure (t j))) →
      JointConclusion (sampleLaw η.toMeasure ν.toMeasure) (fun _ => maximizingFits likelihood) (cdf ν.toMeasure)
        t (fun j => mixedFactor J (cdf ν.toMeasure (t j)))

abbrev CompactObservation := (ℝ × ℝ) × Fin 3

def compactObserve (s : (ℝ × ℝ) × ℝ) : CompactObservation :=
  (s.1, if s.2 ≤ s.1.1 then 0 else if s.2 ≤ s.1.2 then 1 else 2)

def compactSampleLaw (ν : Measure ℝ) (η : Measure (ℝ × ℝ)) (n : ℕ) :
    Measure (Fin n → CompactObservation) :=
  (Measure.pi fun _ : Fin n => η.prod ν).map fun s i => compactObserve (s i)

def compactLikelihood {n : ℕ} (w : Fin n → CompactObservation) (F : ℝ → ℝ) : ℝ :=
  ∏ i, if (w i).2 = 0 then F (w i).1.1
       else if (w i).2 = 1 then F (w i).1.2 - F (w i).1.1 else 1 - F (w i).1.2

def CompactJointLimit : Prop :=
  ∀ {a b : ℝ} (ν : ProbabilityMeasure ℝ) (f : ℝ → ℝ) (k : ℝ × ℝ → ℝ),
    SmoothEventLaw a b ν.toMeasure f →
    IsProbabilityMeasure (LEANG1.originalDesign a b k) →
    ContDiffOn ℝ 2 k (closedTriangle a b) → (∀ p ∈ closedTriangle a b, 0 ≤ k p) →
    ∀ {d : ℕ} (t : Fin d → ℝ), Injective t → (∀ j, t j ∈ Ioo a b) →
      (∀ j, 0 < k (t j, t j)) →
      JointConclusion (compactSampleLaw ν.toMeasure (LEANG1.originalDesign a b k))
        (fun _ => maximizingFits compactLikelihood) (cdf ν.toMeasure) t
        (fun j => (6 * f (t j) ^ 2 / k (t j, t j)) ^ (1 / 3 : ℝ))

/-- Theorem 4 applies to each of the paper's two designs. -/
def JointChernoffLimit : Prop := CompactJointLimit ∧ MixedJointLimit

/-- At zero likelihood the log likelihood is minus infinity. -/
def logLikelihood (p : ℝ) : EReal := if 0 < p then (Real.log p : EReal) else ⊥

def freeProfile {a b : ℝ} {n : ℕ} (w : Sample a b n) : EReal :=
  ⨆ F : {F : ℝ → ℝ // IsCDF F}, logLikelihood (likelihood w F)

def pinnedProfile {a b : ℝ} {n : ℕ} (w : Sample a b n) (t level : ℝ) : EReal :=
  ⨆ F : {F : ℝ → ℝ // IsCDF F ∧ F t = level}, logLikelihood (likelihood w F)

def likelihoodRatio {a b : ℝ} {n : ℕ} (w : Sample a b n) (t level : ℝ) : EReal :=
  (freeProfile w - pinnedProfile w t level) + (freeProfile w - pinnedProfile w t level)

def confidenceSet {a b : ℝ} {n : ℕ} (w : Sample a b n) (t c : ℝ) : Set ℝ :=
  {level ∈ Icc 0 1 | likelihoodRatio w t level ≤ (c : EReal)}

def greatestConvexMinorant (domain : Set ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup {z | ∃ h : ℝ → ℝ, ConvexOn ℝ domain h ∧ (∀ u ∈ domain, h u ≤ g u) ∧ h x = z}

def leftSlope (g : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin g (Iio x) x

def clippedSlope (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then min (leftSlope (greatestConvexMinorant (Iic 0) g) x) 0
  else if 0 < x then max (leftSlope (greatestConvexMinorant (Ici 0) g) x) 0 else 0

def profileFunctional (g : ℝ → ℝ) : ℝ :=
  ∫ x, leftSlope (greatestConvexMinorant univ g) x ^ 2 - clippedSlope g x ^ 2

def brownianProfile (ω : LEANG5.DyadicNoise × LEANG5.DyadicNoise) : ℝ :=
  profileFunctional fun x => LEANBM.twoSided LEANH3.continuousDyadic x ω + x ^ 2

/-- Theorem 6 uses the original full-cell log likelihood and exact pin. -/
def MixedProfileLimit : Prop :=
  ∀ {a b t : ℝ} (ν : ProbabilityMeasure ℝ) (f : ℝ → ℝ)
    (η : ProbabilityMeasure (ScheduleDraw a b)) (s₀ s₁ : ℝ → ℝ) (J : ℝ × ℝ → ℝ),
    SmoothEventLaw a b ν.toMeasure f → t ∈ Ioo a b →
    SmoothMixedDesign η.toMeasure (cdf ν.toMeasure) s₀ s₁ J → 0 < J (cdf ν.toMeasure t, cdf ν.toMeasure t) →
    let Q := LEANG5.dyadicNoiseMeasure.prod LEANG5.dyadicNoiseMeasure
    Weakly (sampleLaw η.toMeasure ν.toMeasure) Q (fun _ w => likelihoodRatio w t (cdf ν.toMeasure t))
      (fun ω => (brownianProfile ω : EReal)) ∧
    ∀ c : ℝ, 0 ≤ c → Q {ω | brownianProfile ω = c} = 0 →
      (∀ n, ∀ᵐ w ∂sampleLaw η.toMeasure ν.toMeasure n, ∃ l u : ℝ, l ≤ u ∧ confidenceSet w t c = Icc l u) ∧
      Tendsto (fun n => sampleLaw η.toMeasure ν.toMeasure n {w | cdf ν.toMeasure t ∈ confidenceSet w t c}) atTop
        (𝓝 (Q {ω | brownianProfile ω ≤ c}))

end GW.LEANFULLA
