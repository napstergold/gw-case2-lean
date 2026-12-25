import GW.LEANG1.Design
import GW.LEANH3.Chernoff
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Statements of Theorems 5 and 3 and Propositions 7 and 8 in the final main
text. A declaration ending in `Statement` is a proposition to be proved. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle originalDesign)

noncomputable section

def densityOn (s : Set ℝ) (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict s).withDensity (ENNReal.ofReal ∘ f)

def closedTriangle (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2}

def IsCDF (F : ℝ → ℝ) : Prop :=
  ∃ ν : Measure ℝ, ∃ _ : IsProbabilityMeasure ν, F = cdf ν

abbrev Rows (α : Type*) (n : ℕ) := Fin n → α
abbrev OriginalRecord := (ℝ × ℝ) × Fin 3

def observedOriginal (p : (ℝ × ℝ) × ℝ) : OriginalRecord :=
  (p.1, if p.2 ≤ p.1.1 then 0 else if p.2 ≤ p.1.2 then 1 else 2)

def originalCell (o : OriginalRecord) : Cell :=
  if o.2 = 0 then .inl o.1.1 else if o.2 = 1 then .inr (.inl o.1) else .inr (.inr o.1.2)

/-- Independent inspection pairs and event times, followed by the observed mark. -/
def originalSamples (ν : Measure ℝ) (ι : Measure (ℝ × ℝ)) (n : ℕ) :
    Measure (Rows OriginalRecord n) :=
  (Measure.pi fun _ : Fin n => ι.prod ν).map fun s i => observedOriginal (s i)

/-- The product likelihood uses the cell probabilities of the observed marks. -/
def maximizingCDFs {n : ℕ} (row : Rows Cell n) : Set (ℝ → ℝ) :=
  {F | IsCDF F ∧ ∀ G, IsCDF G → reducedLikelihood row G ≤ reducedLikelihood row F}

def originalMaximizers {n : ℕ} (row : Rows OriginalRecord n) : Set (ℝ → ℝ) :=
  maximizingCDFs (originalCell ∘ row)

/-- In mixed schedules the reduced observation retains exactly the occupied
cell. Each subject has an independent schedule and a uniform event quantile. -/
def mixedSamples (μ : Design) (n : ℕ) : Measure (Rows Cell n) :=
  Measure.pi fun _ : Fin n =>
    (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))

structure EventDensity (a b : ℝ) (ν : ProbabilityMeasure ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 f (Icc a b)
  positive : ∃ c > 0, ∀ t ∈ Icc a b, c ≤ f t
  law : (ν : Measure ℝ) = densityOn (Icc a b) f

structure PairDensity (a b : ℝ) (ι : ProbabilityMeasure (ℝ × ℝ))
    (k : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 k (closedTriangle a b)
  nonneg : ∀ p ∈ closedTriangle a b, 0 ≤ k p
  law : (ι : Measure (ℝ × ℝ)) = originalDesign a b k

def truncatedVisits (μ : Design) (N : ℕ) : Measure ℝ :=
  Measure.sum fun j =>
    if j + 1 ≤ N then ∑ i : Fin (j + 1), (μ j).map (fun v => v.val i)
    else 0

def MixedSmooth (μ : Design) (s₀ s₁ : ℝ → ℝ) (J : ℝ × ℝ → ℝ) : Prop :=
  (∑' j, μ j univ) = 1 ∧
  ContDiffOn ℝ 1 s₀ (Icc 0 1) ∧ ContDiffOn ℝ 1 s₁ (Icc 0 1) ∧
  (∀ t ∈ Icc 0 1, 0 ≤ s₀ t) ∧ (∀ t ∈ Icc 0 1, 0 ≤ s₁ t) ∧
  ContDiffOn ℝ 2 J (closedTriangle 0 1) ∧
  (∀ p ∈ closedTriangle 0 1, 0 ≤ J p) ∧
  firstMeasure μ = densityOn (Ioo 0 1) s₀ ∧
  lastMeasure μ = densityOn (Ioo 0 1) s₁ ∧
  adjacentMeasure μ = originalDesign 0 1 J ∧
  ((∃ C : ℝ≥0, ∃ N : ℕ, visitMeasure μ ≤ (C : ℝ≥0∞) • truncatedVisits μ N) ∨
    ∃ C : ℝ≥0, visitMeasure μ ≤ (C : ℝ≥0∞) • densityOn (Ioo 0 1) (s₀ + s₁))

def cubeRate (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 / 3) : ℝ)
def logScale (n : ℕ) : ℝ := ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ)
def slowerRate (n : ℕ) : ℝ := cubeRate n * Real.log n ^ (1 / 3 : ℝ)

/-- On a strictly increasing compact event CDF this is its inverse on
the open unit interval. The definition introduces no clock hypothesis. -/
def inverseClock (a b : ℝ) (ν : ProbabilityMeasure ℝ) (y : ℝ) : ℝ :=
  sInf {t ∈ Icc a b | y ≤ cdf (ν : Measure ℝ) t}

/-- The sampled cells are stored as quantiles; evaluate each real-time CDF
at the actual visit that belongs to its recorded cell. -/
def mixedOriginalMaximizers {n : ℕ} (a b : ℝ) (ν : ProbabilityMeasure ℝ)
    (row : Rows Cell n) : Set (ℝ → ℝ) :=
  {F | IsCDF F ∧ ∀ G, IsCDF G →
    reducedLikelihood row (G ∘ inverseClock a b ν) ≤
      reducedLikelihood row (F ∘ inverseClock a b ν)}

/-- Reuse the constructed Brownian Chernoff random variable from the
compact-design development. This is the definition in LEANINT3.Main. -/
def standardChernoff : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map
    (⟨LEANG5.dyadicNoiseMeasure.prod LEANG5.dyadicNoiseMeasure, inferInstance⟩ :
      ProbabilityMeasure (LEANG5.DyadicNoise × LEANG5.DyadicNoise))
    (LEANBM.measurable_chernoff
      (fun q => LEANBM.measurable_twoSided LEANH3.measurable_continuousDyadic q)).aemeasurable

def chernoffAt (c : ℝ) : ProbabilityMeasure ℝ :=
  standardChernoff.map
    ((measurable_const.mul measurable_id : Measurable (fun z : ℝ => c * z)).aemeasurable)

def supError (K : Set ℝ) (F F₀ : ℝ → ℝ) : ℝ :=
  sSup ((fun t => |F t - F₀ t|) '' K)

def SupnormConclusion {α : Type*} [MeasurableSpace α]
    (P : (n : ℕ) → Measure (Rows α n))
    (fits : (n : ℕ) → Rows α n → Set (ℝ → ℝ)) (F₀ : ℝ → ℝ) (K : Set ℝ) : Prop :=
  (∃ c > 0, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
    P n {row | ∃ F ∈ fits n row, supError K F F₀ < c * cubeRate n} ≤ ENNReal.ofReal ε) ∧
  (∀ ε > (0 : ℝ), ∃ C > 0, ∀ᶠ n in atTop,
    P n {row | ∃ F ∈ fits n row, C * cubeRate n < supError K F F₀} ≤ ENNReal.ofReal ε)

def SupnormCompact : Prop :=
  ∀ {a b l u : ℝ} (ν : ProbabilityMeasure ℝ) (ι : ProbabilityMeasure (ℝ × ℝ))
    (f : ℝ → ℝ) (k : ℝ × ℝ → ℝ),
    EventDensity a b ν f → PairDensity a b ι k →
    a < l → l < u → u < b → (∀ t ∈ Icc l u, 0 < k (t,t)) →
    SupnormConclusion (originalSamples ν ι) (fun _ => originalMaximizers)
      (cdf (ν : Measure ℝ)) (Icc l u)

def SupnormMixed : Prop :=
  ∀ {a b l u : ℝ} (ν : ProbabilityMeasure ℝ) (f : ℝ → ℝ)
    (μ : Design) (s₀ s₁ : ℝ → ℝ) (J : ℝ × ℝ → ℝ),
    EventDensity a b ν f → MixedSmooth μ s₀ s₁ J →
    a < l → l < u → u < b →
    (∀ t ∈ Icc l u, 0 < J (cdf (ν : Measure ℝ) t, cdf (ν : Measure ℝ) t)) →
    SupnormConclusion (mixedSamples μ) (fun _ => mixedOriginalMaximizers a b ν)
      (cdf (ν : Measure ℝ)) (Icc l u)

def supnormStatement : Prop := SupnormCompact ∧ SupnormMixed

def VisitsBoundedBelow (ι : Measure ℝ) : Prop :=
  ∃ m : ℝ → ℝ, (∃ c > 0, ∀ t ∈ Icc (0 : ℝ) 1, c ≤ m t) ∧
    ι = densityOn (Ioo 0 1) m

def IsSelection {α : Type*} [MeasurableSpace α]
    (P : (n : ℕ) → Measure (Rows α n))
    (fits : (n : ℕ) → Rows α n → Set (ℝ → ℝ))
    (choose : (n : ℕ) → Rows α n → ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ n, Measurable (fun row => choose n row t)) ∧
  (∀ n, ∀ᵐ row ∂P n, choose n row ∈ fits n row)

def scaledAt (n : ℕ) (F : ℝ → ℝ) (t p : ℝ) : ℝ := logScale n * (F t - p)

def FixedTruthConclusion {α : Type*} [MeasurableSpace α]
    (P : (n : ℕ) → ProbabilityMeasure (Rows α n))
    (fits : (n : ℕ) → Rows α n → Set (ℝ → ℝ)) (t p diagonal scale : ℝ) : Prop :=
  ((∃ choose, IsSelection (fun n => (P n : Measure (Rows α n))) fits choose t ∧
      ∀ ε > (0 : ℝ), ∃ C > 0, ∀ᶠ n in atTop,
        (P n : Measure (Rows α n)) {s | C < |scaledAt n (choose n s) t p|}
          ≤ ENNReal.ofReal ε) ↔ 0 < diagonal) ∧
  (0 < diagonal → ∀ choose
      (h : IsSelection (fun n => (P n : Measure (Rows α n))) fits choose t),
    Tendsto (fun n => (P n).map
      ((measurable_const.mul ((h.1 n).sub measurable_const) :
         Measurable (fun row => scaledAt n (choose n row) t p)).aemeasurable))
      atTop (𝓝 (chernoffAt scale))) ∧
  (diagonal = 0 →
    (∀ M : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      (P n : Measure (Rows α n)) {row | ∃ F ∈ fits n row, |scaledAt n F t p| ≤ M}
        ≤ ENNReal.ofReal ε) ∧
    ∃ C > 0, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      (P n : Measure (Rows α n))
        {row | ¬ ((∀ F ∈ fits n row, ∀ G ∈ fits n row, F t = G t) ∧
          (∀ F ∈ fits n row, |F t - p| ≤ C * slowerRate n))}
        ≤ ENNReal.ofReal ε)

def measurable_observedOriginal : Measurable observedOriginal :=
  measurable_fst.prodMk
    (measurable_const.ite (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
      (measurable_const.ite (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
        measurable_const))

instance originalSamples_probability (ν : ProbabilityMeasure ℝ)
    (ι : ProbabilityMeasure (ℝ × ℝ)) (n : ℕ) :
    IsProbabilityMeasure (originalSamples ν ι n) := by
  have hm : Measurable (fun (s : Rows ((ℝ × ℝ) × ℝ) n) i => observedOriginal (s i)) :=
    measurable_pi_lambda _ fun i => measurable_observedOriginal.comp (measurable_pi_apply i)
  constructor
  rw [originalSamples, Measure.map_apply hm MeasurableSet.univ, preimage_univ, Measure.pi_univ]
  simp

instance mixedSamples_probability (μ : Design) [hμ : Fact ((∑' j, μ j univ) = 1)]
    (n : ℕ) : IsProbabilityMeasure (mixedSamples μ n) := by
  letI : IsProbabilityMeasure
      ((cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))) :=
    ⟨(reduced_mass_univ μ validCDF_id).trans hμ.out⟩
  unfold mixedSamples
  infer_instance

def FixedTruthCompact : Prop :=
  ∀ {a b t : ℝ} (ν : ProbabilityMeasure ℝ) (ι : ProbabilityMeasure (ℝ × ℝ))
    (f : ℝ → ℝ) (k : ℝ × ℝ → ℝ),
    EventDensity a b ν f → PairDensity a b ι k → t ∈ Ioo a b →
    VisitsBoundedBelow
      (((ι : Measure (ℝ × ℝ)).map Prod.fst + (ι : Measure (ℝ × ℝ)).map Prod.snd).map
        (cdf (ν : Measure ℝ))) →
    FixedTruthConclusion (fun n => ⟨originalSamples ν ι n, inferInstance⟩)
      (fun _ => originalMaximizers) t (cdf (ν : Measure ℝ) t) (k (t,t))
      ((6 * f t ^ 2 / k (t,t)) ^ (1 / 3 : ℝ))

def FixedTruthMixed : Prop :=
  ∀ {a b t : ℝ} (ν : ProbabilityMeasure ℝ) (f : ℝ → ℝ)
    (μ : Design) (s₀ s₁ : ℝ → ℝ) (J : ℝ × ℝ → ℝ)
    (h : MixedSmooth μ s₀ s₁ J), EventDensity a b ν f → t ∈ Ioo a b →
    VisitsBoundedBelow (visitMeasure μ) →
    (let y := cdf (ν : Measure ℝ) t
     ContDiffAt ℝ 2 s₀ y → ContDiffAt ℝ 2 s₁ y → 0 < s₀ y + s₁ y →
     letI : Fact ((∑' j, μ j univ) = 1) := ⟨h.1⟩
     FixedTruthConclusion (fun n => ⟨mixedSamples μ n, inferInstance⟩)
      (fun _ => mixedOriginalMaximizers a b ν) t y (J (y,y)) ((6 / J (y,y)) ^ (1 / 3 : ℝ)))

def fixedTruthIffStatement : Prop := FixedTruthCompact ∧ FixedTruthMixed

def inspectionCDF (ι : Measure (ℝ × ℝ)) (t u : ℝ) : ℝ :=
  ι.real (Iic t ×ˢ Iic u)

def LocalConditions (F₀ : ℝ → ℝ) (ι : Measure (ℝ × ℝ))
    (k : ℝ × ℝ → ℝ) (t : ℝ) : Prop :=
  ContDiffAt ℝ 1 F₀ t ∧ 0 < deriv F₀ t ∧
  (∃ r > 0,
    ContinuousOn k (orderedTriangle 0 1 ∩ Metric.ball (t,t) r) ∧
    ContinuousOn (fun u => k (u,u)) (Metric.ball t r ∩ Ioo 0 1) ∧
    ∀ u ∈ Metric.ball t r ∩ Ioo 0 1,
      Tendsto (fun v => k (u,v)) (𝓝[Ioi u] u) (𝓝 (k (u,u)))) ∧
  0 < k (t,t) ∧ F₀ t ∈ Ioo 0 1 ∧ inspectionCDF ι t t ∈ Ioo 0 1

def stripeRate (ν : ProbabilityMeasure ℝ) (ι : ProbabilityMeasure (ℝ × ℝ)) : Prop :=
  ∀ choose, IsSelection (originalSamples ν ι) (fun _ => originalMaximizers) choose (1 / 2) →
    ∀ z > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      originalSamples ν ι n {row | z < |scaledAt n (choose n row) (1 / 2) (1 / 2)|}
        ≤ ENNReal.ofReal ε

def stripesStatement : Prop :=
  ∃ (ν : ProbabilityMeasure ℝ) (ι : ProbabilityMeasure (ℝ × ℝ))
    (k : ℝ × ℝ → ℝ) (m : ℝ → ℝ),
    (ν : Measure ℝ) = volume.restrict (Icc 0 1) ∧
    (ι : Measure (ℝ × ℝ)) = originalDesign 0 1 k ∧
    (∀ p ∈ orderedTriangle 0 1, 0 ≤ k p) ∧
    ContDiffOn ℝ ∞ k (orderedTriangle 0 1) ∧
    (∃ δ > 0, ∃ c > 0, ∀ p ∈ orderedTriangle 0 1, p.2 - p.1 < δ → k p = c) ∧
    ((2 / 3 : ℝ≥0∞) • volume.restrict (Ioo 0 1) ≤
      (ι : Measure (ℝ × ℝ)).map Prod.fst + (ι : Measure (ℝ × ℝ)).map Prod.snd) ∧
    (ι : Measure (ℝ × ℝ)).map Prod.fst = densityOn (Ioo 0 1) m ∧
    (∃ c > 0, Tendsto (fun t => m t * |t - 1 / 2| ^ (9 / 10 : ℝ))
      (𝓝[≠] (1 / 2)) (𝓝 c)) ∧
    Tendsto (fun t =>
      (((ι : Measure (ℝ × ℝ)).map Prod.fst).real (Iic t) -
        ((ι : Measure (ℝ × ℝ)).map Prod.fst).real (Iic (1 / 2))) / (t - 1 / 2))
      (𝓝[≠] (1 / 2)) atTop ∧
    (∀ δ > 0, ∀ C : ℝ, ∃ p ∈ orderedTriangle 0 1,
      p ∈ Metric.ball ((1 / 2 : ℝ), (1 : ℝ)) δ ∧ C < k p) ∧
    (∃ (σ : ProbabilityMeasure (ℝ × ℝ)) (d : ℝ), 0 < d ∧
      (σ : Measure (ℝ × ℝ)) {p | p.2 - p.1 < d} = 0 ∧
      (ι : Measure (ℝ × ℝ)) =
        (1 / 3 : ℝ≥0∞) • originalDesign 0 1 (fun _ => 2) +
          (2 / 3 : ℝ≥0∞) • (σ : Measure (ℝ × ℝ))) ∧
    LocalConditions (cdf (ν : Measure ℝ)) ι k (1 / 2) ∧ stripeRate ν ι

def BoundedInspection (ι : Measure (ℝ × ℝ)) (k : ℝ × ℝ → ℝ)
    (m₀ m₁ : ℝ → ℝ) : Prop :=
  ι = originalDesign 0 1 k ∧ ι.map Prod.fst = densityOn (Ioo 0 1) m₀ ∧
  ι.map Prod.snd = densityOn (Ioo 0 1) m₁ ∧
  ∃ C > 0, (∀ p ∈ orderedTriangle 0 1, 0 ≤ k p ∧ k p ≤ C) ∧
    (∀ t ∈ Ioo 0 1, 0 ≤ m₀ t ∧ m₀ t ≤ C ∧ 0 ≤ m₁ t ∧ m₁ t ≤ C)

def CombLimit (η : ℝ) (ν : ProbabilityMeasure ℝ) (ι : ProbabilityMeasure (ℝ × ℝ))
    (I : Set ℝ) : Prop :=
  ∃ (N : ℕ → ℕ) (Istar : Set ℝ), StrictMono N ∧ Istar ⊆ I ∧ volume (I \ Istar) = 0 ∧
    ∀ t ∈ Istar, ∀ M > 0,
      1 - 4 * η ≤ Filter.liminf (fun i => (originalSamples ν ι (N i)).real
        {row | sSup ((fun F => scaledAt (N i) F t (cdf (ν : Measure ℝ) t)) ''
          originalMaximizers row) ≤ -M}) atTop

def CombExample (η : ℝ) (atomic : Bool) : Prop :=
  ∃ (ν : ProbabilityMeasure ℝ) (ι : ProbabilityMeasure (ℝ × ℝ))
    (k : ℝ × ℝ → ℝ) (m₀ m₁ : ℝ → ℝ) (l u : ℝ),
    0 ≤ l ∧ l < u ∧ u ≤ 1 ∧ BoundedInspection ι k m₀ m₁ ∧
    (∀ t ∈ Ioo l u, LocalConditions (cdf (ν : Measure ℝ)) ι k t) ∧
    (if atomic then
      (∃ c > 0, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), c ≤ m₀ t + m₁ t) ∧
      ContDiffOn ℝ ∞ (cdf (ν : Measure ℝ)) (Ioo l u) ∧
      (∃ t ∉ Ioo l u, 0 < (ν : Measure ℝ) {t})
    else (ν : Measure ℝ) = volume.restrict (Icc 0 1)) ∧
    CombLimit η ν ι (Ioo l u)

def combStatement : Prop :=
  ∀ η ∈ Ioo (0 : ℝ) (1 / 8), CombExample η false ∧ CombExample η true

#print axioms measurable_observedOriginal
#print axioms originalSamples_probability
#print axioms mixedSamples_probability
#print axioms supnormStatement
#print axioms fixedTruthIffStatement
#print axioms stripesStatement
#print axioms combStatement

end
end GW.LEANFULLB
