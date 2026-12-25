import GW.LEANFULLD.OneSidedLimit

/-! The final theorem uses Track C's design and target. Its open input
is the construction-size sign at admissible smooth cutoffs. -/

open Filter MeasureTheory Set
open scoped Topology

namespace GW.LEANFULLD

open LEANFULLC

/-- The radius and smooth cutoffs used by the anchor estimate. -/
structure CombAnchor (t : ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ 1/100
  flat : ∀ y, |y-t| ≤ radius → Icc (y-2*radius) (y+2*radius) ⊆ combAnchorFlatCore
  inner : ℝ → ℝ
  outer : ℝ → ℝ
  innerDeriv : ℝ → ℝ
  outerDeriv : ℝ → ℝ
  innerBound : ℝ
  outerBound : ℝ
  innerBound_nonneg : 0 ≤ innerBound
  outerBound_nonneg : 0 ≤ outerBound
  inner_range : ∀ s, inner s ∈ Icc 0 1
  outer_range : ∀ s, outer s ∈ Icc 0 1
  inner_zero : ∀ s ∈ Icc (0:ℝ) 1, inner s = 0
  inner_one : ∀ s, 2 ≤ s → inner s = 1
  outer_zero : ∀ s, 2*radius ≤ s → outer s = 0
  outer_one : ∀ s, s ≤ radius → outer s = 1
  inner_hasDerivAt : ∀ s, HasDerivAt inner (innerDeriv s) s
  outer_hasDerivAt : ∀ s, HasDerivAt outer (outerDeriv s) s
  innerDeriv_continuous : Continuous innerDeriv
  outerDeriv_continuous : Continuous outerDeriv
  innerDeriv_le : ∀ s, |innerDeriv s| ≤ innerBound
  outerDeriv_le : ∀ s, |outerDeriv s| ≤ outerBound

/-- The cutoff geometry and regularity follow from the already checked
anchor construction. -/
theorem comb_anchor_nonempty {t : ℝ} (ht : t ∈ Ioo (325/1000 : ℝ) (375/1000)) :
    Nonempty (CombAnchor t) := by
  obtain ⟨d,hd,hd₁,hflat⟩ := comb_anchor_neighborhood ht
  obtain ⟨χ,ω,χ',ω',U,V,hU,hV,hχ,hω,hχ₀,hχ₁,hω₀,hω₁,hdχ,hdω,hcχ,hcω,hχB,hωB⟩ :=
    LEANANCH2.exists_anchor_cutoffs hd
  exact ⟨⟨d,hd,hd₁,hflat,χ,ω,χ',ω',U,V,hU,hV,hχ,hω,hχ₀,hχ₁,hω₀,hω₁,
    hdχ,hdω,hcχ,hcω,hχB,hωB⟩⟩

/-- Use the same fixed anchor as in the construction-size sign. -/
theorem comb_one_sided_of_anchor_sign {D : CombDesign} (hD : D.allowed)
    [IsProbabilityMeasure D.visitLaw] {t : ℝ} (ht : t ∈ Ioo (325/1000 : ℝ) (375/1000))
    (A : CombAnchor t) (h : S10_16 D t A.radius A.inner A.outer (combSchedule D))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν = volume.restrict (Icc 0 1)) :
    CombOneSided D t ν :=
  comb_one_sided_of_S10_16 hD ht A.radius_pos A.radius_le A.flat
    (continuous_iff_continuousAt.mpr fun s => (A.inner_hasDerivAt s).continuousAt).measurable
    (continuous_iff_continuousAt.mpr fun s => (A.outer_hasDerivAt s).continuousAt).measurable
    A.inner_range A.outer_range A.inner_zero A.inner_one A.outer_zero A.outer_one h ν hν

/-- The ordinary Chernoff limit forces the threshold to vanish. -/
theorem comb_necessity_of_S10_16 {D : CombDesign} (hD : D.allowed)
    [IsProbabilityMeasure D.visitLaw] {t : ℝ} (ht : t ∈ Ioo (325/1000 : ℝ) (375/1000))
    (A : CombAnchor t) (h : S10_16 D t A.radius A.inner A.outer (combSchedule D))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν = volume.restrict (Icc 0 1))
    (chooseFit : FitSelection) (hvalue : ∀ n, Measurable (fun s => chooseFit n s t))
    (hfit : MaximizingSelection 0 1 ν D.visitLaw chooseFit)
    (hlimit : HasChernoffLimit ν D.visitLaw t t (cherScale 1 D.kappa) chooseFit hvalue) :
    Tendsto D.threshold atTop (𝓝 0) := by
  have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact comb_necessity_of_one_sided hD htI ν (comb_one_sided_of_anchor_sign hD ht A h ν hν)
    chooseFit hvalue hfit hlimit

/-- A diverging threshold forces the upper envelope to escape left. -/
theorem comb_escape_of_S10_16 {D : CombDesign} (hD : D.allowed)
    [IsProbabilityMeasure D.visitLaw] {t : ℝ} (ht : t ∈ Ioo (325/1000 : ℝ) (375/1000))
    (A : CombAnchor t) (h : S10_16 D t A.radius A.inner A.outer (combSchedule D))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν = volume.restrict (Icc 0 1))
    (idx : ℕ → ℕ) (hidx : StrictMono idx) (hdiverge : Tendsto (D.threshold ∘ idx) atTop atTop) :
    EscapesLeft ν D.visitLaw t (D.n ∘ idx) := by
  have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact comb_escape_of_one_sided hD htI ν hν (comb_one_sided_of_anchor_sign hD ht A h ν hν) idx hidx hdiverge

/-- Theorem 8 in Track C's form, with only (S10.16) as its open input. -/
theorem comb_threshold_of_S10_16
    (hsign : ∀ (D : CombDesign), D.allowed → ∀ t ∈ Ioo (325/1000 : ℝ) (375/1000),
      ∃ A : CombAnchor t, S10_16 D t A.radius A.inner A.outer (combSchedule D)) : CombThresholdTarget := by
  apply comb_threshold_of_one_sided
  intro D hD t ht ν inst hν
  letI : IsProbabilityMeasure D.visitLaw := comb_probability_design hD
  obtain ⟨A,hA⟩ := hsign D hD t ht
  exact comb_one_sided_of_anchor_sign hD ht A hA ν hν

#print axioms comb_anchor_nonempty
#print axioms comb_one_sided_of_anchor_sign
#print axioms comb_necessity_of_S10_16
#print axioms comb_escape_of_S10_16
#print axioms comb_threshold_of_S10_16

end GW.LEANFULLD
