import GW.LEANFULLA.AnchorEnergy

/-! Bounds for the multiplication term of the mixed information operator. -/

open MeasureTheory Set
open scoped NNReal

noncomputable section

namespace GW.LEANFULLA

open LEANANC (anchorBeta anchorBeta_C1 anchorBeta_mem_Icc rowMass_partition
  anchorOperator infoOnProduct anchorOperator_zero_eq_infoOnProduct_of_lipschitz)
open LEANQR (symmetricRow)

open private orderedPair_mem symmetricRow_continuousOn from GW.LEANFULLA.VisitDensity

private abbrev I := Icc (0 : ℝ) 1

/-- The adjacent row mass is bounded by the full endpoint weight. The tail
terms in the multiplication coefficient are bounded by that same weight. -/
theorem mixed_anchorBeta_bounds {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hcJ : ContinuousOn J (closedTriangle 0 1))
    (h₀ : ∀ x ∈ I, 0 ≤ s₀ x) (h₁ : ∀ x ∈ I, 0 ≤ s₁ x)
    (hJ : ∀ p ∈ closedTriangle 0 1, 0 ≤ J p) {x : ℝ} (hx : x ∈ I) :
    let S := symmetricRow J
    let m := mixedVisitWeight s₀ s₁ J x
    (∫ v in I, S x v) ∈ Icc 0 m ∧ anchorBeta S s₀ s₁ x ∈ Icc 0 m := by
  let S := symmetricRow J
  have hc : IntegrableOn (S x) I (volume : Measure ℝ) :=
    (symmetricRow_continuousOn hcJ hx).integrableOn_Icc
  have hmass := rowMass_partition (J := S) hx hc
  have heq : mixedVisitWeight s₀ s₁ J x = s₀ x + s₁ x + ∫ v in I, S x v := by
    rw [← hmass]
    unfold mixedVisitWeight S
    ring
  have hn (v : ℝ) (hv : v ∈ I) : 0 ≤ S x v := hJ _ (orderedPair_mem hx hv)
  refine ⟨⟨setIntegral_nonneg measurableSet_Icc hn, ?_⟩, ?_⟩
  · rw [heq]
    linarith [h₀ x hx, h₁ x hx]
  · rw [heq]
    exact anchorBeta_mem_Icc hx hc hn (h₀ x hx) (h₁ x hx)

/-- Boundedness of the full endpoint weight turns the linear bound on
the multiplication coefficient into the weighted bound used by the inverse. -/
theorem mixed_anchorBeta_weighted_bound {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hc₀ : ContinuousOn s₀ I) (hc₁ : ContinuousOn s₁ I) (hcJ : ContinuousOn J (closedTriangle 0 1))
    (h₀ : ∀ x ∈ I, 0 ≤ s₀ x) (h₁ : ∀ x ∈ I, 0 ≤ s₁ x)
    (hJ : ∀ p ∈ closedTriangle 0 1, 0 ≤ J p) :
    ∃ W ≥ (0 : ℝ), ∀ x ∈ I,
      |anchorBeta (symmetricRow J) s₀ s₁ x| ≤ W * Real.sqrt (mixedVisitWeight s₀ s₁ J x) := by
  obtain ⟨_, C, _, hcap⟩ := mixedVisitWeight_properties hc₀ hc₁ hcJ h₀ h₁ hJ
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun x hx => ?_⟩
  obtain ⟨_, hβ⟩ := mixed_anchorBeta_bounds hcJ h₀ h₁ hJ hx
  obtain ⟨hm₀, hm⟩ := hcap x hx
  rw [abs_of_nonneg hβ.1]
  apply hβ.2.trans
  have h := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hm)
    (Real.sqrt_nonneg (mixedVisitWeight s₀ s₁ J x))
  rwa [Real.mul_self_sqrt hm₀] at h

/-- The paper assumes one derivative for each actual tail density. These
within-interval derivatives suffice for the derivative of the anchor coefficient. -/
theorem mixed_anchorBeta_derivative {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} {dS : ℝ → ℝ → ℝ}
    (hs₀ : ContDiffOn ℝ 1 s₀ I) (hs₁ : ContDiffOn ℝ 1 s₁ I)
    (hJ : ContinuousOn J (closedTriangle 0 1)) {A L B : ℝ≥0}
    (hA : ∀ p ∈ closedTriangle 0 1, |J p| ≤ A)
    (hL : ∀ v ∈ I, LipschitzOnWith L (fun x => symmetricRow J x v) I)
    (hd : ∀ x ∈ I, ∀ v ∈ I, v ≠ x → HasDerivWithinAt
      (fun z => symmetricRow J z v) (dS x v) I x)
    (hm : ∀ x ∈ I, AEStronglyMeasurable (dS x) LEANANC.rowMeasure)
    (hB : ∀ x ∈ I, ∀ v ∈ I, v ≠ x → |dS x v| ≤ B)
    (hcd : ∀ x ∈ I, ∀ v ∈ I, v ≠ x → ContinuousWithinAt (fun z => dS z v) I x) :
    ∃ β' : ℝ → ℝ, ∃ P ≥ (0 : ℝ), ContinuousOn β' I ∧
      (∀ x ∈ I, HasDerivWithinAt (anchorBeta (symmetricRow J) s₀ s₁) (β' x) I x) ∧
      ∀ x ∈ I, |β' x| ≤ P := by
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have h0d : ∀ x ∈ I, HasDerivWithinAt s₀ (derivWithin s₀ I x) I x := fun x hx =>
    ((hs₀.differentiableOn le_rfl) x hx).hasDerivWithinAt
  have h1d : ∀ x ∈ I, HasDerivWithinAt s₁ (derivWithin s₁ I x) I x := fun x hx =>
    ((hs₁.differentiableOn le_rfl) x hx).hasDerivWithinAt
  obtain ⟨β', hβc, hβ⟩ := anchorBeta_C1 h0d h1d
    (hs₀.continuousOn_derivWithin hu le_rfl) (hs₁.continuousOn_derivWithin hu le_rfl)
    (fun x hx => symmetricRow_continuousOn hJ hx) (fun x hx v hv => hA _ (orderedPair_mem hx hv))
    hL hd hm hB hcd
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn hβc
  refine ⟨β', max P 0, le_max_right _ _, hβc, hβ, fun x hx => ?_⟩
  have hbound : |β' x| ≤ P := by simpa only [Real.norm_eq_abs] using hP x hx
  exact hbound.trans (le_max_left _ _)

/-- The mixed model gives the flow identity needed to undo the conjugation.
The quotient at either boundary is the canceled information expression. -/
theorem mixed_anchorOperator_zero_eq_information (μ : LEANMIX.Design)
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hfirst : LEANMIX.firstMeasure μ = tailDensity s₀) (hlast : LEANMIX.lastMeasure μ = tailDensity s₁)
    (hpair : LEANMIX.adjacentMeasure μ = LEANG1.originalDesign 0 1 J)
    (hc₀ : ContinuousOn s₀ I) (hc₁ : ContinuousOn s₁ I) (hcJ : ContinuousOn J (closedTriangle 0 1))
    (h₀ : ∀ x ∈ I, 0 ≤ s₀ x) (h₁ : ∀ x ∈ I, 0 ≤ s₁ x)
    (hJ : ∀ p ∈ closedTriangle 0 1, 0 ≤ J p) {u : ℝ → ℝ} {L : ℝ≥0}
    (hu : LipschitzOnWith L u I) :
    let S := symmetricRow J
    EqOn (anchorOperator S s₀ s₁ 0 u) (infoOnProduct S s₀ s₁ u) I := by
  obtain ⟨hflow, _, _⟩ := mixed_visit_density μ hfirst hlast hpair hc₀ hc₁ hcJ h₀ h₁ hJ
  dsimp only
  intro x hx
  exact anchorOperator_zero_eq_infoOnProduct_of_lipschitz hx
    (symmetricRow_continuousOn hcJ hx).integrableOn_Icc (hflow hx) hu

#print axioms mixed_anchorBeta_bounds
#print axioms mixed_anchorBeta_weighted_bound
#print axioms mixed_anchorBeta_derivative
#print axioms mixed_anchorOperator_zero_eq_information

end GW.LEANFULLA
