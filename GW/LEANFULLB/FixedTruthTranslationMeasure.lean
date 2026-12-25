import GW.LEANFULLB.MarkedLaw
import GW.LEANFULLB.FixedTruthOrderType
import Mathlib.MeasureTheory.Function.Jacobian

/-! Change of variables for the translated marked densities in S15.4. -/

open Function MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANG1 (orderedTriangle)
open LEANMIX (Cell Design cellBase cellMass)
open private measurable_middleTag measurable_lastTag from GW.LEANFULLB.MarkedLaw

private theorem pullback_density {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ρ : Measure E) [Measure.IsAddHaarMeasure ρ] {S : Set E} (hS : MeasurableSet S)
    (e : E ≃ᵐ E) (he : e ⁻¹' S = S) {D : E → E →L[ℝ] E}
    (hD : ∀ x ∈ S, HasFDerivAt e (D x) x) (w : E → ℝ≥0∞) :
    ((ρ.restrict S).withDensity w).map e.symm =
      (ρ.restrict S).withDensity (fun x => ENNReal.ofReal |(D x).det| * w (e x)) := by
  ext A hA
  rw [MeasurableEquiv.map_apply, withDensity_apply _ (e.symm.measurable hA),
    withDensity_apply _ hA, Measure.restrict_restrict (e.symm.measurable hA),
    Measure.restrict_restrict hA]
  have hS' (x : E) : e x ∈ S ↔ x ∈ S := by
    change x ∈ e ⁻¹' S ↔ x ∈ S
    rw [he]
  have hi : e.symm ⁻¹' A ∩ S = e '' (A ∩ S) := by
    ext x
    constructor
    · intro hx
      refine ⟨e.symm x, ⟨hx.1, (hS' _).1 ?_⟩, e.apply_symm_apply x⟩
      simpa only [e.apply_symm_apply] using hx.2
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by simpa only [mem_preimage, e.symm_apply_apply] using hy.1, (hS' y).2 hy.2⟩
  rw [hi]
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul ρ (hA.inter hS)
    (fun x hx => (hD x hx.2).hasFDerivWithinAt) e.injective.injOn w

private theorem translation_preimage_unit {ψ : ℝ ≃o ℝ} (h₀ : ψ 0 = 0) (h₁ : ψ 1 = 1) :
    ψ ⁻¹' Ioo 0 1 = Ioo 0 1 := by
  have hz : ψ.symm 0 = 0 := ψ.symm_apply_eq.mpr h₀.symm
  have ho : ψ.symm 1 = 1 := ψ.symm_apply_eq.mpr h₁.symm
  rw [ψ.preimage_Ioo, hz, ho]

/-- Pull back a marked tail density by the coordinate translation. -/
theorem fixed_truth_translation_tail_pullback {ψ : ℝ ≃o ℝ}
    (h₀ : ψ 0 = 0) (h₁ : ψ 1 = 1) (hd : Differentiable ℝ (ψ : ℝ → ℝ))
    (hp : ∀ x, 0 ≤ deriv ψ x) (w : ℝ → ℝ) :
    (densityOn (Ioo 0 1) w).map ψ.symm =
      densityOn (Ioo 0 1) (fun x => w (ψ x) * deriv ψ x) := by
  let e := ψ.toHomeomorph.toMeasurableEquiv
  have h := pullback_density volume measurableSet_Ioo e (translation_preimage_unit h₀ h₁)
    (fun x _ => (hd x).hasDerivAt.hasFDerivAt) (ENNReal.ofReal ∘ w)
  unfold densityOn
  rw [show (ψ.symm : ℝ → ℝ) = e.symm from rfl, h]
  congr 1
  funext x
  rw [ContinuousLinearMap.det_one_smulRight, abs_of_nonneg (hp x)]
  change ENNReal.ofReal (deriv ψ x) * ENNReal.ofReal (w (ψ x)) =
    ENNReal.ofReal (w (ψ x) * deriv ψ x)
  rw [← ENNReal.ofReal_mul (hp x), mul_comm]

/-- The two-coordinate translation preserves the open ordered triangle.
Its Jacobian is the product of the two one-coordinate derivatives. -/
theorem fixed_truth_translation_middle_pullback {ψ : ℝ ≃o ℝ}
    (h₀ : ψ 0 = 0) (h₁ : ψ 1 = 1) (hd : Differentiable ℝ (ψ : ℝ → ℝ))
    (hp : ∀ x, 0 ≤ deriv ψ x) (w : ℝ × ℝ → ℝ) :
    let S := orderedTriangle (0 : ℝ) 1
    ((volume.restrict S).withDensity (ENNReal.ofReal ∘ w)).map (Prod.map ψ.symm ψ.symm) =
      (volume.restrict S).withDensity (fun p : ℝ × ℝ =>
        ENNReal.ofReal (w (ψ p.1, ψ p.2) * (deriv ψ p.1 * deriv ψ p.2))) := by
  let S := orderedTriangle (0 : ℝ) 1
  let e := ψ.toHomeomorph.toMeasurableEquiv
  let E := e.prodCongr e
  have hS : MeasurableSet S :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hunit (x : ℝ) : ψ x ∈ Ioo 0 1 ↔ x ∈ Ioo 0 1 := by
    change x ∈ ψ ⁻¹' Ioo 0 1 ↔ x ∈ Ioo 0 1
    rw [translation_preimage_unit h₀ h₁]
  have hE : E ⁻¹' S = S := by
    ext p
    change (ψ p.1 ∈ Ioo 0 1 ∧ ψ p.2 ∈ Ioo 0 1 ∧ ψ p.1 < ψ p.2) ↔
      (p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1 ∧ p.1 < p.2)
    simp only [hunit, ψ.lt_iff_lt]
  let D (p : ℝ × ℝ) :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv ψ p.1)).prodMap
      ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv ψ p.2))
  have hD (p : ℝ × ℝ) : HasFDerivAt E (D p) p :=
    (hd p.1).hasDerivAt.hasFDerivAt.prodMap p (hd p.2).hasDerivAt.hasFDerivAt
  change ((volume.restrict S).withDensity (ENNReal.ofReal ∘ w)).map E.symm = _
  rw [pullback_density volume hS E hE (fun p _ => hD p)]
  congr 1
  funext p
  have hdet : (D p).det = deriv ψ p.1 * deriv ψ p.2 := by
    unfold D
    change LinearMap.det (((1 : ℝ →L[ℝ] ℝ).smulRight (deriv ψ p.1)).toLinearMap.prodMap
      ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv ψ p.2)).toLinearMap) = _
    rw [LinearMap.det_prodMap]
    change (((1 : ℝ →L[ℝ] ℝ).smulRight (deriv ψ p.1)).det *
      ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv ψ p.2)).det) = _
    simp only [ContinuousLinearMap.det_one_smulRight]
  have hprod := mul_nonneg (hp p.1) (hp p.2)
  rw [hdet, abs_of_nonneg hprod]
  change ENNReal.ofReal (deriv ψ p.1 * deriv ψ p.2) * ENNReal.ofReal (w (ψ p.1, ψ p.2)) = _
  rw [← ENNReal.ofReal_mul hprod, mul_comm]

/-- Change of variables for the whole occupied-row measure, preserving its
mark. The three terms are the actual densities compared in S15.4. -/
theorem fixed_truth_translation_marked_pullback {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {ψ : ℝ ≃o ℝ}
    (h₀ : ψ 0 = 0) (h₁ : ψ 1 = 1) (hd : Differentiable ℝ (ψ : ℝ → ℝ))
    (hp : ∀ x, 0 ≤ deriv ψ x) :
    ((cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))).map
      (mapOccupiedCoords ψ.symm) =
      (densityOn (Ioo 0 1) (fun x => s₀ (ψ x) * (ψ x * deriv ψ x))).map Sum.inl +
      ((volume.restrict (orderedTriangle 0 1)).withDensity (fun p : ℝ × ℝ =>
        ENNReal.ofReal (J (ψ p.1, ψ p.2) *
          ((ψ p.2 - ψ p.1) * (deriv ψ p.1 * deriv ψ p.2))))).map
            (fun p => Sum.inr (Sum.inl p)) +
      (densityOn (Ioo 0 1) (fun x => s₁ (ψ x) * ((1 - ψ x) * deriv ψ x))).map
        (fun x => Sum.inr (Sum.inr x)) := by
  have hψ := ψ.symm.continuous.measurable
  have hmap := measurable_mapOccupiedCoords hψ
  have hmid : Measurable (Prod.map ψ.symm ψ.symm) :=
    (hψ.comp measurable_fst).prodMk (hψ.comp measurable_snd)
  have hleft (ρ : Measure ℝ) :
      (ρ.map (Sum.inl : ℝ → Cell)).map (mapOccupiedCoords ψ.symm) =
        (ρ.map ψ.symm).map Sum.inl := by
    rw [Measure.map_map hmap measurable_inl, Measure.map_map measurable_inl hψ]
    rfl
  have hmiddle (ρ : Measure (ℝ × ℝ)) :
      (ρ.map (fun p : ℝ × ℝ => (Sum.inr (Sum.inl p) : Cell))).map (mapOccupiedCoords ψ.symm) =
        (ρ.map (Prod.map ψ.symm ψ.symm)).map (fun p => Sum.inr (Sum.inl p)) := by
    rw [Measure.map_map hmap measurable_middleTag, Measure.map_map measurable_middleTag hmid]
    rfl
  have hright (ρ : Measure ℝ) :
      (ρ.map (fun x : ℝ => (Sum.inr (Sum.inr x) : Cell))).map (mapOccupiedCoords ψ.symm) =
        (ρ.map ψ.symm).map (fun x => Sum.inr (Sum.inr x)) := by
    rw [Measure.map_map hmap measurable_lastTag, Measure.map_map measurable_lastTag hψ]
    rfl
  rw [mixed_marked_law hμ, Measure.map_add _ _ hmap, Measure.map_add _ _ hmap,
    hleft, hmiddle, hright, fixed_truth_translation_tail_pullback h₀ h₁ hd hp,
    fixed_truth_translation_tail_pullback h₀ h₁ hd hp]
  change _ + (((volume.restrict (orderedTriangle 0 1)).withDensity
    (ENNReal.ofReal ∘ fun p : ℝ × ℝ => J p * (p.2 - p.1))).map (Prod.map ψ.symm ψ.symm)).map
      (fun p => Sum.inr (Sum.inl p)) + _ = _
  rw [fixed_truth_translation_middle_pullback h₀ h₁ hd hp]
  simp only [mul_assoc]

#print axioms fixed_truth_translation_tail_pullback
#print axioms fixed_truth_translation_middle_pullback
#print axioms fixed_truth_translation_marked_pullback

end GW.LEANFULLB
