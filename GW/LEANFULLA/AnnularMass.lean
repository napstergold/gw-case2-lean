import GW.LEANFULLA.Rectangles

/-! Bounds for the true mass of marked middle cells in an annular parent. -/

open Function MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANG1 (orderedTriangle originalDesign)

/-- A tagged middle rectangle has a factor for the largest gap it can
contain, in addition to its area and the bound on the pair intensity. -/
theorem mixed_middle_rectangle_mass (μ : Design)
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    (hJ : Measurable J) {a b c d C G : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hcap : ∀ p ∈ orderedTriangle 0 1 ∩ (Icc a b ×ˢ Icc c d), J p ≤ C ∧ p.2-p.1 ≤ G) :
    ((cellLaw μ).map taggedCell).real ({(1 : Fin 3)} ×ˢ (Icc a b ×ˢ Icc c d)) ≤
      C*G*(b-a)*(d-c) := by
  classical
  let T := orderedTriangle 0 1
  let P := Icc a b ×ˢ Icc c d
  let R : Set (Fin 3 × (ℝ × ℝ)) := {(1 : Fin 3)} ×ˢ P
  let E := taggedCell ⁻¹' R
  let mid (p : ℝ × ℝ) : Cell := Sum.inr (Sum.inl p)
  let last (x : ℝ) : Cell := Sum.inr (Sum.inr x)
  let f := E.indicator (fun z => ENNReal.ofReal (density id z))
  have hT : MeasurableSet T := (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hP : MeasurableSet P := measurableSet_Icc.prod measurableSet_Icc
  have hR : MeasurableSet R := (measurableSet_singleton _).prod hP
  have hE : MeasurableSet E := measurable_taggedCell hR
  have hf : Measurable f := (measurable_density measurable_id).ennreal_ofReal.indicator hE
  have hm : Measurable mid := measurable_inr.comp measurable_inl
  have hl : Measurable last := measurable_inr.comp measurable_inr
  have hleft : f ∘ (Sum.inl : ℝ → Cell) = 0 := by
    funext x
    simp only [Function.comp_apply, Pi.zero_apply, f]
    apply indicator_of_not_mem
    intro hx
    exact (by decide : (0 : Fin 3) ≠ 1) hx.1
  have hright : f ∘ last = 0 := by
    funext x
    simp only [Function.comp_apply, Pi.zero_apply, f]
    apply indicator_of_not_mem
    intro hx
    exact (by decide : (2 : Fin 3) ≠ 1) hx.1
  have hfold : ((cellLaw μ).map taggedCell) R = ∫⁻ p, f (mid p) ∂originalDesign 0 1 J := by
    rw [Measure.map_apply measurable_taggedCell hR, cellLaw, withDensity_apply _ hE,
      ← lintegral_indicator hE, hbase, lintegral_add_measure, lintegral_add_measure,
      lintegral_map hf measurable_inl, lintegral_map hf hm, lintegral_map hf hl]
    change (∫⁻ x, (f ∘ Sum.inl) x ∂tailDensity s₀) + _ + (∫⁻ x, (f ∘ last) x ∂tailDensity s₁) = _
    rw [hleft, hright]
    simp only [Pi.zero_apply, lintegral_zero, zero_add, add_zero]
  have hwidth : 0 ≤ C*G*(b-a) := mul_nonneg (mul_nonneg hC hG) (sub_nonneg.mpr hab)
  have hreal : 0 ≤ C*G*(b-a)*(d-c) := mul_nonneg hwidth (sub_nonneg.mpr hcd)
  have hmass : ((cellLaw μ).map taggedCell) R ≤ ENNReal.ofReal (C*G*(b-a)*(d-c)) := by
    have hmJ : Measurable (ENNReal.ofReal ∘ J) := hJ.ennreal_ofReal
    have hg : Measurable (fun p => f (mid p)) := hf.comp hm
    rw [hfold, originalDesign, lintegral_withDensity_eq_lintegral_mul _ hmJ hg]
    calc
      _ ≤ ∫⁻ p in T, P.indicator (fun _ => ENNReal.ofReal (C*G)) p := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hT] with p hp
        simp only [Pi.mul_apply, Function.comp_apply]
        by_cases h : p ∈ P
        · have hp' : mid p ∈ legalCells := hp
          have he : mid p ∈ E := ⟨rfl,h⟩
          rw [show f (mid p) = ENNReal.ofReal (p.2-p.1) by
            change E.indicator (fun z => ENNReal.ofReal (density id z)) (mid p) = _
            rw [indicator_of_mem he, density, piecewise_eq_of_mem _ _ _ hp']
            rfl, indicator_of_mem h]
          have hc := hcap p ⟨hp,h⟩
          exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hc.1) (ENNReal.ofReal_le_ofReal hc.2)).trans_eq
            (ENNReal.ofReal_mul hC).symm
        · have he : mid p ∉ E := fun hp' => h hp'.2
          simp [f, he, h]
      _ ≤ _ := by
        rw [lintegral_indicator hP, lintegral_const, Measure.restrict_restrict hP,
          Measure.restrict_apply_univ]
        have hv : volume P = ENNReal.ofReal (b-a) * ENNReal.ofReal (d-c) := by
          change volume (Icc a b ×ˢ Icc c d) = _
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
        calc
          _ ≤ ENNReal.ofReal (C*G) * volume P :=
            mul_le_mul_left' (measure_mono inter_subset_left) _
          _ = _ := by
            rw [hv, ENNReal.ofReal_mul hwidth,
              ENNReal.ofReal_mul (mul_nonneg hC hG), mul_assoc]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans_eq (ENNReal.toReal_ofReal hreal)

/-- The open and half-open parent rectangles may use the same width and
gap bounds as their enclosing closed rectangles. -/
theorem mixed_middle_parent_mass (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    (hJ : Measurable J) (P : LEANEMP2.TaggedRectangle 3) (htag : P.tag = 1)
    {C G X Y : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G) (hab : P.a ≤ P.b) (hcd : P.c ≤ P.d)
    (hX : P.b-P.a ≤ X) (hY : P.d-P.c ≤ Y)
    (hcap : ∀ p ∈ orderedTriangle 0 1 ∩ (Icc P.a P.b ×ˢ Icc P.c P.d), J p ≤ C ∧ p.2-p.1 ≤ G) :
    ((cellLaw μ).map taggedCell).real P.event ≤ C*G*X*Y := by
  let ν := (cellLaw μ).map taggedCell
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map measurable_taggedCell.aemeasurable
  have hsub : P.event ⊆ {(1 : Fin 3)} ×ˢ (Icc P.a P.b ×ˢ Icc P.c P.d) := by
    rw [LEANEMP2.TaggedRectangle.event, ← htag]
    exact Set.prod_mono Subset.rfl P.outer
  refine ((measureReal_mono (μ := ν) hsub).trans
    (mixed_middle_rectangle_mass μ hbase hJ hab hcd hC hG hcap)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left hX (mul_nonneg hC hG)) hY
    (sub_nonneg.mpr hcd) (mul_nonneg (mul_nonneg hC hG) ((sub_nonneg.mpr hab).trans hX))

#print axioms mixed_middle_rectangle_mass
#print axioms mixed_middle_parent_mass

end GW.LEANFULLA
