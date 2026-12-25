import GW.LEANFULLA.WeakScore

/-! The signed cell score as three integrals with the actual mixed
intensities. This is the starting point for collecting the coefficient of
each endpoint in the information operator. -/

open MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANK1B
open LEANG1 (orderedTriangle originalDesign)
open private measurable_weakScore integrable_density_score from GW.LEANFULLA.WeakScore

/-- The integral on the occupied-cell space splits across its three marks. -/
theorem integral_mixed_cellBase (μ : Design) {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {f : Cell → ℝ} (hf : Measurable f) (hi : Integrable f (cellBase μ)) :
    (∫ c, f c ∂cellBase μ) =
      (∫ x, f (Sum.inl x) ∂tailDensity s₀) +
      (∫ p, f (Sum.inr (Sum.inl p)) ∂originalDesign 0 1 J) +
      (∫ x, f (Sum.inr (Sum.inr x)) ∂tailDensity s₁) := by
  let e₀ (x : ℝ) : Cell := Sum.inl x
  let eJ (p : ℝ × ℝ) : Cell := Sum.inr (Sum.inl p)
  let e₁ (x : ℝ) : Cell := Sum.inr (Sum.inr x)
  have h₀ : Measurable e₀ := measurable_inl
  have hJ : Measurable eJ := measurable_inr.comp measurable_inl
  have h₁ : Measurable e₁ := measurable_inr.comp measurable_inr
  let A := (tailDensity s₀).map e₀
  let B := (originalDesign 0 1 J).map eJ
  let C := (tailDensity s₁).map e₁
  have habc : cellBase μ = A + B + C := hbase
  have hA : Integrable f A := hi.mono_measure (by
    rw [habc]
    exact Measure.le_add_right (Measure.le_add_right le_rfl))
  have hB : Integrable f B := hi.mono_measure (by
    rw [habc]
    exact Measure.le_add_right (Measure.le_add_left le_rfl))
  have hC : Integrable f C := hi.mono_measure (by
    rw [habc]
    exact Measure.le_add_left le_rfl)
  change (∫ c, f c ∂cellBase μ) = (∫ x, f (e₀ x) ∂tailDensity s₀) +
      (∫ p, f (eJ p) ∂originalDesign 0 1 J) + (∫ x, f (e₁ x) ∂tailDensity s₁)
  rw [habc, integral_add_measure (hA.add_measure hB) hC, integral_add_measure hA hB]
  change (∫ c, f c ∂(tailDensity s₀).map e₀) +
      (∫ c, f c ∂(originalDesign 0 1 J).map eJ) +
      (∫ c, f c ∂(tailDensity s₁).map e₁) = _
  rw [integral_map h₀.aemeasurable hf.aestronglyMeasurable,
    integral_map hJ.aemeasurable hf.aestronglyMeasurable,
    integral_map h₁.aemeasurable hf.aestronglyMeasurable]

private theorem ae_mem_withDensity_restrict {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {S : Set X} (hS : MeasurableSet S) (f : X → ℝ≥0∞) :
    ∀ᵐ x ∂(ν.restrict S).withDensity f, x ∈ S :=
  (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _))
    (ae_restrict_mem hS)

/-- The mixed signed weak-score pairing before collecting the two endpoint
contributions by Fubini. Set the score argument to the fit for (S.6), or
to the identity for its linearization. -/
theorem mixed_signed_cell_pairing (μ : Design) [IsFiniteMeasure (cellBase μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {F G : ℝ → ℝ} (hF : ValidCDF F) (hG : ValidCDF G)
    {D : ℝ → ℝ → ℝ} {K : ℝ} (hD : Measurable (fun p : ℝ × ℝ => D p.1 p.2))
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |D u v| ≤ K) :
    let e (x : ℝ) := F x - x
    (∫ c, (density F c - density id c) * weakScore D G c ∂cellBase μ) =
      (∫ x, e x * D 0 (G x) ∂tailDensity s₀) +
      (∫ p, (e p.2 - e p.1) * D (G p.1) (G p.2) ∂originalDesign 0 1 J) +
      (∫ x, -(e x) * D (G x) 1 ∂tailDensity s₁) := by
  intro e
  let f (c : Cell) := (density F c - density id c) * weakScore D G c
  have hm : Measurable f :=
    ((measurable_density hF.1.measurable).sub (measurable_density measurable_id)).mul
      (measurable_weakScore hG.1.measurable hD)
  have hi : Integrable f (cellBase μ) := by
    simpa only [f, sub_mul] using
      (integrable_density_score μ hG hF hD hbound).sub
        (integrable_density_score μ hG validCDF_id hD hbound)
  have hT : MeasurableSet (orderedTriangle 0 1) :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hmid : (∫ p, f (Sum.inr (Sum.inl p)) ∂originalDesign 0 1 J) =
      ∫ p, (e p.2 - e p.1) * D (G p.1) (G p.2) ∂originalDesign 0 1 J := by
    apply integral_congr_ae
    filter_upwards [ae_mem_withDensity_restrict (ν := volume) hT (ENNReal.ofReal ∘ J)] with p hp
    have hlegal : Sum.inr (Sum.inl p) ∈ legalCells := hp
    simp only [f, density, piecewise_eq_of_mem _ _ _ hlegal, cellMass, weakScore, id_eq, e]
    ring
  have hleft : (∫ x, f (Sum.inl x) ∂tailDensity s₀) =
      ∫ x, e x * D 0 (G x) ∂tailDensity s₀ := by
    apply integral_congr_ae
    filter_upwards [ae_mem_withDensity_restrict (ν := volume)
      (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)) (ENNReal.ofReal ∘ s₀)] with x hx
    have hlegal : Sum.inl x ∈ legalCells := hx
    simp only [f, density, piecewise_eq_of_mem _ _ _ hlegal, cellMass, weakScore, id_eq, e]
  have hright : (∫ x, f (Sum.inr (Sum.inr x)) ∂tailDensity s₁) =
      ∫ x, -(e x) * D (G x) 1 ∂tailDensity s₁ := by
    apply integral_congr_ae
    filter_upwards [ae_mem_withDensity_restrict (ν := volume)
      (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)) (ENNReal.ofReal ∘ s₁)] with x hx
    have hlegal : Sum.inr (Sum.inr x) ∈ legalCells := hx
    simp only [f, density, piecewise_eq_of_mem _ _ _ hlegal, cellMass, weakScore, id_eq, e]
    ring
  change (∫ c, f c ∂cellBase μ) = _
  rw [integral_mixed_cellBase μ hbase hm hi, hleft, hmid, hright]

#print axioms integral_mixed_cellBase
#print axioms mixed_signed_cell_pairing

end GW.LEANFULLA
