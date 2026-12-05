import GW.FG_GWC2.Decoder
import GW.LEANM1.Bands

/-! Finite band summation of the one-band estimate on one exceptional event.

Each band carries its own parameters and its own confidence level `z j`; the
failure probabilities and the deviation bounds add.  With `z j = z + 2 log (j+2)`
and dyadic bands this is the near-region estimate. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace GW.FG_GWC2

open GW.LEANEMP (centeredCount)
open LEANG1 LEANMIX

noncomputable section

/-- The masked jump is bounded and measurable, hence integrable. -/
theorem jump_indicator_integrable (P : Measure Observation) [IsFiniteMeasure P]
    {ξ γ u₀ u₁ m : ℝ} (hinc : RecipInc ξ γ u₀ u₁) (hγ : 0 < γ) (hm : 0 ≤ m)
    {S : Set Observation} (hS : MeasurableSet S) {πf : Observation → ℝ}
    (hπ : Measurable πf) {F : ℝ → ℝ} (hF : Monotone F)
    (hmem : ∀ o ∈ S, πf o ∈ Icc u₀ u₁ ∧ F (πf o) ∈ Icc u₀ u₁ ∧ |F (πf o) - πf o| ≤ m) :
    Integrable (S.indicator (fun o => (ξ - F (πf o))⁻¹ - (ξ - πf o)⁻¹)) P := by
  have hmeas : Measurable (S.indicator (fun o => (ξ - F (πf o))⁻¹ - (ξ - πf o)⁻¹)) :=
    (((measurable_const.sub (hF.measurable.comp hπ)).inv).sub
      ((measurable_const.sub hπ).inv)).indicator hS
  refine (integrable_const (m / γ^2)).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun o => ?_)
  rw [Real.norm_eq_abs]
  by_cases ho : o ∈ S
  · rw [indicator_of_mem ho]
    obtain ⟨h1, h2, h3⟩ := hmem o ho
    exact recipInc_abs_le hinc hγ h2 h1 h3
  · rw [indicator_of_not_mem ho, abs_zero]
    positivity

/-- **Near region, plus orientation**: finitely many partner bands above the level. -/
theorem near_bands_plus (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {a₀ ℓ ξ : ℝ} (hℓ : 0 < ℓ) {N : ℕ}
    (β Λ c γ m lam w₀ z : Fin N → ℝ)
    (hΛ : ∀ j, 0 < Λ j) (hc : ∀ j, 0 < c j) (hγ : ∀ j, 0 < γ j) (hm : ∀ j, 0 < m j)
    (hz : ∀ j, 0 < z j) (hgap : ∀ j, ξ + γ j ≤ β j - m j)
    (hlam : ∀ j, lam j = 2 * m j / (γ j)^2)
    (hw₀ : ∀ j, w₀ j = (Λ j + 2 * m j) / (2 * m j))
    (B : Fin N → Set ℝ) (hB : ∀ j, MeasurableSet (B j))
    (hBsub : ∀ j, B j ⊆ Icc (β j) (β j + Λ j))
    (hcap : ∀ j, ∀ p ∈ Ioc a₀ (a₀ + ℓ) ×ˢ B j, p ∈ orderedTriangle 0 1 →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤ ENNReal.ofReal (c j))
    {n : ℕ} (hn : 0 < n) {ι : Type*}
    (F : ι → ℝ → ℝ) (hF : ∀ i, Monotone (F i))
    (htube : ∀ j i, ∀ v ∈ B j, |F i v - v| ≤ m j)
    (s t : ι → ℝ) (hcuts : ∀ i, a₀ ≤ s i ∧ s i ≤ t i ∧ t i ≤ a₀ + ℓ) :
    ∃ bad : Set (Sample n), MeasurableSet bad ∧
      sampleLaw μ id n bad ≤ ∑ j, ENNReal.ofReal (6 * Real.exp (-(z j))) ∧
      ∀ w ∉ bad, ∀ i,
        |centeredCount (observationLaw μ id) (fun k => w k)
            (fun o => ∑ j, (rows (Ioc a₀ (a₀ + ℓ)) (B j) ∩
                (fun o => (pair o).1) ⁻¹' Ioc (s i) (t i)).indicator
              (fun o => (ξ - F i (pair o).2)⁻¹ - (ξ - (pair o).2)⁻¹) o)| ≤
          ∑ j, lam j * (45 * Real.sqrt (n * (c j * ℓ * Λ j / 2) *
              (z j + 9 * (360 * w₀ j + 18) + 1)) + 4 * (z j + (360 * w₀ j + 18))) := by
  haveI := observationLaw_probability μ validCDF_id
  have hπ : Measurable (fun o : Observation => (pair o).2) :=
    measurable_snd.comp measurable_pair
  have hτ : Measurable (fun o : Observation => (pair o).1) :=
    measurable_fst.comp measurable_pair
  exact LEANM1.centered_bands (sampleLaw μ id n) (observationLaw μ id) (fun i w => w i)
    (fun j i => (rows (Ioc a₀ (a₀ + ℓ)) (B j) ∩
        (fun o => (pair o).1) ⁻¹' Ioc (s i) (t i)).indicator
      (fun o => (ξ - F i (pair o).2)⁻¹ - (ξ - (pair o).2)⁻¹))
    (fun j => ENNReal.ofReal (6 * Real.exp (-(z j))))
    (fun j => lam j * (45 * Real.sqrt (n * (c j * ℓ * Λ j / 2) *
        (z j + 9 * (360 * w₀ j + 18) + 1)) + 4 * (z j + (360 * w₀ j + 18))))
    (fun j i => jump_indicator_integrable (observationLaw μ id)
      (recipInc_above (u₁ := β j + Λ j + m j) (hγ j) (hgap j)) (hγ j) (hm j).le
      ((measurableSet_rows measurableSet_Ioc (hB j)).inter (hτ measurableSet_Ioc)) hπ (hF i)
      (fun o ho => by
        have hπB : (pair o).2 ∈ B j := ho.1.2.2
        have hb := hBsub j hπB
        have ht := abs_le.mp (htube j i _ hπB)
        have hmj := hm j
        exact ⟨⟨by linarith [hb.1], by linarith [hb.2]⟩,
          ⟨by linarith [hb.1], by linarith [hb.2]⟩, htube j i _ hπB⟩))
    (fun j => near_band_plus μ hJ hμ hℓ (hΛ j) (hc j) (hγ j) (hm j) (hgap j) (hlam j)
      (hw₀ j) (hB j) (hBsub j) (hcap j) hn F hF (htube j) s t hcuts (hz j))

/-- **Near region, minus orientation**: finitely many partner bands below the level. -/
theorem near_bands_minus (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {a₀ ℓ ξ : ℝ} (hℓ : 0 < ℓ) {N : ℕ}
    (β Λ c γ m lam w₀ z : Fin N → ℝ)
    (hΛ : ∀ j, 0 < Λ j) (hc : ∀ j, 0 < c j) (hγ : ∀ j, 0 < γ j) (hm : ∀ j, 0 < m j)
    (hz : ∀ j, 0 < z j) (hgap : ∀ j, β j + Λ j + m j ≤ ξ - γ j)
    (hlam : ∀ j, lam j = 2 * m j / (γ j)^2)
    (hw₀ : ∀ j, w₀ j = (Λ j + 2 * m j) / (2 * m j))
    (B : Fin N → Set ℝ) (hB : ∀ j, MeasurableSet (B j))
    (hBsub : ∀ j, B j ⊆ Icc (β j) (β j + Λ j))
    (hcap : ∀ j, ∀ p ∈ B j ×ˢ Ioc a₀ (a₀ + ℓ), p ∈ orderedTriangle 0 1 →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤ ENNReal.ofReal (c j))
    {n : ℕ} (hn : 0 < n) {ι : Type*}
    (F : ι → ℝ → ℝ) (hF : ∀ i, Monotone (F i))
    (htube : ∀ j i, ∀ v ∈ B j, |F i v - v| ≤ m j)
    (s t : ι → ℝ) (hcuts : ∀ i, a₀ ≤ s i ∧ s i ≤ t i ∧ t i ≤ a₀ + ℓ) :
    ∃ bad : Set (Sample n), MeasurableSet bad ∧
      sampleLaw μ id n bad ≤ ∑ j, ENNReal.ofReal (6 * Real.exp (-(z j))) ∧
      ∀ w ∉ bad, ∀ i,
        |centeredCount (observationLaw μ id) (fun k => w k)
            (fun o => ∑ j, (rows (B j) (Ioc a₀ (a₀ + ℓ)) ∩
                (fun o => (pair o).2) ⁻¹' Ioc (s i) (t i)).indicator
              (fun o => (ξ - F i (pair o).1)⁻¹ - (ξ - (pair o).1)⁻¹) o)| ≤
          ∑ j, lam j * (45 * Real.sqrt (n * (c j * ℓ * Λ j / 2) *
              (z j + 9 * (360 * w₀ j + 18) + 1)) + 4 * (z j + (360 * w₀ j + 18))) := by
  haveI := observationLaw_probability μ validCDF_id
  have hπ : Measurable (fun o : Observation => (pair o).1) :=
    measurable_fst.comp measurable_pair
  have hτ : Measurable (fun o : Observation => (pair o).2) :=
    measurable_snd.comp measurable_pair
  exact LEANM1.centered_bands (sampleLaw μ id n) (observationLaw μ id) (fun i w => w i)
    (fun j i => (rows (B j) (Ioc a₀ (a₀ + ℓ)) ∩
        (fun o => (pair o).2) ⁻¹' Ioc (s i) (t i)).indicator
      (fun o => (ξ - F i (pair o).1)⁻¹ - (ξ - (pair o).1)⁻¹))
    (fun j => ENNReal.ofReal (6 * Real.exp (-(z j))))
    (fun j => lam j * (45 * Real.sqrt (n * (c j * ℓ * Λ j / 2) *
        (z j + 9 * (360 * w₀ j + 18) + 1)) + 4 * (z j + (360 * w₀ j + 18))))
    (fun j i => jump_indicator_integrable (observationLaw μ id)
      (recipInc_below (u₀ := β j - m j) (hγ j) (hgap j)) (hγ j) (hm j).le
      ((measurableSet_rows (hB j) measurableSet_Ioc).inter (hτ measurableSet_Ioc)) hπ (hF i)
      (fun o ho => by
        have hπB : (pair o).1 ∈ B j := ho.1.2.1
        have hb := hBsub j hπB
        have ht := abs_le.mp (htube j i _ hπB)
        have hmj := hm j
        exact ⟨⟨by linarith [hb.1], by linarith [hb.2]⟩,
          ⟨by linarith [hb.1], by linarith [hb.2]⟩, htube j i _ hπB⟩))
    (fun j => near_band_minus μ hJ hμ hℓ (hΛ j) (hc j) (hγ j) (hm j) (hgap j) (hlam j)
      (hw₀ j) (hB j) (hBsub j) (hcap j) hn F hF (htube j) s t hcuts (hz j))

#print axioms near_bands_plus
#print axioms near_bands_minus

end
end GW.FG_GWC2
