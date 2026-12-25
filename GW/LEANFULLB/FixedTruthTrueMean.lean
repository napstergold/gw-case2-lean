import GW.LEANFULLB.FixedTruthTracking
import GW.LEANFULLB.ScoreCentering

/-! The untruncated block score is centered under the occupied law. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX (Design Cell cellBase cellMass ValidCDF measurable_cellMass
  reduced_mass_univ validCDF_id)
open LEANFULLA (cellLaw density density_id_pos density_unit measurable_density
  integral_density ae_legalCells withDensity_eq_occupied)

private noncomputable def stepAt (t : ℝ) (x : ℝ) : ℝ := if t ≤ x then 1 else 0

private theorem stepAt_valid (t : ℝ) : ValidCDF (stepAt t) := by
  constructor
  · intro x y hxy
    by_cases hx : t ≤ x
    · simp [stepAt, hx, hx.trans hxy]
    · by_cases hy : t ≤ y <;> simp [stepAt, hx, hy]
  · intro x _
    by_cases hx : t ≤ x <;> simp [stepAt, hx]

/-- The true block score has mean zero. After canceling the mark
probability, its numerator is the difference between the densities
from the two point masses at the ends of the block. -/
theorem fixed_truth_true_block_score_mean {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {a b : ℝ} (hab : a ≤ b) :
    Integrable (blockRowScore (Ico a b) id) (cellLaw μ) ∧
      (∫ c, blockRowScore (Ico a b) id c ∂cellLaw μ) = 0 := by
  classical
  letI : IsFiniteMeasure (cellBase μ) := mixed_finite_cell_base hμ
  letI : IsProbabilityMeasure (cellLaw μ) :=
    ⟨by rw [cellLaw, withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hμ.1]⟩
  have hstep (x : ℝ) : blockDirection (Ico a b) x = stepAt a x-stepAt b x := by
    by_cases hb : b ≤ x
    · simp [blockDirection, stepAt, hb, hab.trans hb, not_lt_of_ge hb]
    · by_cases ha : a ≤ x <;> simp [blockDirection, stepAt, ha, hb, lt_of_not_ge hb]
  let f := fun c => ENNReal.ofReal (cellMass id c)
  have hf : Measurable f := (measurable_cellMass measurable_id).ennreal_ofReal
  have hf_top : ∀ᵐ c ∂cellBase μ, f c < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hcancel : (fun c => (f c).toReal • blockRowScore (Ico a b) id c) =ᵐ[cellBase μ]
      fun c => density (stepAt a) c-density (stepAt b) c := by
    filter_upwards [ae_legalCells μ] with c hc
    have hd (F : ℝ → ℝ) : density F c = cellMass F c := piecewise_eq_of_mem _ _ _ hc
    have hp : 0 < cellMass id c := hd id ▸ density_id_pos c
    rw [hd, hd]
    simp only [f, ENNReal.toReal_ofReal hp.le, smul_eq_mul, blockRowScore, mul_div_cancel₀ _ hp.ne']
    rcases c with x | p | x <;> simp only [cellSlope, cellMass, hstep] <;> ring
  have hi (t : ℝ) : Integrable (density (stepAt t)) (cellBase μ) :=
    Integrable.of_mem_Icc 0 1
      (measurable_density (stepAt_valid t).1.measurable).aemeasurable
      (ae_of_all _ (density_unit (stepAt_valid t)))
  rw [cellLaw, withDensity_eq_occupied]
  refine ⟨(integrable_withDensity_iff_integrable_smul' hf hf_top).mpr
    (((hi a).sub (hi b)).congr hcancel.symm), ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hf
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_congr_ae hcancel, integral_sub (hi a) (hi b),
    integral_density μ (stepAt_valid a), integral_density μ (stepAt_valid b), sub_self]

#print axioms fixed_truth_true_block_score_mean

end GW.LEANFULLB
