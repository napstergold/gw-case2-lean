import GW.LEANFULLB.MixedBand
import GW.LEANFULLB.Supnorm
import GW.LEANFULLA.Fitting

/-! The full true-denominator score has zero population mean. The
normalization of the occupied-cell law gives the cancellation. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle originalDesign)
open LEANFULLA (ae_legalCells cellLaw density density_id_pos density_unit
  measurable_density withDensity_eq_occupied)
open private cellMass_perturbation from GW.LEANFULLB.Supnorm
open private mixed_density_caps from GW.LEANFULLB.MixedBand

private theorem validCDF_of_isCDF {F : ℝ → ℝ} (hF : IsCDF F) : ValidCDF F := by
  obtain ⟨ν, _, rfl⟩ := hF
  exact ⟨monotone_cdf ν, fun t _ => ⟨cdf_nonneg ν t, cdf_le_one ν t⟩⟩

/-- The three smooth densities in the model give a finite base measure
before multiplication by the probability of the observed mark. -/
theorem mixed_finite_cell_base {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) : IsFiniteMeasure (cellBase μ) := by
  obtain ⟨C, _, hC₀, hC₁, hCJ⟩ := mixed_density_caps hμ
  obtain ⟨_, h₀, h₁, _, _, hJ, _, hfirst, hlast, hmiddle, _⟩ := hμ
  have hbase : cellBase μ = (LEANFULLA.tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (LEANFULLA.tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)) := by
    rw [cellBase_split, hfirst, hmiddle, hlast]
    rfl
  have hsub : orderedTriangle (0 : ℝ) 1 ⊆ closedTriangle 0 1 :=
    fun _ hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩
  exact ⟨(LEANFULLA.cellBase_mass_le μ hbase (h₀.continuousOn.mono Ioo_subset_Icc_self)
    (h₁.continuousOn.mono Ioo_subset_Icc_self) (hJ.continuousOn.mono hsub) hC₀ hC₁ hCJ).trans_lt
    (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)⟩

/-- After canceling the true mark probability, the numerator integrates
to zero because both the original CDF and its perturbed version give
total probability one. This applies to the tent at every genuine CDF. -/
theorem mixed_tent_oracle_mean_zero {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {a h : ℝ} {F : ℝ → ℝ} (hF : IsCDF F)
    (h₀ : windowBump a h 0 = 0) (h₁ : windowBump a h 1 = 0) :
    (∫ c, cellSlope (fun t => windowBump a h (F t)) c / cellMass id c
      ∂(cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))) = 0 := by
  classical
  letI : IsFiniteMeasure (cellBase μ) := mixed_finite_cell_base hμ
  letI : IsProbabilityMeasure (cellLaw μ) := by
    constructor
    rw [cellLaw, withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hμ.1]
  let g := fun t => windowBump a h (F t)
  let G := fun t => F t + g t
  have hG : IsCDF G := by
    simpa only [G, g, one_mul] using isCDF_value_perturbation hF (windowBump_lipschitz a h)
      h₀ h₁ (τ := 1) zero_le_one (by simp)
  have hfv := validCDF_of_isCDF hF
  have hgv := validCDF_of_isCDF hG
  have hIg {f : ℝ → ℝ} (hf : ValidCDF f) : Integrable (density f) (cellBase μ) :=
    Integrable.of_mem_Icc 0 1 (measurable_density hf.1.measurable).aemeasurable
      (ae_of_all _ (density_unit hf))
  change (∫ c, cellSlope g c / cellMass id c ∂(cellBase μ).withDensity _) = 0
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_cellMass measurable_id).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun c => (ENNReal.ofReal (cellMass id c)).toReal • (cellSlope g c / cellMass id c)) =ᵐ[cellBase μ]
      fun c => density G c - density F c := by
    filter_upwards [ae_legalCells μ] with c hc
    have hden (f : ℝ → ℝ) : density f c = cellMass f c := piecewise_eq_of_mem _ _ _ hc
    have hp : 0 < cellMass id c := hden id ▸ density_id_pos c
    have hpert : cellMass G c = cellMass F c + cellSlope g c := by
      simpa only [one_mul, G] using cellMass_perturbation F g 1 c
    rw [ENNReal.toReal_ofReal hp.le, smul_eq_mul, mul_div_cancel₀ _ hp.ne',
      hden G, hden F, hpert, add_sub_cancel_left]
  rw [integral_congr_ae heq, integral_sub (hIg hgv) (hIg hfv),
    LEANFULLA.integral_density μ hgv, LEANFULLA.integral_density μ hfv, sub_self]

#print axioms mixed_finite_cell_base
#print axioms mixed_tent_oracle_mean_zero

end GW.LEANFULLB
