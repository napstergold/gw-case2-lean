import GW.LEANFULLB.MixedFibre
import GW.LEANFULLA.Coarse

/-! The simultaneous weighted and coarse fitting bounds for the mixed
occupied-cell law used in Theorem 5. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle originalDesign)
open LEANJ4A (preliminaryRadius coarseRadius)
open private ae_mixed_valid endpoints_quantileCell from GW.LEANFULLB.MixedFibre
open private bounded_design from GW.LEANFULLA.Coarse

private theorem mixed_ae_maximizers_superlevel (μ : Design) (n : ℕ)
    (hmass : (∑' j, μ j univ) = 1) :
    ∀ᵐ row ∂mixedSamples μ n, ∀ F ∈ maximizingCDFs row, F ∈ LEANFULLA.superlevel row := by
  classical
  filter_upwards [ae_mixed_valid μ n hmass] with row hrow
  intro F hF
  have hend (i : Fin n) : (cellEndpoints (row i) : Set ℝ) ⊆ Ioo 0 1 :=
    endpoints_quantileCell (hrow i)
  have hmax := (maximizingCDFs_iff_monotone_competitors row zero_lt_one hend hF.1).mp hF
  refine ⟨?_, ?_⟩
  · obtain ⟨ν, _, rfl⟩ := hF.1
    exact ⟨monotone_cdf ν, fun t _ => ⟨cdf_nonneg ν t, cdf_le_one ν t⟩⟩
  · have hd (G : ℝ → ℝ) : (∏ i, LEANFULLA.density G (row i)) = reducedLikelihood row G := by
      apply Finset.prod_congr rfl
      intro i _
      have hi : row i ∈ LEANFULLA.legalCells := by
        have h := hrow i
        generalize row i = c at h ⊢
        rcases c with x | p | x <;> exact h
      exact piecewise_eq_of_mem _ _ _ hi
    rw [hd, hd]
    exact hmax id validCDF_id.1 validCDF_id.2

/-- Apply the likelihood fitting event to every maximizing interpolation
in the mixed quantile model. The bounds supply the starting ball for
halving and the weighted error used in the lower bound. -/
theorem eventual_mixed_preliminary_fit {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1) (hdiag : 0 < J (y,y)) :
    ∃ r > 0, ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ ε > 0, ∃ B > 0, ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (mixedSamples μ n) (ENNReal.ofReal ε)
        (fun row => ∀ F ∈ maximizingCDFs row,
          (∫⁻ x, sqError F id x ∂rowMeasure μ) ≤ K * 16 * ENNReal.ofReal (preliminaryRadius B n ^ 2) ∧
          GW.LeanHalv.fitsOn F y r (coarseRadius n)) := by
  obtain ⟨K, hK, hweighted⟩ := mixed_weighted_error_of_hellinger hμ
  obtain ⟨hmass, h₀, h₁, _, _, hJ, _, hfirst, hlast, hmiddle, _⟩ := hμ
  have hbase : cellBase μ = (LEANFULLA.tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (LEANFULLA.tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)) := by
    rw [cellBase_split, hfirst, hmiddle, hlast]
    rfl
  obtain ⟨M, hM, hm₀, hm₁, hmJ⟩ := bounded_design h₀.continuousOn h₁.continuousOn hJ.continuousOn
  have hsub : orderedTriangle (0 : ℝ) 1 ⊆ closedTriangle 0 1 :=
    fun _ hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩
  have hs₀ := h₀.continuousOn.mono Ioo_subset_Icc_self
  have hs₁ := h₁.continuousOn.mono Ioo_subset_Icc_self
  have hj := hJ.continuousOn.mono hsub
  letI : IsFiniteMeasure (cellBase μ) := ⟨(LEANFULLA.cellBase_mass_le μ hbase hs₀ hs₁ hj hm₀ hm₁ hmJ).trans_lt
    (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)⟩
  letI : IsProbabilityMeasure (LEANFULLA.cellLaw μ) := by
    constructor
    rw [LEANFULLA.cellLaw, LEANFULLA.withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hmass]
  have hlaw (n : ℕ) : LEANFULLA.cellSampleLaw μ n = mixedSamples μ n := by
    unfold LEANFULLA.cellSampleLaw LEANFULLA.cellLaw mixedSamples
    rw [LEANFULLA.withDensity_eq_occupied]
  obtain ⟨C, A, hC, hA, hcover⟩ := LEANFULLA.mixed_midpoint_root_cover μ hbase hs₀ hs₁ hj hM hm₀ hm₁ hmJ
  obtain ⟨r, c, hr, hc, hlocal⟩ := LEANFULLA.mixed_row_lower_of_diagonal μ hmiddle hy hJ.continuousOn hdiag
  refine ⟨r, hr, K, lt_top_iff_ne_top.mpr hK, fun ε hε => ?_⟩
  obtain ⟨B, hB, hball⟩ := LEANFULLA.eventual_coarse_fitting_balls μ (lt_top_iff_ne_top.mpr hK)
    (fun F hF => hweighted F id hF validCDF_id) hC hA hcover hr hc hlocal hε
  refine ⟨B, hB, ?_⟩
  filter_upwards [hball] with n hn
  rw [hlaw] at hn
  obtain ⟨bad, hbad, hgood, hmeasure⟩ := hn
  let illegal := {row : Rows Cell n | ¬ ∀ F ∈ maximizingCDFs row, F ∈ LEANFULLA.superlevel row}
  have hzero : mixedSamples μ n illegal = 0 := ae_iff.mp (mixed_ae_maximizers_superlevel μ n hmass)
  refine ⟨bad ∪ toMeasurable (mixedSamples μ n) illegal,
    hbad.union (measurableSet_toMeasurable _ _), ?_, ?_⟩
  · intro row hrow F hF
    have hlegal : ∀ G ∈ maximizingCDFs row, G ∈ LEANFULLA.superlevel row :=
      Classical.byContradiction fun hi => hrow (Or.inr (subset_toMeasurable _ _ hi))
    exact hgood row (fun hb => hrow (Or.inl hb)) F (hlegal F hF)
  · refine (measure_union_le _ _).trans ?_
    rwa [measure_toMeasurable, hzero, add_zero]

#print axioms eventual_mixed_preliminary_fit

end GW.LEANFULLB
