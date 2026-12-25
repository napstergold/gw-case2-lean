import GW.LEANFULLB.FixedTruthPositiveGrid
import GW.LEANFULLA.ReflectionDesign

/-! Reflection preserves the mixed model and the fitted values at occupied coordinates. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX (Design Cell cellMass reducedLikelihood visitMeasure)
open LEANFULLA (RectangleCounts legalCells cellLaw reflectCell reflectMixedDesign reflectVisit reflectPair)
open LEANH4 (reflectFit)
open private cellMass_eq_of_agree from GW.LEANFULLB.Interpolation
open private ae_mixed_valid from GW.LEANFULLB.MixedFibre
open private measurable_reflectVisit measurePreserving_reflectVisit from GW.LEANFULLA.ReflectionDesign
open private valid_reflect reflect_involutive from GW.LEANH4.Reflection

/-- Reversal preserves the lower bound on the visit density. The change of
variables uses a measurable equivalence, so it also applies to a density
representative for which no measurability was included in the hypothesis. -/
theorem fixed_truth_reflect_visit_lower {μ : Design}
    (h : VisitsBoundedBelow (visitMeasure μ)) :
    VisitsBoundedBelow (visitMeasure (reflectMixedDesign μ)) := by
  obtain ⟨m,⟨c,hc,hm⟩, hmeasure⟩ := h
  have hinv x : reflectVisit (reflectVisit x) = x := by simp [reflectVisit]
  let R : ℝ ≃ᵐ ℝ :=
    ⟨⟨reflectVisit, reflectVisit, hinv, hinv⟩,measurable_reflectVisit,measurable_reflectVisit⟩
  refine ⟨m ∘ reflectVisit,⟨c,hc,?_⟩,?_⟩
  · intro x hx
    exact hm _ ⟨by unfold reflectVisit; linarith [hx.2], by unfold reflectVisit; linarith [hx.1]⟩
  rw [← LEANFULLA.visitMeasure_reflectMixedDesign,hmeasure]
  let U := Ioo (0 : ℝ) 1
  have hpre : reflectVisit ⁻¹' U = U := by
    ext x
    change (0 < 1-x ∧ 1-x < 1) ↔ (0 < x ∧ x < 1)
    constructor <;> rintro ⟨hl,hr⟩ <;> exact ⟨by linarith,by linarith⟩
  have hvol : ((volume : Measure ℝ).restrict U).map reflectVisit = volume.restrict U := by
    nth_rw 1 [← hpre]
    rw [← Measure.restrict_map measurable_reflectVisit measurableSet_Ioo, measurePreserving_reflectVisit.map_eq]
  ext T hT
  change ((densityOn U m).map reflectVisit) T = (densityOn U (m ∘ reflectVisit)) T
  rw [densityOn, densityOn, Measure.map_apply measurable_reflectVisit hT,
    withDensity_apply _ (measurable_reflectVisit hT), withDensity_apply _ hT]
  have hmap : (((volume : Measure ℝ).restrict U).restrict (reflectVisit ⁻¹' T)).map reflectVisit =
      (volume.restrict U).restrict T := by
    rw [← Measure.restrict_map measurable_reflectVisit hT,hvol]
  change (∫⁻ x, ENNReal.ofReal (m x)
      ∂((volume : Measure ℝ).restrict U).restrict (reflectVisit ⁻¹' T)) =
    ∫⁻ x, ENNReal.ofReal (m (reflectVisit x)) ∂(volume.restrict U).restrict T
  have hemb : MeasurableEmbedding reflectVisit := R.measurableEmbedding
  rw [← hmap, hemb.lintegral_map]
  exact lintegral_congr (fun x => congrArg (ENNReal.ofReal ∘ m) (hinv x).symm)

private theorem fixed_truth_reflect_smooth {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) :
    MixedSmooth (reflectMixedDesign μ) (s₁ ∘ reflectVisit) (s₀ ∘ reflectVisit) (J ∘ reflectPair) := by
  letI := LEANFULLA.reflectedScheduleLaw_probability hμ.1
  have h := LEANFULLA.mixed_smooth_for_halving measurable_id
    (strictMono_id.strictMonoOn (Ioo (0 : ℝ) 1)) (fun _ hx => hx) (LEANFULLA.smoothMixedDesign_reflected hμ)
  rwa [LEANFULLA.transform_reflectedScheduleLaw] at h

private theorem fixed_truth_reflect_cell_legal {cell : Cell} (h : cell ∈ legalCells) :
    reflectCell cell ∈ legalCells := by
  rcases cell with t | ⟨t,u⟩ | u
  · change 0 < t ∧ t < 1 at h
    change 0 < 1-t ∧ 1-t < 1
    exact ⟨by linarith [h.2],by linarith [h.1]⟩
  · change (0 < t ∧ t < 1) ∧ (0 < u ∧ u < 1) ∧ t < u at h
    change (0 < 1-u ∧ 1-u < 1) ∧ (0 < 1-t ∧ 1-t < 1) ∧ 1-u < 1-t
    exact ⟨⟨by linarith [h.2.1.2],by linarith [h.2.1.1]⟩,
      ⟨by linarith [h.1.2],by linarith [h.1.1]⟩, by linarith [h.2.2]⟩
  · change 0 < u ∧ u < 1 at h
    change 0 < 1-u ∧ 1-u < 1
    exact ⟨by linarith [h.2],by linarith [h.1]⟩

private theorem fixed_truth_reflect_grid_mem {n : ℕ} {row : Rows Cell n}
    {x : ℝ} (hx : x ∈ fixedTruthGrid row) :
    reflectVisit x ∈ fixedTruthGrid (reflectCell ∘ row) := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
  apply fixed_truth_endpoints_subset_grid (reflectCell ∘ row) i
  change reflectVisit x ∈ cellEndpoints (reflectCell (row i))
  generalize row i = cell at hi ⊢
  rcases cell with t | ⟨t,u⟩ | u
  · simp only [cellEndpoints, Finset.mem_singleton] at hi
    simp [hi,reflectCell,reflectVisit,cellEndpoints]
  · simp only [cellEndpoints, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [reflectCell,reflectVisit,cellEndpoints]
  · simp only [cellEndpoints, Finset.mem_singleton] at hi
    simp [hi,reflectCell,reflectVisit,cellEndpoints]

private theorem fixed_truth_likelihood_reflect {n : ℕ} (row : Rows Cell n) (F : ℝ → ℝ) :
    reducedLikelihood (reflectCell ∘ row) (reflectFit F) = reducedLikelihood row F := by
  apply Finset.prod_congr rfl
  intro i _
  exact LEANFULLA.cellMass_reflectCell F (row i)

/-- Reflect the fitted values on the grid and extend them to a genuine
CDF for the reflected likelihood. This works for every maximizing CDF. -/
theorem fixed_truth_reflected_maximizer {n : ℕ} {row : Rows Cell n}
    (hrow : ∀ i, row i ∈ legalCells) {F : ℝ → ℝ} (hF : F ∈ maximizingCDFs row) :
    ∃ G ∈ maximizingCDFs (reflectCell ∘ row), ∀ x ∈ fixedTruthGrid row,
      G (reflectVisit x) = 1-F x := by
  have hvalid : LEANMIX.ValidCDF F := by
    obtain ⟨ν,_,rfl⟩ := hF.1
    exact ⟨monotone_cdf ν, fun x _ => ⟨cdf_nonneg ν x,cdf_le_one ν x⟩⟩
  have hreflect := valid_reflect hvalid
  have hgrid := fixed_truth_grid_subset_unit (fun i => fixed_truth_reflect_cell_legal (hrow i))
  obtain ⟨G,hG,hagree⟩ := exists_cdf_eqOn_finset zero_lt_one (fixedTruthGrid (reflectCell ∘ row))
    hgrid (hreflect.1.monotoneOn _) (fun x hx => hreflect.2 x (hgrid hx))
  have hprod : reducedLikelihood (reflectCell ∘ row) G = reducedLikelihood row F := by
    rw [← fixed_truth_likelihood_reflect row F]
    apply Finset.prod_congr rfl
    intro i _
    apply cellMass_eq_of_agree
    exact fun x hx => hagree (fixed_truth_endpoints_subset_grid (reflectCell ∘ row) i hx)
  refine ⟨G,⟨hG,?_⟩,?_⟩
  · intro H hH
    have hmax := (maximizingCDFs_iff_monotone_competitors row zero_lt_one (fun i =>
      (fixed_truth_endpoints_subset_grid row i).trans (fixed_truth_grid_subset_unit hrow)) hF.1).mp hF
    have hHvalid : LEANMIX.ValidCDF H := by
      obtain ⟨ν,_,rfl⟩ := hH
      exact ⟨monotone_cdf ν, fun x _ => ⟨cdf_nonneg ν x,cdf_le_one ν x⟩⟩
    have h := valid_reflect hHvalid
    calc
      reducedLikelihood (reflectCell ∘ row) H = reducedLikelihood row (reflectFit H) := by
        rw [← fixed_truth_likelihood_reflect row (reflectFit H), reflect_involutive]
      _ ≤ reducedLikelihood row F := hmax _ h.1 h.2
      _ = reducedLikelihood (reflectCell ∘ row) G := hprod.symm
  · intro x hx
    exact (hagree (fixed_truth_reflect_grid_mem hx)).trans (by simp [reflectFit,reflectVisit])

/-- The rate on the inner occupied grid is two-sided, with the same
exception for all maximizing CDFs. -/
theorem eventual_fixed_truth_grid_absolute_error {μ : Design}
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (hvisit : VisitsBoundedBelow (visitMeasure μ)) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (hzero : J (y,y) = 0) (htail : 0 < s₀ y+s₁ y) :
    ∃ B > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let ρ := (n : ℝ)^(-(1/5) : ℝ)
      LEANG3.Except (mixedSamples μ n) (ENNReal.ofReal ε) (fun row =>
        RectangleCounts μ row ∧
        ∀ F ∈ maximizingCDFs row, ∀ x ∈ fixedTruthGrid row, |x-y| ≤ ρ/2 →
          |F x-x| ≤ B*slowerRate n) := by
  obtain ⟨B,hB,hupper⟩ := eventual_fixed_truth_grid_positive_error hμ hvisit hy hzero htail
  have hy' : reflectVisit y ∈ Ioo 0 1 := ⟨by unfold reflectVisit; linarith [hy.2],
    by unfold reflectVisit; linarith [hy.1]⟩
  have htail' : 0 < (s₁ ∘ reflectVisit) (reflectVisit y)+(s₀ ∘ reflectVisit) (reflectVisit y) := by
    simpa [Function.comp_apply,reflectVisit, add_comm] using htail
  have hzero' : (J ∘ reflectPair) (reflectVisit y, reflectVisit y) = 0 := by
    simpa [Function.comp_apply,reflectPair,reflectVisit] using hzero
  obtain ⟨C,hC,hlower⟩ := eventual_fixed_truth_grid_positive_error (fixed_truth_reflect_smooth hμ)
    (fixed_truth_reflect_visit_lower hvisit) hy' hzero' htail'
  refine ⟨max B C,hB.trans_le (le_max_left _ _),?_⟩
  intro ε hε
  have hb : 0 < ε/2 := by positivity
  have hn₁ := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1
  filter_upwards [hupper (ε/2) hb,hlower (ε/2) hb,hn₁] with n hupper hlower hn
  change (1 : ℝ) < n at hn
  letI : IsProbabilityMeasure (cellLaw μ) := by
    constructor
    rw [cellLaw,LEANFULLA.withDensity_eq_occupied,LEANMIX.reduced_mass_univ μ LEANMIX.validCDF_id,hμ.1]
  let R : Rows Cell n → Rows Cell n := fun row => reflectCell ∘ row
  have hR : Measurable R :=
    measurable_pi_lambda _ (fun i => LEANFULLA.measurable_reflectCell.comp (measurable_pi_apply i))
  have hmap : (mixedSamples μ n).map R = mixedSamples (reflectMixedDesign μ) n := by
    simpa only [mixedSamples,LEANFULLA.cellSampleLaw,cellLaw,LEANFULLA.withDensity_eq_occupied,R]
      using LEANFULLA.cellSampleLaw_reflectMixedDesign μ n
  obtain ⟨bad,hbad,hgood,hbudget⟩ := hlower
  have hRbound : LEANG3.Except (mixedSamples μ n) (ENNReal.ofReal (ε/2)) (fun row =>
      ∀ G ∈ maximizingCDFs (R row), ∀ x ∈ fixedTruthGrid (R row),
        |x-reflectVisit y| ≤ (n : ℝ)^(-(1/5) : ℝ)/2 → G x-x ≤ C*slowerRate n) := by
    refine ⟨R ⁻¹' bad, hR hbad, fun row hr => (hgood (R row) hr).2, ?_⟩
    rwa [← Measure.map_apply hR hbad,hmap]
  have hlegal : ∀ᵐ row ∂mixedSamples μ n, ∀ i, row i ∈ legalCells := by
    filter_upwards [ae_mixed_valid μ n hμ.1] with row hrow
    intro i
    have hi := hrow i
    generalize row i = cell at hi ⊢
    rcases cell with t | p | u <;> exact hi
  have hae : LEANG3.Except (mixedSamples μ n) 0 (fun row => ∀ i, row i ∈ legalCells) :=
    LEANG3.Except.of_outer (ae_iff.mp hlegal).le
  have hbudget : ENNReal.ofReal (ε/2)+ENNReal.ofReal (ε/2)+0 ≤ ENNReal.ofReal ε := by
    rw [add_zero, ← ENNReal.ofReal_add hb.le hb.le]
    rw [show ε/2+ε/2 = ε by ring]
  refine ((hupper.union hRbound).union hae).mono hbudget ?_
  rintro row ⟨⟨⟨hrect,hup⟩,hlow⟩,hrow⟩
  refine ⟨hrect,?_⟩
  intro F hF x hx hxy
  have hrate : 0 ≤ slowerRate n := by
    dsimp only [slowerRate,cubeRate]
    positivity
  obtain ⟨G,hG,hagree⟩ := fixed_truth_reflected_maximizer hrow hF
  have hxy' : |reflectVisit x-reflectVisit y| ≤ (n : ℝ)^(-(1/5) : ℝ)/2 := by
    rw [show reflectVisit x-reflectVisit y = -(x-y) by simp only [reflectVisit]; ring,abs_neg]
    exact hxy
  have hGx := hlow G hG (reflectVisit x) (fixed_truth_reflect_grid_mem hx) hxy'
  rw [hagree x hx] at hGx
  refine abs_le.mpr ⟨?_,(hup F hF x hx hxy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrate)⟩
  have hneg := hGx.trans (mul_le_mul_of_nonneg_right (le_max_right B C) hrate)
  unfold reflectVisit at hneg
  linarith only [hneg]

#print axioms fixed_truth_reflect_visit_lower
#print axioms fixed_truth_reflected_maximizer
#print axioms eventual_fixed_truth_grid_absolute_error

end GW.LEANFULLB
