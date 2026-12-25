import GW.LEANFULLB.FixedTruthEscape
import GW.LEANFULLB.FixedTruthPointRate

/-! Transfer bounded-interval escape to all interpolations and to time units. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX (Cell Design reducedLikelihood visitMeasure)
open LEANFULLA (cellLaw legalCells reflectCell reflectMixedDesign reflectPair reflectVisit)
open LEANH4 (reflectFit)
open LEANG3 (Except)
open private valid_reflect from GW.LEANH4.Reflection
open private cellMass_eq_of_agree from GW.LEANFULLB.Interpolation
open private fixed_truth_reflect_cell_legal fixed_truth_reflect_smooth
  fixed_truth_reflect_grid_mem from GW.LEANFULLB.FixedTruthReflection
open private fixed_truth_legal_except shift_pullback from GW.LEANFULLB.FixedTruthShiftEvent

/-- Include the target when extending the reflected grid values, so the
new maximizing CDF also reflects the chosen interpolation at the target. -/
theorem fixed_truth_reflected_target_maximizer {n : ℕ} {row : Rows Cell n}
    (hrow : ∀ i, row i ∈ legalCells) {F : ℝ → ℝ} (hF : F ∈ maximizingCDFs row)
    {y : ℝ} (hy : y ∈ Ioo 0 1) :
    ∃ G ∈ maximizingCDFs (reflectCell ∘ row), G (reflectVisit y) = 1-F y := by
  classical
  let R := reflectCell ∘ row
  let S := insert (reflectVisit y) (fixedTruthGrid R)
  have hy' : reflectVisit y ∈ Ioo 0 1 := by
    unfold reflectVisit
    exact ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
  have hvalid : LEANMIX.ValidCDF F := by
    obtain ⟨ν, _, rfl⟩ := hF.1
    exact ⟨monotone_cdf ν, fun x _ => ⟨cdf_nonneg ν x, cdf_le_one ν x⟩⟩
  have hsub : (S : Set ℝ) ⊆ Ioo 0 1 := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hy'
    · exact fixed_truth_grid_subset_unit (fun i => fixed_truth_reflect_cell_legal (hrow i)) ht
  have hV := valid_reflect hvalid
  obtain ⟨G,hG,hagree⟩ := exists_cdf_eqOn_finset zero_lt_one S hsub
    (hV.1.monotoneOn _) (fun x hx => hV.2 x (hsub hx))
  obtain ⟨H,hH,hHagree⟩ := fixed_truth_reflected_maximizer hrow hF
  have hgrid (x : ℝ) (hx : x ∈ fixedTruthGrid R) : H x = reflectFit F x := by
    have hback : reflectVisit x ∈ fixedTruthGrid row := by
      have h := fixed_truth_reflect_grid_mem hx
      have hR : reflectCell ∘ R = row := by
        funext i
        change reflectCell (reflectCell (row i)) = row i
        rcases row i with u | ⟨u,v⟩ | v <;> simp [reflectCell, reflectVisit]
      rwa [hR] at h
    simpa only [reflectVisit, sub_sub_cancel, reflectFit] using hHagree (reflectVisit x) hback
  have hl : reducedLikelihood R H = reducedLikelihood R G := by
    apply Finset.prod_congr rfl
    intro i _
    apply cellMass_eq_of_agree
    intro x hx
    have hx' := fixed_truth_endpoints_subset_grid R i hx
    exact (hgrid x hx').trans (hagree (Finset.mem_insert_of_mem hx')).symm
  refine ⟨G, ⟨hG, fun K hK => (hH.2 K hK).trans_eq hl⟩, ?_⟩
  simpa only [reflectFit, reflectVisit, sub_sub_cancel] using
    hagree (Finset.mem_insert_self (reflectVisit y) (fixedTruthGrid R))

private theorem eventual_fixed_truth_left_all_escape {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (hvisit : VisitsBoundedBelow (visitMeasure μ)) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (hzero : J (y,y) = 0) (hleft : 0 < s₀ y)
    (h₀ : ContDiffAt ℝ 2 s₀ y) (h₁ : ContDiffAt ℝ 2 s₁ y) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Except (mixedSamples μ n) (ENNReal.ofReal ε)
      (fun row => ∀ F ∈ maximizingCDFs row, M < |scaledAt n F y y|) := by
  have htail := add_pos_of_pos_of_nonneg hleft (hμ.2.2.2.2.1 y (Ioo_subset_Icc_self hy))
  have hhalf : 0 < ε/2 := by positivity
  filter_upwards [eventual_fixed_truth_left_escape hμ hvisit hy hzero hleft h₀ h₁ M hhalf,
    eventual_fixed_truth_zero_diagonal_agreement hμ hvisit hy hzero htail h₀ h₁ (ε/2) hhalf]
    with n hescape hagree
  have h : Except (mixedSamples μ n) (ENNReal.ofReal (ε/2))
      (fun row => M < |scaledAt n (leastOccupiedValue row) y y|) :=
    Except.of_outer (by simpa only [not_lt] using hescape)
  refine (h.union hagree).mono ?_ ?_
  · rw [← ENNReal.ofReal_add hhalf.le hhalf.le, add_halves]
  · rintro row ⟨hrow, hsame⟩ F hF
    simpa only [scaledAt, hsame F hF] using hrow

/-- Zero-diagonal escape in either orientation, for every maximizing
interpolation on a common measurable event. -/
theorem eventual_fixed_truth_quantile_escape {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (hvisit : VisitsBoundedBelow (visitMeasure μ)) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (hzero : J (y,y) = 0) (htail : 0 < s₀ y+s₁ y)
    (h₀ : ContDiffAt ℝ 2 s₀ y) (h₁ : ContDiffAt ℝ 2 s₁ y) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Except (mixedSamples μ n) (ENNReal.ofReal ε)
      (fun row => ∀ F ∈ maximizingCDFs row, M < |scaledAt n F y y|) := by
  by_cases hleft : 0 < s₀ y
  · exact eventual_fixed_truth_left_all_escape hμ hvisit hy hzero hleft h₀ h₁ M hε
  have hy' : reflectVisit y ∈ Ioo 0 1 := by
    unfold reflectVisit
    exact ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
  have hzero' : (J ∘ reflectPair) (reflectVisit y, reflectVisit y) = 0 := by
    simpa only [Function.comp_apply, reflectPair, reflectVisit, sub_sub_cancel] using hzero
  have hleft' : 0 < (s₁ ∘ reflectVisit) (reflectVisit y) := by
    simp only [Function.comp_apply, reflectVisit, sub_sub_cancel]
    linarith only [htail, le_of_not_gt hleft]
  have hd : ContDiff ℝ 2 reflectVisit := contDiff_const.sub contDiff_id
  have h₀' : ContDiffAt ℝ 2 (s₁ ∘ reflectVisit) (reflectVisit y) :=
    ContDiffAt.comp _ (by simpa only [reflectVisit, sub_sub_cancel] using h₁) hd.contDiffAt
  have h₁' : ContDiffAt ℝ 2 (s₀ ∘ reflectVisit) (reflectVisit y) :=
    ContDiffAt.comp _ (by simpa only [reflectVisit, sub_sub_cancel] using h₀) hd.contDiffAt
  filter_upwards [eventual_fixed_truth_left_all_escape (fixed_truth_reflect_smooth hμ)
    (fixed_truth_reflect_visit_lower hvisit) hy' hzero' hleft' h₀' h₁' M hε] with n h
  let R : Rows Cell n → Rows Cell n := fun row => reflectCell ∘ row
  have hR : Measurable R :=
    measurable_pi_lambda _ fun i =>
      LEANFULLA.measurable_reflectCell.comp (measurable_pi_apply i)
  letI : IsProbabilityMeasure (cellLaw μ) := by
    constructor
    rw [cellLaw, LEANFULLA.withDensity_eq_occupied, LEANMIX.reduced_mass_univ μ LEANMIX.validCDF_id, hμ.1]
  have hmap : (mixedSamples μ n).map R = mixedSamples (reflectMixedDesign μ) n := by
    simpa only [mixedSamples, LEANFULLA.cellSampleLaw, cellLaw, LEANFULLA.withDensity_eq_occupied, R]
      using LEANFULLA.cellSampleLaw_reflectMixedDesign μ n
  refine ((shift_pullback hR h hmap).union (fixed_truth_legal_except hμ n)).mono (by rw [add_zero]) ?_
  rintro row ⟨hreflected, hrow⟩ F hF
  obtain ⟨G, hG, heq⟩ := fixed_truth_reflected_target_maximizer hrow hF hy
  have hr := hreflected G hG
  rw [show scaledAt n G (reflectVisit y) (reflectVisit y) = -(scaledAt n F y y) by
    rw [scaledAt, scaledAt, heq, reflectVisit]; ring, abs_neg] at hr
  exact hr

/-- The zero-diagonal conclusion of Theorem 3 in the paper's original
time coordinate, for every maximizing interpolation. -/
theorem fixed_truth_mixed_zero_diagonal {a b t : ℝ} (ν : ProbabilityMeasure ℝ)
    {f : ℝ → ℝ} (hf : EventDensity a b ν f) (ht : t ∈ Ioo a b)
    {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (hvisit : VisitsBoundedBelow (visitMeasure μ)) :
    let y := cdf (ν : Measure ℝ) t
    J (y,y) = 0 → 0 < s₀ y+s₁ y → ContDiffAt ℝ 2 s₀ y → ContDiffAt ℝ 2 s₁ y →
    (∀ M : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      mixedSamples μ n {row | ∃ F ∈ mixedOriginalMaximizers a b ν row, |scaledAt n F t y| ≤ M} ≤
        ENNReal.ofReal ε) ∧
    ∃ C > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      mixedSamples μ n {row | ¬ ((∀ F ∈ mixedOriginalMaximizers a b ν row,
          ∀ G ∈ mixedOriginalMaximizers a b ν row, F t = G t) ∧
        ∀ F ∈ mixedOriginalMaximizers a b ν row, |F t-y| ≤ C*slowerRate n)} ≤ ENNReal.ofReal ε := by
  intro y hzero htail h₀ h₁
  obtain ⟨e,he,ha,hb⟩ := eventDensity_orderIso (ht.1.trans ht.2) ν hf
  have ht' : e t = y := he (Ioo_subset_Icc_self ht)
  have hy : y ∈ Ioo 0 1 := by
    rw [← ht']
    exact ⟨ha ▸ e.strictMono ht.1, hb ▸ e.strictMono ht.2⟩
  constructor
  · intro M ε hε
    filter_upwards [eventual_fixed_truth_quantile_escape hμ hvisit hy hzero htail h₀ h₁ M hε]
      with n hevent
    have hfibre := mixed_ae_maximizers_transport ν e he ha hb μ n hμ.1
    have hae := Except.of_outer (ae_iff.mp hfibre).le
    obtain ⟨S, _, hgood, hS⟩ := hevent.union (hae : Except _ 0 _)
    rw [add_zero] at hS
    refine (measure_mono (fun row hr => ?_)).trans hS
    by_contra hrow
    obtain ⟨F, hF, hbound⟩ := hr
    obtain ⟨hescape, hfib⟩ := hgood row hrow
    have h := hescape (F ∘ e.symm) ((hfib F).mp hF)
    rw [scaledAt, ← ht', Function.comp_apply, e.symm_apply_apply, ht', ← scaledAt] at h
    exact (not_lt_of_ge hbound) h
  · obtain ⟨C, hC, hrate⟩ := eventual_fixed_truth_original_point_rate ν hf ht hμ hvisit hzero htail
    refine ⟨C, hC, fun ε hε => ?_⟩
    have hhalf : 0 < ε/2 := by positivity
    filter_upwards [eventual_fixed_truth_original_agreement ν hf ht hμ hvisit hzero htail h₀ h₁
      (ε/2) hhalf, hrate (ε/2) hhalf] with n hsame hrate
    obtain ⟨S, _, hgood, hS⟩ := hsame.union hrate
    rw [← ENNReal.ofReal_add hhalf.le hhalf.le, add_halves] at hS
    exact (measure_mono (fun row hbad => by
      by_contra hrow
      obtain ⟨heq, hrate⟩ := hgood row hrow
      exact hbad ⟨fun F hF G hG => (heq F hF).trans (heq G hG).symm, hrate⟩)).trans hS

/-- The escape statement excludes tightness even for one measurable
choice of a maximizing interpolation. -/
theorem fixed_truth_mixed_not_tight {a b t : ℝ} (ν : ProbabilityMeasure ℝ)
    {f : ℝ → ℝ} (hf : EventDensity a b ν f) (ht : t ∈ Ioo a b)
    {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (hvisit : VisitsBoundedBelow (visitMeasure μ)) :
    let y := cdf (ν : Measure ℝ) t
    J (y,y) = 0 → 0 < s₀ y+s₁ y → ContDiffAt ℝ 2 s₀ y → ContDiffAt ℝ 2 s₁ y →
    ¬ ∃ choose, IsSelection (mixedSamples μ) (fun _ => mixedOriginalMaximizers a b ν) choose t ∧
      ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
        mixedSamples μ n {row | C < |scaledAt n (choose n row) t y|} ≤ ENNReal.ofReal ε := by
  intro y hzero htail h₀ h₁
  letI : Fact ((∑' j, μ j univ) = 1) := ⟨hμ.1⟩
  exact no_tight_selection_of_escape
    (fun n => ⟨mixedSamples μ n, inferInstance⟩) (fun _ => mixedOriginalMaximizers a b ν)
    t y (fixed_truth_mixed_zero_diagonal ν hf ht hμ hvisit hzero htail h₀ h₁).1

end GW.LEANFULLB
