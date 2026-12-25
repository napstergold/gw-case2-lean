import GW.LEANFULLA.Marginals

/-! Visit balance with the first and last visit intensities of the actual
schedule law. The weight of the fitting error counts both cell endpoints. -/

open Filter Function MeasureTheory Set
open scoped Classical Topology

noncomputable section

namespace GW.LEANFULLA

open LEANANC (upperMass lowerMass ae_mem_interval ae_off_diagonal continuousOn_row_integral)
open LEANG1 (originalDesign)
open LEANMIX (Design firstMeasure lastMeasure adjacentMeasure visitMeasure)
open LEANQR (symmetricRow)

open private isCompact_closedTriangle tailDensity_congr_unit from GW.LEANFULLA.Marginals
open private tailDensity_add from GW.LEANFULLA.Flow

private abbrev I := Icc (0 : ℝ) 1
private abbrev V := LEANANC.rowMeasure

private theorem orderedPair_mem {x v : ℝ} (hx : x ∈ I) (hv : v ∈ I) :
    (min x v, max x v) ∈ closedTriangle 0 1 :=
  ⟨⟨le_min hx.1 hv.1, (min_le_left _ _).trans hx.2⟩,
    ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hv.2⟩, (min_le_left _ _).trans (le_max_left _ _)⟩

private theorem symmetricRow_continuousOn {J : ℝ × ℝ → ℝ} (hJ : ContinuousOn J (closedTriangle 0 1))
    {v : ℝ} (hv : v ∈ I) : ContinuousOn (symmetricRow J v) I :=
  hJ.comp ((continuous_const.min continuous_id).prodMk
    (continuous_const.max continuous_id)).continuousOn (fun _ hx => orderedPair_mem hv hx)

private theorem halfRowMass_continuousOn {J : ℝ × ℝ → ℝ}
    (hJ : ContinuousOn J (closedTriangle 0 1)) {half : ℝ → Set ℝ}
    (hm : ∀ x, MeasurableSet (half x))
    (hlocal : ∀ (x v : ℝ), v ≠ x → ∀ᶠ y in 𝓝 x, (v ∈ half y ↔ v ∈ half x)) :
    ContinuousOn (fun x => ∫ v, (half x).indicator (symmetricRow J x) v ∂V) I := by
  obtain ⟨M, hM⟩ := isCompact_closedTriangle.exists_bound_of_continuousOn hJ
  apply continuousOn_row_integral (M := max M 0)
  · intro x hx
    exact ((symmetricRow_continuousOn hJ hx).aestronglyMeasurable measurableSet_Icc).indicator (hm x)
  · intro x hx
    filter_upwards [ae_mem_interval] with v hv
    by_cases h : v ∈ half x
    · simp only [indicator_of_mem h, symmetricRow]
      exact (hM _ (orderedPair_mem hx hv)).trans (le_max_left _ _)
    · simp [h]
  · intro x hx
    filter_upwards [ae_mem_interval, ae_off_diagonal x] with v hv hne
    have hc : ContinuousWithinAt (fun y => (half x).indicator (symmetricRow J y) v) I x := by
      by_cases h : v ∈ half x
      · simpa only [indicator_of_mem h, symmetricRow, min_comm _ v, max_comm _ v] using
          symmetricRow_continuousOn hJ hv x hx
      · simpa only [indicator_of_not_mem h] using
          (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ => (0 : ℝ)) I x)
    apply hc.congr_of_eventuallyEq_of_mem _ hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hlocal x v hne)] with y hy
    by_cases h : v ∈ half x
    · rw [indicator_of_mem h, indicator_of_mem (hy.mpr h)]
    · rw [indicator_of_not_mem h, indicator_of_not_mem (fun hv => h (hy.mp hv))]

/-- An endpoint may pass through the diagonal as the row moves. This affects
only a Lebesgue-null point in the continuity argument. -/
theorem adjacent_rowMass_continuousOn {J : ℝ × ℝ → ℝ} (hJ : ContinuousOn J (closedTriangle 0 1)) :
    ContinuousOn (upperMass (symmetricRow J)) I ∧ ContinuousOn (lowerMass (symmetricRow J)) I := by
  constructor
  · apply halfRowMass_continuousOn hJ (fun _ => measurableSet_Ioi)
    intro x v hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (show ∀ᶠ y in 𝓝 x, v < y from Ioi_mem_nhds h).mono fun _ hy => iff_of_false (not_lt_of_ge hy.le) (not_lt_of_ge h.le)
    · exact (show ∀ᶠ y in 𝓝 x, y < v from Iio_mem_nhds h).mono fun _ hy => iff_of_true hy h
  · apply halfRowMass_continuousOn hJ (fun _ => measurableSet_Iio)
    intro x v hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (show ∀ᶠ y in 𝓝 x, v < y from Ioi_mem_nhds h).mono fun _ hy => iff_of_true hy h
    · exact (show ∀ᶠ y in 𝓝 x, y < v from Iio_mem_nhds h).mono fun _ hy => iff_of_false (not_lt_of_ge hy.le) (not_lt_of_ge h.le)

private theorem halfRowMass_nonneg {J : ℝ × ℝ → ℝ} (hJ₀ : ∀ p ∈ closedTriangle 0 1, 0 ≤ J p)
    {x : ℝ} (hx : x ∈ I) (half : Set ℝ) : 0 ≤ ∫ v, half.indicator (symmetricRow J x) v ∂V := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_mem_interval] with v hv
  by_cases h : v ∈ half
  · simpa only [indicator_of_mem h, symmetricRow] using hJ₀ _ (orderedPair_mem hx hv)
  · simp [h]

/-- The endpoint weight `m` in the weak-score and inverse estimates. -/
def mixedVisitWeight (s₀ s₁ : ℝ → ℝ) (J : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  s₀ x + s₁ x + upperMass (symmetricRow J) x + lowerMass (symmetricRow J) x

/-- The two descriptions of each visit agree pointwise on the closed unit
interval. The endpoint measure has twice the single-visit density. -/
theorem mixed_visit_density (μ : Design) {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hfirst : firstMeasure μ = tailDensity s₀) (hlast : lastMeasure μ = tailDensity s₁)
    (hpair : adjacentMeasure μ = originalDesign 0 1 J)
    (hc₀ : ContinuousOn s₀ I) (hc₁ : ContinuousOn s₁ I) (hcJ : ContinuousOn J (closedTriangle 0 1))
    (h₀ : ∀ x ∈ I, 0 ≤ s₀ x) (h₁ : ∀ x ∈ I, 0 ≤ s₁ x)
    (hJ : ∀ p ∈ closedTriangle 0 1, 0 ≤ J p) :
    let S := symmetricRow J
    EqOn (fun x => s₀ x + lowerMass S x) (fun x => s₁ x + upperMass S x) I ∧
    visitMeasure μ = tailDensity (fun x => s₀ x + lowerMass S x) ∧
    LEANMIX.rowMeasure μ = tailDensity (mixedVisitWeight s₀ s₁ J) := by
  let S := symmetricRow J
  let lo := lowerMass S
  let up := upperMass S
  obtain ⟨hup, hlo⟩ := adjacent_marginals_of_continuous hcJ hJ
  obtain ⟨hcup, hclo⟩ := adjacent_rowMass_continuousOn hcJ
  have h₀lo (x : ℝ) (hx : x ∈ I) : 0 ≤ lo x := halfRowMass_nonneg hJ hx _
  have h₀up (x : ℝ) (hx : x ∈ I) : 0 ≤ up x := halfRowMass_nonneg hJ hx _
  have hcut (f : ℝ → ℝ) : EqOn (I.indicator f) f I := fun _ hx => indicator_of_mem hx _
  have hmeas {f : ℝ → ℝ} (hf : ContinuousOn f I) : Measurable (I.indicator f) := by
    rw [← piecewise_eq_indicator]
    exact hf.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) measurableSet_Icc
  have hcutMeasure (f : ℝ → ℝ) : tailDensity (I.indicator f) = tailDensity f :=
    tailDensity_congr_unit (fun x hx => hcut f (Ioo_subset_Icc_self hx))
  have hpos {f : ℝ → ℝ} (hf : ∀ x ∈ I, 0 ≤ f x) (x : ℝ) (hx : x ∈ Ioo 0 1) :
      0 ≤ I.indicator f x := by
    rw [hcut f (Ioo_subset_Icc_self hx)]
    exact hf x (Ioo_subset_Icc_self hx)
  have hleft : firstMeasure μ + (adjacentMeasure μ).map Prod.snd =
      tailDensity (fun x => I.indicator s₀ x + I.indicator lo x) := by
    rw [tailDensity_add (hmeas hclo) (hpos h₀) (hpos h₀lo), hcutMeasure, hcutMeasure, hfirst, hpair, hlo]
  have hright : lastMeasure μ + (adjacentMeasure μ).map Prod.fst =
      tailDensity (fun x => I.indicator s₁ x + I.indicator up x) := by
    rw [tailDensity_add (hmeas hcup) (hpos h₁) (hpos h₀up), hcutMeasure, hcutMeasure, hlast, hpair, hup]
  have hflow := mixed_flow_of_density_marginals μ
    (by rw [hcutMeasure, hfirst]) (by rw [hcutMeasure, hlast])
    (by rw [hcutMeasure, hpair, hlo]) (by rw [hcutMeasure, hpair, hup])
    (hmeas hc₀) (hmeas hc₁) (hmeas hclo) (hmeas hcup) (hpos h₀) (hpos h₁) (hpos h₀lo) (hpos h₀up)
    ((hc₀.congr (hcut s₀)).add (hclo.congr (hcut lo))) ((hc₁.congr (hcut s₁)).add (hcup.congr (hcut up)))
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simpa only [indicator_of_mem hx] using hflow hx
  · rw [← (LEANMIX.visit_balance μ).1, hleft]
    apply tailDensity_congr_unit
    intro x hx
    simp only [indicator_of_mem (Ioo_subset_Icc_self hx : x ∈ I), lo, S]
  · rw [LEANMIX.rowMeasure, hleft, hright, ← tailDensity_add ((hmeas hc₁).add (hmeas hcup))
      (fun x hx => add_nonneg (hpos h₀ x hx) (hpos h₀lo x hx))
      (fun x hx => add_nonneg (hpos h₁ x hx) (hpos h₀up x hx))]
    apply tailDensity_congr_unit
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    simp only [indicator_of_mem hx', mixedVisitWeight, lo, up, S]
    ring

#print axioms adjacent_rowMass_continuousOn
#print axioms mixed_visit_density

end GW.LEANFULLA
