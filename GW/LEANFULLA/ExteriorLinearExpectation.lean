import GW.LEANFULLA.SubrectangleExpectation
import GW.LEANP13.PrefixExterior
import GW.LEANANN.Localized

/-! Expected variation error for one deterministic partner cell. -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open private countingSample from GW.LEANANN.Localized

set_option maxHeartbeats 800000 in
/-- The fit and the prefix may vary after observing the row. The parent,
the partner interval and its mass are the inputs to the expected bound. -/
theorem mixed_linearized_cell_expectation (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    (n : ℕ) {P₀ : Set Cell} (hP₀ : MeasurableSet P₀)
    {X Y : Cell → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {a b y m d : ℝ} (hab : a ≤ b) (hm : 0 ≤ m) (hwidth : b-a ≤ m)
    (hd : 0 < d) (hgap : ∀ v ∈ Icc a b, d ≤ |v-y|) (hside : y ≤ a ∨ b ≤ y) :
    let Parent := P₀ ∩ Y ⁻¹' Icc a b
    ∃ V : CellSample n → ℝ, Measurable V ∧ Integrable V (cellSampleLaw μ n) ∧
      (∀ s (S : Set ℝ) (F : ℝ → ℝ), OrdConnected S → MonotoneOn F (Icc a b) →
        (∀ v ∈ Icc a b, |F v-v| ≤ m) →
        let R := Parent ∩ X ⁻¹' S
        let w := fun c => (F (Y c) - Y c) / |Y c - y| ^ 2
        |(∫ c in R, w c ∂countingSample s) - n * ∫ c in R, w c ∂cellLaw μ| ≤ V s) ∧
      (∫ s, V s ∂cellSampleLaw μ n) ≤
        (192*m/d^2) * Real.sqrt (n * (cellLaw μ).real Parent) := by
  intro Parent
  have hParent : MeasurableSet Parent := hP₀.inter (hY measurableSet_Icc)
  obtain ⟨U, hU, hUI, hDom, hBudget⟩ :=
    mixed_interval_rectangle_expectation μ n hParent hX hY
  let k := 6 * m / d^2
  refine ⟨fun s => k * U s, measurable_const.mul hU, hUI.const_mul k, ?_, ?_⟩
  · intro s S F hS hF hnear R w
    let x (c : Cell) := max a (min b (Y c))
    have hx : Measurable x := measurable_const.max (measurable_const.min hY)
    have hxR c : x c ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hR : MeasurableSet R := hParent.inter (hX hS.measurableSet)
    have hxEq (c : Cell) (hc : c ∈ R) : x c = Y c := by
      have h := hc.1.2
      simp only [x, min_eq_right h.2, max_eq_right h.1]
    let Q := cellLaw μ
    let A := (countingSample s).restrict R
    let B := (n : ℝ≥0∞) • Q.restrict R
    letI : IsFiniteMeasure A := by dsimp only [A]; infer_instance
    letI : IsFiniteMeasure B := (Q.restrict R).smul_finite (by simp)
    have hCounts (T : Set ℝ)
        (hT : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → u ∈ T → v ∈ T) :
        |A.real (x ⁻¹' T) - B.real (x ⁻¹' T)| ≤ U s := by
      have hTc : OrdConnected (T ∩ Icc a b) := by
        constructor
        intro v hv z hz u hu
        have huI : u ∈ Icc a b := ⟨hv.2.1.trans hu.1, hu.2.trans hz.2.2⟩
        exact ⟨hT v hv.2 u huI hu.1 hv.1, huI⟩
      have hTm : MeasurableSet (x ⁻¹' T) := by
        have he : x ⁻¹' T = x ⁻¹' (T ∩ Icc a b) := by
          ext c
          exact ⟨fun hc => ⟨hc, hxR c⟩, fun hc => hc.1⟩
        rw [he]
        exact hx hTc.measurableSet
      let Z := Parent ∩ (X ⁻¹' S ∩ Y ⁻¹' (T ∩ Icc a b))
      have ht : (x ⁻¹' T) ∩ R = Z := by
        ext c
        constructor
        · rintro ⟨hc, hr⟩
          exact ⟨hr.1, hr.2, (hxEq c hr) ▸ hc, hr.1.2⟩
        · rintro ⟨hc, hs, ht, _⟩
          refine ⟨?_, hc, hs⟩
          change x c ∈ T
          rwa [hxEq c ⟨hc,hs⟩]
      have hZ : MeasurableSet Z := hParent.inter ((hX hS.measurableSet).inter
        (hY hTc.measurableSet))
      have hh := hDom s S (T ∩ Icc a b) hS hTc
      change |(∑ j, Z.indicator (fun _ => (1 : ℝ)) (s j)) - n * Q.real Z| ≤ U s at hh
      change |((countingSample s).restrict R).real (x ⁻¹' T) -
        ((n : ℝ≥0∞) • Q.restrict R).real (x ⁻¹' T)| ≤ U s
      have hcount : (countingSample s).real Z =
          ∑ j, Z.indicator (fun _ => (1 : ℝ)) (s j) := by
        have hfinite : ∀ j ∈ (Finset.univ : Finset (Fin n)), Measure.dirac (s j) Z ≠ ⊤ :=
          fun _ _ => measure_ne_top _ _
        unfold countingSample
        rw [measureReal_def, Measure.finset_sum_apply, ENNReal.toReal_sum hfinite]
        apply Finset.sum_congr rfl
        intro j _
        rw [Measure.dirac_apply' _ hZ]
        by_cases hmem : s j ∈ Z <;> simp [Set.indicator_apply, hmem]
      rw [measureReal_restrict_apply hTm, ht, hcount]
      have hpop : ((n : ℝ≥0∞) • Q.restrict R).real (x ⁻¹' T) = n * Q.real Z := by
        rw [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_natCast, ← measureReal_def, measureReal_restrict_apply hTm, ht]
      rw [hpop]
      exact hh
    have h := LEANP13.reciprocal_cell_integral_discrepancy A B hab hx hxR hF hnear hwidth
      hm hd hgap hside hCounts
    have h₁ : (∫ c, (F (x c) - x c) / |x c - y|^2 ∂A) = ∫ c in R, w c ∂countingSample s := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := countingSample s) hR] with c hc
      simp [w, hxEq c hc]
    have h₂ : (∫ c, (F (x c) - x c) / |x c - y|^2 ∂B) = n * ∫ c in R, w c ∂Q := by
      have he : (∫ c in R, (F (x c) - x c) / |x c - y|^2 ∂Q) = ∫ c in R, w c ∂Q := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := Q) hR] with c hc
        simp [w, hxEq c hc]
      change (∫ c, (F (x c) - x c) / |x c - y|^2 ∂((n : ℝ≥0∞) • Q.restrict R)) = _
      rw [integral_smul_measure, he, smul_eq_mul, ENNReal.toReal_natCast]
    simpa only [h₁,h₂,k] using h
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hBudget (by positivity : 0 ≤ k)).trans_eq ?_
    dsimp only [k]
    ring

#print axioms mixed_linearized_cell_expectation

end GW.LEANFULLA
