import GW.LEANFULLB.FixedTruthLogic

/-! Turn the shifted-data comparison in S15 into a small-window estimate. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

/-- A one-sided shift pushes every point in a closed window above its
upper endpoint except on the comparison failure event. -/
theorem window_mass_le_of_upward_coupling {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : Measurable X)
    {a b d : ℝ} (hd : 0 ≤ d) (habd : b < a + d) {δ : ℝ≥0∞}
    (htail : P {s | b < Y s} ≤ P {s | b < X s} + δ) :
    P {s | X s ∈ Icc a b} ≤ δ + P {s | Y s < X s + d} := by
  let A : Set Ω := {s | X s ∈ Icc a b}
  let D : Set Ω := {s | b < X s}
  let E : Set Ω := {s | Y s < X s + d}
  have hsub : A ∪ D ⊆ {s | b < Y s} ∪ E := by
    intro s hs
    by_cases h : s ∈ E
    · exact Or.inr h
    · have hYX : X s + d ≤ Y s := le_of_not_gt h
      apply Or.inl
      rcases hs with hs | hs
      · exact habd.trans_le ((add_le_add_right hs.1 d).trans hYX)
      · exact (show b < X s from hs).trans_le ((le_add_of_nonneg_right hd).trans hYX)
  have hD : MeasurableSet D := measurableSet_lt measurable_const hX
  have hdisj : Disjoint A D := Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  have hcover := (measure_mono hsub :
    P (A ∪ D) ≤ P ({s | b < Y s} ∪ E)).trans (measure_union_le _ _)
  rw [measure_union hdisj hD] at hcover
  apply ENNReal.le_of_add_le_add_right (measure_ne_top P D)
  calc
    P A + P D ≤ P {s | b < Y s} + P E := hcover
    _ ≤ (P D + δ) + P E := add_le_add_right htail _
    _ = (δ + P E) + P D := by ac_rfl

/-- Coupling yields escape for the whole fit fibre once all maximizing
interpolations share the selected value with high probability. -/
theorem all_fits_escape_of_upward_coupling {α : Type*} [MeasurableSpace α]
    (P : (n : ℕ) → ProbabilityMeasure (Rows α n))
    (fits : (n : ℕ) → Rows α n → Set (ℝ → ℝ)) (t p : ℝ)
    {X : (n : ℕ) → Rows α n → ℝ} (hX : ∀ n, Measurable (X n))
    (hag : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      (P n : Measure (Rows α n))
        {s | ¬ ∀ F ∈ fits n s, scaledAt n F t p = X n s} ≤ ENNReal.ofReal ε)
    (hcouple : ∀ (M : ℝ) (ε : ℝ), 0 < ε → ∃ d > max 0 (2 * M),
      ∃ Q : ℕ → ProbabilityMeasure (ℝ × ℝ),
        (∀ n, (Q n : Measure (ℝ × ℝ)).map Prod.fst =
          (P n : Measure (Rows α n)).map (X n)) ∧
        ∀ᶠ n in atTop,
          (Q n : Measure (ℝ × ℝ)) {s | M < s.2} ≤
            (Q n : Measure (ℝ × ℝ)) {s | M < s.1} + ENNReal.ofReal ε ∧
          (Q n : Measure (ℝ × ℝ)) {s | s.2 < s.1 + d} ≤ ENNReal.ofReal ε) :
    ∀ M : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      (P n : Measure (Rows α n)) {s | ∃ F ∈ fits n s, |scaledAt n F t p| ≤ M}
        ≤ ENNReal.ofReal ε := by
  intro M ε hε
  let η := ε / 3
  have hη : 0 < η := div_pos hε (by norm_num)
  obtain ⟨d, hd, Q, hlaw, hcompare⟩ := hcouple M η hη
  filter_upwards [hag η hη, hcompare] with n hn hcmp
  have hbound := window_mass_le_of_upward_coupling (Q n : Measure (ℝ × ℝ))
    (a := -M) measurable_fst (le_max_left _ _ |>.trans hd.le)
    (show M < -M + d by linarith [lt_of_le_of_lt (le_max_right 0 (2 * M)) hd]) hcmp.1
  have hmass := calc
    (P n : Measure (Rows α n)) {s | X n s ∈ Icc (-M) M}
        = ((P n : Measure (Rows α n)).map (X n)) (Icc (-M) M) :=
          (Measure.map_apply (hX n) measurableSet_Icc).symm
    _ = ((Q n : Measure (ℝ × ℝ)).map Prod.fst) (Icc (-M) M) := by rw [hlaw]
    _ = (Q n : Measure (ℝ × ℝ)) {s | s.1 ∈ Icc (-M) M} :=
          Measure.map_apply measurable_fst measurableSet_Icc
  rw [← hmass] at hbound
  have hsub : {s | ∃ F ∈ fits n s, |scaledAt n F t p| ≤ M} ⊆
      {s | X n s ∈ Icc (-M) M} ∪
        {s | ¬ ∀ F ∈ fits n s, scaledAt n F t p = X n s} := by
    rintro s ⟨F, hF, hsmall⟩
    by_cases h : ∀ G ∈ fits n s, scaledAt n G t p = X n s
    · exact Or.inl (abs_le.mp ((h F hF) ▸ hsmall))
    · exact Or.inr h
  calc
    _ ≤ _ := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ (ENNReal.ofReal η + ENNReal.ofReal η) + ENNReal.ofReal η :=
      add_le_add (hbound.trans (add_le_add_left hcmp.2 _)) hn
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add hη.le hη.le,
        ← ENNReal.ofReal_add (add_nonneg hη.le hη.le) hη.le]
      congr 1
      dsimp only [η]
      ring

#print axioms window_mass_le_of_upward_coupling
#print axioms all_fits_escape_of_upward_coupling

end GW.LEANFULLB
