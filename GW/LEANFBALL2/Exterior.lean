import GW.LEANFBALL2.Margin
import GW.FG_GWC4.Rows

/-! The fitted preliminary prefix uses the same signed cell statistic as peeling. -/

open MeasureTheory Set
open scoped BigOperators

namespace GW.LEANFBALL2

open LEANG1 LEANMIX LEANJ4C LEANFBALL LEANSW FG_GWC4 LEANBRK

noncomputable section

/-- On the occupied middle mark exactly one oriented cell can contribute.
For tail marks the fitted and oracle scores coincide. -/
theorem fittedExterior_eq_cells {n : ℕ} (row : Sample n) (F : ℝ → ℝ)
    {y Δ b c : ℝ} (hΔ : 0 < Δ) (hb : 10 * Δ ≤ b) :
    fittedExterior row F y Δ b c =
      ∑ i, (cellScore false (preliminaryPrefix y Δ c) (Ici (y+b)) F
        (comparisonLevel y Δ) (row i) +
      cellScore true (preliminaryPrefix y Δ c) (Iic (y-b)) F
        (comparisonLevel y Δ) (row i)) := by
  classical
  have hsub {t : ℝ} (ht : t ∈ comparisonWindow y Δ) : t ∈ comparisonBand y b :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  unfold fittedExterior retainedPrefixScore
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨v,j⟩ := row i
  let a := v.val 0
  let d := v.val 1
  have had : a < d := v.property.1 (by decide : (0 : Fin 2) < 1)
  have hcut (t : ℝ) : t ∈ preliminaryPrefix y Δ c ↔
      t ∈ comparisonWindow y Δ ∧ t ≤ c := Iff.rfl
  have h₁ : (a ∈ comparisonWindow y Δ ∧ d ∉ comparisonBand y b) ↔
      (a ∈ comparisonWindow y Δ ∧ y+b ≤ d) := by
    constructor
    · rintro ⟨ha,hd⟩
      exact ⟨ha,le_of_not_gt fun h => hd ⟨(hsub ha).1.trans had,h⟩⟩
    · rintro ⟨ha,hd⟩
      exact ⟨ha,fun h => (not_lt_of_ge hd) h.2⟩
  have h₂ : (d ∈ comparisonWindow y Δ ∧ a ∉ comparisonBand y b) ↔
      (d ∈ comparisonWindow y Δ ∧ a ≤ y-b) := by
    constructor
    · rintro ⟨hd,ha⟩
      exact ⟨hd,le_of_not_gt fun h => ha ⟨h,had.trans (hsub hd).2⟩⟩
    · rintro ⟨hd,ha⟩
      exact ⟨hd,fun h => (not_lt_of_ge ha) h.1⟩
  have helig (j : Fin 3) (up : Bool) (V : Set ℝ) :
      (v,j) ∈ eligible up (preliminaryPrefix y Δ c) V ↔ j = 1 ∧
        (visits up (v,j)).1 ∈ preliminaryPrefix y Δ c ∧ (visits up (v,j)).2 ∈ V := Iff.rfl
  change ((boundaryMark F _ _ (occupied v j)).map _).getD 0 -
      ((boundaryMark id _ _ (occupied v j)).map _).getD 0 =
    cellScore false _ _ F _ (v,j) + cellScore true _ _ F _ (v,j)
  have hsign (s t : ℝ) : -(1 / (s-t)) = (t-s)⁻¹ := by
    rw [one_div, ← inv_neg, neg_sub]
  fin_cases j
  · change ((boundaryMark F _ _ (occupied v (0 : Fin 3))).map _).getD 0 -
      ((boundaryMark id _ _ (occupied v (0 : Fin 3))).map _).getD 0 = _
    rw [occupied_zero]
    by_cases ha : a ∈ comparisonWindow y Δ <;>
      simp [boundaryMark, cellScore, indicator_apply, helig, ha, a]
  · change ((boundaryMark F _ _ (occupied v (1 : Fin 3))).map _).getD 0 -
      ((boundaryMark id _ _ (occupied v (1 : Fin 3))).map _).getD 0 =
      cellScore false _ _ F _ (v,(1 : Fin 3)) + cellScore true _ _ F _ (v,(1 : Fin 3))
    rw [show occupied v (1 : Fin 3) = .inr (.inl (a,d)) from occupied_middle v 0]
    have hvf : visits false (v,(1 : Fin 3)) = (a,d) := visits_false _
    have hvt : visits true (v,(1 : Fin 3)) = (d,a) := visits_true _
    by_cases ha : a ∈ comparisonWindow y Δ ∧ d ∉ comparisonBand y b
    · have hd : d ∉ comparisonWindow y Δ := fun h => ha.2 (hsub h)
      have hb' := (h₁.mp ha).2
      by_cases ha' : a ≤ c <;>
        simp [boundaryMark, cellScore, indicator_apply, helig, hvf, hvt, hcut, ha,
          ha.1, ha', hd, hb', Mark.score, Mark.gap, Mark.sign, neg_div]
      rw [← hsign (F d), ← hsign d]
      ring
    · have hna : ¬ ((a ∈ comparisonWindow y Δ ∧ a ≤ c) ∧ y+b ≤ d) :=
        fun h => ha (h₁.mpr ⟨h.1.1,h.2⟩)
      by_cases hd : d ∈ comparisonWindow y Δ ∧ a ∉ comparisonBand y b
      · have hb' := (h₂.mp hd).2
        by_cases hd' : d ≤ c <;>
          simp [boundaryMark, cellScore, indicator_apply, helig, hvf, hvt, hcut,
            ha, hna, hd, hd.1, hd', hb', Mark.score, Mark.gap, Mark.sign, one_div]
      · have hnd : ¬ ((d ∈ comparisonWindow y Δ ∧ d ≤ c) ∧ a ≤ y-b) :=
          fun h => hd (h₂.mpr ⟨h.1.1,h.2⟩)
        simp [boundaryMark, cellScore, indicator_apply, helig, hvf, hvt, hcut,
          ha, hd, hna, hnd]
  · change ((boundaryMark F _ _ (occupied v (2 : Fin 3))).map _).getD 0 -
      ((boundaryMark id _ _ (occupied v (2 : Fin 3))).map _).getD 0 = _
    rw [show occupied v (2 : Fin 3) = .inr (.inr d) from occupied_last v]
    by_cases hd : d ∈ comparisonWindow y Δ <;>
      simp [boundaryMark, cellScore, indicator_apply, helig, hd, d]

/-- Preserve the sign of the combined population correction. Only centered
deviations from the two cell families are paid separately. -/
theorem fittedExterior_lower_of_centered {n : ℕ} {row : Sample n} {F : ℝ → ℝ}
    {y Δ b c C₁ C₂ T : ℝ} (hΔ : 0 < Δ) (hb : 10*Δ ≤ b)
    (P : Measure LEANG1.Observation)
    (h₁ : |LEANEMP.centeredCount P row (cellScore false (preliminaryPrefix y Δ c)
      (Ici (y+b)) F (comparisonLevel y Δ))| ≤ C₁)
    (h₂ : |LEANEMP.centeredCount P row (cellScore true (preliminaryPrefix y Δ c)
      (Iic (y-b)) F (comparisonLevel y Δ))| ≤ C₂)
    (hP : -T ≤ n * (∫ o, cellScore false (preliminaryPrefix y Δ c) (Ici (y+b)) F
      (comparisonLevel y Δ) o ∂P) + n * (∫ o, cellScore true (preliminaryPrefix y Δ c)
      (Iic (y-b)) F (comparisonLevel y Δ) o ∂P)) :
    -(C₁+C₂+T) ≤ fittedExterior row F y Δ b c := by
  have hl₁ := (abs_le.mp h₁).1
  have hl₂ := (abs_le.mp h₂).1
  unfold LEANEMP.centeredCount at hl₁ hl₂
  rw [fittedExterior_eq_cells row F hΔ hb, Finset.sum_add_distrib]
  linarith only [hl₁,hl₂,hP]

/-- The reduction's discarded lower middle mark is a single marked rectangle. -/
theorem shortCount_eq_rectangle {n : ℕ} (row : Sample n) (y Δ b : ℝ) :
    shortCount row y Δ b =
      ∑ i, (eligible false (comparisonWindow y Δ) (comparisonBand y b)).indicator
        (fun _ => (1 : ℝ)) (row i) := by
  classical
  unfold shortCount
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨v,j⟩ := row i
  let a := v.val 0
  let d := v.val 1
  change ((boundaryShort _ _ (occupied v j)).map _).getD 0 =
    (eligible false _ _).indicator _ (v,j)
  have hv (j : Fin 3) : visits false (v,j) = (a,d) := visits_false _
  fin_cases j
  · change ((boundaryShort _ _ (occupied v (0 : Fin 3))).map _).getD 0 =
      (eligible false _ _).indicator _ (v,(0 : Fin 3))
    simp [boundaryShort, eligible, indicator_apply]
  · change ((boundaryShort _ _ (occupied v (1 : Fin 3))).map _).getD 0 =
      (eligible false _ _).indicator _ (v,(1 : Fin 3))
    rw [show occupied v (1 : Fin 3) = .inr (.inl (a,d)) from occupied_middle v 0]
    by_cases h : a ∈ comparisonWindow y Δ ∧ d ∈ comparisonBand y b <;>
      simp [boundaryShort, eligible, indicator_apply, hv, h]
  · change ((boundaryShort _ _ (occupied v (2 : Fin 3))).map _).getD 0 =
      (eligible false _ _).indicator _ (v,(2 : Fin 3))
    rw [show occupied v (2 : Fin 3) = .inr (.inr d) from occupied_last v]
    simp [boundaryShort, eligible, indicator_apply]

/-- The same rectangle event used for the signed exterior controls the
discarded count at every centre, scale and cut. -/
theorem shortCount_le_on_rectangles (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} {row : Sample n} {U y Δ b : ℝ} (hU : 0 ≤ U)
    (hrect : EligibleCounts (observationLaw μ id) row U)
    (hΔ : 0 < Δ) (hb : 10*Δ ≤ b) :
    shortCount row y Δ b ≤ 13*n*M*Δ*b^2 +
      2*Real.sqrt (13*n*M*Δ*b^2*U) + 5*U := by
  let W := comparisonWindow y Δ
  let V := comparisonBand y b
  let p := (observationLaw μ id).real (eligible false W V)
  have hb₀ : 0 ≤ b := by linarith
  have hmass := eligible_mass_le μ hJ hμ hM₀ hM false (S := W) (V := V)
    (s₀ := y-Δ/8) (s₁ := y+3*Δ) (v₀ := y-b) (v₁ := y+b) (D := 2*b)
    (by linarith) (by linarith) (by positivity)
    (fun _ h => ⟨h.1,h.2.le⟩) (fun _ h => ⟨h.1.le,h.2.le⟩)
    (fun t ht v hv => abs_le.mpr ⟨by linarith [ht.2,hv.1],by linarith [ht.1,hv.2]⟩)
  have hmass' : p ≤ 13*M*Δ*b^2 := by
    refine hmass.trans ?_
    have h : 0 ≤ M*Δ*b^2 := by positivity
    linarith only [h, show M*(2*b)*(((y+3*Δ)-(y-Δ/8))*((y+b)-(y-b))) =
      (25/2)*(M*Δ*b^2) by ring]
  have hn := mul_le_mul_of_nonneg_left hmass' ((show (0 : ℝ) ≤ n from Nat.cast_nonneg n))
  have hroot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hn hU)
  have hcount := (abs_le.mp (hrect false W V ordConnected_Ico ordConnected_Ioo)).2
  rw [shortCount_eq_rectangle]
  have hrew : (n:ℝ)*(13*M*Δ*b^2) = 13*n*M*Δ*b^2 := by ring
  rw [hrew] at hn hroot
  linarith only [hn,hroot,hcount]

#print axioms fittedExterior_eq_cells
#print axioms fittedExterior_lower_of_centered
#print axioms shortCount_eq_rectangle
#print axioms shortCount_le_on_rectangles

end
end GW.LEANFBALL2
