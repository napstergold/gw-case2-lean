import GW.LEANFBALL2.Rounding
import GW.LEANTERM.Counts

/-! Count all visits in the short strip used to round a preliminary cut. -/

open MeasureTheory Set
open scoped BigOperators

namespace GW.LEANHALV2

open LEANG1 LEANMIX LEANJ4A LEANH1 LEANBRK LEANTERM LEANFBALL2 FG_GWC4

noncomputable section

private theorem marked_strip_count (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M a c U : ℝ} (hM : 0 ≤ M) (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (hac : a ≤ c) (hU : 0 ≤ U) {n : ℕ} {row : Sample n}
    (hrect : RectangleCounts (observationLaw μ id) row U) (j : Fin 3) (second : Bool) :
    (∑ i, if (row i).2 = j ∧ (if second then (visitPair (row i).1).2
        else (visitPair (row i).1).1) ∈ Ioc a c then (1 : ℝ) else 0) ≤
      2*n*M*(c-a) + 6*U := by
  classical
  let P := observationLaw μ id
  let V := Icc (0 : ℝ) 1
  let I := Ioc a c ∩ V
  let X := if second then V else I
  let Y := if second then I else V
  have hI : I.OrdConnected := ordConnected_Ioc.inter ordConnected_Icc
  have hX : X.OrdConnected ∧ X ⊆ V := by
    cases second <;> first | exact ⟨hI, inter_subset_right⟩ | exact ⟨ordConnected_Icc, Subset.rfl⟩
  have hY : Y.OrdConnected ∧ Y ⊆ V := by
    cases second <;> first | exact ⟨hI, inter_subset_right⟩ | exact ⟨ordConnected_Icc, Subset.rfl⟩
  obtain ⟨R,hR⟩ := exists_taggedRectangle hX.1 hY.1 hX.2 hY.2 j
  let E := marked j (X ×ˢ Y)
  have hpre : tagged ⁻¹' R.event = E := by
    ext o
    rw [mem_preimage, hR]
    rfl
  have htag : Measurable tagged :=
    measurable_snd.prodMk (visitPair_embedding.measurable.comp measurable_fst)
  have hRm : MeasurableSet R.event := (measurableSet_singleton _).prod R.measurable_region
  have hreal : (P.map tagged).real R.event = P.real E := by
    rw [map_measureReal_apply htag hRm, hpre]
  letI := observationLaw_probability μ validCDF_id
  have hmass : P.real E ≤ M*(c-a) := by
    have hs := compact_marked_strip μ hJ hμ hM hJM j hac
    cases second
    · refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)).trans hs.1
      intro o ho
      exact ⟨ho.1, Ioc_subset_Icc_self ho.2.1.1, mem_univ _⟩
    · refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)).trans hs.2
      intro o ho
      exact ⟨ho.1, mem_univ _, Ioc_subset_Icc_self ho.2.2.1⟩
  have hrow := hrect R
  change |(∑ i, R.event.indicator (fun _ => (1 : ℝ)) (tagged (row i))) -
    n*(P.map tagged).real R.event| ≤ _ at hrow
  rw [hreal] at hrow
  have hsum : (∑ i, R.event.indicator (fun _ => (1 : ℝ)) (tagged (row i))) =
      ∑ i, if (row i).2 = j ∧ (if second then (visitPair (row i).1).2
        else (visitPair (row i).1).1) ∈ Ioc a c then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    have hmem : tagged (row i) ∈ R.event ↔ (row i).2 = j ∧
        (if second then (visitPair (row i).1).2 else (visitPair (row i).1).1) ∈ Ioc a c := by
      change row i ∈ tagged ⁻¹' R.event ↔ _
      rw [hpre]
      have ho := visitPair_mem_unit (row i).1
      cases second <;> simp [E, marked, X, Y, I, V, ho.1.1, ho.1.2, ho.2.1, ho.2.2, and_assoc, and_comm, and_left_comm]
    simp only [indicator, hmem]
  rw [hsum] at hrow
  have hm₀ : 0 ≤ (n:ℝ)*P.real E := by unfold Measure.real; positivity
  have hs' : 2*Real.sqrt ((n:ℝ)*P.real E*U) ≤ (n:ℝ)*P.real E+U := by
    simpa only [mul_comm U, one_mul, div_one, add_comm U] using
      FG_GWC4.two_sqrt_le hU hm₀ (show (0:ℝ) < 1 by norm_num)
  have hp := mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg (α := ℝ) n)
  linarith only [(abs_le.mp hrow).2, hs', hp]

/-- The same marked rectangle event bounds the total visit count, including
both visits of a middle mark if both happen to lie in the strip. -/
theorem visit_strip_count (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M a c U : ℝ} (hM : 0 ≤ M) (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (hac : a ≤ c) (hU : 0 ≤ U) {n : ℕ} {row : Sample n}
    (hrect : RectangleCounts (observationLaw μ id) row U) :
    (∑ i, ((Ioc a c).indicator (fun _ => (1 : ℝ)) (visitPair (row i).1).1 +
      (Ioc a c).indicator (fun _ => (1 : ℝ)) (visitPair (row i).1).2)) ≤
      12*n*M*(c-a) + 36*U := by
  classical
  have h (second : Bool) :
      (∑ i, (Ioc a c).indicator (fun _ => (1 : ℝ)) (if second then
        (visitPair (row i).1).2 else (visitPair (row i).1).1)) ≤ 6*n*M*(c-a)+18*U := by
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) =>
      marked_strip_count μ hJ hμ hM hJM hac hU hrect j second)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [Finset.sum_comm] at hsum
    have heq (i : Fin n) :
        (∑ j : Fin 3, if (row i).2 = j ∧ (if second then (visitPair (row i).1).2
          else (visitPair (row i).1).1) ∈ Ioc a c then (1 : ℝ) else 0) =
        (Ioc a c).indicator (fun _ => (1 : ℝ)) (if second then
          (visitPair (row i).1).2 else (visitPair (row i).1).1) := by
      by_cases hv : (if second then (visitPair (row i).1).2
          else (visitPair (row i).1).1) ∈ Ioc a c <;> simp [hv]
    simp_rw [heq] at hsum
    exact hsum.trans_eq (by push_cast; ring)
  rw [Finset.sum_add_distrib]
  have h₀ := h false
  have h₁ := h true
  simp only [Bool.false_eq_true, ↓reduceIte] at h₀
  simp only [↓reduceIte] at h₁
  linarith only [h₀,h₁]

/-- Cut rounding on the actual sampled marked law costs the strip count
times the uniform retained-score envelope. -/
theorem retained_prefix_rounding_on_rectangles (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M U : ℝ} (hM : 0 ≤ M) (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (hU : 0 ≤ U) {n : ℕ} {row : Sample n}
    (hrect : RectangleCounts (observationLaw μ id) row U)
    {y Δ b c₀ c₁ : ℝ} (hΔ : 0 < Δ) (hb : 10*Δ ≤ b)
    (hby : b ≤ y) (hby' : b ≤ 1-y) (hc : c₀ ≤ c₁) :
    |retainedPrefixScore row id y Δ b c₁ - retainedPrefixScore row id y Δ b c₀| ≤
      (2/b)*(12*n*M*(c₁-c₀)+36*U) :=
  (retained_prefix_rounding row hΔ hb hby hby' hc).trans
    (mul_le_mul_of_nonneg_left (visit_strip_count μ hJ hμ hM hJM hc hU hrect)
      (div_nonneg (by norm_num) (show 0 ≤ b by linarith)))

#print axioms visit_strip_count
#print axioms retained_prefix_rounding_on_rectangles

end
end GW.LEANHALV2
