import GW.LEANFULLB.FixedTruthOscillationEvent
import GW.LEANFULLB.FixedTruthRecordedEvent

/-! The score of an endpoint span and the comparison for a pair of
cells hit by jumps in S15.4. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace GW.LEANFULLB

open LEANMIX (Cell Design)
open LEANFULLA (cellLaw)
open private ae_real_records from GW.LEANFULLB.FixedTruthConditionalPrefix

noncomputable section

/-- The prefix difference uses exactly the records in the half-open
span, with all rows retained when several records share a coordinate. -/
theorem fixed_truth_recorded_span_sum {n : ℕ} (row : Rows Cell n) (W : Set ℝ)
    (D : ℝ) {u v : ℝ} (huv : u ≤ v) :
    fixedTruthRecordedPrefix row W D v - fixedTruthRecordedPrefix row W D u =
      ∑ i ∈ fixedTruthRecordIndices (fixedTruthRecord W ∘ row) (Ioc u v),
        fixedTruthRecordedScore W D (row i) := by
  classical
  unfold fixedTruthRecordedPrefix
  rw [← Finset.sum_sub_distrib]
  have hspan :
      (∑ i ∈ fixedTruthRecordIndices (fixedTruthRecord W ∘ row) (Ioc u v),
        fixedTruthRecordedScore W D (row i)) =
        ∑ i, fixedTruthRecordedPart W D (Ioc u v) (row i) := by
    simp only [fixedTruthRecordIndices, Finset.sum_filter, Function.comp_apply,
      fixedTruthRecordedPart, Set.indicator_apply]
  rw [hspan]
  apply Finset.sum_congr rfl
  intro i _
  unfold fixedTruthRecordedPart
  cases h : fixedTruthRecord W (row i) with
  | inr c => simp [Set.indicator_apply]
  | inl x =>
    by_cases hu : u < x
    · by_cases hv : x ≤ v <;>
        simp [Set.indicator_apply, hu, hv, not_le.mpr hu]
    · have hxu : x ≤ u := le_of_not_gt hu
      simp [Set.indicator_apply, hu, hxu, hxu.trans huv]

/-- The count event bounds the size of the exact subfamily whose
scores enter the endpoint difference. -/
theorem fixed_truth_recorded_span_count {n : ℕ} {record : Rows (ℝ ⊕ Unit) n}
    {y c C : ℝ} (hcount : fixedTruthRecordCountEvent y n c C record)
    {i j : ℕ} (hij : i < j) (hj : j ≤ precedingCellCount n) :
    c*((n : ℝ)*precedingCellWidth n*((j : ℝ)-i)) ≤
      ((fixedTruthRecordIndices record (Ioc (precedingEndpoint y n j)
        (precedingEndpoint y n i))).card : ℝ) := by
  classical
  have h := hcount.2 i j hij hj
  convert h using 1
  simp only [fixedTruthRecordIndices, fixedTruthRecordCount, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Set.indicator_apply]

/-- Two hit cells yield an endpoint pair satisfying the tolerance in
S15.4. The jump comparison uses left limits even if a jump is at the
right endpoint of a cell. -/
theorem fixed_truth_hit_cell_endpoint_bound {n : ℕ} (row : Rows Cell n) (W : Set ℝ)
    (D y : ℝ) {i j : ℕ} {x z E L : ℝ}
    (hx : x ∈ precedingCell y n j) (hz : z ∈ precedingCell y n i)
    (hij : i < j) (hs : 0 ≤ precedingCellWidth n)
    (hxosc : |fixedTruthRecordedPrefixLeft row W D x -
      fixedTruthRecordedPrefix row W D (precedingEndpoint y n j)| ≤ 2*L)
    (hzosc : |fixedTruthRecordedPrefixLeft row W D z -
      fixedTruthRecordedPrefix row W D (precedingEndpoint y n i)| ≤ 2*L)
    (hjump : x < z → |fixedTruthRecordedPrefixLeft row W D z -
      fixedTruthRecordedPrefixLeft row W D x| ≤ E) :
    |fixedTruthRecordedPrefix row W D (precedingEndpoint y n i) -
      fixedTruthRecordedPrefix row W D (precedingEndpoint y n j)| ≤ E+4*L := by
  have hleft : precedingEndpoint y n (j-1) ≤ precedingEndpoint y n i := by
    unfold precedingEndpoint
    have hnat : (i : ℝ) ≤ ((j-1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt hij
    linarith [mul_le_mul_of_nonneg_right hnat hs]
  have hxz : x < z := (hx.2.trans hleft).trans_lt hz.1
  have hmiddle := hjump hxz
  rw [abs_le] at hxosc hzosc hmiddle ⊢
  constructor <;> linarith [hxosc.1, hxosc.2, hzosc.1, hzosc.2, hmiddle.1, hmiddle.2]

/-- The two separated tail probabilities hold simultaneously for all
the real coordinates under the sample record law. -/
theorem eventual_fixed_truth_sample_conditional_score_signs {μ : Design}
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {y : ℝ} (hy : y ∈ Ioo 0 1) (htail : 0 < s₀ y+s₁ y) :
    letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
      rw [cellLaw, LEANFULLA.withDensity_eq_occupied,
        LEANMIX.reduced_mass_univ μ LEANMIX.validCDF_id, hμ.1]⟩
    ∃ π : ℝ≥0∞, 0 < π ∧ ∀ᶠ n : ℕ in atTop,
      let W := Ioc (y-precedingWindowWidth n) y
      let D := precedingGapCutoff n
      ∀ᵐ record ∂fixedTruthSampleRecordLaw μ n W, ∀ i : Fin n,
        record i ∈ range Sum.inl → ∀ positive : Bool,
        π ≤ fixedTruthScoreKernel μ W D (record i) (fixedTruthScoreSignSet positive) := by
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, LEANFULLA.withDensity_eq_occupied,
      LEANMIX.reduced_mass_univ μ LEANMIX.validCDF_id, hμ.1]⟩
  obtain ⟨π, hπ, hsign⟩ := eventual_fixed_truth_conditional_sign_lower hμ hy htail
  refine ⟨π, hπ, ?_⟩
  filter_upwards [hsign] with n hn
  let W := Ioc (y-precedingWindowWidth n) y
  let D := precedingGapCutoff n
  have hW : MeasurableSet W := measurableSet_Ioc
  have hdata := fixed_truth_record_law_real hμ hW D
  have hsingle := ae_real_records hdata (p := fun x =>
    ∀ positive : Bool, π ≤ fixedTruthScoreKernel μ W D x (fixedTruthScoreSignSet positive)) hn
  have hcoord (i : Fin n) := (ae_of_ae_map (f := fun record : Rows (ℝ ⊕ Unit) n => record i)
      (measurable_pi_apply i).aemeasurable) <| by
        rw [fixed_truth_sample_record_marginal μ n hW i]
        exact hsingle
  exact ae_all_iff.mpr hcoord

end

end GW.LEANFULLB
