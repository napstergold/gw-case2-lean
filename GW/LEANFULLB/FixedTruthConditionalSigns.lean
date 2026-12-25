import GW.LEANFULLB.FixedTruthConditionalDensity

/-! Conditional probabilities of scores in the positive and negative
half-lines separated from zero by one. -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal ProbabilityTheory

namespace GW.LEANFULLB

open LEANMIX (Design)
open LEANFULLA (cellLaw)
open LEANG1 (orderedTriangle)

noncomputable section

def fixedTruthScoreSignSet (positive : Bool) : Set ℝ :=
  if positive then Ici 1 else Iic (-1)

theorem measurableSet_fixedTruthScoreSignSet (positive : Bool) :
    MeasurableSet (fixedTruthScoreSignSet positive) := by
  cases positive
  · exact measurableSet_Iic
  · exact measurableSet_Ici

def fixedTruthSignDensity (s₀ s₁ : ℝ → ℝ) (J : ℝ × ℝ → ℝ)
    (W : Set ℝ) (D : ℝ) (positive : Bool) (x : ℝ) : ℝ≥0∞ := by
  classical
  exact if positive then
    fixedTruthScoreTailDensity s₀ false x +
      ∫⁻ v, if v ∉ W ∧ D < x-v then fixedTruthMiddleDensity J (v,x) else 0
  else
    fixedTruthScoreTailDensity s₁ true x +
      ∫⁻ v, if v ∉ W ∧ D < v-x then fixedTruthMiddleDensity J (x,v) else 0

private theorem middle_sign_test (J : ℝ × ℝ → ℝ) (W : Set ℝ) (D : ℝ)
    (positive upper : Bool) (p : ℝ × ℝ) :
    fixedTruthMiddleDensity J p * fixedTruthMiddleTest W D
        ((fixedTruthScoreSignSet positive).indicator (fun _ => 1)) upper p =
      if positive = upper ∧ (if upper then p.1 else p.2) ∉ W ∧ D < p.2-p.1
        then fixedTruthMiddleDensity J p else 0 := by
  classical
  by_cases hp : p ∈ orderedTriangle (0 : ℝ) 1
  · have hd : 0 < p.2-p.1 := sub_pos.mpr hp.2.2
    have hg : p.2-p.1 ≤ 1 := by linarith [hp.1.1, hp.2.1.2]
    have hpos : 1 ≤ 1/(p.2-p.1) := (le_div_iff₀ hd).mpr (by simpa using hg)
    have hneg : -1/(p.2-p.1) ≤ -1 := (div_le_iff₀ hd).mpr (by linarith)
    have hnop : ¬ 1 ≤ -1/(p.2-p.1) := by linarith
    have hnon : ¬ 1/(p.2-p.1) ≤ -1 := by linarith
    simp only [one_div] at hpos hnon
    cases positive <;> cases upper <;>
      by_cases hD : D < p.2-p.1 <;> by_cases ht : p.1 ∈ W <;> by_cases hu : p.2 ∈ W <;>
        simp [fixedTruthMiddleTest, fixedTruthScoreSignSet, indicator_apply, hD, ht, hu, hpos, hneg, hnop, hnon]
  · simp [fixedTruthMiddleDensity, hp]

/-- The two sign numerators use opposite middle orientations. A short
middle gap has score zero and contributes to neither sign. -/
theorem fixed_truth_sign_density_eq {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    {W : Set ℝ} {D x : ℝ} (hx : x ∈ W) (hx₀ : x ∈ Ioo (0 : ℝ) 1) (positive : Bool) :
    fixedTruthRecordDensity s₀ s₁ J W D
        ((fixedTruthScoreSignSet positive).indicator (fun _ => 1)) x =
      fixedTruthSignDensity s₀ s₁ J W D positive x := by
  classical
  have hpos : 1 ≤ 1/x := (le_div_iff₀ hx₀.1).mpr (by simpa using hx₀.2.le)
  have hneg : -1/(1-x) ≤ -1 := (div_le_iff₀ (sub_pos.mpr hx₀.2)).mpr (by linarith [hx₀.1])
  have hnop : ¬ 1 ≤ -1/(1-x) := by linarith
  have hnon : ¬ 1/x ≤ -1 := by linarith
  simp only [one_div] at hpos hnon
  simp only [fixedTruthRecordDensity, indicator_of_mem hx, middle_sign_test]
  cases positive <;> simp [fixedTruthSignDensity, fixedTruthScoreSignSet, indicator_apply, hpos,
    hneg, hnop, hnon, add_comm]

/-- The conditional law of each nonzero sign is the corresponding
marked intensity divided by the total intensity of coordinate records. -/
theorem fixed_truth_conditional_sign_probability {μ : Design} [IsFiniteMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {W : Set ℝ} (hW : MeasurableSet W) (D : ℝ) (positive : Bool) :
    let d := fixedTruthRecordDensity s₀ s₁ J W D (fun _ => 1)
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ W → x ∈ Ioo 0 1 → d x ≠ 0 → d x ≠ ∞ →
      fixedTruthScoreKernel μ W D (.inl x) (fixedTruthScoreSignSet positive) =
        fixedTruthSignDensity s₀ s₁ J W D positive x / d x := by
  let S := fixedTruthScoreSignSet positive
  have hS : MeasurableSet S := measurableSet_fixedTruthScoreSignSet positive
  filter_upwards [fixed_truth_conditional_lintegral_density hμ hW D
    (g := S.indicator (fun _ => 1)) (measurable_const.indicator hS)] with x he hx hx₀ h0 htop
  change _ * (∫⁻ z, S.indicator (1 : ℝ → ℝ≥0∞) z ∂fixedTruthScoreKernel μ W D (.inl x)) =
    fixedTruthRecordDensity s₀ s₁ J W D
      ((fixedTruthScoreSignSet positive).indicator (fun _ => 1)) x at he
  rw [lintegral_indicator_one hS, fixed_truth_sign_density_eq hx hx₀] at he
  exact (ENNReal.eq_div_iff h0 htop).mpr he

/-- The sign identities hold almost everywhere for the density of
the actual real records in an interior window. -/
theorem fixed_truth_conditional_sign_probability_ae {μ : Design}
    [IsFiniteMeasure (cellLaw μ)] {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {W : Set ℝ} (hW : MeasurableSet W)
    (hWu : W ⊆ Ioo 0 1) (D : ℝ) (positive : Bool) :
    let d := fixedTruthRecordDensity s₀ s₁ J W D (fun _ => 1)
    ∀ᵐ x ∂(volume.withDensity d),
      fixedTruthScoreKernel μ W D (.inl x) (fixedTruthScoreSignSet positive) =
        fixedTruthSignDensity s₀ s₁ J W D positive x / d x := by
  let d := fixedTruthRecordDensity s₀ s₁ J W D (fun _ => 1)
  have he := (withDensity_absolutelyContinuous volume d).ae_le
    (fixed_truth_conditional_sign_probability hμ hW D positive)
  filter_upwards [fixed_truth_record_density_ae_pos_finite hμ hW D, he] with x hx h
  exact h hx.1 (hWu hx.1) hx.2.1 hx.2.2

#print axioms fixed_truth_conditional_sign_probability_ae
#print axioms fixed_truth_sign_density_eq
#print axioms fixed_truth_conditional_sign_probability

end
end GW.LEANFULLB
