import GW.LEANFBALL2.Margin

/-! Feed a common marked-row margin event to the predecessor's halving and peeling handoff. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace GW.LEANFBALL2

open LEANG1 LEANMIX LEANG3 LEANJ4C LEANFBALL LEANJ4A LEANH4 LEANINT2

noncomputable section

/-- Extract the exponential attenuation before estimating the sum of
retained squared inverse gaps. -/
theorem preliminary_penalty_le {n : ℕ} (row : Sample n) (F : ℝ → ℝ)
    {y Δ b ρ η : ℝ} (hρ : 0 < ρ) :
    boundaryPenalty row F (comparisonLevel y Δ) (comparisonWindow y Δ)
          (comparisonBand y b) (fun i t => (comparisonGap row F y Δ b i t ^ 2)⁻¹)
          (y-Δ/4) ρ η ≤
      (ρ * Real.exp (-(Δ/16)/ρ)) *
        (∑ i, ((boundaryMark F (comparisonWindow y Δ) (comparisonBand y b)
            (reduce (row i))).map fun (t,_) => (comparisonGap row F y Δ b i t ^ 2)⁻¹).getD 0) +
        (η/ρ) * shortCount row y Δ b := by
  classical
  have active {W B : Set ℝ} {cell : Cell} {t : ℝ} {m : LEANSW.Mark}
      (hm : boundaryMark F W B cell = some (t,m)) : t ∈ W := by
    rcases cell with a | (⟨a,d⟩ | d)
    · by_cases h : a ∈ W
      · simp [boundaryMark, h] at hm
        simpa [← hm.1] using h
      · simp [boundaryMark, h] at hm
    · by_cases ha : a ∈ W ∧ d ∉ B
      · simp [boundaryMark, ha] at hm
        simpa [← hm.1] using ha.1
      · by_cases hd : d ∈ W ∧ a ∉ B
        · simp [boundaryMark, ha, hd] at hm
          simpa [← hm.1] using hd.1
        · simp [boundaryMark, ha, hd] at hm
    · by_cases h : d ∈ W
      · simp [boundaryMark, h] at hm
        simpa [← hm.1] using h
      · simp [boundaryMark, h] at hm
  unfold boundaryPenalty shortCount
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i _
    cases h : boundaryMark F (comparisonWindow y Δ) (comparisonBand y b) (reduce (row i)) with
    | none => simp
    | some tm =>
      obtain ⟨t,m⟩ := tm
      simp only [Option.map_some, Option.getD_some]
      have ht := (active h).1
      have hw : Δ/16 ≤ comparisonLevel y Δ t-(y-Δ/4) := by
        unfold comparisonLevel
        linarith
      have hE := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hw) hρ.le)
      calc
        _ ≤ ρ * (comparisonGap row F y Δ b i t ^ 2)⁻¹ * Real.exp (-(Δ/16)/ρ) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
        _ = _ := by simp [mul_comm, mul_left_comm, mul_assoc]
  · apply Finset.sum_le_sum
    intro i _
    cases h : boundaryShort (comparisonWindow y Δ) (comparisonBand y b) (reduce (row i)) <;>
      simp

/-- Keep the four budgets visible: oracle drift after sampling, fitted
exterior, full discarded count and terminal damping. -/
theorem preliminary_margin_of_signed_budgets {n : ℕ} {row : Sample n} {F : ℝ → ℝ}
    (hF : F ∈ fits row) {y Δ b ρ A E S : ℝ} (hΔ : 0 < Δ) (hρ : 0 < ρ)
    (hb : 10*Δ ≤ b) (hy₀ : 5*Δ ≤ y) (hy₁ : 5*Δ ≤ 1-y)
    (hlocal : ∀ t ∈ Icc (y-b) (y+b), |F t-t| ≤ Δ)
    (hA : ∀ c ∈ Icc y (y+3*Δ), A ≤ retainedPrefixScore row id y Δ b c)
    (hE : ∀ c ∈ Icc y (y+3*Δ), -E ≤ fittedExterior row F y Δ b c)
    (hS : shortCount row y Δ b ≤ S)
    (hpen : boundaryPenalty row F (comparisonLevel y Δ) (comparisonWindow y Δ)
      (comparisonBand y b) (fun i t => (comparisonGap row F y Δ b i t ^ 2)⁻¹)
      (y-Δ/4) ρ (Real.exp (-Δ/ρ)) < (1-Real.exp (-Δ/ρ))*(A-E-S/ρ)) :
    Nonempty (SamplePrefixMargin row F y (y-Δ/4)) :=
  preliminary_margin_of_budgets hF hΔ hρ hb hy₀ hy₁ hlocal
    (fun c hc => prefix_lower_of_signed_budgets hρ (hA c hc) (hE c hc) hS) hpen

/-- Transport the row event to the padded experiment without changing its
budget, using the original prefix pushforward. -/
theorem padded_exception_of_sample (d : Observation)
    (μ : Measure (Schedule 1)) (hprob : IsProbabilityMeasure μ)
    {n : ℕ} {budget : ℝ≥0∞} {good : Sample n → Prop}
    (h : Except (sampleLaw μ id n) budget good) :
    Except (rowProbability d μ hprob n : Measure Outcomes)
      budget (fun ω => good (samplePrefix n ω)) := by
  obtain ⟨bad, hbad, hgood, hmass⟩ := h
  refine ⟨samplePrefix n ⁻¹' bad, measurable_prefix n hbad, fun ω hω => hgood _ hω, ?_⟩
  rwa [← Measure.map_apply (measurable_prefix n) hbad, rowProbability_prefix d μ hprob n]

/-- Exact finite-row hypothesis for the two-sided preliminary halving. -/
def HalvingMargins (design : Design) (y r B K : ℝ) {n : ℕ} (row : Sample n) : Prop :=
  ∀ F ∈ fits row,
    weightedErrorSq design F ≤ 128 * ENNReal.ofReal (preliminaryRadius B n ^ 2) →
    GW.LeanHalv.fitsOn F y r (coarseRadius n) →
    ∀ k : ℕ, fittingFloor K n ≤ coarseRadius n / 2 ^ k →
      ∀ s ∈ halvingGrid n, s ∈ Icc (y-r/4) (y+r/4) →
        (∀ t ∈ Icc (s-halvingBuffer r n) (s+halvingBuffer r n),
          |F t-t| ≤ coarseRadius n / 2 ^ k) →
        let Δ := coarseRadius n / 2 ^ k
        Nonempty (SamplePrefixMargin row F s (s-Δ/4)) ∧
          Nonempty (SamplePrefixMargin (reflectSample row) (reflectFit F) (1-s) (1-s-Δ/4))

/-- Supply the fitting event expected by the fixed-slab and growing-window peeling adapters. -/
theorem fitting_balls_for_peeling (d : Observation) (design : Design)
    (hprob : IsProbabilityMeasure (design 1))
    (htwo : ∀ n ≠ 1, design n = 0)
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : (design 1).map visitPair = originalDesign 0 1 J)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {y r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hlower : ENNReal.ofReal c • (volume : Measure ℝ).restrict (Icc (y-2*r) (y+2*r))
      ≤ rowMeasure design)
    (hm : ∀ B > 0, ∃ K > 0, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Except (sampleLaw (design 1) id n) (ENNReal.ofReal ε)
        (fun row => HalvingMargins design y r B K row)) :
    ∀ ε > 0, ∃ B > 0, ∃ K > 0, ∀ᶠ n : ℕ in atTop,
      Except (rowProbability d (design 1) hprob n : Measure Outcomes) (ENNReal.ofReal ε)
        (fun ω => ∀ F ∈ fits (samplePrefix n ω), inFittingBalls design y (r/8) B K n F) := by
  apply eventual_fitting_balls_of_prefix_margins d design hprob htwo hJ hμ hM₀ hM hr hc hlower
  intro B hB
  obtain ⟨K,hK,h⟩ := hm B hB
  refine ⟨K,hK,fun ε hε => ?_⟩
  filter_upwards [h ε hε] with n hn
  exact padded_exception_of_sample d (design 1) hprob hn

#print axioms preliminary_penalty_le
#print axioms preliminary_margin_of_signed_budgets
#print axioms padded_exception_of_sample
#print axioms fitting_balls_for_peeling

end
end GW.LEANFBALL2
