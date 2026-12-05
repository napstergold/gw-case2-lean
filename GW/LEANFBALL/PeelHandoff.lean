import GW.LEANFBALL.FittingBalls
import GW.LEANPEEL.Assembly

/-! Pass the simultaneous fitting event to the signed-cell peeling theorem. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace GW.LEANFBALL

open LEANG1 LEANINT2 LEANMIX LEANG3 LEANI2 FG_GWC4 LEANPEEL

/-- Remove the deterministic padding, preserving the common exception and
its budget even when the underlying good predicate quantifies over fits. -/
theorem sample_exception_of_padded {n : ℕ} (d : Observation)
    (μ : Measure (Schedule 1)) (hprob : IsProbabilityMeasure μ)
    {budget : ℝ≥0∞} {good : Sample n → Prop}
    (h : Except (rowProbability d μ hprob n : Measure Outcomes) budget
      (fun ω => good (samplePrefix n ω))) :
    Except (sampleLaw μ id n) budget good := by
  let liftRow (row : Sample n) : Outcomes := fun i => if hi : i < n then row ⟨i, hi⟩ else d
  have hlift : Measurable liftRow := by
    apply measurable_pi_lambda
    intro i
    by_cases hi : i < n
    · simpa only [liftRow, dif_pos hi] using
        (measurable_pi_apply (⟨i, hi⟩ : Fin n) : Measurable (fun row : Sample n => row ⟨i, hi⟩))
    · simpa only [liftRow, dif_neg hi] using
        (measurable_const : Measurable (fun _ : Sample n => d))
  have hprefix (row : Sample n) : samplePrefix n (liftRow row) = row := by
    funext i
    simp only [samplePrefix, liftRow, dif_pos i.isLt, Fin.eta]
  have hmap : (rowProbability d μ hprob n : Measure Outcomes) =
      (sampleLaw μ id n).map liftRow := rfl
  obtain ⟨bad, hbad, hgood, hmass⟩ := h
  refine ⟨liftRow ⁻¹' bad, hlift hbad, fun row hr => ?_, ?_⟩
  · simpa only [hprefix] using hgood (liftRow row) hr
  · exact (Measure.map_apply hlift hbad).symm.trans_le (hmap ▸ hmass)

/-- Once the signed-cell estimate holds on the two named balls, the fitting
event removes the restriction from LEANPEEL's slab theorem. The constants
of the balls are chosen before taking the window and sample-size limits. -/
theorem slabBudget_of_cells_on_fitting_balls
    (d : Observation) (design : Design) [IsProbabilityMeasure (design 1)]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : (design 1).map visitPair = originalDesign 0 1 J)
    {y a : ℝ} (hcont : ContinuousAt J (y,y))
    (hball : ∀ ε > 0, ∃ B > 0, ∃ K > 0, ∀ᶠ n : ℕ in atTop,
      Except (rowProbability d (design 1) inferInstance n : Measure Outcomes) (ENNReal.ofReal ε)
        (fun ω => ∀ F ∈ fits (samplePrefix n ω), inFittingBalls design y a B K n F))
    (hcell : ∀ B > 0, ∀ K > 0, ∀ z ε : ℝ, 0 < ε →
      ∀ᶠ R : ℕ in atTop, ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
        let r := radius n
        let b := r * Real.log n ^ (5 / 12 : ℝ)
        let w := fun _ : ℝ => LEANINT.testLevel y z n
        Except (sampleLaw (design 1) id n) (ENNReal.ofReal ε) (fun row =>
          ∀ F ∈ fits row, inFittingBalls design y a B K n F →
            ∀ s ∈ Icc (-(R : ℝ)) R,
              r * |∑ i, (cellScore false (prefixSlab y r R s) (Ico (y + b) 1) F w (row i) +
                cellScore true (prefixSlab y r R s) (Ioc 0 (y - b)) F w (row i))| ≤ δ)) :
    LEANINT8.SlabBudget (design 1) y := by
  apply slabBudget_of_peeling_cells (design 1) hJ hμ hcont
  intro z ε hε
  obtain ⟨B, hB, K, hK, hb⟩ := hball (ε/2) (half_pos hε)
  filter_upwards [hcell B hB K hK z (ε/2) (half_pos hε)] with R hR
  intro δ hδ
  filter_upwards [hb, hR δ hδ] with n hbn hcn
  have hbrow := sample_exception_of_padded d (design 1) inferInstance
    (good := fun row => ∀ F ∈ fits row, inFittingBalls design y a B K n F) hbn
  refine (hbrow.union hcn).mono ?_ (fun _ hw F hF => hw.2 F hF (hw.1 F hF))
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- Remove the fitting-ball restriction from a growing-window crossing
event proved by LEANPEEL, with the same order of quantifiers. -/
theorem rightCrossings_of_events_on_fitting_balls
    (d : Observation) (design : Design) [IsProbabilityMeasure (design 1)] {y a : ℝ}
    (hball : ∀ ε > 0, ∃ B > 0, ∃ K > 0, ∀ᶠ n : ℕ in atTop,
      Except (rowProbability d (design 1) inferInstance n : Measure Outcomes) (ENNReal.ofReal ε)
        (fun ω => ∀ F ∈ fits (samplePrefix n ω), inFittingBalls design y a B K n F))
    (hcross : ∀ B > 0, ∀ K > 0, ∀ z ε : ℝ, 0 < ε →
      ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
        Except (sampleLaw (design 1) id n) (ENNReal.ofReal ε)
          (fun row => ∀ F ∈ fits row, inFittingBalls design y a B K n F →
            LEANINT.testLevel y z n < F (y + radius n * R))) :
    LEANINT8.RightCrossings (design 1) y := by
  apply rightCrossings_of_peeling_and_balls (design 1)
  intro z ε hε
  obtain ⟨B, hB, K, hK, hb⟩ := hball (ε/2) (half_pos hε)
  refine ⟨fun n _ F => inFittingBalls design y a B K n F, ?_,
    hcross B hB K hK z (ε/2) (half_pos hε)⟩
  filter_upwards [hb] with n hn
  exact sample_exception_of_padded d (design 1) inferInstance hn

#print axioms sample_exception_of_padded
#print axioms slabBudget_of_cells_on_fitting_balls
#print axioms rightCrossings_of_events_on_fitting_balls

end GW.LEANFBALL
