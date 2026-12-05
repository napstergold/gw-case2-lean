import GW.LEANJ5B.Reflection
import GW.LEANI2.SwitchException

/-! The weak left crossing is the weak right crossing on reflected rows. -/

open Filter MeasureTheory
open scoped ENNReal

namespace GW.LEANINT8

open LEANG1 LEANG3 LEANH4 LEANI2 LEANJ5B LEANMIX

def RightCrossings (μ : Measure (Schedule 1)) (y : ℝ) : Prop :=
  ∀ z ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun w =>
      ∀ F ∈ fits w, LEANINT.testLevel y z n ≤ F (y + radius n * R))

/-- Reflect the left endpoint and negate the test parameter.
Each right-crossing estimate spends half the exceptional probability. -/
theorem weak_crossings_of_reflection (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {y : ℝ} (hR : RightCrossings μ y)
    (hL : RightCrossings (μ.map reverseVisits) (1 - y)) :
    ∀ z ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      Except (sampleLaw μ id n) (ENNReal.ofReal ε)
        (fun w => ∀ F ∈ fits w, F (y - radius n * R) ≤ LEANINT.testLevel y z n ∧
          LEANINT.testLevel y z n ≤ F (y + radius n * R)) := by
  intro z ε hε
  have he := half_pos hε
  filter_upwards [hR z (ε / 2) he, hL (-z) (ε / 2) he] with R hr hl
  filter_upwards [hr, hl] with n hrn hln
  rw [← reflect_sample_law μ n] at hln
  have hObs : Measurable reflectObservation :=
    (measurable_reverseVisits.comp measurable_fst).prodMk
      ((measurable_of_countable (fun i : Fin 3 => i.rev)).comp measurable_snd)
  have hm : Measurable (@reflectSample n) :=
    measurable_pi_lambda _ (fun i => hObs.comp (measurable_pi_apply i))
  have hsum := hrn.union (LEANJ4B.except_map_pullback hm hln)
  rw [← ENNReal.ofReal_add he.le he.le, add_halves] at hsum
  refine hsum.mono le_rfl ?_
  intro w hw F hF
  refine ⟨?_, hw.1 F hF⟩
  have h := hw.2 (reflectFit F) (reflect_mem_fits hF)
  change (1 - y) + radius n * (-z) ≤ 1 - F (1 - (1 - y + radius n * R)) at h
  rw [show 1 - (1 - y + radius n * R) = y - radius n * R by ring, mul_neg] at h
  change F (y - radius n * R) ≤ y + radius n * z
  linarith

#print axioms weak_crossings_of_reflection

end GW.LEANINT8
