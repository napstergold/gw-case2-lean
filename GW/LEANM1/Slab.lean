import GW.LEANINT8.Main

/-! A prefix estimate supplies the exact signed-slab comparison interface. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANM1

open LEANG1 LEANG2 LEANG3 LEANI2 LEANINT8 LEANMIX

/-- It suffices to have a common prefix-transfer event at tolerance `ξ/2`.
The oracle comparison cut is attained and can be chosen after sampling. -/
theorem slabBudget_of_prefix_transfer {μ : Measure (Schedule 1)} {y : ℝ}
    (h : ∀ z ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun w =>
        let x := LEANINT.testLevel y z n
        let raw F := sampleScore (observations w) F x y (radius n) R
        ∀ F ∈ fits w, ∀ s ∈ Icc (-(R : ℝ)) R, |raw F s - raw id s| ≤ δ)) :
    SlabBudget μ y := by
  apply slabBudget_of_exact_minimizers
  intro z ε hε
  filter_upwards [h z ε hε] with R hR
  intro ξ hξ
  filter_upwards [hR (ξ/2) (by positivity)] with n hn
  apply hn.mono le_rfl
  intro w hw
  dsimp only at hw ⊢
  intro F hF cut hcut _ t ht _
  have hr : 0 ≤ radius n := by unfold radius; positivity
  rw [LEANK2.adverseExterior_eq _ _ _ _ _ _ _ _ hr]
  have h₁ := (abs_le.mp (hw F hF cut hcut)).1
  have h₂ := (abs_le.mp (hw F hF t ht)).2
  linarith

#print axioms slabBudget_of_prefix_transfer

end GW.LEANM1
