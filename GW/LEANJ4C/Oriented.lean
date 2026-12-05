import GW.LEANJ4C.Prefix
import GW.LEANJ4B.Boundary

/-! Both exact boundary events from prefix margins on the two sample orientations. -/

open Set MeasureTheory
open scoped ENNReal

namespace GW.LEANJ4C

open LEANG1 LEANMIX LEANH4 LeanHalv LEANINT2 LEANI2

/-- Inputs for the one-sided comparison in a particular orientation. -/
structure SamplePrefixMargin {n : ℕ} (s : Sample n) (F : ℝ → ℝ) (e x : ℝ) where
  l : ℝ
  u : ℝ
  r : ℝ
  η : ℝ
  D : ℝ
  B : Set ℝ
  w : ℝ → ℝ
  gap : Fin n → ℝ → ℝ
  eval_le : e ≤ u
  radius_pos : 0 < r
  eta_nonneg : 0 ≤ η
  eta_le_one : η ≤ 1
  stop_one : psi x r η 1 = 0
  stop_terminal : psi x r η (F u) = 0
  window_subset : Ico l u ⊆ B
  segment_gap : ∀ i t m, boundaryMark F (Ico l u) B (reduce (s i)) = some (t,m) →
    x < w t ∧ 0 < gap i t ∧ ∀ v ∈ uIcc (w t) (F t), gap i t ≤ m.gap v
  prefix_lower : ∀ c ∈ Icc e u, D ≤ boundaryPrefix s F w (Ico l u) B r c
  penalty_lt : boundaryPenalty s F w (Ico l u) B (fun i t => (gap i t ^ 2)⁻¹) x r η < (1-η)*D

/-- The prefix and gap conditions suffice at any point of the actual fit. -/
theorem strict_right_of_margin {n : ℕ} {s : Sample n} {F : ℝ → ℝ} {e x : ℝ}
    (hF : F ∈ fits s) (m : SamplePrefixMargin s F e x) : x < F e := by
  refine strict_right_of_sample_prefix hF m.eval_le m.radius_pos m.eta_le_one
    m.stop_one m.stop_terminal m.window_subset m.w _ ?_ m.prefix_lower m.penalty_lt
  intro i t mark hm
  obtain ⟨hx,hγ,hgap⟩ := m.segment_gap i t mark hm
  exact retained_score_of_gap mark m.radius_pos m.eta_nonneg hx hγ hgap

/-- Measurable margins on the original and reflected rows give the two
strict inequalities in precisely the form required by AnalyticBudgets. -/
theorem strict_boundaries_of_sample_margins
    {n : ℕ} (P : Measure Outcomes) (y z R : ℝ) (onBalls : Outcomes → Prop)
    (rightBalls leftBalls : Sample n → (ℝ → ℝ) → Prop) (eRight eLeft : ℝ)
    (hballs : ∀ ω F, F ∈ fits (samplePrefix n ω) → onBalls ω →
      rightBalls (samplePrefix n ω) F ∧
      leftBalls (reflectSample (samplePrefix n ω)) (reflectFit F))
    (hright : LEANG3.Except (P.map (samplePrefix n)) (ENNReal.ofReal eRight)
      (fun w => ∀ F ∈ fits w, rightBalls w F →
        Nonempty (SamplePrefixMargin w F (y + radius n * R) (LEANINT.testLevel y z n))))
    (hleft : LEANG3.Except (P.map (reflectSample ∘ samplePrefix n)) (ENNReal.ofReal eLeft)
      (fun w => ∀ F ∈ fits w, leftBalls w F →
        Nonempty (SamplePrefixMargin w F (1-y + radius n * R) (LEANINT.testLevel (1-y) (-z) n)))) :
    LEANG3.Except P (ENNReal.ofReal eRight)
      (fun ω => ∀ F ∈ {F ∈ fits (samplePrefix n ω) | onBalls ω},
        LEANINT.testLevel y z n < F (y + radius n * R)) ∧
    LEANG3.Except P (ENNReal.ofReal eLeft)
      (fun ω => ∀ F ∈ {F ∈ fits (samplePrefix n ω) | onBalls ω},
        1 - LEANINT.testLevel y z n < 1 - F (y - radius n * R)) := by
  apply LEANJ4B.strict_boundaries_of_oriented_events P y z R onBalls rightBalls leftBalls eRight eLeft hballs
  · exact hright.mono le_rfl (fun _ h F hF hb => (h F hF hb).elim (strict_right_of_margin hF))
  · exact hleft.mono le_rfl (fun _ h F hF hb => (h F hF hb).elim (strict_right_of_margin hF))

#print axioms strict_right_of_margin
#print axioms strict_boundaries_of_sample_margins

end GW.LEANJ4C
