import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Linarith

/-! A variation bound for the two reciprocal tail scores in S15.3. -/

open Set
open scoped ENNReal

namespace GW.LEANFULLB

/-- Use the negative of each signed tail score so that both weights
are increasing on the block. Taking an absolute discrepancy removes
this common sign. -/
noncomputable def fixedTruthIncreasingTailWeight (right : Bool) (x : ℝ) : ℝ :=
  if right then 1/(1-x) else -(1/x)

theorem fixed_truth_true_tail_weight_variation {a b m : ℝ}
    (hm : 0 < m) (ha : m ≤ a) (hab : a ≤ b) (hb : b ≤ 1-m) (right : Bool) :
    let w := fixedTruthIncreasingTailWeight right
    BoundedVariationOn w (Icc a b) ∧
      |w a| + (eVariationOn w (Icc a b)).toReal ≤ 2/m := by
  dsimp only
  let w := fixedTruthIncreasingTailWeight right
  have hleft {x : ℝ} (hx : x ∈ Icc a b) : m ≤ x := ha.trans hx.1
  have hright {x : ℝ} (hx : x ∈ Icc a b) : m ≤ 1-x := by
    linarith [hx.2]
  have hmono : MonotoneOn w (Icc a b) := by
    intro x hx y hy hxy
    cases right
    · exact neg_le_neg (one_div_le_one_div_of_le (hm.trans_le (hleft hx)) hxy)
    · exact one_div_le_one_div_of_le (hm.trans_le (hright hy)) (sub_le_sub_left hxy 1)
  have hwat (x : ℝ) (hx : x ∈ Icc a b) : |w x| ≤ 1/m := by
    cases right
    · change |-(1/x)| ≤ 1/m
      rw [abs_neg, abs_of_nonneg (one_div_nonneg.mpr (hm.trans_le (hleft hx)).le)]
      exact one_div_le_one_div_of_le hm (hleft hx)
    · change |1/(1-x)| ≤ 1/m
      rw [abs_of_nonneg (one_div_nonneg.mpr (hm.trans_le (hright hx)).le)]
      exact one_div_le_one_div_of_le hm (hright hx)
  have hma : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hmb : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have hvar := hmono.eVariationOn_le hma hmb
  rw [inter_self] at hvar
  have hvarReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hmono hma hmb hab))] at hvarReal
  have hdiff : w b-w a ≤ 1/m := by
    cases right
    · have hwb : w b ≤ 0 := neg_nonpos.mpr (one_div_nonneg.mpr (hm.trans_le (hleft hmb)).le)
      linarith [(neg_le_abs (w a)).trans (hwat a hma)]
    · have hwa : 0 ≤ w a := one_div_nonneg.mpr (hm.trans_le (hright hma)).le
      linarith [(le_abs_self (w b)).trans (hwat b hmb)]
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvar, ?_⟩
  calc
    _ ≤ 1/m + 1/m := add_le_add (hwat a hma) (hvarReal.trans hdiff)
    _ = _ := by rw [← add_div, one_add_one_eq_two]

#print axioms fixed_truth_true_tail_weight_variation

end GW.LEANFULLB
