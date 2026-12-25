import GW.LEANFULLB.FixedTruthTrueRetained
import GW.LEANFULLB.FixedTruthTrueSum

/-! Center the actual retained middle score using the disjoint shell sum. -/

open MeasureTheory Set
open Finset (range)

namespace GW.LEANFULLB

open LEANMIX (Design Cell)
open LEANFULLA (RectangleCounts taggedCell cellLaw)

private theorem fixed_truth_shell_count_unit {a b s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (upper : Bool) {k : ℕ}
    (hwidth : ∀ j ∈ range k, s*2^j ≤ remoteShellReach a b upper) :
    (k : ℝ) ≤ 1 + Real.log (1/s)/Real.log 2 := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  cases k with
  | zero =>
    simp only [Nat.cast_zero]
    have h : 0 ≤ Real.log (1/s) := Real.log_nonneg ((le_div_iff₀ hs).mpr (by simpa using hs₁))
    positivity
  | succ m =>
    have hreach : remoteShellReach a b upper ≤ 1 := by
      cases upper <;> dsimp [remoteShellReach] <;> linarith [ha.2,hb.1]
    have hm := (hwidth m (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans hreach
    have hp : (2 : ℝ)^m ≤ 1/s := (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using hm)
    have hl := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hl
    have hd := (le_div_iff₀ hlog).mpr hl
    rw [Nat.cast_succ, add_comm 1]
    exact add_le_add_right hd 1

theorem measurableSet_fixedTruthRetainedEvent (a b s : ℝ) (upper : Bool) :
    MeasurableSet (fixedTruthRetainedEvent a b s upper) := by
  have ht : Measurable (fun p : Fin 3 × (ℝ × ℝ) => p.2.1) :=
    measurable_fst.comp measurable_snd
  have hu : Measurable (fun p : Fin 3 × (ℝ × ℝ) => p.2.2) :=
    measurable_snd.comp measurable_snd
  have htag : MeasurableSet {p : Fin 3 × (ℝ × ℝ) | p.1 = 1} :=
    measurable_fst (measurableSet_singleton _)
  cases upper
  · exact htag.inter ((ht measurableSet_Ico).inter
      ((hu measurableSet_Icc).inter (measurableSet_le measurable_const (hu.sub measurable_const))))
  · exact htag.inter ((hu measurableSet_Ico).inter
      ((ht measurableSet_Icc).inter (measurableSet_le measurable_const (measurable_const.sub ht))))

theorem measurable_fixedTruthMiddleWeight (upper : Bool) :
    Measurable (fixedTruthMiddleWeight upper) := by
  cases upper
  · exact measurable_const.div ((measurable_fst.comp measurable_snd).sub
      (measurable_snd.comp measurable_snd))
  · exact measurable_const.div ((measurable_snd.comp measurable_snd).sub
      (measurable_fst.comp measurable_snd))

/-- Sum the centered marked-shell discrepancies to control the actual
retained middle score, including its marked population integral. -/
theorem fixed_truth_retained_middle_discrepancy {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    [IsFiniteMeasure (cellLaw μ)] {n : ℕ} {row : Rows Cell n} (hrect : RectangleCounts μ row)
    {a b y K ρ s : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hs : 0 < s) (hs₁ : s ≤ 1)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a ≤ b) (hlen : b-a ≤ s) (hA : ∀ x ∈ Ico a b, |x-y| ≤ ρ)
    (hdensity : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K*(|p.1-y|+(p.2-p.1)) ∧ J p ≤ K*(|p.2-y|+(p.2-p.1))) (upper : Bool) :
    let u := 20*Real.log ((n : ℝ)+1)
    let S := fixedTruthRetainedEvent a b s upper
    let w := fixedTruthMiddleWeight upper
    |(∑ i, S.indicator w (taggedCell (row i))) -
      (n : ℝ)*(∫ p, S.indicator w p ∂(cellLaw μ).map taggedCell)| ≤
      24*Real.sqrt (9*K*(b-a)*n*u)*((1+Real.log (1/s)/Real.log 2)*Real.sqrt ρ+6) +
        120*u/s := by
  classical
  dsimp only
  obtain ⟨k,hwidth,hpart⟩ := fixed_truth_retained_shell_partition hs ha hb upper
  let M := (cellLaw μ).map taggedCell
  letI : IsFiniteMeasure M := Measure.isFiniteMeasure_map _ _
  let R (j : {j // j ∈ range k}) := fixedTruthRemoteRectangle ha hb
    (show 0 < s*2^j.1 by positivity) upper (hwidth j.1 j.2)
  let w := fixedTruthMiddleWeight upper
  let f := fun j => (R j).event.indicator w
  have hevent (j) : MeasurableSet (R j).event :=
    (measurableSet_singleton _).prod (R j).measurable_region
  have hfi (j) : Integrable (f j) M := by
    have hbnd (p : Fin 3 × (ℝ × ℝ)) : ‖f j p‖ ≤ 1/s := by
      by_cases hp : p ∈ (R j).event
      · obtain ⟨hx,_,hd⟩ := (fixed_truth_remote_rectangle_region ha hb _ upper _ p.2).mp hp.2
        have hj : s ≤ s*2^j.1 := le_mul_of_one_le_right hs.le (one_le_pow₀ (by norm_num))
        have hsep := hj.trans hd.1
        rw [show f j = (R j).event.indicator w from rfl, indicator_of_mem hp, Real.norm_eq_abs]
        have hgap : s ≤ p.2.2-p.2.1 := by
          cases upper
          · change s ≤ p.2.2-b at hsep
            exact hsep.trans (sub_le_sub_left hx.2.le _)
          · change s ≤ a-p.2.1 at hsep
            exact hsep.trans (sub_le_sub_right hx.1 _)
        have hg := hs.trans_le hgap
        have hw' : |w p| = 1/(p.2.2-p.2.1) := by
          cases upper
          · change |1/(p.2.1-p.2.2)| = _
            rw [show p.2.1-p.2.2 = -(p.2.2-p.2.1) by ring, div_neg, abs_neg]
            exact abs_of_nonneg (by positivity)
          · exact abs_of_nonneg (by change 0 ≤ 1/(p.2.2-p.2.1); positivity)
        rw [hw']
        exact one_div_le_one_div_of_le hs hgap
      · rw [show f j = (R j).event.indicator w from rfl, indicator_of_not_mem hp, norm_zero]
        positivity
    exact (integrable_const (1/s : ℝ)).mono' ((measurable_fixedTruthMiddleWeight upper).indicator
      (hevent j)).aestronglyMeasurable (ae_of_all _ hbnd)
  have hsetInt (j) : (∫ p, f j p ∂M) = ∫ p in (R j).event, w p ∂M :=
    integral_indicator (hevent j)
  have hsum : (∑ i, (fixedTruthRetainedEvent a b s upper).indicator w (taggedCell (row i))) =
      ∑ j ∈ (range k).attach, ∑ i, f j (taggedCell (row i)) := by
    simp_rw [← hpart w]
    exact Finset.sum_comm
  have hmean : (∫ p, (fixedTruthRetainedEvent a b s upper).indicator w p ∂M) =
      ∑ j ∈ (range k).attach, ∫ p in (R j).event, w p ∂M := by
    simp_rw [← hpart w]
    rw [integral_finset_sum _ (fun j _ => hfi j)]
    exact Finset.sum_congr rfl (fun j _ => hsetInt j)
  change |(∑ i, (fixedTruthRetainedEvent a b s upper).indicator w (taggedCell (row i))) -
    (n : ℝ)*(∫ p, (fixedTruthRetainedEvent a b s upper).indicator w p ∂M)| ≤ _
  rw [hsum, hmean, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hD := fixed_truth_true_middle_shell_sum hμ hrect hK hρ hs ha hb hab hlen hA hdensity upper hwidth
  dsimp only at hD
  refine hD.trans ?_
  have hk := fixed_truth_shell_count_unit hs hs₁ ha hb upper hwidth
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg ρ)) 6) (by positivity)) _

#print axioms fixed_truth_retained_middle_discrepancy

end GW.LEANFULLB
