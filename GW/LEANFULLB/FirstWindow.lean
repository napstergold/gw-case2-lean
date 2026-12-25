import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Selecting the first successful window preserves the uniform failure
budget of the complementary scores. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

private def firstSuccess {Ω ι : Type*} [LinearOrder ι] (failed : ι → Set Ω) (j : ι) :
    Set Ω := (failed j)ᶜ ∩ ⋂ i : {i // i < j}, failed i.val

/-- Select the least index whose trial does not fail. For each index it
is enough that its complementary failure event be jointly independent
of all the trial failures. The complementary events may depend on each other. -/
theorem first_success_complementary_failure {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [LinearOrder ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (failed other : ι → Set Ω) (hf : ∀ j, MeasurableSet (failed j))
    (ho : ∀ j, MeasurableSet (other j)) (δ : ℝ≥0∞) (hδ : ∀ j, P (other j) ≤ δ)
    (hind : ∀ j, iIndepSet (Option.elim' (other j) failed) P) :
    P {w | ∃ j, w ∉ failed j ∧ (∀ i < j, w ∈ failed i) ∧ w ∈ other j} ≤ δ := by
  classical
  have hmeas (j : ι) : MeasurableSet (firstSuccess failed j) :=
    (hf j).compl.inter (MeasurableSet.iInter fun i => hf i.val)
  have hdis : Pairwise (Disjoint on firstSuccess failed) := by
    intro i j hij
    change Disjoint (firstSuccess failed i) (firstSuccess failed j)
    rw [Set.disjoint_left]
    intro w hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hi.1 (mem_iInter.mp hj.2 ⟨i, h⟩)
    · exact hj.1 (mem_iInter.mp hi.2 ⟨j, h⟩)
  have hfactor (j : ι) : P (firstSuccess failed j ∩ other j) =
      P (firstSuccess failed j) * P (other j) := by
    let trial := Option.elim' (other j) failed
    let S : Set (Option ι) := range some
    let T : Set (Option ι) := {none}
    have hsep : Disjoint S T := by simp [S, T, disjoint_singleton_right]
    have hm : ∀ i, MeasurableSet (trial i) := by
      intro i
      cases i with
      | none => exact ho j
      | some i => exact hf i
    have hI := (hind j).indep_generateFrom_of_disjoint hm S T hsep
    have hl (i : ι) : MeasurableSet[MeasurableSpace.generateFrom
        {t | ∃ k ∈ S, trial k = t}] (failed i) :=
      MeasurableSpace.measurableSet_generateFrom ⟨some i, ⟨i, rfl⟩, rfl⟩
    have hr : MeasurableSet[MeasurableSpace.generateFrom
        {t | ∃ k ∈ T, trial k = t}] (other j) :=
      MeasurableSpace.measurableSet_generateFrom ⟨none, by simp [T], rfl⟩
    have hfirst : MeasurableSet[MeasurableSpace.generateFrom
        {t | ∃ k ∈ S, trial k = t}] (firstSuccess failed j) :=
      (hl j).compl.inter (MeasurableSet.iInter fun i : {i // i < j} => hl i.val)
    exact (hI.indepSet_of_measurableSet hfirst hr).measure_inter_eq_mul
  have heq : {w | ∃ j, w ∉ failed j ∧ (∀ i < j, w ∈ failed i) ∧ w ∈ other j} =
      ⋃ j, firstSuccess failed j ∩ other j := by
    ext w
    simp only [mem_setOf_eq, mem_iUnion, firstSuccess, mem_inter_iff, mem_compl_iff,
      mem_iInter, Subtype.forall, and_assoc]
  rw [heq]
  calc
    _ ≤ ∑ j, P (firstSuccess failed j ∩ other j) := measure_iUnion_fintype_le P _
    _ ≤ ∑ j, P (firstSuccess failed j) * δ :=
      Finset.sum_le_sum fun j _ => (hfactor j).le.trans (mul_le_mul_left' (hδ j) _)
    _ = (∑ j, P (firstSuccess failed j)) * δ := (Finset.sum_mul _ _ _).symm
    _ = P (⋃ j, firstSuccess failed j) * δ := by
      rw [measure_iUnion hdis hmeas, tsum_fintype]
    _ ≤ 1 * δ := mul_le_mul_right' (prob_le_one) _
    _ = δ := one_mul _

#print axioms first_success_complementary_failure

end GW.LEANFULLB
