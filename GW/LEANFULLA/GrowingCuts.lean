import GW.LEANFULLA.RetainedEndpoints
import GW.LEANFULLA.HalvingBridge
import GW.LEANFULLB.MixedComparison
import Mathlib.Order.Interval.Set.Infinite

/-! The auxiliary tail visits can avoid the same cuts as the occupied endpoints. -/

open MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANG1 LEANMIX
open private twoVisits from GW.LEANFULLB.MixedComparison

private def CutsAvoided (cuts : Finset ℝ) (cell : Cell) : Prop :=
  match cell with
  | .inl t => t ∉ cuts
  | .inr (.inl p) => p.1 ∉ cuts ∧ p.2 ∉ cuts
  | .inr (.inr t) => t ∉ cuts

private theorem cut_free_representation (cuts : Finset ℝ) {cell : Cell}
    (hc : cell ∈ legalCells) (hcut : CutsAvoided cuts cell) :
    ∃ o : LEANG1.Observation, reduce o = cell ∧ ∀ j, o.1.val j ∉ cuts := by
  rcases cell with t | (⟨t,v⟩ | v)
  · change t ∈ Ioo (0:ℝ) 1 at hc
    obtain ⟨v,hv,hnew⟩ := ((Set.Ioo_infinite hc.2).diff cuts.finite_toSet).nonempty
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hc.1.trans hv.1,hv.2⟩
    refine ⟨(twoVisits hc hv' hv.1,0),rfl,?_⟩
    intro j
    fin_cases j
    · exact hcut
    · exact hnew
  · change (t,v) ∈ orderedTriangle 0 1 at hc
    have hcut' : t ∉ cuts ∧ v ∉ cuts := hcut
    refine ⟨(twoVisits hc.1 hc.2.1 hc.2.2,1), occupied_middle _ 0, ?_⟩
    intro j
    fin_cases j
    · exact hcut'.1
    · exact hcut'.2
  · change v ∈ Ioo (0:ℝ) 1 at hc
    obtain ⟨t,ht,hnew⟩ := ((Set.Ioo_infinite hc.1).diff cuts.finite_toSet).nonempty
    have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans hc.2⟩
    refine ⟨(twoVisits ht' hc ht.2,2), occupied_last _, ?_⟩
    intro j
    fin_cases j
    · exact hnew
    · exact hcut

/-- Almost every mixed row has a two-visit representation that avoids
all prescribed cuts. The representation supports all maximizing CDFs. -/
theorem mixed_growing_cut_exception {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    (n : ℕ) (cuts : Finset ℝ) :
    LEANG3.Except (cellSampleLaw μ n) 0 (fun cells => (∀ i, cells i ∈ legalCells) →
      ∃ s : LEANG1.Sample n, reduce ∘ s = cells ∧ (∀ i j, (s i).1.val j ∉ cuts) ∧
        ∀ F ∈ maximizingFits reducedLikelihood cells, F ∈ fits s) := by
  apply LEANG3.Except.of_outer
  apply le_of_eq
  rw [← ae_iff]
  filter_upwards [ae_mixed_sample_avoid_cuts hμ n cuts] with cells hc hlegal
  choose s hs hcut using fun i => cut_free_representation cuts (hlegal i) (hc i)
  have hr : reduce ∘ s = cells := funext hs
  refine ⟨s,hr,hcut,?_⟩
  intro F hF
  exact (LEANFULLB.maximizingCDFs_reduce_iff_fits s (mixed_isCDF_iff.mp hF.1)).mp
    (mixed_maximizingCDFs_eq _ ▸ (hr.symm ▸ hF))

#print axioms mixed_growing_cut_exception

end GW.LEANFULLA
