import GW.LEANFULLC.CombReturnProduct

/-! A cut and an ordering chosen from the observed visits act on
the conditional product law by selecting distinct coordinates. -/

open MeasureTheory ProbabilityTheory Set

namespace GW.LEANFULLC

noncomputable section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private theorem map_pi_select {n m : ℕ} (ν : Fin n → Measure β)
    [∀ i, IsProbabilityMeasure (ν i)] (e : Fin m ↪ Fin n) :
    (Measure.pi ν).map (fun w j => w (e j)) = Measure.pi (fun j => ν (e j)) := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  let t (i : Fin n) : Set β := if h : ∃ j, e j = i then s (Classical.choose h) else univ
  have ht (j : Fin m) : t (e j) = s j := by
    have he : ∃ k, e k = e j := ⟨j, rfl⟩
    rw [show t (e j) = s (Classical.choose he) by simp [t, he]]
    rw [e.injective (Classical.choose_spec he)]
  have hpre : (fun (w : Fin n → β) j => w (e j)) ⁻¹' univ.pi s = univ.pi t := by
    ext w
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro hw i
      by_cases he : ∃ j, e j = i
      · obtain ⟨j, rfl⟩ := he
        simpa only [ht] using hw j
      · simp [t, he]
    · intro hw j
      simpa only [ht] using hw (e j)
  have hm : Measurable (fun (w : Fin n → β) j => w (e j)) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply (e j)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  calc
    _ = ∏ i ∈ Finset.univ.map e, ν i (t i) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hi
      have he : ¬ ∃ j, e j = i := by
        rintro ⟨j, rfl⟩
        exact hi (Finset.mem_map.2 ⟨j, Finset.mem_univ _, rfl⟩)
      simp [t, he]
    _ = _ := by simp [Finset.prod_map, ht]

/-- For fixed conditioning data, the selected rows remain independent in
any injective order, including order by the second visit and either
direction starting at a fixed cut. -/
theorem comb_return_conditional_reindex {n m : ℕ} (κ : Fin n → Kernel α β)
    (hκ : ∀ i, IsMarkovKernel (κ i)) (a : α) (e : Fin m ↪ Fin n) :
    (combReturnPiKernel κ a).map (fun w j => w (e j)) =
      Measure.pi (fun j => κ (e j) a) := by
  letI (i : Fin n) := hκ i
  rw [comb_return_pi_kernel_apply κ hκ a]
  exact map_pi_select (fun i => κ i a) e

#print axioms comb_return_conditional_reindex

end

end GW.LEANFULLC
