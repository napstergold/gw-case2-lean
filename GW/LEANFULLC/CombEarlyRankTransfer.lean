import GW.LEANFULLC.CombEarlyConditionalTransfer
import GW.LEANFULLC.CombReturnSlabEvent

/-! A conditional estimate can be used on each realized rank stratum.
The sublevel set of the conditional probability is measurable. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open private slabLabel slabOrderStratum measurableSet_slabOrderStratum_preimage
  from GW.LEANFULLC.CombReturnSlabEvent

noncomputable section

private theorem measurable_comb_ranked_probability {D : CombDesign}
    (hD : D.allowed) {n m : ℕ} (label : Fin m → Fin 3) (e : Fin m ↪ Fin n)
    {E : Set ((Fin n → ℝ) × (Fin m → ℝ × Bool))} (hE : MeasurableSet E) :
    Measurable (fun v : Fin n → ℝ =>
      (Measure.pi fun j => combReturnRowKernel D (label j) (v (e j))) (Prod.mk v ⁻¹' E)) := by
  let κ (j : Fin m) := (combReturnRowKernel D (label j)).comap
    (fun v : Fin n → ℝ => v (e j)) (measurable_pi_apply (e j))
  letI (j : Fin m) := comb_return_row_markov hD (label j)
  have hκ (j : Fin m) : IsMarkovKernel (κ j) := by dsimp only [κ]; infer_instance
  haveI := comb_return_pi_kernel_markov κ hκ
  have h (v : Fin n → ℝ) : combReturnPiKernel κ v =
      Measure.pi (fun j => combReturnRowKernel D (label j) (v (e j))) :=
    comb_return_pi_kernel_apply κ hκ v
  simpa only [h] using Kernel.measurable_kernel_prodMk_left (κ := combReturnPiKernel κ) hE

set_option maxHeartbeats 900000 in
/-- Bound a rank-dependent failure event on the original sample. The
conditional probability bound need only hold for visits that actually
occur on the designated good event. -/
theorem comb_early_rank_transfer {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    {n : ℕ} (good : Sample n → Prop)
    (E : (Fin n → Option (Fin 3)) → (r : CombReturnSlabRank n) →
      Set ((Fin n → ℝ) × (Fin r.1.val → ℝ × Bool)))
    (hE : ∀ l r, MeasurableSet (E l r)) {p : ℝ≥0∞}
    (hcond : ∀ w, good w → ∀ l r, w ∈ slabOrderStratum D false 0 l r →
      let v (j : Fin n) := (combReturnObserved (w j)).1
      (Measure.pi fun j => combReturnRowKernel D (slabLabel l r j) (v (r.2 j)))
        (Prod.mk v ⁻¹' E l r) ≤ p) :
    sampleLaw μ id n {w | good w ∧ ∃ l r, w ∈ slabOrderStratum D false 0 l r ∧
      ((fun j => (combReturnObserved (w j)).1),
        fun j => (combReturnObserved (w (r.2 j))).2) ∈ E l r} ≤ p := by
  classical
  let ι := (Fin n → Option (Fin 3)) × CombReturnSlabRank n
  let S (a : ι) := slabOrderStratum D false 0 a.1 a.2
  let Q (a : ι) : Set (Sample n) := {w | good w ∧ w ∈ S a ∧
    ((fun j => (combReturnObserved (w j)).1),
        fun j => (combReturnObserved (w (a.2.2 j))).2) ∈ E a.1 a.2}
  have hS (a : ι) : MeasurableSet (S a) :=
    measurableSet_slabOrderStratum_preimage hD false measurable_const measurable_id a.1 a.2
  have hdis : Pairwise (Disjoint on S) := by
    rintro ⟨l, r⟩ ⟨l', r'⟩ hne
    apply Set.disjoint_left.2
    intro w hw hw'
    have eq : l = l' := funext fun j => (hw.1 j).symm.trans (hw'.1 j)
    subst l'
    exact hne (Prod.ext rfl (comb_return_slab_order_unique hw.2 hw'.2))
  have hQ (a : ι) : sampleLaw μ id n (Q a) ≤ p * sampleLaw μ id n (S a) := by
    obtain ⟨l,r⟩ := a
    let P (v : Fin n → ℝ) :=
      (Measure.pi fun j => combReturnRowKernel D (slabLabel l r j) (v (r.2 j)))
        (Prod.mk v ⁻¹' E l r)
    let B : Set (Fin n → ℝ) := {v | combReturnSlabOrder false 0 l v r ∧ P v ≤ p}
    have hm : Measurable P := measurable_comb_ranked_probability hD (slabLabel l r) r.2 (hE l r)
    have hB : MeasurableSet B :=
      ((measurable_const.prodMk measurable_id) (measurableSet_combReturnSlabOrder false l r)).inter
        (measurableSet_le hm measurable_const)
    by_cases hl : ∀ j : Fin r.1.val, l (r.2 j) = some (slabLabel l r j)
    · have hz (w : Sample n) (j : Fin r.1.val) :
          (combReturnSampleRecord (l (r.2 j)) (w (r.2 j))).2 =
            (combReturnObserved (w (r.2 j))).2 := by rw [hl j]; rfl
      have hv (w : Sample n) (j : Fin n) :
          (combReturnSampleRecord (l j) (w j)).1 = (combReturnObserved (w j)).1 := rfl
      have ht := comb_early_conditional_transfer hD μ hμ l r.2 (slabLabel l r) hl
        hB (hE l r) (fun _ hv => hv.2)
      simp only [hv, hz] at ht
      refine (measure_mono ?_).trans (ht.trans (mul_le_mul_left' (measure_mono ?_) p))
      · rintro w ⟨hg, hs, hfail⟩
        exact ⟨hs.1, ⟨hs.2, hcond w hg l r hs⟩, hfail⟩
      · rintro w ⟨hl', hb⟩
        exact ⟨hl', hb.1⟩
    · have he : S (l,r) = ∅ := by
        apply Set.subset_empty_iff.1
        intro w hw
        exfalso
        apply hl
        intro j
        have hr := hw.2.1 ▸ mem_range_self j
        have hs : (l (r.2 j)).isSome := hr.1
        cases hj : l (r.2 j) with
        | none => simp [hj] at hs
        | some i => simp [slabLabel, hj]
      simp [Q, he]
  letI := sampleLaw_probability μ validCDF_id n
  refine (measure_mono (t := ⋃ a, Q a) ?_).trans ((comb_return_slab_union_strata hS hdis hQ).trans ?_)
  · rintro w ⟨hg,l,r,hs,he⟩
    exact mem_iUnion.2 ⟨(l,r),hg,hs,he⟩
  · exact (mul_le_mul_left' (measure_mono (subset_univ (⋃ a, S a))) p).trans_eq
      (by rw [measure_univ, mul_one])

#print axioms comb_early_rank_transfer

end

end GW.LEANFULLC
