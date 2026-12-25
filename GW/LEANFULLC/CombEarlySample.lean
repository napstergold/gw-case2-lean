import GW.LEANFULLC.CombEarlyStrips

/-! The labels of the actual likelihood ranks at the five cell cuts. -/

open MeasureTheory Finset

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open private observation_visit_ne from GW.LEANI2.Geometry

noncomputable section

theorem comb_early_cell_endpoints_ae {D : CombDesign}
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (n stage : ℕ) :
    ∀ᵐ w ∂sampleLaw μ id n, ∀ (i : Fin (D.cells stage)) (j : Fin n),
      (visitPair (w j).1).2 ≠ D.center stage i-2*D.stripWidth stage ∧
      (visitPair (w j).1).2 ≠ D.center stage i+D.stripWidth stage := by
  letI := observationLaw_probability μ validCDF_id
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  have hrow := (observation_visit_ne μ hμ 1 (D.center stage i-2*D.stripWidth stage)).and
    (observation_visit_ne μ hμ 1 (D.center stage i+D.stripWidth stage))
  exact (Measure.tendsto_eval_ae_ae
    (μ := fun _ : Fin n => observationLaw μ id) (i := j)).eventually hrow

theorem comb_early_cell_rank_profiles {D : CombDesign} (hD : D.allowed)
    (stage : ℕ) (i : Fin (D.cells stage)) {n : ℕ} (w : Sample n)
    (hend : ∀ j, (visitPair (w j).1).2 ≠ 78/100 ∧ (visitPair (w j).1).2 ≠ 869/1000)
    (hends : ∀ j, (visitPair (w j).1).2 ≠ D.center stage i-2*D.stripWidth stage ∧
      (visitPair (w j).1).2 ≠ D.center stage i+D.stripWidth stage)
    {r : CombReturnSlabRank n}
    (hr : combReturnSlabOrder false 0 (fun j => combReturnLabel D (w j))
      (fun j => (combReturnObserved (w j)).1) r) :
    let s := D.spacing stage
    let d := D.stripWidth stage
    let z := D.center stage i
    let c := combReturnVisitCut w r
    let b := c (z-s/2+s/8)
    let k := c (z-2*d)
    let m := c (z-d)
    let g := c (z+d)
    let l := c (z+2*d)
    (∀ j : Fin r.1.val, j.val ∈ Ico b k → combReturnLabel D (w (r.2 j)) = some 0) ∧
    (∀ j : Fin r.1.val, j.val ∈ Ico k m → combReturnLabel D (w (r.2 j)) = some 1) ∧
    (∀ j : Fin r.1.val, j.val ∈ Ico m g → combReturnLabel D (w (r.2 j)) = some 0) ∧
    (∀ j : Fin r.1.val, j.val ∈ Ico g l → combReturnLabel D (w (r.2 j)) = some 2) := by
  intro s d z c b k m g l
  have hR := hr.1.trans (comb_return_likelihood_rows D w hend)
  have hlab (p : Fin 3) (j : Fin r.1.val) {a b : ℝ} (hj : j.val ∈ Ico (c a) (c b))
      (hp : (visitPair (w (r.2 j)).1).2 ∈ Set.Ioc a b →
        (visitPair (w (r.2 j)).1).2 ∈ D.profileRegion p) :
      combReturnLabel D (w (r.2 j)) = some p := by
    have hrow := Set.mem_range_self (f := r.2) j
    rw [hR] at hrow
    have hU := ((comb_return_visit_stretch_mem D w hr a b j.val).1 hj).2
    rw [combReturnRankVisit, dif_pos j.isLt] at hU
    exact (comb_return_label_some hD _ _).2
      ⟨⟨⟨hrow.1.1.le,hrow.1.2.le⟩,hp hU⟩,hrow.2⟩
  have hp (j : Fin r.1.val) := comb_early_cell_visit_profiles hD stage i
    (hends (r.2 j)).1 (hends (r.2 j)).2
  exact ⟨fun j hj => hlab 0 j hj (hp j).1,
    fun j hj => hlab 1 j hj (hp j).2.1,
    fun j hj => hlab 0 j hj (hp j).2.2.1,
    fun j hj => hlab 2 j hj (hp j).2.2.2⟩

#print axioms comb_early_cell_endpoints_ae
#print axioms comb_early_cell_rank_profiles

end

end GW.LEANFULLC
