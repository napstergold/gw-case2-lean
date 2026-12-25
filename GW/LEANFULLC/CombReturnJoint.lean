import GW.LEANFULLC.CombReturnKernel

/-! The restricted ordinary observation law and its conditional
first-visit and mark kernel. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open private conditionalWeight measurable_conditionalWeight from GW.LEANFULLC.CombReturnKernel

noncomputable section

def combReturnSecondBand (D : CombDesign) (i : Fin 3) : Set ℝ :=
  combCheckpointBand ∩ D.profileRegion i

theorem measurableSet_combReturnSecondBand {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    MeasurableSet (combReturnSecondBand D i) :=
  measurableSet_Icc.inter (comb_profile_region h i).1

/-- A specified label, with the second visit in the checkpoint band and
the observed mark either middle or right. -/
def combReturnRowEvent (D : CombDesign) (i : Fin 3) : Set Observation :=
  {o | (visitPair o.1).2 ∈ combReturnSecondBand D i ∧ o.2 ≠ 0}

def combReturnObserved (o : Observation) : ℝ × (ℝ × Bool) :=
  ((visitPair o.1).2, (visitPair o.1).1, decide (o.2 = 1))

private theorem measurable_return_mark :
    Measurable (fun m : Fin 3 => decide (m = 1)) :=
  measurable_of_countable _

theorem measurable_combReturnObserved : Measurable combReturnObserved := by
  have hv := visitPair_embedding.measurable.comp
    (measurable_fst : Measurable (Prod.fst : Observation → Schedule 1))
  exact (measurable_snd.comp hv).prodMk
    ((measurable_fst.comp hv).prodMk (measurable_return_mark.comp measurable_snd))

theorem measurableSet_combReturnRowEvent {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    MeasurableSet (combReturnRowEvent D i) :=
  ((measurable_snd.comp (visitPair_embedding.measurable.comp measurable_fst))
    (measurableSet_combReturnSecondBand h i)).inter
    (measurable_snd (measurableSet_singleton (0 : Fin 3)).compl)

def combReturnSecondLaw (D : CombDesign) (i : Fin 3) : Measure ℝ :=
  ENNReal.ofReal (combNonLeftMass D i) • (D.profileLink i).restrict (combReturnSecondBand D i)

theorem comb_return_second_finite {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    IsFiniteMeasure (combReturnSecondLaw D i) := by
  letI := comb_profile_finite h i
  unfold combReturnSecondLaw
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- Disintegration of the retained, labelled row, under the actual
model, over its observed second visit. -/
theorem comb_return_joint {D : CombDesign} (h : D.allowed)
    (μ : Measure (Schedule 1)) (hμ : μ.map visitPair = D.visitLaw) (i : Fin 3) :
    ((observationLaw μ id).restrict (combReturnRowEvent D i)).map combReturnObserved =
      (combReturnSecondLaw D i).compProd (combReturnRowKernel D i) := by
  letI := comb_non_left_first_probability h i
  letI := comb_profile_finite h i
  letI := comb_return_second_finite h i
  letI := comb_return_row_markov h i
  ext s hs
  let B := combReturnSecondBand D i
  let γ := D.profileLink i
  let ν := combNonLeftFirst D i
  let Z := ENNReal.ofReal (combNonLeftMass D i)
  let A (b : Bool) := (fun z : ℝ × ℝ => (z.2,(z.1,b))) ⁻¹' s
  let f (b : Bool) := (A b).indicator (conditionalWeight b)
  have hB : MeasurableSet B := measurableSet_combReturnSecondBand h i
  have hA (b : Bool) : MeasurableSet (A b) :=
    (measurable_snd.prodMk (measurable_fst.prodMk measurable_const)) hs
  have hf (b : Bool) : Measurable (f b) :=
    (measurable_conditionalWeight b).indicator (hA b)
  let R (b : Bool) := LEANH1.marked (if b then 1 else 2) (A b ∩ Prod.snd ⁻¹' B)
  have hR (b : Bool) : MeasurableSet (R b) :=
    LEANH1.measurableSet_marked ((hA b).inter (measurable_snd hB))
  have hjoin : (combReturnObserved ⁻¹' s) ∩ combReturnRowEvent D i = R true ∪ R false := by
    ext o
    have hm : o.2 = 0 ∨ o.2 = 1 ∨ o.2 = 2 := by
      have hb := o.2.isLt
      rcases (show o.2.val = 0 ∨ o.2.val = 1 ∨ o.2.val = 2 by omega) with h0 | h1 | h2
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Fin.ext h2))
    rcases hm with hm | hm | hm <;>
      simp [R, A, B, LEANH1.marked, combReturnObserved, combReturnRowEvent, hm]
  have hdis : Disjoint (R true) (R false) := Set.disjoint_left.2 fun o ho ho' => by
    have h1 : o.2 = 1 := ho.1
    have h2 : o.2 = 2 := ho'.1
    exact (show (1 : Fin 3) ≠ 2 by decide) (h1.symm.trans h2)
  have hpieces (b : Bool) :
      observationLaw μ id (R b) = Z * ∫⁻ u in B, ∫⁻ x, f b (x,u) ∂ν ∂γ := by
    have hAB := (hA b).inter (measurable_snd hB)
    let w (z : ℝ × ℝ) := ENNReal.ofReal (if b then z.2-z.1 else 1-z.2)
    let Q := ((combCoreLaw i).withDensity (ENNReal.ofReal ∘ D.peakAt i)).prod γ
    have hm : observationLaw μ id (R b) = Q.withDensity w (A b ∩ Prod.snd ⁻¹' B) := by
      dsimp only [R]
      rw [comb_checkpoint_marked_probability h μ hμ i _ hAB inter_subset_right,
        withDensity_apply _ hAB]
      cases b <;> rfl
    rw [hm, show Q.withDensity w = ((Z • ν).prod γ).withDensity (conditionalWeight b) from
      comb_profile_mark_factor h i b, withDensity_apply _ hAB, ← lintegral_indicator hAB]
    rw [lintegral_prod_symm' _ ((measurable_conditionalWeight b).indicator hAB)]
    simp_rw [lintegral_smul_measure, smul_eq_mul]
    rw [← lintegral_indicator hB, ← lintegral_const_mul Z
      (((hf b).lintegral_prod_left').indicator hB)]
    apply lintegral_congr
    intro u
    by_cases hu : u ∈ B
    · rw [indicator_of_mem hu]
      apply congrArg (Z * ·)
      apply lintegral_congr
      intro x
      by_cases hx : (x,u) ∈ A b
      · rw [indicator_of_mem (show (x,u) ∈ A b ∩ Prod.snd ⁻¹' B from ⟨hx,hu⟩)]
        exact (indicator_of_mem hx _).symm
      · rw [indicator_of_not_mem (show (x,u) ∉ A b ∩ Prod.snd ⁻¹' B from fun H => hx H.1)]
        exact (indicator_of_not_mem hx _).symm
    · rw [indicator_of_not_mem hu]
      have hz : (∫⁻ x, (A b ∩ Prod.snd ⁻¹' B).indicator (conditionalWeight b) (x,u) ∂ν) =
          ∫⁻ _ : ℝ, 0 ∂ν := by
        apply lintegral_congr
        intro x
        exact indicator_of_not_mem (show (x,u) ∉ A b ∩ Prod.snd ⁻¹' B from fun H => hu H.2) _
      rw [hz, lintegral_zero, mul_zero]
  rw [Measure.map_apply measurable_combReturnObserved hs,
    Measure.restrict_apply (measurable_combReturnObserved hs), hjoin, measure_union hdis (hR false),
    hpieces true, hpieces false, ← mul_add, Measure.compProd_apply hs]
  change _ = ∫⁻ u, combReturnRowKernel D i u (Prod.mk u ⁻¹' s) ∂(Z • γ.restrict B)
  rw [lintegral_smul_measure, smul_eq_mul, ← lintegral_add_left ((hf true).lintegral_prod_left')]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := γ) hB] with u hu
  rw [comb_return_row_apply h i hu.1 (measurable_prodMk_left hs)]
  have hsec (b : Bool) : MeasurableSet ((fun x => (x,b)) ⁻¹' (Prod.mk u ⁻¹' s)) :=
    (measurable_id.prodMk (measurable_const (a := u))) (hA b)
  rw [← lintegral_indicator (hsec true), ← lintegral_indicator (hsec false)]
  rfl

#print axioms comb_return_joint

end

end GW.LEANFULLC
