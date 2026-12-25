import GW.LEANFULLC.CombNormalization
import GW.LEANJ4A.Rectangle
import GW.LEANC3.Score

/-! The rectangle event can distinguish visits to the current early
teeth as required in (S10.15). -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANH1 LEANMIX
open private fitted_threshold_interval from GW.LEANC3.Score

noncomputable section

def combCurrentEarly (D : CombDesign) (j : ℕ) : Set ℝ :=
  ⋃ i : Fin (D.cells j),
    Icc (D.center j i-2*D.stripWidth j) (D.center j i-D.stripWidth j)

private theorem measurableSet_combCurrentEarly (D : CombDesign) (j : ℕ) :
    MeasurableSet (combCurrentEarly D j) :=
  MeasurableSet.iUnion fun _ => measurableSet_Icc

private def earlyTagEquiv : (Fin 3 × Bool) ≃ Fin 6 :=
  (Fintype.equivFin _).trans (finCongr (by simp))

def combEarlyTagged (D : CombDesign) (j : ℕ) (o : Observation) : Fin 6 × (ℝ × ℝ) := by
  classical
  exact (earlyTagEquiv (o.2, if (visitPair o.1).2 ∈ combCurrentEarly D j then true else false),
    visitPair o.1)

def combEarlyStageTag (i : Fin 3) : Fin 6 := earlyTagEquiv (i,true)

theorem comb_early_stage_tag_iff (D : CombDesign) (j : ℕ) (o : Observation) (i : Fin 3) :
    (combEarlyTagged D j o).1 = combEarlyStageTag i ↔
      o.2 = i ∧ (visitPair o.1).2 ∈ combCurrentEarly D j := by
  classical
  simp [combEarlyTagged,combEarlyStageTag,Prod.mk.injEq]

theorem comb_early_fitted_threshold_rectangle (D : CombDesign) (j : ℕ) (i : Fin 3)
    {F : ℝ → ℝ} (hF : Monotone F) (t u : ℝ) :
    ∃ R : LEANEMP2.TaggedRectangle 6, ∀ o : Observation,
      combEarlyTagged D j o ∈ R.event ↔
        (o.2 = i ∧ (visitPair o.1).2 ∈ combCurrentEarly D j) ∧
        t ≤ F (visitPair o.1).1 ∧ u ≤ F (visitPair o.1).2 := by
  obtain ⟨a,ha,hai,hae⟩ := fitted_threshold_interval hF t
  obtain ⟨b,hb,hbi,hbe⟩ := fitted_threshold_interval hF u
  let A := {x ∈ Icc a 1 | t ≤ F x}
  let B := {x ∈ Icc b 1 | u ≤ F x}
  have hA : MeasurableSet A := measurableSet_Icc.inter (measurableSet_le measurable_const hF.measurable)
  have hB : MeasurableSet B := measurableSet_Icc.inter (measurableSet_le measurable_const hF.measurable)
  have h₁ : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨⟨combEarlyStageTag i,a,1,b,1,ha,h₁,hb,h₁,A ×ˢ B,hA.prod hB,
    Set.prod_mono hai hbi,Set.prod_mono (fun _ h => h.1) (fun _ h => h.1)⟩,?_⟩
  intro o
  change ((combEarlyTagged D j o).1 = combEarlyStageTag i ∧
    (visitPair o.1).1 ∈ A ∧ (visitPair o.1).2 ∈ B) ↔ _
  rw [comb_early_stage_tag_iff]
  exact and_congr Iff.rfl (and_congr (hae _ (o.1.property.2 0)).symm
    (hbe _ (o.1.property.2 1)).symm)

private theorem measurable_combEarlyTagged (D : CombDesign) (j : ℕ) :
    Measurable (combEarlyTagged D j) := by
  classical
  have hv : Measurable (fun o : Observation => visitPair o.1) :=
    visitPair_embedding.measurable.comp measurable_fst
  have hb : Measurable (fun o : Observation =>
      if (visitPair o.1).2 ∈ combCurrentEarly D j then true else false) :=
    Measurable.ite (hv.snd (measurableSet_combCurrentEarly D j)) measurable_const measurable_const
  exact ((measurable_of_finite earlyTagEquiv).comp (measurable_snd.prodMk hb)).prodMk hv

set_option maxHeartbeats 1200000 in
theorem comb_early_labelled_rectangle_exception {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (j : ℕ) {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, D.density p ≤ M)
    (hlarge : 8*M ≤ (D.n j:ℝ)^3) :
    let n := D.n j
    let tag := combEarlyTagged D j
    let P := (observationLaw μ id).map tag
    let u := 20*Real.log ((n:ℝ)+1)
    LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal (24/((n:ℝ)+1)^4))
      (fun w => ∀ R : LEANEMP2.TaggedRectangle 6,
        |(∑ i, R.event.indicator (fun _ => (1:ℝ)) (tag (w i))) - n*P.real R.event| ≤
          2*Real.sqrt (n*P.real R.event*u)+5*u) := by
  intro n tag P u
  have ht : Measurable tag := measurable_combEarlyTagged D j
  letI := observationLaw_probability μ validCDF_id
  letI := sampleLaw_probability μ validCDF_id n
  letI : IsProbabilityMeasure P := isProbabilityMeasure_map ht.aemeasurable
  have hiid := LEANH1.sample_iid μ n
  have hreal (i : Fin 6) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
      P.real ({i} ×ˢ A) ≤ (observationLaw μ id).real (marked (earlyTagEquiv.symm i).1 A) := by
    unfold Measure.real
    rw [Measure.map_apply ht ((measurableSet_singleton _).prod hA)]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    rintro o ⟨ho, hA'⟩
    have hi := Set.mem_singleton_iff.1 ho
    change earlyTagEquiv _ = i at hi
    have hm := congrArg (fun k => (earlyTagEquiv.symm k).1) hi
    simp only [earlyTagEquiv.symm_apply_apply, Prod.fst] at hm
    exact ⟨hm, hA'⟩
  have he := LEANG3.rectangle_exception (P := P)
    (sample := fun (i : Fin n) (w : Sample n) => tag (w i))
    (fun _ => ht.comp (measurable_pi_apply _))
    (hiid.1.comp (fun _ => tag) (fun _ => ht))
    (fun i => by
      change Measure.map (tag ∘ fun w : Sample n => w i) (sampleLaw μ id n) = P
      rw [← Measure.map_map ht (measurable_pi_apply i), hiid.2 i])
    (comb_stage_positive hD j).2 M hM₀ hlarge
    (fun i _ _ hab => (hreal i (measurableSet_Icc.prod MeasurableSet.univ)).trans
      (LEANJ4A.compact_marked_strip μ (comb_density_measurable hD) hμ hM₀ hM _ hab).1)
    (fun i _ _ hab => (hreal i (MeasurableSet.univ.prod measurableSet_Icc)).trans
      (LEANJ4A.compact_marked_strip μ (comb_density_measurable hD) hμ hM₀ hM _ hab).2)
  norm_num only [Nat.cast_ofNat, show (4:ℝ)*6 = 24 by norm_num] at he
  exact he

#print axioms comb_early_labelled_rectangle_exception
#print axioms comb_early_stage_tag_iff
#print axioms comb_early_fitted_threshold_rectangle

end

end GW.LEANFULLC
