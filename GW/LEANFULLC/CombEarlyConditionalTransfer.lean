import GW.LEANFULLC.CombReturnSlabTransfer

/-! Integrating uniform conditional event bounds over a fixed
label and rank stratum of the marked sample. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open private measurable_combReturnSampleRecord sampleRowKernel_markov sampleRowSecond_finite
  from GW.LEANFULLC.CombReturnSampleKernel

noncomputable section

/-- The probability cost on a stratum is the conditional bound times
the probability of the stratum, for any measurable joint failure event. -/
theorem comb_early_conditional_transfer {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    {n m : ℕ} (label : Fin n → Option (Fin 3)) (e : Fin m ↪ Fin n)
    (i : Fin m → Fin 3) (hi : ∀ j, label (e j) = some (i j))
    {B : Set (Fin n → ℝ)} (hB : MeasurableSet B)
    {E : Set ((Fin n → ℝ) × (Fin m → ℝ × Bool))} (hE : MeasurableSet E)
    {p : ℝ≥0∞}
    (hcond : ∀ v ∈ B, (Measure.pi fun j => combReturnRowKernel D (i j) (v (e j)))
      (Prod.mk v ⁻¹' E) ≤ p) :
    let u (w : Sample n) (j : Fin n) := (combReturnSampleRecord (label j) (w j)).1
    let z (w : Sample n) (j : Fin m) := (combReturnSampleRecord (label (e j)) (w (e j))).2
    let L : Set (Sample n) := {w | ∀ j, combReturnLabel D (w j) = label j}
    sampleLaw μ id n {w | w ∈ L ∧ u w ∈ B ∧ (u w,z w) ∈ E} ≤
      p * sampleLaw μ id n {w | w ∈ L ∧ u w ∈ B} := by
  classical
  intro u z L
  let A := combReturnLabel D ⁻¹' ({none} : Set (Option (Fin 3)))
  let ν := Measure.pi (fun j => combReturnSampleSecond D μ A (label j))
  let κ (j : Fin n) := (combReturnSampleKernel D (label j)).comap
    (fun v : Fin n → ℝ => v j) (measurable_pi_apply j)
  let K := combReturnPiKernel κ
  letI (j : Fin n) := sampleRowSecond_finite hD μ A (label j)
  letI : IsMarkovKernel K := comb_return_pi_kernel_markov κ (fun j => by
    letI := sampleRowKernel_markov hD (label j)
    dsimp only [κ]
    infer_instance)
  let P (w : Sample n) := (u w, fun j => (combReturnSampleRecord (label j) (w j)).2)
  let Q (v : (Fin n → ℝ) × (Fin n → ℝ × Bool)) := (v.1,fun j => v.2 (e j))
  let J := (B ×ˢ (univ : Set (Fin n → ℝ × Bool))) ∩ Q ⁻¹' E
  have hP : Measurable P := (measurable_pi_iff.2 fun j =>
    (measurable_combReturnSampleRecord (label j)).fst.comp (measurable_pi_apply j)).prodMk
      (measurable_pi_iff.2 fun j =>
        (measurable_combReturnSampleRecord (label j)).snd.comp (measurable_pi_apply j))
  have hQ : Measurable Q := measurable_fst.prodMk
    (measurable_pi_iff.2 fun j => (measurable_pi_apply (e j)).comp measurable_snd)
  have hJ : MeasurableSet J := (hB.prod MeasurableSet.univ).inter (hQ hE)
  have hj : ((sampleLaw μ id n).restrict L).map P = ν.compProd K := by
    rw [show L = _ from comb_return_label_stratum hD label]
    exact comb_return_sample_joint hD μ hμ label (fun _ => A)
  have hmeasure {S : Set ((Fin n → ℝ) × (Fin n → ℝ × Bool))} (hS : MeasurableSet S) :
      sampleLaw μ id n {w | w ∈ L ∧ P w ∈ S} = (ν.compProd K) S := by
    rw [← hj, Measure.map_apply hP hS, Measure.restrict_apply (hP hS), inter_comm]
    rfl
  have hbase : {w | w ∈ L ∧ u w ∈ B} = {w | w ∈ L ∧ P w ∈ B ×ˢ univ} := by
    ext w
    simp [P]
  have hevent : {w | w ∈ L ∧ u w ∈ B ∧ (u w,z w) ∈ E} = {w | w ∈ L ∧ P w ∈ J} := by
    ext w
    simp [J,P,Q,z]
  rw [hbase,hevent,hmeasure hJ,hmeasure (hB.prod MeasurableSet.univ),Measure.compProd_apply hJ,
    Measure.compProd_apply_prod hB MeasurableSet.univ]
  simp only [measure_univ, lintegral_const, one_mul, Measure.restrict_apply_univ]
  calc
    _ ≤ ∫⁻ v, B.indicator (fun _ => p) v ∂ν := by
      apply lintegral_mono
      intro v
      change (K v) (Prod.mk v ⁻¹' J) ≤ _
      by_cases hv : v ∈ B
      · rw [indicator_of_mem hv]
        have heq : Prod.mk v ⁻¹' J = (fun (w : Fin n → ℝ × Bool) j => w (e j)) ⁻¹'
            (Prod.mk v ⁻¹' E) := by
          ext w
          simp [J,Q,hv]
        have hk := comb_return_sorted_kernel hD label v e i hi
        change (K v).map (fun w j => w (e j)) = _ at hk
        rw [heq,← Measure.map_apply (measurable_pi_iff.2 fun j => measurable_pi_apply (e j))
          (measurable_prodMk_left hE),hk]
        exact hcond v hv
      · have heq : Prod.mk v ⁻¹' J = ∅ := by
          ext w
          simp [J,hv]
        rw [heq,measure_empty,indicator_of_not_mem hv]
    _ = _ := by rw [lintegral_indicator hB,lintegral_const,Measure.restrict_apply_univ]

#print axioms comb_early_conditional_transfer

end

end GW.LEANFULLC
