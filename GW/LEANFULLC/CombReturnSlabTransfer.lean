import GW.LEANFULLC.CombReturnSlabTail
import GW.LEANFULLC.CombReturnSampleKernel

/-! Transfer the conditional crossing bound to a fixed rank stratum of the
ordinary sample. -/

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal BigOperators

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open private measurable_combReturnSampleRecord sampleRowKernel_markov sampleRowSecond_finite
  from GW.LEANFULLC.CombReturnSampleKernel

noncomputable section

private theorem measurable_combReturnPrefixProcess_joint {n : ℕ} (D : CombDesign)
    (which : Option (Fin 3)) (label : Fin n → Fin 3) (m : ℕ) :
    Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ × Bool) =>
      combReturnPrefixProcess D which label z.1 m z.2) := by
  have hu (j : Fin n) : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ × Bool) =>
      z.1 j) := (measurable_pi_apply j).comp measurable_fst
  have hw (j : Fin n) : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ × Bool) =>
      z.2 j) := (measurable_pi_apply j).comp measurable_snd
  cases which with
  | none =>
    unfold combReturnPrefixProcess combReturnPrefix
    apply Measurable.abs
    apply Finset.measurable_sum
    intro j _
    split_ifs with hm
    · unfold combReturnScore
      exact Measurable.ite ((hw j).snd (measurableSet_singleton true))
        (measurable_const.div ((hu j).sub (hw j).fst))
        ((measurable_const.div (measurable_const.sub (hu j))).neg)
    · exact measurable_const
  | some i =>
    unfold combReturnPrefixProcess combReturnPrefixDiscrepancy
    apply Measurable.iSup
    intro q
    apply Measurable.abs
    unfold combReturnPrefix combReturnCenteredCut
    apply Finset.measurable_sum
    intro j _
    split_ifs
    · apply ((measurable_combReturnMiddleIndicator q).comp (hw j)).sub
      exact (((combReturnRowKernel D (label j)).measurable_coe
        (measurableSet_Iic.prod (measurableSet_singleton true))).comp (hu j)).ennreal_toReal
    all_goals exact measurable_const

/-- A fixed rank stratum gives a deterministic embedding of the retained
prefix order. Its crossing bound is proportional to the probability
of the stratum. -/
theorem comb_return_slab_rank_stratum {D : CombDesign} (h : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    {n m : ℕ} (label : Fin n → Option (Fin 3)) (e : Fin m ↪ Fin n)
    (i : Fin m → Fin 3) (hi : ∀ j, label (e j) = some (i j))
    {B : Set (Fin n → ℝ)} (hB : MeasurableSet B)
    (hband : ∀ u ∈ B, ∀ j, u (e j) ∈ combCheckpointBand)
    {H : ℕ} (hH : 0 < H) {x : ℝ} (hx : 0 < x) :
    let u (w : Sample n) (j : Fin n) := (combReturnSampleRecord (label j) (w j)).1
    let z (w : Sample n) (j : Fin n) := (combReturnSampleRecord (label j) (w j)).2
    let L : Set (Sample n) := {w | ∀ j, combReturnLabel D (w j) = label j}
    sampleLaw μ id n {w | w ∈ L ∧ u w ∈ B ∧
      ∃ k : Fin (m+1), H ≤ k.val ∧ ∃ which : Option (Fin 3), (k.val : ℝ)*(x/12) ≤
        combReturnPrefixProcess D which i (fun j => u w (e j)) k (fun j => z w (e j))} ≤
      ENNReal.ofReal (240*Real.exp (-((H : ℝ)*x^2/518400))) *
        sampleLaw μ id n {w | w ∈ L ∧ u w ∈ B} := by
  intro u z L
  let A := combReturnLabel D ⁻¹' ({none} : Set (Option (Fin 3)))
  let ν := Measure.pi (fun j => combReturnSampleSecond D μ A (label j))
  let κ (j : Fin n) := (combReturnSampleKernel D (label j)).comap
    (fun v : Fin n → ℝ => v j) (measurable_pi_apply j)
  let K := combReturnPiKernel κ
  letI (j : Fin n) := sampleRowSecond_finite h μ A (label j)
  letI : IsMarkovKernel K := comb_return_pi_kernel_markov κ (fun j => by
    letI := sampleRowKernel_markov h (label j)
    dsimp only [κ]
    infer_instance)
  let P (w : Sample n) := (u w, z w)
  let Y := (Fin n → ℝ) × (Fin n → ℝ × Bool)
  let Q (r : Y) := (fun j => r.1 (e j), fun j => r.2 (e j))
  let E : Set Y := {r | r.1 ∈ B ∧
    ∃ k : Fin (m+1), H ≤ k.val ∧ ∃ which : Option (Fin 3), (k.val : ℝ)*(x/12) ≤
      combReturnPrefixProcess D which i (Q r).1 k (Q r).2}
  have hP : Measurable P := (measurable_pi_iff.2 fun j =>
    (measurable_combReturnSampleRecord (label j)).fst.comp (measurable_pi_apply j)).prodMk
      (measurable_pi_iff.2 fun j =>
        (measurable_combReturnSampleRecord (label j)).snd.comp (measurable_pi_apply j))
  have hQ : Measurable Q := (measurable_pi_iff.2 fun j =>
    (measurable_pi_apply (e j)).comp measurable_fst).prodMk (measurable_pi_iff.2 fun j =>
      (measurable_pi_apply (e j)).comp measurable_snd)
  have hE : MeasurableSet E := by
    apply (measurable_fst hB).inter
    change MeasurableSet {r : Y | ∃ k : Fin (m+1), H ≤ k.val ∧
      ∃ which : Option (Fin 3), (k.val : ℝ)*(x/12) ≤
        combReturnPrefixProcess D which i (Q r).1 k (Q r).2}
    simp only [setOf_exists, setOf_and]
    exact MeasurableSet.iUnion fun k => MeasurableSet.inter (MeasurableSet.const _)
      (MeasurableSet.iUnion fun which => measurableSet_le measurable_const
        ((measurable_combReturnPrefixProcess_joint D which i k).comp hQ))
  have hj : ((sampleLaw μ id n).restrict L).map P = ν.compProd K := by
    rw [show L = _ from comb_return_label_stratum h label]
    exact comb_return_sample_joint h μ hμ label (fun _ => A)
  have hmeasure {S : Set Y} (hS : MeasurableSet S) :
      sampleLaw μ id n {w | w ∈ L ∧ P w ∈ S} = (ν.compProd K) S := by
    rw [← hj, Measure.map_apply hP hS, Measure.restrict_apply (hP hS), inter_comm]
    rfl
  let c := ENNReal.ofReal (240*Real.exp (-((H : ℝ)*x^2/518400)))
  have hbase : {w | w ∈ L ∧ u w ∈ B} = {w | w ∈ L ∧ P w ∈ B ×ˢ univ} := by
    ext w
    simp [P]
  rw [hbase]
  change sampleLaw μ id n {w | w ∈ L ∧ P w ∈ E} ≤
    c * sampleLaw μ id n {w | w ∈ L ∧ P w ∈ B ×ˢ univ}
  rw [hmeasure hE, hmeasure (hB.prod MeasurableSet.univ), Measure.compProd_apply hE,
    Measure.compProd_apply_prod hB MeasurableSet.univ]
  simp only [measure_univ, lintegral_const, one_mul, Measure.restrict_apply_univ]
  calc
    _ ≤ ∫⁻ v, B.indicator (fun _ => c) v ∂ν := by
      apply lintegral_mono
      intro v
      change (K v) (Prod.mk v ⁻¹' E) ≤ _
      by_cases hv : v ∈ B
      · rw [indicator_of_mem hv]
        let J : Set (Fin m → ℝ × Bool) := {p |
          ∃ k : Fin (m+1), H ≤ k.val ∧ ∃ which : Option (Fin 3), (k.val : ℝ)*(x/12) ≤
            combReturnPrefixProcess D which i (fun j => v (e j)) k p}
        have hJ : MeasurableSet J := by
          simp only [J, setOf_exists, setOf_and]
          exact MeasurableSet.iUnion fun k => MeasurableSet.inter (MeasurableSet.const _)
            (MeasurableSet.iUnion fun which => measurableSet_le measurable_const
              (measurable_combReturnPrefixProcess D which i (fun j => v (e j)) k))
        have heq : Prod.mk v ⁻¹' E = (fun r j => r (e j)) ⁻¹' J := by
          ext r
          change (v ∈ B ∧ (fun j => r (e j)) ∈ J) ↔ (fun j => r (e j)) ∈ J
          exact and_iff_right hv
        have hk := comb_return_sorted_kernel h label v e i hi
        change (K v).map (fun w j => w (e j)) = _ at hk
        rw [heq, ← Measure.map_apply (measurable_pi_iff.2 fun j => measurable_pi_apply (e j)) hJ, hk]
        exact comb_return_conditional_slab_tail h i (fun j => v (e j)) (hband v hv) hH hx
      · have heq : Prod.mk v ⁻¹' E = ∅ := by
          ext r
          exact ⟨fun hr => (hv (show (v, r) ∈ E from hr).1).elim,
            fun hr => (Set.not_mem_empty r hr).elim⟩
        rw [heq, measure_empty, indicator_of_not_mem hv]
    _ = _ := by rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ]

/-- Summing bounds proportional to disjoint strata costs only their total
probability, so there is no factor for the number of possible ranks. -/
theorem comb_return_slab_union_strata {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {S E : ι → Set Ω} (hS : ∀ i, MeasurableSet (S i))
    (hdis : Pairwise (Disjoint on S)) {c : ℝ≥0∞} (hE : ∀ i, μ (E i) ≤ c * μ (S i)) :
    μ (⋃ i, E i) ≤ c * μ (⋃ i, S i) := by
  calc
    _ ≤ ∑' i, μ (E i) := measure_iUnion_le _
    _ ≤ ∑' i, c * μ (S i) := ENNReal.tsum_le_tsum hE
    _ = _ := by rw [ENNReal.tsum_mul_left, measure_iUnion hdis hS]

#print axioms comb_return_slab_rank_stratum
#print axioms comb_return_slab_union_strata

end

end GW.LEANFULLC
