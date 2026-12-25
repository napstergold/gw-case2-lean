import GW.LEANFULLC.CombReturnJoint
import GW.LEANFULLC.CombReturnReindex

/-! The conditioning identity on a finite stratum of the ordinary
sample, with arbitrary recorded events for the discarded rows. -/

open MeasureTheory ProbabilityTheory Set

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open private comb_profile_region_disjoint from GW.LEANFULLC.CombReturnLaw

noncomputable section

def combReturnSampleEvent (D : CombDesign) (inactive : Set Observation) :
    Option (Fin 3) → Set Observation
  | some i => combReturnRowEvent D i
  | none => inactive

def combReturnSampleRecord (label : Option (Fin 3)) (o : Observation) : ℝ × (ℝ × Bool) :=
  ((combReturnObserved o).1,
    match label with
    | some _ => (combReturnObserved o).2
    | none => (0,false))

private theorem measurable_combReturnSampleRecord (label : Option (Fin 3)) :
    Measurable (combReturnSampleRecord label) := by
  cases label
  · exact (measurable_fst.comp measurable_combReturnObserved).prodMk measurable_const
  · exact measurable_combReturnObserved

def combReturnSampleKernel (D : CombDesign) : Option (Fin 3) → Kernel ℝ (ℝ × Bool)
  | some i => combReturnRowKernel D i
  | none => Kernel.deterministic (fun _ => (0,false)) measurable_const

private theorem sampleRowKernel_markov {D : CombDesign} (h : D.allowed)
    (label : Option (Fin 3)) : IsMarkovKernel (combReturnSampleKernel D label) := by
  cases label
  · dsimp [combReturnSampleKernel]
    infer_instance
  · exact comb_return_row_markov h _

def combReturnSampleSecond (D : CombDesign) (μ : Measure (Schedule 1))
    (inactive : Set Observation) : Option (Fin 3) → Measure ℝ
  | some i => combReturnSecondLaw D i
  | none => ((observationLaw μ id).restrict inactive).map
    (fun o => (combReturnObserved o).1)

private theorem sampleRowSecond_finite {D : CombDesign} (h : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (inactive : Set Observation)
    (label : Option (Fin 3)) : IsFiniteMeasure (combReturnSampleSecond D μ inactive label) := by
  cases label
  · letI := observationLaw_probability μ validCDF_id
    dsimp [combReturnSampleSecond]
    infer_instance
  · exact comb_return_second_finite h _

private theorem sample_row_joint {D : CombDesign} (h : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (inactive : Set Observation) (label : Option (Fin 3)) :
    ((observationLaw μ id).restrict (combReturnSampleEvent D inactive label)).map
        (combReturnSampleRecord label) =
      (combReturnSampleSecond D μ inactive label).compProd (combReturnSampleKernel D label) := by
  cases label with
  | some i => exact comb_return_joint h μ hμ i
  | none =>
    letI := observationLaw_probability μ validCDF_id
    let ν := (observationLaw μ id).restrict inactive
    let u : Observation → ℝ := fun o => (combReturnObserved o).1
    let g : ℝ → ℝ × (ℝ × Bool) := fun t => (t,(0,false))
    have hu : Measurable u := measurable_fst.comp measurable_combReturnObserved
    have hg : Measurable g := measurable_id.prodMk measurable_const
    change ν.map (g ∘ u) = (ν.map u).compProd
      (Kernel.deterministic (fun _ => (0,false)) measurable_const)
    rw [← Measure.map_map hg hu]
    ext s hs
    rw [Measure.map_apply hg hs, Measure.compProd_apply hs]
    simp_rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (measurable_prodMk_left hs)]
    exact (lintegral_indicator_one (hg hs)).symm

private theorem map_restricted_rows {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {n : ℕ} (μ : Measure α) [IsFiniteMeasure μ] (A : Fin n → Set α)
    (r : Fin n → α → β) (hr : ∀ j, Measurable (r j)) :
    ((Measure.pi fun _ : Fin n => μ).restrict (univ.pi A)).map (fun a j => r j (a j)) =
      Measure.pi (fun j => (μ.restrict (A j)).map (r j)) := by
  rw [Measure.restrict_pi_pi]
  symm
  apply Measure.pi_eq
  intro s hs
  have hm : Measurable (fun (a : Fin n → α) j => r j (a j)) :=
    measurable_pi_iff.2 fun j => (hr j).comp (measurable_pi_apply j)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  change Measure.pi (fun j => μ.restrict (A j)) (univ.pi fun j => r j ⁻¹' s j) = _
  rw [Measure.pi_pi]
  simp_rw [Measure.map_apply (hr _) (hs _)]

/-- Fix the row labels and retention indicators. On this stratum, the
joint law of all observed second visits and retained latent rows is
a product of the specified kernels given the observed visits.
Discarded rows can have additional recorded events and their
second visits are still included in the observed vector. -/
theorem comb_return_sample_joint {D : CombDesign} (h : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    {n : ℕ} (label : Fin n → Option (Fin 3)) (inactive : Fin n → Set Observation) :
    let A := fun j => combReturnSampleEvent D (inactive j) (label j)
    let v := fun j => combReturnSampleSecond D μ (inactive j) (label j)
    let k := fun j => combReturnSampleKernel D (label j)
    ((sampleLaw μ id n).restrict (univ.pi A)).map
        (fun w => (fun j => (combReturnSampleRecord (label j) (w j)).1,
          fun j => (combReturnSampleRecord (label j) (w j)).2)) =
      (Measure.pi v).compProd (combReturnPiKernel
        (fun j => (k j).comap (fun u : Fin n → ℝ => u j) (measurable_pi_apply j))) := by
  intro A v k
  letI := observationLaw_probability μ validCDF_id
  letI (j : Fin n) := sampleRowSecond_finite h μ (inactive j) (label j)
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ (ℝ × Bool) (Fin n)
  let r := fun j => combReturnSampleRecord (label j)
  have hr j := measurable_combReturnSampleRecord (label j)
  have hm : Measurable (fun (w : Sample n) j => r j (w j)) :=
    measurable_pi_iff.2 fun j => (hr j).comp (measurable_pi_apply j)
  change ((sampleLaw μ id n).restrict (univ.pi A)).map
    (e ∘ (fun w j => r j (w j))) = _
  rw [← Measure.map_map e.measurable hm, sampleLaw, map_restricted_rows _ A r hr]
  simp_rw [show ∀ j, ((observationLaw μ id).restrict (A j)).map (r j) =
    (v j).compProd (k j) from fun j => sample_row_joint h μ hμ (inactive j) (label j)]
  exact comb_return_sample_series v k (fun j => sampleRowKernel_markov h (label j))

private theorem exists_return_row_event_iff {D : CombDesign} (o : Observation) :
    (∃ i, o ∈ combReturnRowEvent D i) ↔
      (visitPair o.1).2 ∈ combCheckpointBand ∧ o.2 ≠ 0 := by
  constructor
  · rintro ⟨_, hi⟩
    exact ⟨hi.1.1, hi.2⟩
  · rintro ⟨hu, hm⟩
    let u := (visitPair o.1).2
    by_cases he : u ∈ D.earlyReturns
    · exact ⟨1, ⟨⟨hu, by simpa [CombDesign.profileRegion] using he⟩, hm⟩⟩
    by_cases hl : u ∈ D.lateReturns
    · exact ⟨2, ⟨⟨hu, by simpa [CombDesign.profileRegion] using hl⟩, hm⟩⟩
    have hs : u ∈ Icc (3/4:ℝ) (87/100) := by
      have hlo : (78/100:ℝ) ≤ u := hu.1
      have hhi : u ≤ (869/1000:ℝ) := hu.2
      exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
    have hf : u ∈ Icc (3/4:ℝ) (87/100) \ (D.earlyReturns ∪ D.lateReturns) :=
      ⟨hs, fun H => H.elim he hl⟩
    exact ⟨0, ⟨⟨hu, by simpa [CombDesign.profileRegion] using hf⟩, hm⟩⟩

/-- The profile label of a retained checkpoint observation. -/
def combReturnLabel (D : CombDesign) (o : Observation) : Option (Fin 3) := by
  classical
  exact if h : ∃ i, o ∈ combReturnRowEvent D i then some (Classical.choose h) else none

theorem comb_return_label_some {D : CombDesign} (h : D.allowed) (o : Observation) (i : Fin 3) :
    combReturnLabel D o = some i ↔ o ∈ combReturnRowEvent D i := by
  classical
  unfold combReturnLabel
  split_ifs with he
  · have hc := Classical.choose_spec he
    constructor
    · intro hi
      rwa [← Option.some.inj hi]
    · intro hi
      congr 1
      by_contra hne
      exact Set.disjoint_left.1 (comb_profile_region_disjoint h hne) hc.1.2 hi.1.2
  · exact ⟨by simp, fun hi => (he ⟨i, hi⟩).elim⟩

theorem comb_return_label_none (D : CombDesign) (o : Observation) :
    combReturnLabel D o = none ↔ ¬ ((visitPair o.1).2 ∈ combCheckpointBand ∧ o.2 ≠ 0) := by
  classical
  rw [← exists_return_row_event_iff (D := D) o]
  unfold combReturnLabel
  split_ifs <;> simp_all

theorem measurable_combReturnLabel {D : CombDesign} (h : D.allowed) :
    @Measurable Observation (Option (Fin 3)) _ ⊤ (combReturnLabel D) := by
  letI : MeasurableSpace (Option (Fin 3)) := ⊤
  apply measurable_to_countable'
  intro label
  cases label with
  | some i =>
    convert measurableSet_combReturnRowEvent h i using 1
    ext o
    exact comb_return_label_some h o i
  | none =>
    have H : combReturnLabel D ⁻¹' {none} = (⋃ i, combReturnRowEvent D i)ᶜ := by
      ext o
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion]
      rw [comb_return_label_none D o, exists_return_row_event_iff]
    rw [H]
    exact (MeasurableSet.iUnion (measurableSet_combReturnRowEvent h)).compl

/-- The sample event in the product-law identity when conditioning on
the actual retention indicators and profile labels. -/
theorem comb_return_label_stratum {D : CombDesign} (h : D.allowed) {n : ℕ}
    (label : Fin n → Option (Fin 3)) :
    {w : Sample n | ∀ j, combReturnLabel D (w j) = label j} =
      univ.pi (fun j => combReturnSampleEvent D (combReturnLabel D ⁻¹' {none}) (label j)) := by
  ext w
  simp only [mem_setOf_eq, mem_univ_pi]
  apply forall_congr'
  intro j
  cases hj : label j with
  | some i => exact comb_return_label_some h (w j) i
  | none => rfl

/-- Applying a conditionally fixed ordering and cut to the latent
coordinates of the sample law leaves the product of the selected
label kernels at the actual second visits. -/
theorem comb_return_sorted_kernel {D : CombDesign} (h : D.allowed) {n m : ℕ}
    (label : Fin n → Option (Fin 3)) (u : Fin n → ℝ) (e : Fin m ↪ Fin n)
    (i : Fin m → Fin 3) (hi : ∀ j, label (e j) = some (i j)) :
    let k := fun j => (combReturnSampleKernel D (label j)).comap
      (fun v : Fin n → ℝ => v j) (measurable_pi_apply j)
    (combReturnPiKernel k u).map (fun w j => w (e j)) =
      Measure.pi (fun j => combReturnRowKernel D (i j) (u (e j))) := by
  intro k
  have hk (j : Fin n) : IsMarkovKernel (k j) := by
    letI := sampleRowKernel_markov h (label j)
    dsimp only [k]
    infer_instance
  rw [comb_return_conditional_reindex k hk u e]
  simp [k, hi, Kernel.comap_apply, combReturnSampleKernel]

#print axioms comb_return_sample_joint
#print axioms comb_return_label_some
#print axioms comb_return_label_none
#print axioms measurable_combReturnLabel
#print axioms comb_return_label_stratum
#print axioms comb_return_sorted_kernel


end

end GW.LEANFULLC
