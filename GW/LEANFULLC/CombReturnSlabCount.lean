import GW.LEANFULLC.CombReturnJoint
import GW.LEANFULLC.CombReturnSlabIntegral
import GW.LEANH1.Sampling

/-! Ordinary-sample counts at deterministic checkpoint slabs. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open private comb_profile_region_disjoint from GW.LEANFULLC.CombReturnLaw

noncomputable section

/-- A row is counted if its second visit lies in the half-open slab and
its second visit enters the observed likelihood. -/
def combReturnSlab (a b : ℝ) : Set Observation :=
  {o | (visitPair o.1).2 ∈ Ioc a b ∧ o.2 ≠ 0}

theorem measurableSet_combReturnSlab (a b : ℝ) : MeasurableSet (combReturnSlab a b) :=
  ((measurable_snd.comp (visitPair_embedding.measurable.comp measurable_fst))
    measurableSet_Ioc).inter (measurable_snd (measurableSet_singleton (0 : Fin 3)).compl)

private theorem comb_profile_covers_checkpoint {D : CombDesign} {u : ℝ}
    (hu : u ∈ combCheckpointBand) : ∃ i : Fin 3, u ∈ D.profileRegion i := by
  by_cases he : u ∈ D.earlyReturns
  · exact ⟨1, by simpa [CombDesign.profileRegion] using he⟩
  by_cases hl : u ∈ D.lateReturns
  · exact ⟨2, by simpa [CombDesign.profileRegion] using hl⟩
  refine ⟨0, ?_⟩
  have h₀ : u ∈ Icc (3/4 : ℝ) (87/100) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  simp [CombDesign.profileRegion, h₀, he, hl]

private theorem comb_profile_height_lower {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    D.filler ≤ D.profileHeight i := by
  obtain ⟨_, _, hθ, hθ', _, _, _, _, _, hε, _⟩ := h
  unfold CombDesign.profileHeight
  split_ifs
  · exact le_rfl
  · apply (le_div_iff₀ hθ).2
    calc
      D.filler * D.theta ≤ (1/100 : ℝ) * D.theta := mul_le_mul_of_nonneg_right hε hθ.le
      _ ≤ (1/100 : ℝ) * (1/8) := mul_le_mul_of_nonneg_left hθ' (by norm_num)
      _ ≤ 8 := by norm_num

private theorem comb_return_labelled_slab_mass {D : CombDesign} (h : D.allowed)
    (μ : Measure (Schedule 1)) (hμ : μ.map visitPair = D.visitLaw)
    (i : Fin 3) {a b : ℝ} (hband : Ioc a b ⊆ combCheckpointBand) :
    observationLaw μ id (combReturnSlab a b ∩ combReturnRowEvent D i) =
      ENNReal.ofReal (combNonLeftMass D i) * ENNReal.ofReal (D.profileHeight i) *
        volume (Ioc a b ∩ D.profileRegion i) := by
  letI := comb_return_second_finite h i
  letI := comb_return_row_markov h i
  have hj := congrArg (fun ν : Measure (ℝ × (ℝ × Bool)) => ν (Ioc a b ×ˢ univ))
    (comb_return_joint h μ hμ i)
  dsimp only at hj
  have he : combReturnObserved ⁻¹' (Ioc a b ×ˢ (univ : Set (ℝ × Bool))) ∩
      combReturnRowEvent D i = combReturnSlab a b ∩ combReturnRowEvent D i := by
    ext o
    simp only [mem_inter_iff, mem_preimage, combReturnObserved, mem_prod, mem_univ, and_true]
    exact ⟨fun ⟨ha, hb⟩ => ⟨⟨ha, hb.2⟩, hb⟩, fun ⟨ha, hb⟩ => ⟨ha.1, hb⟩⟩
  rw [Measure.map_apply measurable_combReturnObserved (measurableSet_Ioc.prod MeasurableSet.univ),
    Measure.restrict_apply (measurable_combReturnObserved (measurableSet_Ioc.prod MeasurableSet.univ)),
    he, Measure.compProd_apply_prod measurableSet_Ioc MeasurableSet.univ] at hj
  have hregion : (Ioc a b ∩ combReturnSecondBand D i) ∩ D.profileRegion i =
      Ioc a b ∩ D.profileRegion i := by
    ext u
    simp only [combReturnSecondBand, mem_inter_iff]
    exact ⟨fun hu => ⟨hu.1.1, hu.2⟩, fun hu => ⟨⟨hu.1, hband hu.1, hu.2⟩, hu.2⟩⟩
  rw [hj]
  simp only [measure_univ, lintegral_const, one_mul]
  rw [Measure.restrict_apply_univ, combReturnSecondLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioc,
    CombDesign.profileLink, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_Ioc.inter (measurableSet_combReturnSecondBand h i)),
    hregion, mul_assoc]

/-- The mass of a retained row is at least `.44 ε₀` times slab length,
including when the slab meets either family of strips. -/
theorem comb_return_slab_probability {D : CombDesign} (h : D.allowed)
    (μ : Measure (Schedule 1)) (hμ : μ.map visitPair = D.visitLaw)
    {a b : ℝ} (hband : Ioc a b ⊆ combCheckpointBand) :
    ENNReal.ofReal ((44/100 : ℝ)*D.filler*(b-a)) ≤
      observationLaw μ id (combReturnSlab a b) := by
  classical
  let B (i : Fin 3) := Ioc a b ∩ D.profileRegion i
  let A (i : Fin 3) := combReturnSlab a b ∩ combReturnRowEvent D i
  have hB : (⋃ i ∈ (Finset.univ : Finset (Fin 3)), B i) = Ioc a b := by
    ext u
    simp only [mem_iUnion, Finset.mem_univ, exists_const, B, mem_inter_iff]
    exact ⟨fun ⟨_, hu, _⟩ => hu, fun hu => by
      obtain ⟨i, hi⟩ := comb_profile_covers_checkpoint (D := D) (hband hu)
      exact ⟨i, hu, hi⟩⟩
  have hA : (⋃ i ∈ (Finset.univ : Finset (Fin 3)), A i) = combReturnSlab a b := by
    ext o
    simp only [mem_iUnion, Finset.mem_univ, exists_const, A, mem_inter_iff]
    exact ⟨fun ⟨_, ho, _⟩ => ho, fun ho => by
      obtain ⟨i, hi⟩ := comb_profile_covers_checkpoint (D := D) (hband ho.1)
      exact ⟨i, ho, ⟨⟨hband ho.1, hi⟩, ho.2⟩⟩⟩
  have hAsep : PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3))) A := by
    intro i _ j _ hij
    exact Set.disjoint_left.2 fun o hi hj =>
      Set.disjoint_left.1 (comb_profile_region_disjoint h hij) hi.2.1.2 hj.2.1.2
  have hBsep : PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3))) B := by
    intro i _ j _ hij
    exact Set.disjoint_left.2 fun _ hi hj =>
      Set.disjoint_left.1 (comb_profile_region_disjoint h hij) hi.2 hj.2
  have hε := h.2.2.2.2.2.2.2.2.1
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (44/100 : ℝ)*D.filler), ← Real.volume_Ioc,
    ← hB, measure_biUnion_finset hBsep (fun i _ => measurableSet_Ioc.inter (comb_profile_region h i).1),
    Finset.mul_sum, ← hA, measure_biUnion_finset hAsep
      (fun i _ => (measurableSet_combReturnSlab a b).inter (measurableSet_combReturnRowEvent h i))]
  apply Finset.sum_le_sum
  intro i _
  rw [comb_return_labelled_slab_mass h μ hμ i hband, ENNReal.ofReal_mul (by norm_num : 0 ≤ (44/100 : ℝ))]
  exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (comb_non_left_mass h i).1)
    (ENNReal.ofReal_le_ofReal (comb_profile_height_lower h i))) le_rfl

/-- For the ordinary iid sample, the mean count is at least
`.44 ε₀ n` times slab length. -/
theorem comb_return_slab_expected_count {D : CombDesign} (h : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (n : ℕ) {a b : ℝ} (hab : a ≤ b) (hband : Ioc a b ⊆ combCheckpointBand) :
    (44/100 : ℝ)*D.filler*(n : ℝ)*(b-a) ≤
      ∫ w, (∑ i : Fin n, (combReturnSlab a b).indicator (fun _ => (1 : ℝ)) (w i))
        ∂sampleLaw μ id n := by
  letI := observationLaw_probability μ validCDF_id
  letI := sampleLaw_probability μ validCDF_id n
  let A := combReturnSlab a b
  let q := observationLaw μ id
  have hA : MeasurableSet A := measurableSet_combReturnSlab a b
  have hf : Integrable (A.indicator (fun _ : Observation => (1 : ℝ))) q :=
    (integrable_const 1).indicator hA
  have hmap (i : Fin n) := (LEANH1.sample_iid μ n).2 i
  have hmeas (i : Fin n) : Measurable (fun w : Sample n => w i) := measurable_pi_apply i
  have hε := h.2.2.2.2.2.2.2.2.1
  have hp : (44/100 : ℝ)*D.filler*(b-a) ≤ q.real A := by
    have hle := ENNReal.toReal_mono (measure_ne_top q A) (comb_return_slab_probability h μ hμ hband)
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.mpr hab))] at hle
    exact hle
  change _ ≤ ∫ w, ∑ i : Fin n, A.indicator (fun _ => (1 : ℝ)) (w i) ∂sampleLaw μ id n
  have hint (i : Fin n) : Integrable
      (fun w : Sample n => A.indicator (fun _ => (1 : ℝ)) (w i)) (sampleLaw μ id n) := by
    change Integrable (A.indicator (fun _ => (1 : ℝ)) ∘ (fun w : Sample n => w i)) _
    exact Integrable.comp_measurable (by rw [hmap i]; exact hf) (hmeas i)
  rw [integral_finset_sum _ (fun i _ => hint i)]
  have hterm (i : Fin n) : (∫ w, A.indicator (fun _ => (1 : ℝ)) (w i) ∂sampleLaw μ id n) =
      q.real A := by
    change (∫ w, (A.indicator (fun _ => (1 : ℝ)) ∘ (fun w : Sample n => w i)) w
      ∂sampleLaw μ id n) = _
    calc
      _ = ∫ o, A.indicator (fun _ => (1 : ℝ)) o
          ∂((sampleLaw μ id n).map (fun w => w i)) := by
        symm
        exact integral_map (hmeas i).aemeasurable (by rw [hmap i]; exact hf.aestronglyMeasurable)
      _ = _ := by rw [hmap i, integral_indicator hA]; simp [measureReal_def, q]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  convert mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n) using 1; ring

/-- A slab count below half the guaranteed mean has the ordinary-sample
exponential bound, with the lower density of the filler profile. -/
theorem comb_return_slab_low_count {D : CombDesign} (h : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    {n : ℕ} (hn : 0 < n) {a b : ℝ} (hab : a < b) (hband : Ioc a b ⊆ combCheckpointBand) :
    sampleLaw μ id n {w | (∑ i : Fin n,
      (combReturnSlab a b).indicator (fun _ => (1 : ℝ)) (w i)) ≤
        (22/100 : ℝ)*D.filler*(n : ℝ)*(b-a)} ≤
      ENNReal.ofReal (2*Real.exp (-((44/100 : ℝ)*D.filler*(n : ℝ)*(b-a)/100))) := by
  letI := observationLaw_probability μ validCDF_id
  letI := sampleLaw_probability μ validCDF_id n
  let A := combReturnSlab a b
  let p := (observationLaw μ id).real A
  let q := (44/100 : ℝ)*D.filler*(b-a)
  have hA : MeasurableSet A := measurableSet_combReturnSlab a b
  have hε := h.2.2.2.2.2.2.2.2.1
  have hq : 0 < q := mul_pos (mul_pos (by norm_num) hε) (sub_pos.2 hab)
  have hqp : q ≤ p := by
    simpa only [q, p, measureReal_def, ENNReal.toReal_ofReal hq.le] using
      ENNReal.toReal_mono (measure_ne_top (observationLaw μ id) A)
        (comb_return_slab_probability h μ hμ hband)
  have hp₁ : p ≤ 1 := by
    simpa [p] using (measureReal_mono (μ := observationLaw μ id) (subset_univ A))
  have hp (i : Fin n) : (sampleLaw μ id n).real ((fun w : Sample n => w i) ⁻¹' A) = p := by
    rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply i) hA, (LEANH1.sample_iid μ n).2 i]
    rfl
  have htail := comb_return_low_slab_count (μ := sampleLaw μ id n)
    (fun i => measurable_pi_apply i) (LEANH1.sample_iid μ n).1 hA (hq.trans_le hqp) hp₁ hp hn
  have hmul := mul_le_mul_of_nonneg_left hqp (Nat.cast_nonneg n)
  refine (measure_mono ?_).trans (htail.trans ?_)
  · intro w hw
    exact (show (∑ i : Fin n, A.indicator (fun _ => (1 : ℝ)) (w i)) ≤ _ from hw).trans
      (show (22/100 : ℝ)*D.filler*(n : ℝ)*(b-a) ≤ (n : ℝ)*p/2 by dsimp [q] at hmul; linarith)
  · apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 _) (by norm_num)
    dsimp [q] at hmul
    linarith

#print axioms comb_return_slab_probability
#print axioms comb_return_slab_expected_count
#print axioms comb_return_slab_low_count

end

end GW.LEANFULLC
