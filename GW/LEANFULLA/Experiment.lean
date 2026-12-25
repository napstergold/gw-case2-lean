import GW.LEANFULLA.Bridge
import Mathlib.Order.Interval.Finset.Fin

/-! The cell probabilities follow from the original event-time experiment. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

def observedRank {a b : ℝ} {m : ℕ} (s : OriginalSchedule a b m) (x : ℝ) :
    Fin (m + 2) := (observe ⟨m, s⟩ x).2.2

/-- The number of visits strictly before the event is at most the index
of a visit exactly when the event is at or before that visit. -/
private theorem rank_le_iff {a b : ℝ} {m : ℕ} (s : OriginalSchedule a b m)
    (x : ℝ) (i : Fin (m + 1)) : (observedRank s x).val ≤ i.val ↔ x ≤ s.val i := by
  change (Finset.univ.filter fun j => s.val j < x).card ≤ i.val ↔ x ≤ s.val i
  constructor
  · contrapose!
    intro hx
    have hsubset : Finset.Iic i ⊆ Finset.univ.filter (fun j => s.val j < x) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (s.property.1.monotone (Finset.mem_Iic.mp hj)).trans_lt hx⟩
    have hcard := Finset.card_le_card hsubset
    rw [Fin.card_Iic] at hcard
    omega
  · intro hx
    have hsubset : Finset.univ.filter (fun j => s.val j < x) ⊆ Finset.Iio i := by
      intro j hj
      exact Finset.mem_Iio.mpr ((s.property.1.lt_iff_lt).mp
        ((Finset.mem_filter.mp hj).2.trans_le hx))
    simpa only [Fin.card_Iio] using Finset.card_le_card hsubset

private theorem leftRank_iff {a b : ℝ} {m : ℕ} (s : OriginalSchedule a b m) (x : ℝ) :
    observedRank s x = 0 ↔ x ≤ s.val 0 := by
  rw [← rank_le_iff s x 0]
  constructor
  · intro he
    rw [he]
    exact le_rfl
  · intro hx
    apply Fin.ext
    exact Nat.le_zero.mp hx

private theorem rightRank_iff {a b : ℝ} {m : ℕ} (s : OriginalSchedule a b m) (x : ℝ) :
    observedRank s x = (Fin.last m).succ ↔ s.val (Fin.last m) < x := by
  rw [← not_le, ← rank_le_iff s x (Fin.last m)]
  have h := (observedRank s x).isLt
  constructor
  · intro he
    rw [he]
    change ¬m + 1 ≤ m
    omega
  · intro hn
    apply Fin.ext
    change (observedRank s x).val = m + 1
    change ¬(observedRank s x).val ≤ m at hn
    omega

private theorem middleRank_iff {a b : ℝ} {m : ℕ} (s : OriginalSchedule a b m)
    (x : ℝ) (i : Fin m) : observedRank s x = i.castSucc.succ ↔
      s.val i.castSucc < x ∧ x ≤ s.val i.succ := by
  rw [← not_le, ← rank_le_iff s x i.castSucc, ← rank_le_iff s x i.succ]
  constructor
  · intro he
    rw [he]
    change (¬i.val + 1 ≤ i.val) ∧ i.val + 1 ≤ i.val + 1
    exact ⟨by omega, le_rfl⟩
  · rintro ⟨hl, hu⟩
    apply Fin.ext
    change (observedRank s x).val = i.val + 1
    change ¬(observedRank s x).val ≤ i.val at hl
    change (observedRank s x).val ≤ i.val + 1 at hu
    omega

/-- Fixing a schedule, drawing the independent event time produces exactly
the cell mass used in the ordinary likelihood, including the two tails. -/
theorem measure_observedRank {a b : ℝ} {m : ℕ} (s : OriginalSchedule a b m)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : Fin (m + 2)) :
    ν {x | observedRank s x = i} =
      ENNReal.ofReal (LEANMIX.cellMass (cdf ν) (occupiedCell ⟨m, s, i⟩)) := by
  induction i using Fin.cases with
  | zero =>
    rw [show {x | observedRank s x = 0} = Iic (s.val 0) from
      Set.ext (leftRank_iff s)]
    exact (ofReal_cdf ν _).symm
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [show {x | observedRank s x = (Fin.last m).succ} = Ioi (s.val (Fin.last m)) from
        Set.ext (rightRank_iff s), ← measure_cdf ν,
        StieltjesFunction.measure_Ioi _ (tendsto_cdf_atTop ν)]
      simp only [occupiedCell, Fin.cases_succ, Fin.lastCases_last, LEANMIX.cellMass]
      rw [measure_cdf ν]
    | cast i =>
      rw [show {x | observedRank s x = i.castSucc.succ} = Ioc (s.val i.castSucc) (s.val i.succ) from
        Set.ext (fun x => (middleRank_iff s x i).trans Iff.rfl),
        ← measure_cdf ν, StieltjesFunction.measure_Ioc]
      simp only [occupiedCell, Fin.cases_succ, Fin.lastCases_castSucc, LEANMIX.cellMass]
      rw [measure_cdf ν]

private theorem sigmaMk_embedding {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (i : ι) : MeasurableEmbedding (Sigma.mk i : X i → Sigma X) := by
  have hi : Injective (Sigma.mk i : X i → Sigma X) := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  refine ⟨hi, ?_, ?_⟩
  · intro s hs
    exact MeasurableSpace.measurableSet_iInf.mp hs i
  · intro s hs
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro j
    change MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' s))
    by_cases h : j = i
    · subst j
      rwa [preimage_image_eq _ hi]
    · convert MeasurableSet.empty using 1
      ext x
      simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
      rintro ⟨y, _, he⟩
      exact h (congrArg Sigma.fst he).symm

private theorem measurable_from_scheduleStrata {a b : ℝ} {Y : Type*} [MeasurableSpace Y]
    (f : ScheduleDraw a b × ℝ → Y)
    (hf : ∀ m, Measurable (fun p : OriginalSchedule a b m × ℝ => f (⟨m, p.1⟩, p.2))) :
    Measurable f := by
  intro s hs
  let inject (m : ℕ) := Prod.map (Sigma.mk m : OriginalSchedule a b m → ScheduleDraw a b) (id : ℝ → ℝ)
  have heq : f ⁻¹' s = ⋃ m, inject m '' {p | f (⟨m, p.1⟩, p.2) ∈ s} := by
    ext p
    rcases p with ⟨⟨m, v⟩, x⟩
    constructor
    · intro hp
      exact mem_iUnion.mpr ⟨m, (v, x), hp, rfl⟩
    · intro hp
      obtain ⟨j, z, hz, he⟩ := mem_iUnion.mp hp
      rw [← he]
      exact hz
  rw [heq]
  apply MeasurableSet.iUnion
  intro m
  have hinj : MeasurableEmbedding (inject m) :=
    (sigmaMk_embedding m).prodMap MeasurableEmbedding.id
  exact hinj.measurableSet_image.mpr (hf m hs)

private theorem measurable_rank {a b : ℝ} (m : ℕ) :
    Measurable (fun p : OriginalSchedule a b m × ℝ => observedRank p.1 p.2) := by
  have h (i : Fin (m + 1)) : Measurable (fun p : OriginalSchedule a b m × ℝ => p.1.val i) :=
    (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_fst)
  apply measurable_to_countable'
  intro i
  change MeasurableSet {p : OriginalSchedule a b m × ℝ | observedRank p.1 p.2 = i}
  induction i using Fin.cases with
  | zero =>
    simpa only [leftRank_iff] using measurableSet_le measurable_snd (h 0)
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      change MeasurableSet {p : OriginalSchedule a b m × ℝ | observedRank p.1 p.2 = (Fin.last m).succ}
      simpa only [rightRank_iff] using measurableSet_lt (h (Fin.last m)) measurable_snd
    | cast i =>
      simpa only [middleRank_iff, setOf_and] using
        (measurableSet_lt (h i.castSucc) measurable_snd).inter (measurableSet_le measurable_snd (h i.succ))

/-- The original observation retains the entire schedule, along with its
occupied cell. It is a measurable function of the independent draws. -/
theorem measurable_observe {a b : ℝ} :
    Measurable (fun p : ScheduleDraw a b × ℝ => observe p.1 p.2) := by
  apply measurable_from_scheduleStrata
  intro m
  exact (sigmaMk_embedding m).measurable.comp (measurable_fst.prodMk (measurable_rank m))

instance sampleLaw_probability {a b : ℝ} (η : Measure (ScheduleDraw a b)) (ν : Measure ℝ)
    [IsProbabilityMeasure η] [IsProbabilityMeasure ν] (n : ℕ) :
    IsProbabilityMeasure (sampleLaw η ν n) := by
  constructor
  unfold sampleLaw
  have hm : Measurable (fun (x : Fin n → ScheduleDraw a b × ℝ) i => observe (x i).1 (x i).2) :=
    measurable_pi_lambda _ fun i => measurable_observe.comp (measurable_pi_apply i)
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]

private theorem sum_strata {a b : ℝ} (η : Measure (ScheduleDraw a b)) :
    (Measure.sum fun m => (stratum η m).map (Sigma.mk m)) = η := by
  ext A hA
  let R (m : ℕ) := Set.range (Sigma.mk m : OriginalSchedule a b m → ScheduleDraw a b)
  have hR (m : ℕ) : MeasurableSet (R m) := (sigmaMk_embedding m).measurableSet_range
  have hparts : (⋃ m, A ∩ R m) = A := by
    ext v
    constructor
    · intro hv
      obtain ⟨m, hm⟩ := mem_iUnion.mp hv
      exact hm.1
    · intro hv
      exact mem_iUnion.mpr ⟨v.1, hv, v.2, by cases v; rfl⟩
  have hdisj : Pairwise (Disjoint on fun m => A ∩ R m) := by
    intro j k hjk
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, v, rfl⟩ ⟨_, w, hw⟩
    exact hjk (congrArg Sigma.fst hw).symm
  rw [Measure.sum_apply _ hA]
  conv_rhs => rw [← hparts, measure_iUnion hdisj (fun m => hA.inter (hR m))]
  congr 1
  funext m
  have he := sigmaMk_embedding (X := OriginalSchedule a b) m
  rw [Measure.map_apply he.measurable hA, stratum,
    Measure.comap_preimage _ _ he.injective he.measurable
      (fun _ h => (he.measurableSet_image.mpr h).nullMeasurableSet) hA]

def quantileOccupied {a b : ℝ} {H : ℝ → ℝ}
    (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (o : Observation a b) : LEANMIX.Cell :=
  LEANMIX.occupied (transformSchedule hH hI o.2.1) o.2.2

theorem measurable_quantileOccupied {a b : ℝ} {H : ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1)) :
    Measurable (quantileOccupied hH hI) := by
  intro A hA
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro m
  exact ((LEANMIX.measurable_occupied_prod m).comp
    (((measurable_transformSchedule hm hH hI).comp measurable_fst).prodMk measurable_snd)) hA

private theorem quantile_cell_section {a b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hH : StrictMonoOn (cdf ν) (Ioo a b)) (hI : MapsTo (cdf ν) (Ioo a b) (Ioo 0 1))
    (s : ScheduleDraw a b) (A : Set LEANMIX.Cell) :
    ν {x | quantileOccupied hH hI (observe s x) ∈ A} =
      ∑ i : Fin (s.1 + 2), A.indicator (fun c => ENNReal.ofReal (LEANMIX.cellMass id c))
        (quantileOccupied hH hI ⟨s.1, s.2, i⟩) := by
  rcases s with ⟨m, v⟩
  let part (i : Fin (m + 2)) :=
    {x | observedRank v x = i} ∩ {x : ℝ | quantileOccupied hH hI ⟨m, v, i⟩ ∈ A}
  have hparts : {x | quantileOccupied hH hI (observe ⟨m, v⟩ x) ∈ A} = ⋃ i, part i := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨observedRank v x, rfl, hx⟩
    · intro hx
      obtain ⟨i, hi, ha⟩ := mem_iUnion.mp hx
      change quantileOccupied hH hI ⟨m, v, observedRank v x⟩ ∈ A
      rw [show observedRank v x = i from hi]
      exact ha
  have hdisj : Pairwise (Disjoint on part) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    exact hij (hx.1.symm.trans hy.1)
  have hmeas (i : Fin (m + 2)) : MeasurableSet (part i) := by
    have hr : Measurable (observedRank v) := (measurable_rank m).comp (measurable_const.prodMk measurable_id)
    exact (hr (measurableSet_singleton i)).inter (by simp)
  rw [hparts, measure_iUnion hdisj hmeas, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : quantileOccupied hH hI ⟨m, v, i⟩ ∈ A
  · rw [Set.indicator_of_mem hi]
    have hp : part i = {x | observedRank v x = i} := by simp [part, hi]
    rw [hp, measure_observedRank]
    exact congrArg ENNReal.ofReal (occupied_mass_transform hH hI ⟨m, v, i⟩ id)
  · rw [Set.indicator_of_not_mem hi]
    simp [part, hi]

/-- The law of an occupied quantile cell in the full independent
experiment. The pushforward retains precisely the three intensities. -/
theorem occupied_quantile_law {a b : ℝ} (η : Measure (ScheduleDraw a b))
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hH : StrictMonoOn (cdf ν) (Ioo a b)) (hI : MapsTo (cdf ν) (Ioo a b) (Ioo 0 1)) :
    (η.prod ν).map (fun p => quantileOccupied hH hI (observe p.1 p.2)) =
      (LEANMIX.cellBase (transformDesign η hH hI)).withDensity
        (fun c => ENNReal.ofReal (LEANMIX.cellMass id c)) := by
  ext A hA
  have hm := measurable_quantileOccupied (monotone_cdf (μ := ν)).measurable hH hI
  have ho : Measurable (fun p : ScheduleDraw a b × ℝ => quantileOccupied hH hI (observe p.1 p.2)) :=
    hm.comp measurable_observe
  let g := A.indicator (fun c => ENNReal.ofReal (LEANMIX.cellMass id c))
  have hg : Measurable g := (LEANMIX.measurable_cellMass measurable_id).ennreal_ofReal.indicator hA
  rw [Measure.map_apply ho hA, Measure.prod_apply (ho hA), withDensity_apply _ hA,
    ← lintegral_indicator hA, LEANMIX.lintegral_cellBase _ hg]
  have heq (s : ScheduleDraw a b) :
      ν (Prod.mk s ⁻¹' ((fun p => quantileOccupied hH hI (observe p.1 p.2)) ⁻¹' A)) =
        ∑ i : Fin (s.1 + 2), g (quantileOccupied hH hI ⟨s.1, s.2, i⟩) :=
    quantile_cell_section hH hI s A
  simp_rw [heq]
  conv_lhs => rw [← sum_strata η, lintegral_sum_measure]
  congr 1
  funext m
  have hs : Measurable (fun v : LEANMIX.Schedule m => ∑ i, g (LEANMIX.occupied v i)) :=
    Finset.measurable_sum _ fun i _ => hg.comp (LEANMIX.measurable_occupied i)
  rw [transformDesign, lintegral_map hs
    (measurable_transformSchedule (monotone_cdf (μ := ν)).measurable hH hI)]
  have hwhole : Measurable (fun s : ScheduleDraw a b =>
      ∑ i : Fin (s.1 + 2), g (quantileOccupied hH hI ⟨s.1, s.2, i⟩)) := by
    intro B hB
    change MeasurableSet[⨅ j, (inferInstance : MeasurableSpace (OriginalSchedule a b j)).map
      (Sigma.mk j)] _
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro j
    have hj : Measurable (fun v : OriginalSchedule a b j => ∑ i : Fin (j + 2),
        g (LEANMIX.occupied (transformSchedule hH hI v) i)) :=
      Finset.measurable_sum _ fun i _ => hg.comp ((LEANMIX.measurable_occupied i).comp
        (measurable_transformSchedule (monotone_cdf (μ := ν)).measurable hH hI))
    exact hj hB
  rw [lintegral_map hwhole (sigmaMk_embedding m).measurable]
  rfl

/-- Reducing the independent full sample yields the product of the
occupied-cell laws for every sample size. -/
theorem occupied_quantile_sample_law {a b : ℝ} (η : Measure (ScheduleDraw a b))
    (ν : Measure ℝ) [IsProbabilityMeasure η] [IsProbabilityMeasure ν] (n : ℕ)
    (hH : StrictMonoOn (cdf ν) (Ioo a b)) (hI : MapsTo (cdf ν) (Ioo a b) (Ioo 0 1)) :
    (sampleLaw η ν n).map (fun w i => quantileOccupied hH hI (w i)) =
      Measure.pi fun _ : Fin n => (LEANMIX.cellBase (transformDesign η hH hI)).withDensity
        (fun c => ENNReal.ofReal (LEANMIX.cellMass id c)) := by
  let ρ := (LEANMIX.cellBase (transformDesign η hH hI)).withDensity
    (fun c => ENNReal.ofReal (LEANMIX.cellMass id c))
  let reduce (p : ScheduleDraw a b × ℝ) := quantileOccupied hH hI (observe p.1 p.2)
  have hm := measurable_quantileOccupied (monotone_cdf (μ := ν)).measurable hH hI
  have hr : Measurable reduce := hm.comp measurable_observe
  have hmap : (η.prod ν).map reduce = ρ := occupied_quantile_law η ν hH hI
  haveI : IsProbabilityMeasure ρ := by
    constructor
    rw [← hmap, Measure.map_apply hr MeasurableSet.univ, preimage_univ, measure_univ]
  have hp : MeasurePreserving reduce (η.prod ν) ρ := ⟨hr, hmap⟩
  have he : Measurable (fun (w : Sample a b n) i => quantileOccupied hH hI (w i)) :=
    measurable_pi_lambda _ fun i => hm.comp (measurable_pi_apply i)
  have ho : Measurable (fun (s : Fin n → ScheduleDraw a b × ℝ) i => observe (s i).1 (s i).2) :=
    measurable_pi_lambda _ fun i => measurable_observe.comp (measurable_pi_apply i)
  rw [sampleLaw, Measure.map_map he ho]
  exact (measurePreserving_pi (fun _ : Fin n => η.prod ν) (fun _ => ρ) (fun _ => hp)).map_eq

private theorem isCDF_comp {F : ℝ → ℝ} (hF : IsCDF F) (e : ℝ ≃o ℝ) : IsCDF (F ∘ e) := by
  refine ⟨hF.1.comp e.monotone, fun t => ?_, hF.2.2.1.comp e.tendsto_atBot,
    hF.2.2.2.comp e.tendsto_atTop⟩
  exact (hF.2.1 (e t)).comp e.continuous.continuousWithinAt (fun _ hx => e.monotone hx)

/-- The reduced objective preserves all maximizing CDFs, even when a
representative is evaluated away from the observed visits. -/
theorem maximizingFits_quantile_iff {a b : ℝ} {H : ℝ → ℝ} {n : ℕ}
    (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (e : ℝ ≃o ℝ) (he : EqOn e H (Ioo a b)) (w : Sample a b n) (F : ℝ → ℝ) :
    F ∈ maximizingFits likelihood w ↔
      F ∘ e.symm ∈ maximizingFits LEANMIX.reducedLikelihood (quantileOccupied hH hI ∘ w) := by
  have heM : StrictMonoOn e (Ioo a b) := e.strictMono.strictMonoOn _
  have heI : MapsTo e (Ioo a b) (Ioo 0 1) := by
    intro x hx
    rw [he hx]
    exact hI hx
  have hl (G : ℝ → ℝ) : likelihood w (G ∘ e) =
      LEANMIX.reducedLikelihood (quantileOccupied hH hI ∘ w) G := by
    rw [likelihood_transform heM heI]
    unfold LEANMIX.fullLikelihood LEANMIX.reducedLikelihood
    apply Finset.prod_congr rfl
    intro i _
    have hsame : transformSchedule heM heI (w i).2.1 =
        transformSchedule hH hI (w i).2.1 := by
      apply Subtype.ext
      funext j
      exact he ((w i).2.1.property.2 j)
    change LEANMIX.cellMass G (LEANMIX.occupied
      (transformSchedule heM heI (w i).2.1) (w i).2.2) = _
    rw [hsame]
    rfl
  have hback (G : ℝ → ℝ) : (G ∘ e.symm) ∘ e = G := by funext x; simp
  have hl' (G : ℝ → ℝ) : likelihood w G =
      LEANMIX.reducedLikelihood (quantileOccupied hH hI ∘ w) (G ∘ e.symm) := by
    simpa only [hback] using hl (G ∘ e.symm)
  constructor
  · rintro ⟨hf, hmax⟩
    refine ⟨isCDF_comp hf _, fun G hg => ?_⟩
    rw [← hl G, ← hl' F]
    exact hmax (G ∘ e) (isCDF_comp hg e)
  · rintro ⟨hf, hmax⟩
    refine ⟨?_, fun G hg => ?_⟩
    · simpa only [hback] using isCDF_comp hf e
    · rw [hl' G, hl' F]
      exact hmax (G ∘ e.symm) (isCDF_comp hg e.symm)

private theorem true_quantile_mass_pos {m : ℕ} (s : LEANMIX.Schedule m) (i : Fin (m + 2)) :
    0 < LEANMIX.cellMass id (LEANMIX.occupied s i) := by
  induction i using Fin.cases with
  | zero => exact (s.property.2 0).1
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      change 0 < LEANMIX.cellMass id (LEANMIX.occupied s (Fin.last m).succ)
      rw [LEANMIX.occupied_last]
      exact sub_pos.mpr (s.property.2 (Fin.last m)).2
    | cast i =>
      rw [LEANMIX.occupied_middle]
      exact sub_pos.mpr (s.property.1 (by change i.val < i.val + 1; omega))

/-- Every full sample of strict interior schedules has positive likelihood
at the truth, for any observed cell ranks. -/
theorem likelihood_truth_pos {a b : ℝ} (hab : a < b) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hν : SmoothEventLaw a b ν f) {n : ℕ} (w : Sample a b n) :
    0 < likelihood w (cdf ν) := by
  obtain ⟨hH, hI⟩ := cdf_clock hab hν
  change 0 < likelihood w (id ∘ cdf ν)
  rw [likelihood_transform hH hI]
  exact Finset.prod_pos fun i _ =>
    true_quantile_mass_pos (transformSchedule hH hI (w i).2.1) (w i).2.2

/-- Thus an ordinary maximizing interpolation gives positive mass to the
observed sample. The truth is also a feasible positive-likelihood pin. -/
theorem likelihood_maximizing_pos {a b : ℝ} (hab : a < b) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hν : SmoothEventLaw a b ν f) {n : ℕ} {w : Sample a b n} {F : ℝ → ℝ}
    (hF : F ∈ maximizingFits likelihood w) : 0 < likelihood w F := by
  have hc : IsCDF (cdf ν) :=
    ⟨monotone_cdf ν, (cdf ν).right_continuous, tendsto_cdf_atBot ν, tendsto_cdf_atTop ν⟩
  exact (likelihood_truth_pos hab hν w).trans_le (hF.2 _ hc)

private theorem logLikelihood_le_iff {p q : ℝ} (hq : 0 < q) :
    logLikelihood p ≤ logLikelihood q ↔ p ≤ q := by
  by_cases hp : 0 < p
  · simp only [logLikelihood, if_pos hp, if_pos hq, EReal.coe_le_coe_iff]
    exact Real.log_le_log_iff hp hq
  · simp [logLikelihood, hp, hq, (le_of_not_gt hp).trans hq.le]

/-- Maximizing the product on the full sample is exactly the paper's
ordinary log-likelihood maximization, with `log 0 = -∞`. -/
theorem maximizingFits_log_iff {a b : ℝ} (hab : a < b) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hν : SmoothEventLaw a b ν f) {n : ℕ} {w : Sample a b n} {F : ℝ → ℝ} :
    F ∈ maximizingFits likelihood w ↔
      IsCDF F ∧ ∀ G, IsCDF G → logLikelihood (likelihood w G) ≤ logLikelihood (likelihood w F) := by
  constructor
  · intro hF
    have hp := likelihood_maximizing_pos hab hν hF
    exact ⟨hF.1, fun G hG => (logLikelihood_le_iff hp).mpr (hF.2 G hG)⟩
  · rintro ⟨hF, hmax⟩
    have hc : IsCDF (cdf ν) :=
      ⟨monotone_cdf ν, (cdf ν).right_continuous, tendsto_cdf_atBot ν, tendsto_cdf_atTop ν⟩
    have hp : 0 < likelihood w F := by
      by_contra! hzero
      have hh := hmax (cdf ν) hc
      rw [logLikelihood, if_pos (likelihood_truth_pos hab hν w), logLikelihood, if_neg (not_lt_of_ge hzero)] at hh
      exact EReal.coe_ne_bot _ (le_bot_iff.mp hh)
    exact ⟨hF, fun G hG => (logLikelihood_le_iff hp).mp (hmax G hG)⟩

#print axioms maximizingFits_log_iff
#print axioms likelihood_truth_pos
#print axioms likelihood_maximizing_pos
#print axioms maximizingFits_quantile_iff
#print axioms occupied_quantile_sample_law
#print axioms occupied_quantile_law
#print axioms measurable_observe
#print axioms sampleLaw_probability
#print axioms measure_observedRank

end GW.LEANFULLA
