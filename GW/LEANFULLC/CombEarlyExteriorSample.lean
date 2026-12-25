import GW.LEANFULLC.CombEarlyExteriorEvent
import GW.LEANFULLC.CombEarlyExteriorMeasurable
import GW.LEANFULLC.CombEarlyRankTransfer

/-! Transfer the exterior term in (S10.14) to the original sample. -/

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open private slabLabel slabOrderStratum from GW.LEANFULLC.CombReturnSlabEvent

noncomputable section

private def rankedVisit {m : ℕ} (v : Fin m → ℝ) (p : ℕ) : ℝ :=
  if hp : p < m then v ⟨p,hp⟩ else 0

private theorem measurable_ranked_cut {m : ℕ} (x : ℝ) :
    Measurable (fun v : Fin m → ℝ => LEANSW.cutCount m (rankedVisit v) x) := by
  classical
  simp only [LEANSW.cutCount, Finset.card_filter]
  apply Finset.measurable_sum _
  intro p _
  have hm : Measurable (fun v : Fin m → ℝ => rankedVisit v p) := by
    by_cases hp : p < m
    · simpa only [rankedVisit, dif_pos hp] using measurable_pi_apply (⟨p,hp⟩ : Fin m)
    · simpa only [rankedVisit, dif_neg hp] using
        (measurable_const : Measurable (fun _ : Fin m → ℝ => (0:ℝ)))
  exact Measurable.ite (measurableSet_le hm measurable_const) measurable_const measurable_const

private def combEarlyExteriorSum {m : ℕ} (D : CombDesign) (j : ℕ) (l : Fin m → Fin 3)
    (u : Fin m → ℝ) (z : Fin m → ℝ × Bool) : ℝ :=
  let b (i : Fin (D.cells j)) :=
    LEANSW.cutCount m (rankedVisit u) (D.center j i-D.spacing j/2+D.spacing j/8)
  let k (i : Fin (D.cells j)) :=
    LEANSW.cutCount m (rankedVisit u) (D.center j i-2*D.stripWidth j)
  ∑ i : Fin (D.cells j),
    combEarlyExterior D l u (b i) (k i) (LEANSW.cutCount_le ..) m (D.spacing j/16) z

private theorem measurable_comb_early_exterior_sum_joint {m : ℕ}
    (D : CombDesign) (j : ℕ) (l : Fin m → Fin 3) :
    Measurable (fun q : (Fin m → ℝ) × (Fin m → ℝ × Bool) =>
      combEarlyExteriorSum D j l q.1 q.2) := by
  unfold combEarlyExteriorSum
  dsimp only
  exact Finset.measurable_sum _ fun _ _ =>
    measurable_comb_early_exterior_joint D l _ _ (fun _ => LEANSW.cutCount_le ..)
      (measurable_ranked_cut _) (measurable_ranked_cut _) _ _

def combEarlyExteriorOnRank (D : CombDesign) (j : ℕ)
    (w : Sample (D.n j)) (r : CombReturnSlabRank (D.n j)) : ℝ :=
  combEarlyExteriorSum D j (fun a => combEarlyRankLabel D w r a.val)
    (fun a => combReturnRankVisit w r a.val) (fun a => (combReturnObserved (w (r.2 a))).2)

private def exteriorThreshold (D : CombDesign) (j : ℕ) : ℝ :=
  (1/1000:ℝ)/128*(D.cells j)*Real.sqrt ((D.n j:ℝ)*D.a j/D.cells j)

def combEarlyExteriorFailure (D : CombDesign) (j : ℕ) : Set (Sample (D.n j)) :=
  {w | ∃ r : CombReturnSlabRank (D.n j),
    combReturnSlabOrder false 0 (fun a => combReturnLabel D (w a))
      (fun a => (combReturnObserved (w a)).1) r ∧
    exteriorThreshold D j ≤ combEarlyExteriorOnRank D j w r}

private def exteriorJointEvent (D : CombDesign) (j : ℕ) (l : Fin (D.n j) → Option (Fin 3))
    (r : CombReturnSlabRank (D.n j)) :
    Set ((Fin (D.n j) → ℝ) × (Fin r.1.val → ℝ × Bool)) :=
  {q | exteriorThreshold D j ≤ combEarlyExteriorSum D j (slabLabel l r) (q.1 ∘ r.2) q.2}

set_option maxHeartbeats 900000 in
private theorem exteriorJointEvent_measurable (D : CombDesign) (j : ℕ)
    (l : Fin (D.n j) → Option (Fin 3)) (r : CombReturnSlabRank (D.n j)) :
    MeasurableSet (exteriorJointEvent D j l r) := by
  let Ω := (Fin (D.n j) → ℝ) × (Fin r.1.val → CombRankRow)
  let P (q : Ω) := (q.1 ∘ r.2,q.2)
  have hm : Measurable P :=
    (measurable_pi_lambda _ fun a => (measurable_pi_apply (r.2 a)).comp measurable_fst).prodMk
      measurable_snd
  have hP := (measurable_comb_early_exterior_sum_joint D j (slabLabel l r)).comp hm
  change MeasurableSet {q : Ω | exteriorThreshold D j ≤
    combEarlyExteriorSum D j (slabLabel l r) (P q).1 (P q).2}
  exact measurableSet_le (measurable_const : Measurable (fun _ : Ω => exteriorThreshold D j)) hP

private def exteriorGood (D : CombDesign) (j : ℕ) (w : Sample (D.n j)) : Prop :=
  (∀ a, (visitPair (w a).1).2 ≠ 78/100 ∧ (visitPair (w a).1).2 ≠ 869/1000) ∧
    ∀ i, combEarlyCellCounts D j i w

private theorem earlyRankLabel_realized {D : CombDesign} {n : ℕ} (w : Sample n)
    (l : Fin n → Option (Fin 3)) (r : CombReturnSlabRank n) (hl : ∀ a, combReturnLabel D (w a) = l a) :
    (fun a : Fin r.1.val => combEarlyRankLabel D w r a.val) = slabLabel l r := by
  funext a
  simp only [combEarlyRankLabel, dif_pos a.isLt, slabLabel, hl]

private theorem rankedVisit_realized {n : ℕ} (w : Sample n) (r : CombReturnSlabRank n) :
    (fun a : Fin r.1.val => combReturnRankVisit w r a.val) =
      (fun a => (combReturnObserved (w (r.2 a))).1) := by
  funext a
  simp only [combReturnRankVisit, dif_pos a.isLt, combReturnObserved]

set_option maxHeartbeats 1000000 in
private theorem eventual_comb_early_exterior_on_strata {D : CombDesign} (hD : D.allowed)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ w, exteriorGood D j w → ∀ l r, w ∈ slabOrderStratum D false 0 l r →
      let v (a : Fin (D.n j)) := (combReturnObserved (w a)).1
      (Measure.pi fun a => combReturnRowKernel D (slabLabel l r a) (v (r.2 a)))
        (Prod.mk v ⁻¹' exteriorJointEvent D j l r) ≤ ENNReal.ofReal ε := by
  filter_upwards [eventual_comb_early_conditional_exterior hD hε] with j hj
  intro w hg l r hr
  obtain ⟨hl,ho⟩ := hr
  have hir : combReturnSlabOrder false 0 (fun a => combReturnLabel D (w a))
      (fun a => (combReturnObserved (w a)).1) r := by rw [funext hl]; exact ho
  have hu (a : Fin r.1.val) : combReturnRankVisit w r a.val ∈ combCheckpointBand := by
    have ha := (hir.1 ▸ mem_range_self a : r.2 a ∈ combReturnSlabRows false 0
      (fun i => combReturnLabel D (w i)) (fun i => (combReturnObserved (w i)).1))
    simpa only [combReturnRankVisit,dif_pos a.isLt] using ha.2.1
  have ht := hj w r hg.1 hir hg.2 hu
  have hranked : rankedVisit (fun a : Fin r.1.val => combReturnRankVisit w r a.val) =
      combReturnRankVisit w r := by
    funext a
    by_cases ha : a < r.1.val
    · simp only [rankedVisit, dif_pos ha]
    · simp only [rankedVisit, combReturnRankVisit, dif_neg ha]
  intro v
  change (Measure.pi fun a => combReturnRowKernel D (slabLabel l r a) (v (r.2 a)))
    {z | exteriorThreshold D j ≤ combEarlyExteriorSum D j (slabLabel l r) (v ∘ r.2) z} ≤ _
  rw [← earlyRankLabel_realized w l r hl]
  have hv : (fun a : Fin r.1.val => v (r.2 a)) = (fun a => combReturnRankVisit w r a.val) :=
    (rankedVisit_realized w r).symm
  change (Measure.pi fun a => combReturnRowKernel D (combEarlyRankLabel D w r a.val)
    ((v ∘ r.2) a)) {z | exteriorThreshold D j ≤ combEarlyExteriorSum D j
      (fun a => combEarlyRankLabel D w r a.val) (v ∘ r.2) z} ≤ _
  rw [show v ∘ r.2 = _ from hv]
  simpa only [combEarlyExteriorSum, hranked, combReturnVisitCut, exteriorThreshold] using ht

private theorem exterior_failure_on_good_subset (D : CombDesign) (j : ℕ) :
    combEarlyExteriorFailure D j ∩ {w | exteriorGood D j w} ⊆
      {w | exteriorGood D j w ∧ ∃ l r, w ∈ slabOrderStratum D false 0 l r ∧
        ((fun a => (combReturnObserved (w a)).1),
          fun a => (combReturnObserved (w (r.2 a))).2) ∈ exteriorJointEvent D j l r} := by
  rintro w ⟨⟨r,hr,hz⟩,hg⟩
  let l := fun a => combReturnLabel D (w a)
  refine ⟨hg, l, r, ⟨fun _ => rfl,hr⟩, ?_⟩
  change exteriorThreshold D j ≤ combEarlyExteriorSum D j (slabLabel l r)
    (fun a => (combReturnObserved (w (r.2 a))).1) (fun a => (combReturnObserved (w (r.2 a))).2)
  simpa only [combEarlyExteriorOnRank, earlyRankLabel_realized w l r (fun _ => rfl),
    rankedVisit_realized w r] using hz

set_option maxHeartbeats 700000 in
theorem eventual_comb_early_exterior_sample {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, sampleLaw μ id (D.n j) (combEarlyExteriorFailure D j) ≤ ENNReal.ofReal ε := by
  have hε' : 0 < ε/2 := half_pos hε
  filter_upwards [eventual_comb_early_exterior_on_strata hD hε',
    (tendsto_comb_early_all_counts_failure hD μ hμ).eventually_lt_const
      (ENNReal.ofReal_pos.2 hε')] with j hj hc
  let P := sampleLaw μ id (D.n j)
  have ht := comb_early_rank_transfer hD μ hμ (exteriorGood D j) (exteriorJointEvent D j)
    (exteriorJointEvent_measurable D j) hj
  have hgood : P (combEarlyExteriorFailure D j ∩ {w | exteriorGood D j w}) ≤ ENNReal.ofReal (ε/2) :=
    (measure_mono (exterior_failure_on_good_subset D j)).trans ht
  have hcheckpoint := comb_return_second_avoids_checkpoints μ hμ (D.n j)
  have hbad : P {w | ¬ exteriorGood D j w} ≤ ENNReal.ofReal (ε/2) := by
    have hsub : {w | ¬ exteriorGood D j w} ⊆
        {w | ¬ ∀ a, (visitPair (w a).1).2 ≠ 78/100 ∧ (visitPair (w a).1).2 ≠ 869/1000} ∪
          {w | ¬ ∀ i, combEarlyCellCounts D j i w} := by
      intro w hw
      by_cases he : ∀ a, (visitPair (w a).1).2 ≠ 78/100 ∧ (visitPair (w a).1).2 ≠ 869/1000
      · exact Or.inr (fun h => hw ⟨he,h⟩)
      · exact Or.inl he
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      (by rw [ae_iff.1 hcheckpoint,zero_add]; exact hc.le))
  refine (measure_mono (t := (combEarlyExteriorFailure D j ∩ {w | exteriorGood D j w}) ∪
    {w | ¬ exteriorGood D j w}) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add hgood hbad).trans_eq ?_))
  · intro w hw
    by_cases hg : exteriorGood D j w
    · exact Or.inl ⟨hw,hg⟩
    · exact Or.inr hg
  · rw [← ENNReal.ofReal_add hε'.le hε'.le]
    congr 1
    ring

#print axioms eventual_comb_early_exterior_sample

end

end GW.LEANFULLC
