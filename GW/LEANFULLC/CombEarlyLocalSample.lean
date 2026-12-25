import GW.LEANFULLC.CombEarlyLocalRankRows
import GW.LEANFULLC.CombEarlyExteriorRate

/-! Move the signed local average from the conditional product to the
ordinary sample. The bounding event is measurable in visits and marks. -/

open Filter Finset MeasureTheory
open scoped ENNReal Topology

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open private rankedVisit measurable_ranked_cut exteriorGood earlyRankLabel_realized rankedVisit_realized
  from GW.LEANFULLC.CombEarlyExteriorSample
open private slabLabel slabOrderStratum from GW.LEANFULLC.CombReturnSlabEvent
open private measurable_combReturnPrefixProcess_joint from GW.LEANFULLC.CombReturnSlabTransfer

noncomputable section

private theorem measurable_local_discrepancy_joint {n m : ℕ} (D : CombDesign)
    (label : Fin n → Fin 3) (e : Fin m ↪ Fin n) (i : Fin 3) :
    Measurable (fun q : (Fin n → ℝ) × (Fin n → CombRankRow) =>
      combEarlyDiscrepancyMax D label q.1 e i q.2) := by
  let π (q : (Fin n → ℝ) × (Fin n → CombRankRow)) := (q.1 ∘ e,q.2 ∘ e)
  have hπ : Measurable π :=
    (measurable_pi_lambda _ fun a => (measurable_pi_apply (e a)).comp measurable_fst).prodMk
      (measurable_pi_lambda _ fun a => (measurable_pi_apply (e a)).comp measurable_snd)
  have hP (a : ℕ) : Measurable (fun q =>
      combReturnPrefixProcess D (some i) (label ∘ e) (π q).1 a (π q).2) :=
    (measurable_combReturnPrefixProcess_joint D (some i) (label ∘ e) a).comp hπ
  exact Measurable.iSup fun a : Fin (m+1) =>
    ((hP a.val).sub_const ((a.val:ℝ)*0)).max measurable_const

private theorem measurable_oracle_sum_joint {n : ℕ} (J : Finset (Fin n)) :
    Measurable (fun q : (Fin n → ℝ) × (Fin n → CombRankRow) => combEarlyOracleSum q.1 J q.2) := by
  apply Finset.measurable_sum _
  intro i _
  let u (q : (Fin n → ℝ) × (Fin n → CombRankRow)) := q.1 i
  let z (q : (Fin n → ℝ) × (Fin n → CombRankRow)) := q.2 i
  have hu : Measurable u := (measurable_pi_apply i).comp measurable_fst
  have hz : Measurable z := (measurable_pi_apply i).comp measurable_snd
  change Measurable (fun q => combReturnScore (z q).2 (u q) (z q).1)
  unfold combReturnScore
  exact Measurable.ite (hz.snd (measurableSet_singleton true))
    (measurable_const.div (hu.sub hz.fst)) (measurable_const.div (measurable_const.sub hu)).neg

private theorem measurable_local_score_joint_fixed {n : ℕ}
    (D : CombDesign) (label : Fin n → Fin 3) (a : CombEarlyLocalRows n) :
    Measurable (fun q : (Fin n → ℝ) × (Fin n → CombRankRow) => combEarlyLocalSignedScore D label q.1 a q.2) := by
  have hY := (measurable_const (a := (0:ℝ))).max ((measurable_oracle_sum_joint (univ.map a.early)).min
    (measurable_oracle_sum_joint (univ.map a.late)).neg)
  have hX := (measurable_oracle_sum_joint (univ.map a.gap)).abs
  have hR := ((measurable_local_discrepancy_joint D label a.early 1).add
    (measurable_local_discrepancy_joint D label a.gap 0)).add
      (measurable_local_discrepancy_joint D label a.late 2)
  have hW := measurable_comb_early_stretch_joint D label a.buffer a.bufferSize 0
  exact (((hY.sub hX).sub (hR.const_mul _)).const_mul _).sub hW

private theorem measurable_local_score_joint {n : ℕ} (D : CombDesign)
    (j : ℕ) (i : Fin (D.cells j)) (label : Fin n → Fin 3) :
    Measurable (fun q : (Fin n → ℝ) × (Fin n → CombRankRow) =>
      combEarlyLocalSignedScore D label q.1 (combEarlyRowsOfCuts (combEarlyCellRanks D j i q.1)) q.2) := by
  let Ω := (Fin n → ℝ) × (Fin n → CombRankRow)
  let c (q : Ω) := combEarlyCellRanks D j i q.1
  let f (a : Fin 5 → Fin (n+1)) (q : Ω) :=
    combEarlyLocalSignedScore D label q.1 (combEarlyRowsOfCuts a) q.2
  have hc : Measurable c := by
    apply measurable_pi_lambda _
    intro k
    let g (a : ℕ) : Fin (n+1) := ⟨a%(n+1),Nat.mod_lt _ (Nat.succ_pos n)⟩
    have hg : Measurable g := measurable_of_countable g
    have hcut : Measurable (fun q : Ω =>
        LEANSW.cutCount n (rankedVisit q.1) (combEarlyCellCuts D j i k)) :=
      (measurable_ranked_cut (combEarlyCellCuts D j i k)).comp measurable_fst
    convert hg.comp hcut using 1
    funext q
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (c q k).isLt).symm
  have hf (a : Fin 5 → Fin (n+1)) : Measurable (f a) :=
    measurable_local_score_joint_fixed D label (combEarlyRowsOfCuts a)
  intro T hT
  change MeasurableSet {q | f (c q) q ∈ T}
  have h : {q | f (c q) q ∈ T} = ⋃ a, c ⁻¹' {a} ∩ f a ⁻¹' T := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hq => ⟨c q,rfl,hq⟩,fun ⟨a,ha,hq⟩ => ha.symm ▸ hq⟩
  rw [h]
  exact MeasurableSet.iUnion fun a => (hc (measurableSet_singleton a)).inter (hf a hT)

def combEarlyLocalSum {n : ℕ} (D : CombDesign) (j : ℕ) (label : Fin n → Fin 3)
    (u : Fin n → ℝ) (z : Fin n → CombRankRow) : ℝ :=
  ∑ i : Fin (D.cells j), combEarlyLocalSignedScore D label u
    (combEarlyRowsOfCuts (combEarlyCellRanks D j i u)) z

def combEarlyLocalOnRank (D : CombDesign) (j : ℕ) (w : Sample (D.n j))
    (r : CombReturnSlabRank (D.n j)) : ℝ :=
  combEarlyLocalSum D j (fun a => combEarlyRankLabel D w r a.val)
    (fun a => combReturnRankVisit w r a.val) (fun a => (combReturnObserved (w (r.2 a))).2)

def combEarlyLocalThreshold (D : CombDesign) (j : ℕ) : ℝ :=
  (1/1000:ℝ)/12*(D.cells j)*Real.sqrt ((D.n j:ℝ)*D.a j/D.cells j)

private def localJointEvent (D : CombDesign) (j : ℕ) (l : Fin (D.n j) → Option (Fin 3))
    (r : CombReturnSlabRank (D.n j)) :
    Set ((Fin (D.n j) → ℝ) × (Fin r.1.val → CombRankRow)) :=
  {q | combEarlyLocalSum D j (slabLabel l r) (q.1 ∘ r.2) q.2 ≤ combEarlyLocalThreshold D j}

set_option maxHeartbeats 1100000 in
private theorem measurable_local_joint_event (D : CombDesign) (j : ℕ)
    (l : Fin (D.n j) → Option (Fin 3)) (r : CombReturnSlabRank (D.n j)) :
    MeasurableSet (localJointEvent D j l r) := by
  let Ω := (Fin (D.n j) → ℝ) × (Fin r.1.val → CombRankRow)
  let π (q : Ω) := (q.1 ∘ r.2,q.2)
  have hπ : Measurable π :=
    (measurable_pi_lambda _ fun a => (measurable_pi_apply (r.2 a)).comp measurable_fst).prodMk
      measurable_snd
  have hm : Measurable (fun q : (Fin r.1.val → ℝ) × (Fin r.1.val → CombRankRow) =>
      combEarlyLocalSum D j (slabLabel l r) q.1 q.2) :=
    Finset.measurable_sum _ fun i _ => measurable_local_score_joint D j i (slabLabel l r)
  change MeasurableSet {q : Ω |
    combEarlyLocalSum D j (slabLabel l r) (π q).1 (π q).2 ≤ combEarlyLocalThreshold D j}
  exact measurableSet_le (hm.comp hπ) measurable_const

private theorem eventually_comb_early_local_sample_scales {D : CombDesign} (hD : D.allowed)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      let N := (D.n j:ℝ)*D.a j/D.cells j
      let δ := (1/1000:ℝ)/60*(D.cells j)*Real.sqrt N
      (1568/3:ℝ) ≤ N ∧ ((D.cells j:ℝ)*(3000000*N)/δ^2) ≤ ε := by
  have hseq := hD.2.2.2.2.2.2.2.2.2.2.2.1
  have hn : Tendsto D.n atTop atTop :=
    (strictMono_nat_of_lt_succ fun j => (hseq j).2.2.2.1).tendsto_atTop
  have hcast := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  let C := (3/4:ℝ)/(4*D.lambda)^(2/3:ℝ)
  have hlam : 0 < D.lambda := by have := hD.1; linarith
  have hC : 0 < C := by dsimp only [C]; positivity
  have hK : Tendsto (fun j => (D.cells j:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun j => (comb_early_exterior_scale hD j).2.2.2.2.1) ?_
    exact ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hcast).const_mul_atTop hC
  have ha := (comb_mass_summable hD).1.tendsto_atTop_zero
  filter_upwards [hK.eventually_ge_atTop (3000000/(((1/1000:ℝ)/60)^2*ε)),
    ha.eventually_le_const (by norm_num : (0:ℝ) < 1)] with j hK ha
  intro N δ
  have hKpos : 0 < (D.cells j:ℝ) := Nat.cast_pos.2
    ((by decide : 0 < 4).trans_le (comb_cells_rounded hD j).1)
  have hK₁ : (1:ℝ) ≤ D.cells j := by
    exact_mod_cast (show 1 ≤ D.cells j from (by decide : 1 ≤ 4).trans (comb_cells_rounded hD j).1)
  have hN : 0 < N := (comb_early_cell_scale hD j).1
  have ha₀ := (comb_stage_positive hD j).1.le
  have hs : D.spacing j ≤ 1/4 := by
    change D.a j/4/(D.cells j:ℝ) ≤ 1/4
    exact (div_le_self (by positivity : 0 ≤ D.a j/4) hK₁).trans (by linarith only [ha])
  have h := (comb_early_cell_scale hD j).2.1
  have hS : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hbig : 32 ≤ Real.sqrt N := by
    have hm := mul_le_mul_of_nonneg_right hs hS
    linarith only [hD.1,h,hm]
  refine ⟨by nlinarith only [Real.sq_sqrt hN.le,hbig,sq_nonneg (Real.sqrt N-32)],?_⟩
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  apply (div_le_iff₀ (sq_pos_of_pos hδ)).2
  have hk := (div_le_iff₀ (show 0 < ((1/1000:ℝ)/60)^2*ε by positivity)).1 hK
  dsimp only [δ]
  rw [mul_pow,mul_pow,Real.sq_sqrt hN.le]
  have hm := mul_le_mul_of_nonneg_right hk (mul_nonneg hKpos.le hN.le)
  convert hm using 1 <;> ring

private theorem eventual_comb_early_local_on_strata {D : CombDesign} (hD : D.allowed)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ w, exteriorGood D j w → ∀ l r, w ∈ slabOrderStratum D false 0 l r →
      let v (i : Fin (D.n j)) := (combReturnObserved (w i)).1
      (Measure.pi fun a => combReturnRowKernel D (slabLabel l r a) (v (r.2 a)))
        (Prod.mk v ⁻¹' localJointEvent D j l r) ≤ ENNReal.ofReal ε := by
  filter_upwards [eventually_comb_early_local_sample_scales hD hε] with j hj
  intro w hg l r hr v
  obtain ⟨hl,ho⟩ := hr
  have hir : combReturnSlabOrder false 0 (fun a => combReturnLabel D (w a))
      (fun a => (combReturnObserved (w a)).1) r := by rw [funext hl]; exact ho
  let u (a : Fin r.1.val) := combReturnRankVisit w r a.val
  let label (a : Fin r.1.val) := combEarlyRankLabel D w r a.val
  let A i := combEarlyRowsOfCuts (combEarlyCellRanks D j i u)
  have hu (a : Fin r.1.val) : u a ∈ combCheckpointBand := by
    have ha := (hir.1 ▸ Set.mem_range_self a : r.2 a ∈ combReturnSlabRows false 0
      (fun i => combReturnLabel D (w i)) (fun i => (combReturnObserved (w i)).1))
    simpa only [u,combReturnRankVisit,dif_pos a.isLt] using ha.2.1
  let N := (D.n j:ℝ)*D.a j/D.cells j
  let δ := (1/1000:ℝ)/60*(D.cells j)*Real.sqrt N
  have hN : 0 < N := (comb_early_cell_scale hD j).1
  have hK : 0 < (D.cells j:ℝ) := Nat.cast_pos.2
    ((by decide : 0 < 4).trans_le (comb_cells_rounded hD j).1)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hc := comb_early_conditional_local_signed_average hD label u hu A hj.1
    (fun i => comb_early_local_rows_counts hD j w r hg.1 hir i (hg.2 i))
    (comb_early_local_rows_disjoint hD j w r) hδ
  have hth : (1/1000:ℝ)/10*Real.sqrt N*(D.cells j)-δ = combEarlyLocalThreshold D j := by
    dsimp only [δ,combEarlyLocalThreshold,N]
    ring
  change (Measure.pi fun a => combReturnRowKernel D (slabLabel l r a) (v (r.2 a)))
    {z | combEarlyLocalSum D j (slabLabel l r) (v ∘ r.2) z ≤ combEarlyLocalThreshold D j} ≤ _
  have he : v ∘ r.2 = u := (rankedVisit_realized w r).symm
  simp only [← earlyRankLabel_realized w l r hl, he,
    show ∀ a, v (r.2 a) = u a from congrFun he]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hj.2)
  simpa only [combEarlyLocalSum, ← hth] using hc

set_option maxHeartbeats 600000 in
theorem eventual_comb_early_local_sample {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, LEANG3.Except (sampleLaw μ id (D.n j)) (ENNReal.ofReal ε) (fun w =>
      exteriorGood D j w →
        ∀ r, combReturnSlabOrder false 0 (fun a => combReturnLabel D (w a))
          (fun a => (combReturnObserved (w a)).1) r →
          combEarlyLocalThreshold D j < combEarlyLocalOnRank D j w r) := by
  filter_upwards [eventual_comb_early_local_on_strata hD hε] with j hj
  have ht := comb_early_rank_transfer hD μ hμ (exteriorGood D j) (localJointEvent D j)
    (measurable_local_joint_event D j) hj
  refine LEANG3.Except.of_outer ((measure_mono ?_).trans ht)
  intro w hw
  simp only [Set.mem_setOf_eq,_root_.not_imp,not_forall,not_lt] at hw
  obtain ⟨hg,r,hr,hfail⟩ := hw
  let l := fun a => combReturnLabel D (w a)
  refine ⟨hg,l,r,⟨fun _ => rfl,hr⟩,?_⟩
  change combEarlyLocalSum D j (slabLabel l r)
    (fun a => (combReturnObserved (w (r.2 a))).1) (fun a => (combReturnObserved (w (r.2 a))).2) ≤
    combEarlyLocalThreshold D j
  simpa only [combEarlyLocalOnRank, earlyRankLabel_realized w l r (fun _ => rfl),
    rankedVisit_realized w r] using hfail

#print axioms eventual_comb_early_local_sample

end

end GW.LEANFULLC
