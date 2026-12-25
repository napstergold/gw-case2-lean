import GW.LEANFULLC.CombEarlyCellCounts

/-! The simultaneous count event for the ordinary construction samples. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLC

open LEANG1 LEANMIX

noncomputable section

/-- The four count restrictions of S10.4 on a single cell. -/
def combEarlyCellCounts (D : CombDesign) (j : ℕ) (i : Fin (D.cells j))
    (w : Sample (D.n j)) : Prop :=
  let s := D.spacing j
  let d := D.stripWidth j
  let z := D.center j i
  let a := z-s/2+s/8
  let N := (D.n j : ℝ)*D.a j/D.cells j
  combSampleSlabCount w (z-2*d) (z-d) ∈ Icc (N/8) N ∧
  combSampleSlabCount w (z+d) (z+2*d) ∈ Icc (N/8) N ∧
  combSampleSlabCount w (z-d) (z+d) ≤ D.filler*D.theta*N ∧
  combSampleSlabCount w a (z-2*d) ≤ D.filler*N/4

/-- The event is measured on the original observations, before
conditioning on ordered second visits and labels. -/
theorem measurableSet_comb_early_counts (D : CombDesign) (j : ℕ) :
    MeasurableSet {w | ∀ i, combEarlyCellCounts D j i w} := by
  have hc (a b : ℝ) : Measurable (fun w : Sample (D.n j) => combSampleSlabCount w a b) := by
    simp only [comb_sample_slab_count_eq_sum]
    exact Finset.measurable_sum _ fun i _ =>
      (measurable_const.indicator (measurableSet_combReturnSlab a b)).comp (measurable_pi_apply i)
  rw [show {w | ∀ i, combEarlyCellCounts D j i w} = ⋂ i, {w | combEarlyCellCounts D j i w} by
    ext w; simp]
  apply MeasurableSet.iInter
  intro i
  exact ((hc _ _) measurableSet_Icc).inter (((hc _ _) measurableSet_Icc).inter
    ((measurableSet_le (hc _ _) measurable_const).inter
      (measurableSet_le (hc _ _) measurable_const)))

theorem comb_early_all_counts_failure {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (j : ℕ) :
    let N := (D.n j : ℝ)*D.a j/D.cells j
    sampleLaw μ id (D.n j) {w | ¬ ∀ i, combEarlyCellCounts D j i w} ≤
      ENNReal.ofReal ((D.cells j : ℝ)*(8*Real.exp (-(D.filler*D.theta*N)/1024))) := by
  intro N
  let P := sampleLaw μ id (D.n j)
  let E (i : Fin (D.cells j)) : Set (Sample (D.n j)) := {w | ¬ combEarlyCellCounts D j i w}
  let c := 8*Real.exp (-(D.filler*D.theta*N)/1024)
  have hE : {w | ¬ ∀ i, combEarlyCellCounts D j i w} = ⋃ i, E i := by
    ext w
    simp [E]
  rw [hE]
  calc
    P (⋃ i, E i) ≤ ∑' i, P (E i) := measure_iUnion_le _
    _ ≤ ∑' _i : Fin (D.cells j), ENNReal.ofReal c :=
      ENNReal.tsum_le_tsum fun i => comb_early_cell_count_failure hD μ hμ j i
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- The simultaneous count failure probability goes to zero along the
construction sample sizes. The rounded design gives `K ≤ n^(2/3) ≤ N`. -/
theorem tendsto_comb_early_all_counts_failure {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw) :
    Tendsto (fun j => sampleLaw μ id (D.n j) {w | ¬ ∀ i, combEarlyCellCounts D j i w})
      atTop (𝓝 0) := by
  let x (j : ℕ) := (D.n j : ℝ)^(2/3:ℝ)
  let c := D.filler*D.theta/1024
  obtain ⟨hlam, _, hθ, _, _, _, _, _, hε, _, _, hseq, _⟩ := show D.allowed from hD
  have hc : 0 < c := by dsimp only [c]; positivity
  have hnmono : StrictMono D.n := strictMono_nat_of_lt_succ fun j => (hseq j).2.2.2.1
  have hn := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hnmono.tendsto_atTop
  have hx : Tendsto x atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp hn
  have hlim : Tendsto (fun j => (8:ℝ)*(x j*Real.exp (-(c*x j)))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).comp hx
    simpa only [Function.comp_def,Real.rpow_one,neg_mul,mul_zero] using h.const_mul (8 : ℝ)
  have hlim' : Tendsto (fun j => ENNReal.ofReal (8*(x j*Real.exp (-(c*x j))))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim' (fun _ => zero_le _) ?_
  intro j
  let n := (D.n j : ℝ)
  let K := (D.cells j : ℝ)
  let N := n*D.a j/K
  have hn₁ : 1 ≤ n := by
    change (1:ℝ) ≤ (D.n j : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (comb_stage_positive hD j).2)
  have hn₀ : 0 < n := by linarith only [hn₁]
  have ha := (comb_stage_positive hD j).1
  have hK : 0 < K := by
    have h := (comb_cells_rounded hD j).1
    exact Nat.cast_pos.2 (by omega : 0 < D.cells j)
  have ha₁ : D.a j ≤ 1 := (hseq j).2.1.trans
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show -(j : ℝ)-4 ≤ 0 by have := Nat.cast_nonneg (α := ℝ) j; linarith)).trans_eq (Real.rpow_zero _))
  have hden : 1 ≤ (4*D.lambda)^(2/3:ℝ) := by
    have h := Real.rpow_le_rpow (show (0:ℝ) ≤ 1 by norm_num)
      (show 1 ≤ 4*D.lambda by linarith only [hlam]) (by norm_num : (0:ℝ) ≤ 2/3)
    simpa only [Real.one_rpow] using h
  have hround := (comb_cells_rounded hD j).2.2
  have hk : K ≤ D.a j*n^(1/3:ℝ) := hround.trans
    (div_le_self (mul_nonneg ha.le (Real.rpow_nonneg hn₀.le _)) hden)
  have hkx : K ≤ x j := (hk.trans (mul_le_of_le_one_left (Real.rpow_nonneg hn₀.le _) ha₁)).trans
    (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num))
  have hxN : x j ≤ N := by
    apply (le_div_iff₀ hK).2
    calc
      _ ≤ x j*(D.a j*n^(1/3:ℝ)) := mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hn₀.le _)
      _ = n*D.a j := by
        change n^(2/3:ℝ)*(D.a j*n^(1/3:ℝ)) = _
        rw [show n^(2/3:ℝ)*(D.a j*n^(1/3:ℝ)) = (n^(2/3:ℝ)*n^(1/3:ℝ))*D.a j by ring,
          ← Real.rpow_add hn₀, show (2/3:ℝ)+1/3 = 1 by norm_num,Real.rpow_one]
  refine (comb_early_all_counts_failure hD μ hμ j).trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp : Real.exp (-(D.filler*D.theta*N)/1024) ≤ Real.exp (-(c*x j)) := by
    apply Real.exp_le_exp.2
    have h := mul_le_mul_of_nonneg_left hxN hc.le
    dsimp only [c] at h ⊢
    linarith only [h]
  calc
    _ ≤ x j*(8*Real.exp (-(c*x j))) :=
      mul_le_mul hkx (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by positivity)
        (Real.rpow_nonneg hn₀.le _)
    _ = _ := by ring

#print axioms measurableSet_comb_early_counts
#print axioms comb_early_all_counts_failure
#print axioms tendsto_comb_early_all_counts_failure

end

end GW.LEANFULLC
