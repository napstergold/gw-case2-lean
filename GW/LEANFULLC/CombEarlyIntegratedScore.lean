import GW.LEANFULLC.CombEarlyPopulationScore
import GW.LEANFULLC.CombReturnInitialBall

/-! The empirical and population bounds hold together on the original
sample and simultaneously for the whole maximizing fibre. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANJ4A
open private measurable_combEarlyTagged from GW.LEANFULLC.CombEarlyRectangles
open private early_mark_box_ae early_gap_bounds from GW.LEANFULLC.CombEarlyPopulationScore

noncomputable section

def combEarlyRectangleError (n : ℕ) : ℝ :=
  let u := 20*Real.log ((n:ℝ)+1)
  (2*Real.sqrt (n*u)+5*u)/n

set_option maxHeartbeats 800000 in
/-- The empirical part of (S10.15) uses the labelled rectangle error.
The other error uses the mass of the current early strips. -/
theorem eventual_comb_early_integrated_score {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (d : Observation) :
    ∃ C > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ j : ℕ in atTop,
      let n := D.n j
      let P := (combEarlyPeakLaw D).prod (combEarlyStripLaw D j)
      LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun w =>
        ∀ F ∈ fits w,
          |(∑ i, combEarlyWeightedScore D j F (w i))/n -
            (∫ p, combEarlyLinearScore F p ∂P)| ≤
            C*combEarlyRectangleError n+22*(coarseRadius n)^2*(D.a j/2)) := by
  obtain ⟨C,hC,hemp⟩ := comb_early_weighted_empirical_discrepancy
  obtain ⟨M,hM,hbound⟩ := comb_density_bounds hD
  have hseq := hD.2.2.2.2.2.2.2.2.2.2.2.1
  have hn : Tendsto D.n atTop atTop :=
    (strictMono_nat_of_lt_succ fun j => (hseq j).2.2.2.1).tendsto_atTop
  have hcast := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have hb := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5)).comp hcast
  refine ⟨C,hC,?_⟩
  intro ε hε
  have hhalf := half_pos hε
  obtain ⟨_,_,hball⟩ := eventual_comb_return_initial_ball hD μ hμ d hhalf
  filter_upwards [hn.eventually hball, hb.eventually_le_const (by norm_num : (0:ℝ) < 1/1000),
    hcast.eventually_ge_atTop (max 1 (8*M)), hcast.eventually_ge_atTop (48/ε)] with j hball hb hM' hbudget
  intro n P
  let ν := observationLaw μ id
  letI : IsProbabilityMeasure ν := observationLaw_probability μ validCDF_id
  let tag := combEarlyTagged D j
  letI : IsProbabilityMeasure (ν.map tag) :=
    isProbabilityMeasure_map (measurable_combEarlyTagged D j).aemeasurable
  have hn₀ : 0 < n := (comb_stage_positive hD j).2
  have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn₀
  have hn₁ : (1:ℝ) ≤ n := (le_max_left _ _).trans hM'
  have hlarge : 8*M ≤ (n:ℝ)^3 :=
    ((le_max_right _ _).trans hM').trans (le_self_pow₀ hn₁ (by norm_num))
  have hbudget' : 24/((n:ℝ)+1)^4 ≤ ε/2 := by
    have hp : (n:ℝ) ≤ ((n:ℝ)+1)^4 :=
      (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (by linarith only [hn₁]) (by norm_num))
    have h := (div_le_iff₀ hε).1 (hbudget.trans hp)
    exact (div_le_iff₀ (by positivity)).2 (by linarith only [h])
  have hrect := comb_early_labelled_rectangle_exception hD μ hμ j hM.le
    (fun p _ => (hbound p).2) hlarge
  have hsupport : ∀ᵐ o ∂ν, o ∈ combEarlyMark D j 1 →
      (visitPair o.1).1 ∈ Icc (345/1000 : ℝ) (355/1000) ∧
      (visitPair o.1).2 ∈ Icc (4/5 : ℝ) (69/80) :=
    (ae_restrict_iff' (measurableSet_combEarlyMark D j 1)).1 (early_mark_box_ae hD μ hμ j 1)
  have hsample : ∀ᵐ w ∂sampleLaw μ id n, ∀ i : Fin n, w i ∈ combEarlyMark D j 1 →
      (visitPair (w i).1).1 ∈ Icc (345/1000 : ℝ) (355/1000) ∧
      (visitPair (w i).1).2 ∈ Icc (4/5 : ℝ) (69/80) :=
    ae_all_iff.2 fun i => (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin n => ν) (i := i)).eventually hsupport
  have hs := LEANG3.Except.of_outer (ae_iff.1 hsample).le
  have hB : ENNReal.ofReal (ε/2) + (ENNReal.ofReal (24/((n:ℝ)+1)^4)+0) ≤ ENNReal.ofReal ε := by
    rw [add_zero]
    exact (add_le_add_left (ENNReal.ofReal_le_ofReal hbudget') _).trans_eq (by
      rw [← ENNReal.ofReal_add hhalf.le hhalf.le, add_halves])
  refine (hball.union (hrect.union hs)).mono hB fun w hw F hF => ?_
  have hfit := (hw.1.2 F hF).2
  have hsmall : coarseRadius n ≤ 1/1000 := by
    simpa only [Function.comp_apply, coarseRadius] using hb
  have hsep (o : Observation) (hx : (visitPair o.1).1 ∈ Icc (345/1000 : ℝ) (355/1000))
      (hu : (visitPair o.1).2 ∈ Icc (4/5 : ℝ) (69/80)) :
      F (visitPair o.1).1 ≤ 1/2 ∧ 3/4 ≤ F (visitPair o.1).2 := by
    have h := early_gap_bounds hx hu hsmall
      (hfit _ (Icc_subset_Icc (by norm_num) (by norm_num) hx))
      (hfit _ (Icc_subset_Icc (by norm_num) (by norm_num) hu))
    exact ⟨h.1,h.2.1⟩
  let u := 20*Real.log ((n:ℝ)+1)
  have hu : 0 ≤ u := by
    dsimp only [u]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [hn₁]))
  have hB₀ : 0 ≤ combEarlyRectangleError n := by dsimp only [combEarlyRectangleError]; positivity
  have h1 := hemp D j ν hF.1 hn₀ hB₀
    (fun i hi => hsep _ (hw.2.2 i hi).1 (hw.2.2 i hi).2)
    (hsupport.mono fun o ho hE => hsep o (ho hE).1 (ho hE).2) (fun R => by
      have hP : (ν.map tag).real R.event ≤ 1 := by
        exact (ENNReal.toReal_mono ENNReal.one_ne_top
          (show (ν.map tag) R.event ≤ 1 from prob_le_one)).trans_eq ENNReal.toReal_one
      have hmul := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hn'.le hP) hu)
      refine (hw.2.1 R).trans ?_
      change 2*Real.sqrt (n*(ν.map tag).real R.event*u)+5*u ≤
        n*((2*Real.sqrt (n*u)+5*u)/n)
      rw [mul_div_cancel₀ _ hn'.ne']
      linarith only [hmul])
  have h2 := comb_early_population_score hD μ hμ j hF.1 hsmall hfit
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

#print axioms eventual_comb_early_integrated_score

end

end GW.LEANFULLC
