import GW.LEANFULLC.CombEarlyFrozenScore
import GW.LEANFULLC.CombEarlyIntegratedRate
import GW.LEANFULLC.CombEarlyWeightedSample

/-! The current early strips have a negative mean fitting error of
the construction-size order. The coefficient is fixed before the
exception budget. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLC

open LEANG1 LEANMIX

set_option maxHeartbeats 1000000 in
theorem eventual_comb_early_signed_mean {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (d : Observation) :
    ∃ c > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ j : ℕ in atTop,
      let n := D.n j
      let h := (n:ℝ)^(-1/3:ℝ)
      LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun w =>
        ∀ F ∈ fits w, (∫ u, F u-u ∂combEarlyStripLaw D j) ≤ -(c*D.a j*h)) := by
  obtain ⟨c,hc,hscore⟩ := eventual_comb_early_weighted_sample hD μ hμ d
  obtain ⟨C,hC,hint⟩ := eventual_comb_early_integrated_score hD μ hμ d
  refine ⟨c/6,by positivity,?_⟩
  intro ε hε
  have hq : 0 < ε/3 := by positivity
  obtain ⟨K,hK,hslab⟩ := eventual_comb_return_slab_rate hD μ hμ d hq
  have hseq := hD.2.2.2.2.2.2.2.2.2.2.2.1
  have hn : Tendsto D.n atTop atTop :=
    (strictMono_nat_of_lt_succ fun j => (hseq j).2.2.2.1).tendsto_atTop
  have hcast := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have hδ := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 6/1000)).comp hcast
  have ha := (comb_mass_summable hD).1.tendsto_atTop_zero
  have hℓ : Tendsto (fun j => D.length j) atTop (𝓝 0) := by
    simpa only [CombDesign.length,zero_div] using ha.div_const 4
  have hrem : Tendsto (fun j =>
      K*(6*D.length j+(D.a j+(D.n j:ℝ)^(-6/1000:ℝ))/2)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,neg_div,mul_zero,add_zero,zero_div] using
      (((hℓ.const_mul 6).add ((ha.add hδ).div_const 2)).const_mul K)
  have hEq : ENNReal.ofReal (ε/3) + (ENNReal.ofReal (ε/3)+ENNReal.ofReal (ε/3)) =
      ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add hq.le hq.le,← ENNReal.ofReal_add hq.le (by positivity)]
    congr 1
    ring
  filter_upwards [hscore (ε/3) hq,hint (ε/3) hq,hn.eventually hslab,
    hrem.eventually_le_const (by positivity : 0 < c/4),
    eventual_comb_early_integrated_remainder hD hC.le (by positivity : 0 < c/4)] with j hs hi hslab hr hρ
  intro n h
  let a := D.a j
  let Q := combEarlyStripLaw D j
  let P := combEarlyPeakLaw D
  let U := K*(a+(n:ℝ)^(-6/1000:ℝ))*h
  have ha : 0 < a := (comb_stage_positive hD j).1
  have hh : 0 < h := Real.rpow_pos_of_pos (Nat.cast_pos.2 (comb_stage_positive hD j).2) _
  have hℓ₀ : 0 ≤ D.length j := div_nonneg ha.le (by norm_num)
  have hj := comb_construction_stage hD j
  refine (hs.union (hi.union (hslab j hj.1 hj.2))).mono hEq.le ?_
  intro w hw F hF
  have hforce (u : ℝ) (hu : u ∈ Icc (4/5 : ℝ) (69/80)) :
      |∫ x, (F x-x)*combReturnForcing D 1 u u x ∂combCoreLaw 1| ≤ U :=
    (hw.2.2 F hF).2 1 u u (Icc_subset_Icc (by norm_num) (by norm_num) hu)
      (Icc_subset_Icc (by norm_num) (by norm_num) hu)
  have hAe : (∫ u, |F u-u| ∂Q) ≤ K*a*h :=
    (comb_early_current_abs_error hD j hF.1).trans (hw.2.2 F hF).1
  have hlinear := comb_early_linear_score_frozen hD j hF.1 hforce
  have hscore' := hw.1 F hF
  have herror' := (hw.2.1 F hF).trans hρ
  let L := ∫ p, combEarlyLinearScore F p ∂P.prod Q
  let E := ∫ u, F u-u ∂Q
  let g := combEarlyCoefficient D (combEarlyStageCentre D j)
  have hlin : (3*c/4)*a*h ≤ L := by
    have hx := le_abs_self ((∑ a, combEarlyWeightedScore D j F (w a))/n-L)
    change c*a*h ≤ _ at hscore'
    change |_ - L| ≤ (c/4)*a*h at herror'
    linarith only [hscore',herror',hx]
  have hcost : 6*D.length j*(∫ u, |F u-u| ∂Q)+U*(a/2) ≤ (c/4)*a*h := by
    calc
      _ ≤ 6*D.length j*(K*a*h)+U*(a/2) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hAe (by positivity)) _
      _ = (a*h)*(K*(6*D.length j+(a+(n:ℝ)^(-6/1000:ℝ))/2)) := by dsimp only [U]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hr (mul_nonneg ha.le hh.le)).trans_eq (by ring)
  change L ≤ -g*E+6*D.length j*(∫ u, |F u-u| ∂Q)+U*(a/2) at hlinear
  have hmass : (c/2)*a*h ≤ g*(-E) := by linarith only [hlin,hcost,hlinear]
  have hg := comb_early_coefficient_bounds hD (comb_early_stage_centre_range hD j)
  have hg₀ : 0 < g := (by norm_num : (0:ℝ) < 1/2).trans_le hg.1
  have hE : 0 ≤ -E := nonneg_of_mul_nonneg_right
    ((show 0 ≤ (c/2)*a*h by positivity).trans hmass) hg₀
  have hfinal := hmass.trans (mul_le_mul_of_nonneg_right hg.2 hE)
  change E ≤ _
  linarith only [hfinal]

#print axioms eventual_comb_early_signed_mean

end GW.LEANFULLC
