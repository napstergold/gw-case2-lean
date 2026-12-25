import GW.LEANFULLC.CombEarlyWeightedReindex

/-! A positive weighted score over the current early teeth, at the
construction sizes and for all maximizing interpolations. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANJ4A
open private exteriorGood exteriorThreshold from GW.LEANFULLC.CombEarlyExteriorSample

set_option maxHeartbeats 1100000 in
theorem eventual_comb_early_weighted_sample {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (d : Observation) :
    ∃ c > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ j : ℕ in atTop,
      let n := D.n j
      let h := (n:ℝ)^(-1/3:ℝ)
      LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun w =>
        ∀ F ∈ fits w, c*D.a j*h ≤ (∑ a, combEarlyWeightedScore D j F (w a))/n) := by
  let M := Real.sqrt (4/3*(4*D.lambda)^(2/3:ℝ))
  have hLam : 0 < D.lambda := by linarith only [hD.1]
  have hM : 0 < M := by dsimp only [M]; positivity
  let c := ((1/1000:ℝ)/32)/M
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨c,hc,?_⟩
  intro ε hε
  have hq : 0 < ε/4 := by positivity
  obtain ⟨B,hB,hpot⟩ := eventual_comb_early_potentials hD μ hμ d hq
  obtain ⟨_,_,hball⟩ := eventual_comb_return_initial_ball hD μ hμ d hq
  have hloc := eventual_comb_early_local_sample hD μ hμ hq
  have hext := eventual_comb_early_exterior_sample hD μ hμ hq
  have hseq := hD.2.2.2.2.2.2.2.2.2.2.2.1
  have hn : Tendsto D.n atTop atTop :=
    (strictMono_nat_of_lt_succ fun j => (hseq j).2.2.2.1).tendsto_atTop
  have hcast := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have hsmall := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5)).comp hcast).eventually_le_const
    (by norm_num : (0:ℝ) < 1/1000)
  have herr := (tendsto_comb_early_normalized_error hD hB.le).eventually_le_const
    (by norm_num : (0:ℝ) < (1/1000)/256)
  filter_upwards [hpot,hn.eventually hball,hloc,hext,hsmall,herr] with j hp hb hl hv hs he
  intro n h
  let N := (n:ℝ)*D.a j/D.cells j
  have hN : 0 < N := (comb_early_cell_scale hD j).1
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.2 (comb_stage_positive hD j).2
  have hK : 0 < (D.cells j:ℝ) := Nat.cast_pos.2 ((by decide : 0 < 4).trans_le (comb_cells_rounded hD j).1)
  have ha : 0 < D.a j := (comb_stage_positive hD j).1
  have hsqrt : Real.sqrt N*h ≤ M := comb_early_sqrt_count_mul_scale hD j
  have hKha : (D.cells j:ℝ)*N = (n:ℝ)*D.a j := by
    dsimp only [N]
    field_simp [hK.ne']
  have hscale : c*D.a j*h ≤ ((1/1000:ℝ)/32)*(D.cells j)*Real.sqrt N/n := by
    have hn' := Real.sqrt_pos.2 hN
    have hsq := Real.sq_sqrt hN.le
    apply (le_div_iff₀ hn₀).2
    have heq : c*D.a j*h*n = ((1/1000:ℝ)/32)*(D.cells j)*Real.sqrt N*(Real.sqrt N*h/M) := by
      dsimp only [c]
      rw [show ((1/1000:ℝ)/32)*(D.cells j)*Real.sqrt N*(Real.sqrt N*h/M) =
        ((1/1000:ℝ)/32)*((D.cells j:ℝ)*(Real.sqrt N)^2)*h/M by ring, hsq,hKha]
      ring
    rw [heq]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hM).2 hsqrt)
  have hv' : LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal (ε/4))
      (fun w => ∀ r, combReturnSlabOrder false 0 (fun a => combReturnLabel D (w a))
        (fun a => (combReturnObserved (w a)).1) r →
          combEarlyExteriorOnRank D j w r ≤ exteriorThreshold D j) := by
    refine LEANG3.Except.of_outer ((measure_mono ?_).trans hv)
    intro w hw
    simp only [mem_setOf_eq,not_forall,not_le,_root_.not_imp] at hw
    obtain ⟨r,hr,hh⟩ := hw
    exact ⟨r,hr,hh.le⟩
  have hg := LEANG3.Except.of_outer (ae_iff.1 (comb_early_construction_geometry_ae hD μ hμ j)).le
  have hEq : ENNReal.ofReal (ε/4) +
      (ENNReal.ofReal (ε/4) + (ENNReal.ofReal (ε/4) + (ENNReal.ofReal (ε/4) + 0))) =
      ENNReal.ofReal ε := by
    rw [add_zero,← ENNReal.ofReal_add hq.le hq.le, ← ENNReal.ofReal_add hq.le (by positivity),
      ← ENNReal.ofReal_add hq.le (by positivity)]
    congr 1
    ring
  refine (hp.union (hb.union (hl.union (hv'.union hg)))).mono hEq.le ?_
  intro w hw F hF
  obtain ⟨hcnt,⟨r,hr⟩,hp⟩ := hw.1
  obtain ⟨hfirst,hend,_,hends,_⟩ := hw.2.2.2.2
  have hout := comb_early_weighted_rank_average hD j w r hF (hw.2.1.2 F hF).2
    (by simpa only [coarseRadius,Function.comp_apply] using hs)
    hfirst hend hends hr hcnt (hp r hr F hF)
    (hw.2.2.1 ⟨hend,hcnt⟩ r hr).le (hw.2.2.2.1 r hr) he
  have hsum := comb_early_weighted_sum_eq hD j w r hF hend (fun i a => (hends i a).1) hr
  rw [hsum] at hout
  exact hscale.trans (div_le_div_of_nonneg_right hout hn₀.le)

#print axioms eventual_comb_early_weighted_sample

end GW.LEANFULLC
