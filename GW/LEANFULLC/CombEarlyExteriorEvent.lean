import GW.LEANFULLC.CombEarlyExteriorRate
import GW.LEANFULLC.CombEarlyExteriorCells

/-! The exterior estimate on each conditional law is uniform over
the observed visits when the cell counts hold. -/

open Filter MeasureTheory Finset
open scoped ENNReal Topology

namespace GW.LEANFULLC

open LEANG1

noncomputable section

theorem eventual_comb_early_conditional_exterior {D : CombDesign} (hD : D.allowed)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (w : Sample (D.n j)) (r : CombReturnSlabRank (D.n j)),
      (∀ a, (visitPair (w a).1).2 ≠ 78/100 ∧ (visitPair (w a).1).2 ≠ 869/1000) →
      combReturnSlabOrder false 0 (fun a => combReturnLabel D (w a))
        (fun a => (combReturnObserved (w a)).1) r →
      (∀ i, combEarlyCellCounts D j i w) →
      (∀ a : Fin r.1.val, combReturnRankVisit w r a.val ∈ combCheckpointBand) →
      let K := D.cells j
      let N := (D.n j:ℝ)*D.a j/K
      let s := D.spacing j
      let label (a : Fin r.1.val) := combEarlyRankLabel D w r a.val
      let u (a : Fin r.1.val) := combReturnRankVisit w r a.val
      let μ := Measure.pi fun a => combReturnRowKernel D (label a) (u a)
      let b (i : Fin K) := combReturnVisitCut w r (D.center j i-s/2+s/8)
      let k (i : Fin K) := combReturnVisitCut w r (D.center j i-2*D.stripWidth j)
      let V (i : Fin K) := combEarlyExterior D label u (b i) (k i) (LEANSW.cutCount_le ..) r.1.val (s/16)
      μ {z | (1/1000:ℝ)/128*K*Real.sqrt N ≤ ∑ i : Fin K, V i z} ≤ ENNReal.ofReal ε := by
  let η : ℝ := (1/1000)/256
  have hη : 0 < η := by norm_num [η]
  filter_upwards [(tendsto_comb_early_exterior_error hD hη).eventually_lt_const
    (ENNReal.ofReal_pos.2 hε)] with j hj
  intro w r hend hrank hcounts hu K N s label u μ b k V
  obtain ⟨hH,hB,hBW,_,_,_,_⟩ := comb_early_exterior_scale hD j
  have hN : 0 < N := (comb_early_cell_scale hD j).1
  have hK : 0 < (K:ℝ) := Nat.cast_pos.2 (by have := (comb_cells_rounded hD j).1; omega)
  have hlam : 0 < D.lambda := by linarith only [hD.1]
  have hs : 0 < s := div_pos (div_pos (comb_stage_positive hD j).1 (by norm_num)) hK
  have hscale : D.lambda ≤ s*Real.sqrt N := (comb_early_cell_scale hD j).2.1
  have hmean : 2*10^8/s ≤ η*Real.sqrt N := by
    apply (div_le_iff₀ hs).2
    calc
      _ ≤ η*D.lambda := (div_le_iff₀ hlam).1 hD.2.1
      _ ≤ η*(s*Real.sqrt N) := mul_le_mul_of_nonneg_left hscale hη.le
      _ = _ := by ring
  have hδ : 0 < η*K*Real.sqrt N := by positivity
  have hbound : (K:ℝ)*(2*10^8/s)+η*K*Real.sqrt N ≤ (1/1000:ℝ)/128*K*Real.sqrt N := by
    have hh := mul_le_mul_of_nonneg_left hmean hK.le
    dsimp only [η] at hh ⊢
    linarith only [hh]
  have hc := comb_early_exterior_at_cell_cuts hD j w r hend hrank hcounts hu hH hB hδ hBW
  refine (measure_mono ?_).trans (hc.trans hj.le)
  intro z hz
  exact hbound.trans hz

#print axioms eventual_comb_early_conditional_exterior

end

end GW.LEANFULLC
