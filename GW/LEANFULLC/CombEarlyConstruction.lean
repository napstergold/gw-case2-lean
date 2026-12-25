import GW.LEANFULLC.CombEarlyIncomingCell
import GW.LEANFULLC.CombEarlyErrorScale
import GW.LEANFULLC.CombEarlySamplePotential
import GW.LEANFULLC.CombReturnSlabRate
import GW.LEANFULLC.CombElimination

/-! The construction-size event for (S10.13) and (S10.14) uses the common fit bounds
and the cell counts on the ordinary marked sample. -/

open Filter MeasureTheory Set Finset
open scoped ENNReal Topology

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANJ4A

noncomputable section

/-- The outgoing lower bound in (S10.13) at the four likelihood cuts. -/
def combEarlyOutgoingBound (D : CombDesign) (j : ℕ) (i : Fin (D.cells j))
    (w : Sample (D.n j)) (r : CombReturnSlabRank (D.n j)) (F : ℝ → ℝ) (B : ℝ) : Prop :=
  let z := D.center j i
  let d := D.stripWidth j
  let N := (D.n j : ℝ)*D.a j/D.cells j
  let c := combReturnVisitCut w r
  let E := Finset.Ico (c (z-2*d)) (c (z-d))
  let G := Finset.Ico (c (z-d)) (c (z+d))
  let L := Finset.Ico (c (z+d)) (c (z+2*d))
  let X := combReturnRankOracle w r
  let A := combReturnRankDiscrepancy D w r
  let e₀ := coarseRadius (D.n j)
  max 0 (min (X E) (-X L)) - |X G| - 410*D.theta*D.lambda*Real.sqrt N -
    2*N*(3*B+80*e₀^2) - 500*D.peakWidth*(A E 1+A G 0+A L 2) ≤
    combPrefixPotential w F (combReturnRankCut w r (c (z-d)))

theorem comb_early_construction_geometry_ae {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (j : ℕ) :
    ∀ᵐ w ∂sampleLaw μ id (D.n j),
      (∀ a, (visitPair (w a).1).1 < 78/100) ∧
      (∀ a, (visitPair (w a).1).2 ≠ 78/100 ∧ (visitPair (w a).1).2 ≠ 869/1000) ∧
      (∀ a b, combReturnLabel D (w a) = some b →
        (visitPair (w a).1).1 ∈ combPeakInterval D b) ∧
      (∀ (i : Fin (D.cells j)) a,
        (visitPair (w a).1).2 ≠ D.center j i-2*D.stripWidth j ∧
        (visitPair (w a).1).2 ≠ D.center j i+D.stripWidth j) ∧
      ∃ r, combReturnSlabOrder false 0 (fun a => combReturnLabel D (w a))
        (fun a => (combReturnObserved (w a)).1) r := by
  filter_upwards [comb_return_sample_first_before_checkpoint hD μ hμ (D.n j),
    comb_return_second_avoids_checkpoints μ hμ (D.n j),
    comb_return_retained_peak_ae hD μ hμ (D.n j),
    comb_early_cell_endpoints_ae μ hμ (D.n j) j,
    comb_return_slab_order_ae_exists μ hμ (D.n j)] with w hf he hp hc hr
  exact ⟨hf, he, hp, hc, hr false 0⟩

set_option maxHeartbeats 700000 in
/-- On one measurable exception complement, (S10.13) and (S10.14) hold for
every cell and every ordinary maximizing interpolation. -/
theorem eventual_comb_early_potentials {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (d : Observation) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
      let n := D.n j
      let h := (n : ℝ)^(-1/3:ℝ)
      let B := C*(D.a j+(n:ℝ)^(-6/1000:ℝ))*h
      LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun w =>
        (∀ i, combEarlyCellCounts D j i w) ∧
        (∃ r, combReturnSlabOrder false 0 (fun a => combReturnLabel D (w a))
          (fun a => (combReturnObserved (w a)).1) r) ∧
        ∀ r, combReturnSlabOrder false 0 (fun a => combReturnLabel D (w a))
          (fun a => (combReturnObserved (w a)).1) r →
          ∀ F ∈ fits w, ∀ i, combEarlyOutgoingBound D j i w r F B ∧
            combEarlyIncomingBound D j i w r F B) := by
  have hquarter : 0 < ε/4 := by positivity
  have hseq := hD.2.2.2.2.2.2.2.2.2.2.2.1
  have hn : Tendsto D.n atTop atTop :=
    (strictMono_nat_of_lt_succ fun j => (hseq j).2.2.2.1).tendsto_atTop
  obtain ⟨C,hC,hslab⟩ := eventual_comb_return_slab_rate hD μ hμ d hquarter
  obtain ⟨_,_,hball⟩ := eventual_comb_return_initial_ball hD μ hμ d hquarter
  have hcount := (tendsto_comb_early_all_counts_failure hD μ hμ).eventually_lt_const
    (ENNReal.ofReal_pos.2 hquarter)
  refine ⟨C,hC,?_⟩
  filter_upwards [hn.eventually hslab, hn.eventually hball, hcount,
    hn.eventually (comb_return_slab_scales hD (B := 0) le_rfl),
    eventual_comb_early_incoming_error hD hC.le] with j hs hb hc hscale hsmall
  intro n h B
  have hstage := comb_construction_stage hD j
  have he := LEANG3.Except.of_outer (ae_iff.1 (comb_early_construction_geometry_ae hD μ hμ j)).le
  have hcounts : LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal (ε/4))
      (fun w => ∀ i, combEarlyCellCounts D j i w) := LEANG3.Except.of_outer hc.le
  have hBudget : ENNReal.ofReal (ε/4) + (ENNReal.ofReal (ε/4) +
      (ENNReal.ofReal (ε/4) + 0)) ≤ ENNReal.ofReal ε := by
    rw [add_zero, ← ENNReal.ofReal_add hquarter.le hquarter.le,
      ← ENNReal.ofReal_add hquarter.le (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ((hs j hstage.1 hstage.2).union (hb.union (hcounts.union he))).mono hBudget ?_
  intro w hw
  obtain ⟨hfirst,hend,hpeak,hends,hrank⟩ := hw.2.2.2
  refine ⟨hw.2.2.1,hrank,?_⟩
  intro r hr F hF i
  let e₀ := coarseRadius n
  have he₀ : 0 ≤ e₀ := by dsimp [e₀,coarseRadius]; positivity
  have he₁ : e₀ ≤ 1/1000 := hscale.2.2.1.trans hscale.2.2.2.1
  have he₂ : e₀ ≤ D.peakWidth := hscale.2.2.2.2.1
  have ha := (comb_stage_positive hD j).1
  have hB : 0 ≤ B := by dsimp [B,h]; positivity
  have hcoarse := (hw.2.1.2 F hF).2
  have hlo : |F (78/100)-78/100| ≤ 1/1000 :=
    (hcoarse _ (by constructor <;> norm_num)).trans he₁
  have hhi : |F (869/1000)-869/1000| ≤ 1/1000 :=
    (hcoarse _ (by constructor <;> norm_num)).trans he₁
  have herr b x (hx : x ∈ combPeakInterval D b) : |F x-x| ≤ e₀ := by
    have hy := comb_peak_interval_range hD b hx
    exact hcoarse _ ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have ⟨hy,hz⟩ := comb_early_cell_tests hD j i
  have hy' : D.center j i-D.spacing j/4 ∈ Icc (79/100 : ℝ) (87/100) :=
    ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  refine ⟨?_, comb_early_incoming_at_cell hD j i w hF hlo hhi hfirst hend (hends i)
    hpeak hr (hw.2.2.1 i) hB he₁ he₂ herr hsmall
    (fun b u hu => (hw.1 F hF).2 b u _ hu hy')⟩
  have hz' : D.center j i ∈ Icc (79/100 : ℝ) (87/100) :=
    ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  obtain ⟨hE,hL,hG,_⟩ := hw.2.2.1 i
  have hfill : D.filler ≤ 1 := hD.2.2.2.2.2.2.2.2.2.1.trans (by norm_num)
  have hθ : D.theta ≤ 1 := hD.2.2.2.1.trans (by norm_num)
  have hGn : _ ≤ (n:ℝ)*D.a j/D.cells j := hG.trans (mul_le_of_le_one_left
    (by positivity) (mul_le_one₀ hfill hD.2.2.1.le hθ))
  simp only [combSampleSlabCount,combReturnSlab,Set.mem_setOf_eq] at hE hL hGn
  refine comb_early_cell_potential_of_sample_counts hD j i w hF hlo hfirst hend (hends i)
    hpeak hr he₀ he₁ he₂ hB herr ?_ ?_ ?_
    (fun b u hu => (hw.1 F hF).2 b u _ hu hz')
  · convert hE.2 using 1
    exact congrArg (fun S : Finset (Fin (D.n j)) => (S.card : ℝ)) (Finset.ext fun _ => by simp)
  · convert hGn using 1
    exact congrArg (fun S : Finset (Fin (D.n j)) => (S.card : ℝ)) (Finset.ext fun _ => by simp)
  · convert hL.2 using 1
    exact congrArg (fun S : Finset (Fin (D.n j)) => (S.card : ℝ)) (Finset.ext fun _ => by simp)

#print axioms comb_early_construction_geometry_ae
#print axioms eventual_comb_early_potentials

end

end GW.LEANFULLC
