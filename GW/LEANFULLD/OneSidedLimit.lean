import GW.LEANFULLD.EnvelopeSwitch
import GW.LEANFULLD.LeftCrossing
import GW.LEANFULLD.OuterTilt
import GW.LEANFULLD.ShiftedWindow
import GW.LEANFULLD.Assembly

/-! Assemble the one-sided Brownian probability comparison on the
original marked sample, then apply the two envelope consequences. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLD

open LEANG1 LEANG3 LEANG5 LEANMIX LEANINT2 LEANINT3 LEANINT10 LEANFULLC LEANH3
  LEANFBALL LEANJ4A LEANTILT LEANI1
open LEANQR (symmetricRow)
open private padding from GW.LEANINT6.Main

private abbrev I := Icc (0 : ℝ) 1

set_option maxHeartbeats 1400000 in
/-- Equation (S10.3) follows from (S10.16) at the admissible starting
cutoff. The shift constant works for every separated subsequence. -/
theorem comb_one_sided_of_S10_16 {D : CombDesign} (hD : D.allowed) [IsProbabilityMeasure D.visitLaw]
    {t d : ℝ} (ht : t ∈ Ioo (325/1000 : ℝ) (375/1000)) (hd : 0 < d) (hd₁ : d ≤ 1/100)
    (hflat : ∀ y, |y-t| ≤ d → Icc (y-2*d) (y+2*d) ⊆ combAnchorFlatCore)
    {χ ω : ℝ → ℝ} (hmχ : Measurable χ) (hmω : Measurable ω)
    (hχ : ∀ r, χ r ∈ Icc 0 1) (hω : ∀ r, ω r ∈ Icc 0 1)
    (hχ₀ : ∀ r ∈ Icc (0:ℝ) 1, χ r = 0) (hχ₁ : ∀ r, 2 ≤ r → χ r = 1)
    (hω₀ : ∀ r, 2*d ≤ r → ω r = 0) (hω₁ : ∀ r, r ≤ d → ω r = 1)
    (hsign : S10_16 D t d χ ω (combSchedule D))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν = volume.restrict I) : CombOneSided D t ν := by
  let μ := combSchedule D
  letI : IsProbabilityMeasure μ := comb_schedule_probability hD
  let P := rowProbability padding μ (inferInstance : IsProbabilityMeasure μ)
  let Q := dyadicNoiseMeasure.prod dyadicNoiseMeasure
  let J := combRows D
  let σ := Real.sqrt (2*D.kappa/3)
  let ρ := d/8
  have hκ := comb_kappa_pos hD
  have hσ : 0 < σ := Real.sqrt_pos.2 (by positivity)
  have hvar : σ^2 = 2*D.kappa/3 := Real.sq_sqrt (by positivity)
  have hσscale : (2/σ)^(2/3 : ℝ) = cherScale 1 D.kappa := by
    simpa [cherScale] using LEANBP.chernoff_scale hσ hκ hvar
  have hJ := comb_rows_measurable hD
  have hμ : μ.map visitPair = D.visitLaw := comb_schedule_pair D
  have hμJ : μ.map visitPair = originalDesign 0 1 J := hμ.trans (comb_rows_law D).symm
  have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hj : J (t,t) = D.kappa := comb_anchor_flat_row hD (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht)
  have hdiag : 0 < J (t,t) := hj ▸ hκ
  obtain ⟨K,hK,hcapD⟩ := comb_density_bounds hD
  obtain ⟨H,_,hR2⟩ := comb_rows_r2 hD
  obtain ⟨A,hreg⟩ := comb_rows_lipschitz_on_strip hD
  have hcap (p : ℝ × ℝ) (_ : p ∈ I ×ˢ I) : J p ∈ Icc 0 K := hcapD (min p.1 p.2,max p.1 p.2)
  have hγ : (0 : ℝ≥0) < 1 := by norm_num
  have hcont := continuousAt_holder_diagonal htI (show (0:ℝ) < 7/100 by norm_num) hγ hreg.holderOnWith
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρw : ρ < 7/100 := by dsimp [ρ]; linarith
  have hρ₀ : 0 < t-ρ := by dsimp [ρ]; linarith [ht.1]
  have hρ₁ : t+ρ < 1 := by dsimp [ρ]; linarith [ht.2]
  have hrow : ∀ᵐ x ∂(volume : Measure ℝ).restrict I,
      x ∈ Icc (t-ρ) (t+ρ) → RowIntegralBound J x H := Eventually.of_forall fun x _ => hR2 x
  have hwindow (z : ℝ) (R : ℕ) (hR : 0 < R) :
      WindowLimit P brownianProbability R (oracleScore (B := continuousDyadic) σ z)
        (retainedOracle t (5/12) z R) := by
    rw [show σ = Real.sqrt (2*J (t,t)/3) by rw [hj]]
    exact rough_retained_oracle_window padding μ hJ hμJ htI (by norm_num) hγ hcap
      hreg.holderOnWith (by norm_num) (by norm_num) hR
  obtain ⟨c,hc,BLoc,hBloc,htilt⟩ := eventual_comb_negative_tilt_on_ball hD ht hd hd₁ hflat
    hmχ hmω hχ hω hχ₀ hχ₁ hω₀ hω₁ μ hμ padding hsign
  refine ⟨c/σ^2,by positivity,?_⟩
  intro idx hidx a ha hsep z
  let N := D.n ∘ idx
  let f := Filter.map N atTop
  let m := c*a
  let z' := z+m/σ^2
  let score := oracleScore (B := continuousDyadic) σ z'
  have hN : Tendsto N atTop atTop := (comb_sizes_strictMono hD).tendsto_atTop.comp hidx.tendsto_atTop
  have hf : f ≤ atTop := hN
  have hfit (e : ℝ) (he : 0 < e) : ∃ B > (0 : ℝ), ∀ᶠ n in f,
      Except (sampleLaw μ id n) (ENNReal.ofReal e) (fun row =>
        ∀ F ∈ fits row, inFittingBalls (twoVisitDesign μ) t ρ B BLoc n F ∧
          radialTilt (foldedRow (symmetricRow D.density) F t) ρ (cutoff (5/12) n) /
            (scale n*Real.log n) ≤ -m) := htilt idx hidx a ha hsep e he
  have hleft := left_crossing_of_nonpositive_tilt μ hJ hμJ (comb_rows_symmetric D) hK hρ
    hρw hγ hdiag hcap hreg.holderOnWith hrow hρ₀ hρ₁ hf (by
      intro e he
      obtain ⟨B,hB,hfit⟩ := hfit e he
      exact ⟨B,hB,BLoc,hBloc,hfit.mono (fun _ h => h.mono le_rfl fun _ hr F hF =>
        ⟨(hr F hF).1,(hr F hF).2.trans (neg_nonpos.mpr (mul_nonneg hc.le ha.le))⟩)⟩)
  have hmeas (q : ℚ) : Measurable (fun ω => score ω q) :=
    oracleScore_measurable measurable_continuousDyadic σ z' q
  have hpaths := oracle_paths measurable_continuousDyadic continuousDyadic_finiteIndependentIncrements
    (fun _ _ => continuousDyadic_increment_law) ae_continuous_continuousDyadic hκ hσ hvar z'
  have hsignR := LEANBP.window_sign_limit Q (fun R => LEANINT.measurable_windowMin hmeas R)
    (LEANINT.measurable_wholeMin hmeas) (hpaths.mono fun ω hpath =>
      LEANBP.eventually_eq_whole_argmin (LEANINT.wholeMin_unique hpath.1 hpath.2.1 hpath.2.2)
        (fun R => (LEANINT.windowMin_spec hpath.1 R).2))
  haveI : NoAtoms (chernoffLaw : Measure ℝ) := dyadic_chernoff_noAtoms
  have hcher := LEANBP.chernoff_sign Q (chernoffLaw : Measure ℝ)
    (show 0 < (2/σ)^(2/3:ℝ) by positivity) (LEANINT.measurable_wholeMin hmeas)
    (dyadic_oracle_whole_law hκ hσ hvar z')
  rw [hσscale] at hcher
  unfold Measure.real at hcher
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic] at hcher
  let τ : Set ℝ := {u | cherScale 1 D.kappa*u ≤ z+c/σ^2*a}
  have hset : (fun u => cherScale 1 D.kappa*u) ⁻¹' Iic z' = τ := by
    ext u
    change cherScale 1 D.kappa*u ≤ z' ↔ cherScale 1 D.kappa*u ≤ z+c/σ^2*a
    rw [show z' = z+c/σ^2*a by dsimp [z',m]; ring]
  rw [hset] at hcher
  have hwhole : Q.real {ω | 0 < LEANINT.wholeMin (score ω)} = (chernoffLaw : Measure ℝ).real τ := hcher
  let E (n : ℕ) : Set (OriginalSample n) := {s | highestScaledFit t s ≤ z}
  change (chernoffLaw : Measure ℝ) τ ≤ liminf (fun j => originalSampleLaw ν D.visitLaw (N j) (E (N j))) atTop
  apply ENNReal.le_of_forall_pos_le_add
  intro e he _
  let e₀ := (e : ℝ)/3
  have he₀ : 0 < e₀ := div_pos (by exact_mod_cast he) (by norm_num)
  obtain ⟨R,hR,hL,hBrownian⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((hleft z (e₀/5) (by positivity)).and ((tendsto_order.1 hsignR).1 _
      (sub_lt_self _ he₀)))).exists
  have hlimit := windowLimit_shift_test hσ (hwindow z R hR) m
  obtain ⟨δ,ξ,hδ,hδR,hξ,hgap⟩ := oracle_gaps_of_window_limit hR hlimit hmeas
    (oracle_window_unique measurable_continuousDyadic continuousDyadic_finiteIndependentIncrements
      (fun _ _ => continuousDyadic_increment_law) ae_continuous_continuousDyadic hσ z' R)
    (oracle_window_nonzero measurable_continuousDyadic continuousDyadic_finiteIndependentIncrements
      (fun _ _ => continuousDyadic_increment_law) ae_continuous_continuousDyadic hσ z' hR) he₀
  obtain ⟨B,hB,hjoint⟩ := hfit (e₀/5) (by positivity)
  have hswitch := eventual_shifted_gap_implies_all_below μ hJ hμJ (comb_rows_symmetric D) hK hρ hρw
    hγ hcont hdiag hcap hreg.holderOnWith hrow hρ₀ hρ₁ hf z R hB.le hBloc.le hδ hδR hξ he₀ hL hjoint
  let L := liminf (fun j => originalSampleLaw ν D.visitLaw (N j) (E (N j))) atTop
  have hmass : ENNReal.ofReal ((chernoffLaw : Measure ℝ).real τ-(e:ℝ)) ≤ L := by
    refine le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (x := 1)
      fun j => prob_le_one) ?_
    have hevent := hf (eventually_ge_atTop (2:ℕ))
    filter_upwards [show ∀ᶠ j in atTop, N j ≥ 2 from hevent, hN.eventually hgap,
      show ∀ᶠ j in atTop, _ from hswitch] with j hn hgapn hsw
    let n := N j
    have hpr := rowProbability_prefix padding μ inferInstance n
    have hpad := LEANJ4B.except_map_pullback (measurable_prefix n) (hpr.symm ▸ hsw)
    obtain ⟨bad,_,hgood,hbad⟩ := hpad
    let e' := OrderIso.refl ℝ
    let g := originalRow e' ∘ samplePrefix n
    have hg : Measurable g := (measurable_originalRow e').comp (measurable_prefix n)
    have hmap : (P n : Measure Outcomes).map g = originalSampleLaw ν D.visitLaw n := by
      rw [← Measure.map_map (measurable_originalRow e') (measurable_prefix n), hpr,
        comb_original_sample_transport hD ν hν n]
    let pos := LEANINT.oracleGapSet (fun ω s => retainedOracle t (5/12) z R n ω s-m*(s+R))
      R ξ (Icc (-(R:ℝ)) δ)
    have hsub : pos \ bad ⊆ g ⁻¹' E n := by
      rintro ω ⟨hp,hb⟩
      let row := samplePrefix n ω
      have hb' := hgood ω hb hp
      have htG (G : ℝ → ℝ) (hG : G ∈ originalFits 0 1 (g ω)) : scaledError t n (G t) ≤ z := by
        have h : G ∈ fits row := by
          have heq := originalFits_transport (a := 0) (b := 1) e' (by simp [e']) (by simp [e']) row G
          simpa only [e',OrderIso.symm_refl,OrderIso.coe_refl,comp_id] using heq.mp hG
        exact (LEANBP.normalized_le_iff hn (G t) t z).2 (hb' G h)
      have hrows : ∀ i, (g ω i).1 ∈ orderedTriangle 0 1 := by
        intro i
        exact ⟨(row i).1.2.2 0,(row i).1.2.2 1,(row i).1.2.1 (by decide : (0 : Fin 2) < 1)⟩
      exact csSup_le ⟨_,mem_image_of_mem _ (LEANEXIST.originalRepresentative_mem_originalFits (by norm_num) n _ hrows)⟩
        (by rintro _ ⟨G,hG,rfl⟩; exact htG G hG)
    have hE := nullMeasurableSet_upper_envelope_le hD htI ν hν n z
    have hmeasure : (P n : Measure Outcomes) (g ⁻¹' E n) = originalSampleLaw ν D.visitLaw n (E n) := by
      rw [← Measure.map_apply₀ hg.aemeasurable (hmap.symm ▸ hE),hmap]
    have hreal := (le_measureReal_diff (μ := (P n : Measure Outcomes)) (s₁ := pos) (s₂ := bad)).trans
      (measureReal_mono hsub)
    have hbad' := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad).trans_eq (ENNReal.toReal_ofReal he₀.le)
    change (P n : Measure Outcomes).real bad ≤ e₀ at hbad'
    have hgap' := hgapn.1
    have hprob : (chernoffLaw : Measure ℝ).real τ-(e:ℝ) ≤
        (originalSampleLaw ν D.visitLaw n).real (E n) := by
      rw [hwhole] at hBrownian
      change Q.real {ω | 0 < LEANINT.windowMin R (score ω)} - e₀ ≤
        (P n : Measure Outcomes).real pos at hgap'
      rw [show (P n : Measure Outcomes).real (g ⁻¹' E n) =
        (originalSampleLaw ν D.visitLaw n).real (E n) from congrArg ENNReal.toReal hmeasure] at hreal
      linarith only [hBrownian,hgap',hreal,hbad',show (e:ℝ) = 3*e₀ by dsimp [e₀]; ring]
    exact (ENNReal.ofReal_le_ofReal hprob).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  have hfin := measure_ne_top (chernoffLaw : Measure ℝ) τ
  by_cases hsmall : (chernoffLaw : Measure ℝ).real τ ≤ (e:ℝ)
  · have hsmall' := ENNReal.ofReal_le_ofReal hsmall
    rw [Measure.real, ENNReal.ofReal_toReal hfin, ENNReal.ofReal_coe_nnreal] at hsmall'
    exact hsmall'.trans (le_add_left le_rfl)
  · have hnon : 0 ≤ (chernoffLaw : Measure ℝ).real τ-(e:ℝ) := sub_nonneg.mpr (le_of_not_ge hsmall)
    calc
      _ = ENNReal.ofReal ((chernoffLaw : Measure ℝ).real τ-(e:ℝ)) + e := by
        rw [← ENNReal.ofReal_coe_nnreal (p := e),← ENNReal.ofReal_add hnon e.coe_nonneg, sub_add_cancel,
          Measure.real, ENNReal.ofReal_toReal hfin]
      _ ≤ _ := add_le_add_right hmass _

#print axioms comb_one_sided_of_S10_16

end GW.LEANFULLD
