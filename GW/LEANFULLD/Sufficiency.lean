import GW.LEANFULLD.Window
import GW.LEANFULLC.RoughCrossingBoth

/-! The fixed and growing windows give the usual likelihood switch
when the comb's starting term is negligible. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLD

open LEANG1 LEANMIX LEANINT2 LEANINT3 LEANINT7 LEANINT8 LEANINT10 LEANFULLC
open LEANJ5B (measurable_reverseVisits reverseVisits reflect_compact_design)
open private compact_limit_of_gap_signs from GW.LEANINT7.Main
open private padding from GW.LEANINT6.Main

private abbrev I := Icc (0 : ℝ) 1

set_option maxHeartbeats 850000 in
/-- The ordinary comb fit satisfies the two crossing bounds and the
slab budget in the sufficiency regime. -/
theorem comb_cut_budgets {D : CombDesign} (hD : D.allowed)
    {t : ℝ} (ht : t ∈ Ioo (325/1000 : ℝ) (375/1000))
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (obs : Observation) (hthreshold : Tendsto D.threshold atTop (𝓝 0)) :
    FiniteRowCutBudgets μ t := by
  let J := combRows D
  let w : ℝ := 7/100
  have hJ := comb_rows_measurable hD
  have hμJ : μ.map visitPair = originalDesign 0 1 J := hμ.trans (comb_rows_law D).symm
  have hsym := comb_rows_symmetric D
  have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have htflat := Ioo_subset_Icc_self ht
  have hj : 0 < J (t,t) := by
    rw [show J (t,t) = D.kappa from comb_anchor_flat_row hD htflat htflat]
    exact comb_kappa_pos hD
  obtain ⟨K,hK,hKbound⟩ := comb_density_bounds hD
  obtain ⟨H,_,hR2⟩ := comb_rows_r2 hD
  obtain ⟨A,hLip⟩ := comb_rows_lipschitz_on_strip hD
  have hreg : HolderOnWith A 1 J (diagonalStrip w) := hLip.holderOnWith
  have hcap (p : ℝ × ℝ) (_ : p ∈ I ×ˢ I) : J p ∈ Icc 0 K :=
    hKbound (min p.1 p.2,max p.1 p.2)
  obtain ⟨d,hd,hdw,hlo,hhi,hfit⟩ :=
    eventual_comb_window_fitting hD ht μ hμ obs hthreshold
  have hR2₀ : ∀ᵐ x ∂(volume : Measure ℝ).restrict I,
      x ∈ Icc (t-d) (t+d) → RowIntegralBound J x H :=
    Eventually.of_forall fun x _ => hR2 x
  have hγ : (0 : ℝ≥0) < 1 := zero_lt_one
  have hcont := continuousAt_holder_diagonal htI (show 0 < w by norm_num [w]) hγ hreg
  have hright := rough_rightCrossings_of_fitting_and_tilt μ hJ hμJ hsym
    hK hd hdw hγ hj hcap hreg hR2₀ hlo hhi hfit
  have hslab := rough_slab_of_fitting_and_tilt μ hJ hμJ hsym hK hd hdw hγ
    hcont hcap hreg hR2₀ hlo hhi hfit
  let R (p : ℝ × ℝ) : ℝ × ℝ := (1-p.2,1-p.1)
  let J' := J ∘ R
  let μ' := μ.map reverseVisits
  have hJ' : Measurable J' :=
    hJ.comp ((measurable_const.sub measurable_snd).prodMk (measurable_const.sub measurable_fst))
  letI : IsProbabilityMeasure μ' := isProbabilityMeasure_map measurable_reverseVisits.aemeasurable
  have hμ' : μ'.map visitPair = originalDesign 0 1 J' := reflect_compact_design μ hJ hμJ
  have hsym' (x u : ℝ) : J' (x,u) = J' (u,x) := hsym (1-u) (1-x)
  have hmem (x) (hx : x ∈ I) : 1-x ∈ I := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hcap' (p) (hp : p ∈ I ×ˢ I) : J' p ∈ Icc 0 K :=
    hcap (R p) ⟨hmem _ hp.2,hmem _ hp.1⟩
  have hstrip (p) (hp : p ∈ diagonalStrip w) : R p ∈ diagonalStrip w := by
    refine ⟨⟨hmem _ hp.1.2,hmem _ hp.1.1⟩,?_⟩
    change |(1-p.1)-(1-p.2)| ≤ w
    rw [show 1-p.1-(1-p.2) = p.2-p.1 by ring]
    exact hp.2
  have hRdist (p q : ℝ × ℝ) : dist (R p) (R q) = dist p q := by
    simp only [R, Prod.dist_eq, Real.dist_eq]
    rw [show 1-p.2-(1-q.2) = -(p.2-q.2) by ring, show 1-p.1-(1-q.1) = -(p.1-q.1) by ring,
      abs_neg,abs_neg,max_comm]
  have hreg' : HolderOnWith A 1 J' (diagonalStrip w) := by
    intro p hp q hq
    change edist (J (R p)) (J (R q)) ≤ _
    simpa only [edist_dist, hRdist] using hreg _ (hstrip _ hp) _ (hstrip _ hq)
  have hj' : 0 < J' (1-t,1-t) := by
    change 0 < J (1-(1-t),1-(1-t))
    rwa [sub_sub_cancel]
  have hR2' := ae_rowIntegralBound_reflect hJ hsym hR2₀
  rw [show 1-(t+d) = (1-t)-d by ring,show 1-(t-d) = (1-t)+d by ring] at hR2'
  have hleft := rough_rightCrossings_of_fitting_and_tilt μ' hJ' hμ' hsym'
    hK hd hdw hγ hj' hcap' hreg' hR2' (by linarith) (by linarith)
    (rough_window_fitting_reflect μ hsym hfit)
  exact cut_budgets_of_crossings_and_slabs (weak_crossings_of_reflection μ hright hleft) hslab

set_option maxHeartbeats 800000 in
theorem comb_sufficiency {D : CombDesign} (hD : D.allowed) [IsProbabilityMeasure D.visitLaw]
    {t : ℝ} (ht : t ∈ Ioo (325/1000 : ℝ) (375/1000))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν = volume.restrict I) :
    CombSufficiency D t ν := by
  intro hthreshold chooseFit hvalue hfit
  let μ := combSchedule D
  letI : IsProbabilityMeasure μ := comb_schedule_probability hD
  let e := OrderIso.refl ℝ
  let J := combRows D
  let select (n : ℕ) (row : Sample n) := chooseFit n (originalRow e row)
  let P := rowProbability padding μ (inferInstance : IsProbabilityMeasure μ)
  let σ := Real.sqrt (2*D.kappa/3)
  have hκ := comb_kappa_pos hD
  have hσ : 0 < σ := Real.sqrt_pos.2 (by positivity)
  have hvar : σ^2 = 2*(D.kappa/(1:ℝ)^2)/3 := by
    rw [show σ = Real.sqrt (2*D.kappa/3) from rfl,Real.sq_sqrt (by positivity),one_pow,div_one]
  have hJ := comb_rows_measurable hD
  have hμ : μ.map visitPair = D.visitLaw := comb_schedule_pair D
  have hμJ : μ.map visitPair = originalDesign 0 1 J := hμ.trans (comb_rows_law D).symm
  have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hj : J (t,t) = D.kappa :=
    comb_anchor_flat_row hD (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht)
  obtain ⟨K,_,hcap⟩ := comb_density_bounds hD
  obtain ⟨A,hreg⟩ := comb_rows_lipschitz_on_strip hD
  have hcont := continuousAt_holder_diagonal htI (show (0:ℝ) < 7/100 by norm_num)
    (show (0:ℝ≥0) < 1 by norm_num) hreg.holderOnWith
  have hwindow (z : ℝ) (R : ℕ) (hR : 0 < R) :
      WindowLimit P LEANI1.brownianProbability R
        (LEANG5.oracleScore (B := LEANH3.continuousDyadic) σ z)
        (retainedOracle t (5/12) z R) := by
    rw [show σ = Real.sqrt (2*J (t,t)/3) by rw [hj]]
    exact rough_retained_oracle_window padding μ hJ hμJ htI (by norm_num)
      (show (0:ℝ≥0) < 1 by norm_num) (fun p _ => hcap (min p.1 p.2,max p.1 p.2))
      hreg.holderOnWith (by norm_num) (by norm_num) hR
  have hpadFit (n : ℕ) :
      ∀ᵐ ω ∂(P n : Measure Outcomes), select n (samplePrefix n ω) ∈ fits (samplePrefix n ω) := by
    apply ae_of_ae_map (μ := (P n : Measure Outcomes)) (p := fun row => select n row ∈ fits row)
      (measurable_prefix n).aemeasurable
    rw [rowProbability_prefix]
    have hmap : (sampleLaw μ id n).map (originalRow e) = originalSampleLaw ν D.visitLaw n :=
      comb_original_sample_transport hD ν hν n
    have hsel : ∀ᵐ row ∂(sampleLaw μ id n), select n row ∈ originalFits 0 1 (originalRow e row) :=
      ae_of_ae_map (measurable_originalRow e).aemeasurable (hmap.symm ▸ hfit n)
    filter_upwards [hsel] with row hrow
    have h := originalFits_transport (a := 0) (b := 1) e
      (by simp [e]) (by simp [e]) row (select n row)
    simpa only [e,OrderIso.symm_refl,OrderIso.coe_refl, comp_id] using h.mp hrow
  have hlim := compact_limit_of_gap_signs P t htI select hpadFit
    (fun n => ((hvalue n).comp (measurable_originalRow e)).comp (measurable_prefix n))
    one_pos hκ hσ hvar hwindow
    (gap_signs_of_cut_budgets padding μ inferInstance hJ hμJ htI hcont (by change 0 < J (t,t); rwa [hj])
      (comb_cut_budgets hD ht μ hμ padding hthreshold))
  unfold HasChernoffLimit
  convert hlim using 2 with n
  apply ProbabilityMeasure.toMeasure_injective
  let f (row : OriginalSample n) := scaledError t n (chooseFit n row t)
  have hf : Measurable f := measurable_const.mul ((hvalue n).sub measurable_const)
  change (originalSampleLaw ν D.visitLaw n).map f =
    (P n : Measure Outcomes).map ((f ∘ originalRow e) ∘ samplePrefix n)
  rw [← Measure.map_map (hf.comp (measurable_originalRow e)) (measurable_prefix n),
    rowProbability_prefix, ← Measure.map_map hf (measurable_originalRow e),
    comb_original_sample_transport hD ν hν n]

#print axioms comb_cut_budgets
#print axioms comb_sufficiency

end GW.LEANFULLD
