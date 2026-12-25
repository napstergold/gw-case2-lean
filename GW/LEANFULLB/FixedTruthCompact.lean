import GW.LEANFULLB.CompactUpper
import GW.LEANFULLB.FixedTruthLogic
import GW.LEANFULLB.MixedClock
import GW.LEANWHIT.Main

/-! The positive compact branch of the fixed-truth criterion. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANG1 (Observation Sample orderedTriangle originalDesign visitPair visitPair_embedding)
open LEANINT10 (originalFits originalFits_transport originalRow)

open private padding originalCell_endpoints originalMaximizers_mem_originalFits
  from GW.LEANFULLB.CompactUpper
open private isCDF_comp_clock from GW.LEANFULLB.MixedFibre
open private visitPair_range from GW.LEANG1.Design

private theorem originalSamples_ae_interior {a b : ℝ} (ν : ProbabilityMeasure ℝ)
    (ι : ProbabilityMeasure (ℝ × ℝ)) {k : ℝ × ℝ → ℝ}
    (hι : (ι : Measure (ℝ × ℝ)) = originalDesign a b k) (n : ℕ) :
    ∀ᵐ row ∂originalSamples ν ι n, ∀ i, (row i).1 ∈ orderedTriangle a b := by
  have hs : MeasurableSet (orderedTriangle a b) :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hpair : ∀ᵐ p ∂(ι : Measure (ℝ × ℝ)), p ∈ orderedTriangle a b := by
    rw [hι, originalDesign]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hs)
  have hraw : ∀ᵐ p ∂(ι : Measure (ℝ × ℝ)).prod (ν : Measure ℝ),
      p.1 ∈ orderedTriangle a b := by
    rw [Measure.ae_prod_iff_ae_ae (hs.preimage measurable_fst)]
    filter_upwards [hpair] with p hp
    exact Eventually.of_forall fun _ => hp
  have hm : Measurable (fun (s : Rows ((ℝ × ℝ) × ℝ) n) i => observedOriginal (s i)) :=
    measurable_pi_lambda _ fun i => measurable_observedOriginal.comp (measurable_pi_apply i)
  have hset : MeasurableSet {row : Rows OriginalRecord n | ∀ i, (row i).1 ∈ orderedTriangle a b} := by
    rw [show {row : Rows OriginalRecord n | ∀ i, (row i).1 ∈ orderedTriangle a b} =
      ⋂ i : Fin n, {row | (row i).1 ∈ orderedTriangle a b} by ext; simp]
    exact MeasurableSet.iInter fun i => hs.preimage (measurable_fst.comp (measurable_pi_apply i))
  rw [originalSamples, ae_map_iff hm.aemeasurable hset]
  refine eventually_all.mpr fun i => ?_
  exact (Measure.tendsto_eval_ae_ae
    (μ := fun _ : Fin n => (ι : Measure (ℝ × ℝ)).prod (ν : Measure ℝ)) (i := i)).eventually
      (p := fun p : (ℝ × ℝ) × ℝ => p.1 ∈ orderedTriangle a b) hraw

private theorem compact_representative_cdf {n : ℕ} (s : Sample n) :
    IsCDF (LEANH4.representative s) := by
  let H : StieltjesFunction := ⟨LEANH4.representative s,
    (LEANH4.representative_mem_fits s).1.1, LEANH4.representative_rightContinuous s⟩
  have hbot : Tendsto H atBot (𝓝 0) := tendsto_const_nhds.congr'
    ((eventually_le_atBot (0 : ℝ)).mono fun _ hx => (LEANH4.representative_zero s hx).symm)
  have htop : Tendsto H atTop (𝓝 1) := tendsto_const_nhds.congr'
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hx => (LEANH4.representative_one s hx).symm)
  refine ⟨H.measure, ⟨by rw [H.measure_univ hbot htop, sub_zero, ENNReal.ofReal_one]⟩, ?_⟩
  exact congrArg (fun K : StieltjesFunction => (K : ℝ → ℝ))
    (cdf_measure_stieltjesFunction H hbot htop).symm

theorem compact_original_selection {a b t : ℝ} (ht : t ∈ Ioo a b)
    (ν : ProbabilityMeasure ℝ) (ι : ProbabilityMeasure (ℝ × ℝ))
    {f : ℝ → ℝ} {k : ℝ × ℝ → ℝ} (hf : EventDensity a b ν f) (hk : PairDensity a b ι k) :
    ∃ choose, IsSelection (originalSamples ν ι) (fun _ => originalMaximizers) choose t := by
  obtain ⟨e, _, ha, hb⟩ := eventDensity_orderIso (ht.1.trans ht.2) ν hf
  let decode : ℝ × ℝ → LEANMIX.Schedule 1 := Function.extend visitPair id (fun _ => padding.1)
  let input (n : ℕ) (s : Rows OriginalRecord n) : Sample n :=
    fun i => (decode (Prod.map e e (s i).1), (s i).2)
  have hdec : Measurable decode := visitPair_embedding.measurable_extend measurable_id measurable_const
  have hm (n : ℕ) : Measurable (input n) := by
    have hpair : Measurable (Prod.map e e : ℝ × ℝ → ℝ × ℝ) :=
      (e.continuous.measurable.comp measurable_fst).prodMk
        (e.continuous.measurable.comp measurable_snd)
    exact measurable_pi_lambda _ fun i =>
      ((hdec.comp (hpair.comp measurable_fst)).prodMk measurable_snd).comp (measurable_pi_apply i)
  let choose (n : ℕ) (s : Rows OriginalRecord n) := LEANH4.representative (input n s) ∘ e
  refine ⟨choose, (fun n => LEANH4.measurable_representative.comp ((hm n).prodMk measurable_const)), ?_⟩
  intro n
  filter_upwards [originalSamples_ae_interior ν ι hk.law n] with s hs
  have hrow : originalRow e (input n s) = s := by
    funext i
    let p := (s i).1
    have hp := hs i
    have h₀ : e p.1 ∈ Ioo (0 : ℝ) 1 := ⟨ha ▸ e.strictMono hp.1.1, hb ▸ e.strictMono hp.1.2⟩
    have h₁ : e p.2 ∈ Ioo (0 : ℝ) 1 := ⟨ha ▸ e.strictMono hp.2.1.1, hb ▸ e.strictMono hp.2.1.2⟩
    have hpair : Prod.map e e p ∈ orderedTriangle 0 1 :=
      ⟨h₀, h₁, e.strictMono hp.2.2⟩
    obtain ⟨v, hv⟩ : Prod.map e e p ∈ range visitPair := visitPair_range.symm ▸ hpair
    have hdecode : decode (Prod.map e e p) = v := by
      rw [← hv]
      exact visitPair_embedding.injective.extend_apply _ _ _
    change (Prod.map e.symm e.symm (visitPair (decode (Prod.map e e p))), (s i).2) = s i
    rw [hdecode, hv]
    exact Prod.ext (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _)) rfl
  have hfit : choose n s ∈ originalFits a b s := by
    have hfit' : choose n s ∈ originalFits a b (originalRow e (input n s)) := by
      apply (originalFits_transport e ha hb (input n s) _).mpr
      simpa only [choose, comp_def, e.apply_symm_apply] using LEANH4.representative_mem_fits (input n s)
    simpa only [hrow] using hfit'
  have hCDF := isCDF_comp_clock (compact_representative_cdf (input n s)) e
  have hend (i : Fin n) :
      (cellEndpoints ((originalCell ∘ s) i) : Set ℝ) ⊆ Ioo a b :=
    originalCell_endpoints _ (hs i)
  exact (maximizingCDFs_iff_monotone_competitors (originalCell ∘ s)
    (ht.1.trans ht.2) hend hCDF).mpr (fun G hG hG' => hfit.2 G ⟨hG, hG'⟩)

theorem compact_fixed_truth_positive_limit {a b t : ℝ} (ht : t ∈ Ioo a b)
    (ν : ProbabilityMeasure ℝ) (ι : ProbabilityMeasure (ℝ × ℝ))
    {f : ℝ → ℝ} {k : ℝ × ℝ → ℝ} (hf : EventDensity a b ν f) (hk : PairDensity a b ι k)
    (hpos : 0 < k (t,t)) {choose : (n : ℕ) → Rows OriginalRecord n → ℝ → ℝ}
    (h : IsSelection (originalSamples ν ι) (fun _ => originalMaximizers) choose t) :
    Tendsto (fun n => ProbabilityMeasure.map
      (⟨originalSamples ν ι n, inferInstance⟩ : ProbabilityMeasure (Rows OriginalRecord n))
      ((measurable_const.mul ((h.1 n).sub measurable_const) :
        Measurable (fun row => scaledAt n (choose n row) t (cdf (ν : Measure ℝ) t))).aemeasurable))
      atTop (𝓝 (chernoffAt ((6 * f t ^ 2 / k (t,t)) ^ (1 / 3 : ℝ)))) := by
  letI : IsProbabilityMeasure (originalDesign a b k) := hk.law ▸ inferInstance
  have hfit (n : ℕ) : ∀ᵐ s ∂LEANINT10.originalSampleLaw ν (originalDesign a b k) n,
      choose n s ∈ originalFits a b s := by
    rw [← hk.law]
    change ∀ᵐ s ∂originalSamples ν ι n, choose n s ∈ originalFits a b s
    filter_upwards [h.2 n, originalSamples_ae_interior ν ι hk.law n] with s hs hs'
    exact originalMaximizers_mem_originalFits (ht.1.trans ht.2) hs' hs
  obtain ⟨c, hc, hc'⟩ := hf.positive
  have hfpos (x : ℝ) (hx : x ∈ Icc a b) : 0 < f x := hc.trans_le (hc' x hx)
  have hlim := LEANWHIT.compact_design_limit ht hf.smooth hfpos
    (ν : Measure ℝ) hf.law k hk.smooth (fun p h₁ h₂ h₃ => hk.nonneg p ⟨h₁,h₂,h₃⟩)
    hpos choose h.1 hfit
  have hP (n : ℕ) : (⟨LEANINT10.originalSampleLaw ν (originalDesign a b k) n, inferInstance⟩ :
      ProbabilityMeasure (Rows OriginalRecord n)) = ⟨originalSamples ν ι n, inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    change LEANINT10.originalSampleLaw ν (originalDesign a b k) n = originalSamples ν ι n
    rw [← hk.law]
    rfl
  convert hlim using 1
  funext n
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, hP]
  rfl

/-- The entire positive branch, including tightness for an ordinary CDF maximizer. -/
theorem compact_fixed_truth_of_positive {a b t : ℝ} (ht : t ∈ Ioo a b)
    (ν : ProbabilityMeasure ℝ) (ι : ProbabilityMeasure (ℝ × ℝ))
    {f : ℝ → ℝ} {k : ℝ × ℝ → ℝ} (hf : EventDensity a b ν f) (hk : PairDensity a b ι k)
    (hpos : 0 < k (t,t)) :
    FixedTruthConclusion (fun n => ⟨originalSamples ν ι n, inferInstance⟩)
      (fun _ => originalMaximizers) t (cdf (ν : Measure ℝ) t) (k (t,t))
      ((6 * f t ^ 2 / k (t,t)) ^ (1 / 3 : ℝ)) := by
  refine ⟨⟨fun _ => hpos, fun _ => ?_⟩, fun _ _ h => compact_fixed_truth_positive_limit ht ν ι hf hk hpos h,
    fun hzero => False.elim (hpos.ne' hzero)⟩
  obtain ⟨choose, hchoose⟩ := compact_original_selection ht ν ι hf hk
  exact ⟨choose, hchoose, eventual_tail_bound_of_weak_limit _
    (fun n => measurable_const.mul ((hchoose.1 n).sub measurable_const))
    (compact_fixed_truth_positive_limit ht ν ι hf hk hpos hchoose)⟩

#print axioms compact_original_selection
#print axioms compact_fixed_truth_positive_limit
#print axioms compact_fixed_truth_of_positive

end GW.LEANFULLB
