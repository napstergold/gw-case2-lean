import GW.LEANFULLC.RoughLimit
import GW.LEANFULLC.LipschitzSchedule
import GW.LEANFULLC.HolderSchedule
import GW.LEANFULLC.StripCriterion

/-! The three physical regularity alternatives for Theorem 9. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANINT3 LEANINT10

private abbrev I := Icc (0 : ℝ) 1

noncomputable section

set_option maxHeartbeats 900000 in
/-- Transfer the probability-clock limit through the original likelihood
fibre and the independent original marked-sample law. -/
private theorem rough_limit_on_original_clock
    {a b target : ℝ} (ht : target ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {c : ℝ≥0} (hc : 0 < c)
    (hfloor : ∀ x ∈ Icc a b, (c : ℝ) ≤ f x)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)]
    (hk : 0 < k (target,target))
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hsym : ∀ x u, J (x,u) = J (u,x))
    {width K C M : ℝ} {A γ : ℝ≥0} (hwidth : 0 < width)
    (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 K)
    (hreg : HolderOnWith A γ J (diagonalStrip width)) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hshift : ∀ s : ℝ, 0 < s → s < 1 →
      (∫ x in Icc 0 (1-s), visitRowIncrement J (x+s,x)) ≤ M*s^(γ : ℝ))
    (hR2 : ∀ x ∈ I, RowIntegralBound J x C)
    (hμ : (compactScheduleLaw a b k (cdf ν)).map visitPair = originalDesign 0 1 J)
    (hdiag : J (cdf ν target,cdf ν target) = k (target,target) / f target^2)
    (chooseFit : FitSelection) (hvalue : ∀ n, Measurable (fun s => chooseFit n s target))
    (hfit : MaximizingSelection a b ν (originalDesign a b k) chooseFit) :
    HasChernoffLimit ν (originalDesign a b k) target (cdf ν target)
      (cherScale (f target) (k (target,target))) chooseFit hvalue := by
  let y := cdf ν target
  let μ := compactScheduleLaw a b k (cdf ν)
  have hpos x hx : 0 < f x := (NNReal.coe_pos.mpr hc).trans_le (hfloor x hx)
  obtain ⟨e,_,_,he,ha,hb,_,_,_,_,_,_,_⟩ :=
    continuous_compact_clock (ht.1.trans ht.2) hf hc hfloor ν hν
  obtain ⟨_,horig,hprob,hy,_,hinv⟩ := clock_schedule_transport ht hf hpos ν hν k e he ha hb
  letI : IsProbabilityMeasure μ := hprob
  have hyt : y = e target := (he (Ioo_subset_Icc_self ht)).symm
  have hleft : e.symm y = target := by rw [hyt,e.symm_apply_apply]
  have hf₀ := hpos _ (Ioo_subset_Icc_self ht)
  have hj : 0 < J (y,y) := hdiag ▸ div_pos hk (pow_pos hf₀ 2)
  have hR2' : ∀ᵐ x ∂(volume : Measure ℝ).restrict I,
      x ∈ Icc (y-1) (y+1) → RowIntegralBound J x C :=
    (ae_restrict_mem measurableSet_Icc).mono fun x hx _ => hR2 x hx
  let fitQ (n : ℕ) (s : Sample n) := chooseFit n (originalRow e s) ∘ e.symm
  have htarget (n : ℕ) (s : Sample n) : fitQ n s y = chooseFit n (originalRow e s) target := by
    simp only [fitQ,Function.comp_apply,hleft]
  have hvalQ (n : ℕ) : Measurable (fun s => fitQ n s y) := by
    simpa only [htarget] using (hvalue n).comp (measurable_originalRow e)
  have hraw (n : ℕ) : (sampleLaw μ id n).map (originalRow e) =
      originalSampleLaw ν (originalDesign a b k) n :=
    originalSampleLaw_transport ν μ (originalDesign a b k) e horig hinv n
  have hfitQ (n : ℕ) : ∀ᵐ s ∂sampleLaw μ id n, fitQ n s ∈ fits s := by
    have h := hfit n
    rw [← hraw n] at h
    filter_upwards [ae_of_ae_map (measurable_originalRow e).aemeasurable h] with s hs
    exact (originalFits_transport e ha hb s _).mp hs
  have hlim := rough_probability_clock_limit μ hJ hμ hsym hy hj hwidth one_pos hcap
    hreg hγ₀ hγ₁ hshift hR2' fitQ hvalQ hfitQ
  have hscale : 6/J (y,y) = 6*f target^2/k (target,target) := by
    rw [hdiag,div_div_eq_mul_div]
  unfold HasChernoffLimit cherScale
  convert hlim using 1
  · funext n
    apply ProbabilityMeasure.toMeasure_injective
    change (originalSampleLaw ν (originalDesign a b k) n).map
        (fun s => scaledError y n (chooseFit n s target)) =
      (sampleLaw μ id n).map (fun s => scaledError y n (fitQ n s y))
    have hm : Measurable (fun s : OriginalSample n => scaledError y n (chooseFit n s target)) :=
      measurable_const.mul ((hvalue n).sub measurable_const)
    rw [← hraw n, Measure.map_map hm (measurable_originalRow e)]
    simp only [Function.comp_def,htarget]
  · apply congrArg nhds
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (fun x : ℝ => (6*f target^2/k (target,target))^(1/3:ℝ)*x)
        (chernoffLaw : Measure ℝ) =
      Measure.map (fun x : ℝ => (6/J (y,y))^(1/3:ℝ)*x) (chernoffLaw : Measure ℝ)
    rw [hscale]

set_option maxHeartbeats 900000 in
/-- Theorem 9 of the ready manuscript. Each of the three regularity
conditions gives the same original-time Chernoff limit. -/
theorem rough_visits : RoughVisitsStatement := by
  intro a b target ht f k ν _ _ hν hfloor hkm hnonneg hdiag hcases chooseFit hvalue hfit
  obtain ⟨c₀,hc₀,hf₀⟩ := hfloor
  let c : ℝ≥0 := ⟨c₀,hc₀.le⟩
  have hc : 0 < c := NNReal.coe_pos.mp hc₀
  rcases hcases with ⟨⟨Cf,hf⟩,⟨Ck,hk⟩⟩ | ⟨hpool,⟨α,Cf,hα,hf⟩,hvisits⟩
  · obtain ⟨_,_,J,C,K,hJ,hLip,_,hcap,hsym,hμ,hjd,_,hR1,hR2⟩ :=
      lipschitz_schedule_bounds ht hf hk hc hf₀ hnonneg hdiag ν hν
    have hreg : HolderOnWith C 1 J (diagonalStrip 1) := hLip.holderOnWith.mono inter_subset_left
    exact rough_limit_on_original_clock ht hf.continuousOn hc hf₀ ν hν k hdiag hJ hsym
      one_pos hcap hreg one_pos le_rfl (by simpa only [NNReal.coe_one, Real.rpow_one] using hR1)
      hR2 hμ hjd chooseFit hvalue hfit
  · rcases hvisits with ⟨β,Ck,hβ,hk⟩ | ⟨⟨B₀,hB₀⟩,width,hwidth,⟨β,Ck,hβ,hk⟩,hvariation⟩
    · obtain ⟨_,_,J,C,γ,K,hJ,hγ,hγ₁,hreg,_,hcap,hsym,hμ,hjd,_,hR1,hR2⟩ :=
        global_holder_schedule_bounds ht hf hα hk hβ hc hf₀ hkm hnonneg hdiag hpool ν hν
      exact rough_limit_on_original_clock ht (hf.continuousOn hα) hc hf₀ ν hν k hdiag hJ hsym
        one_pos hcap (hreg.mono (show diagonalStrip 1 ⊆ I ×ˢ I from inter_subset_left)) hγ hγ₁
        hR1 hR2 hμ hjd chooseFit hvalue hfit
    · let B := Real.toNNReal B₀
      have hcap p hp := And.intro (hnonneg p hp)
        ((le_abs_self _).trans ((hB₀ p hp).trans (Real.le_coe_toNNReal B₀)))
      obtain ⟨_,_,J,C,γ,δ,K,M,hJ,hδ,hγ,hγ₁,hreg,_,hbound,hsym,hμ,hjd,_,hR1,hR2⟩ :=
        section_variation_schedule_bounds ht hwidth hf hα hk hβ hc hf₀ hkm
          (B := B) hcap hdiag hpool hvariation.1 hvariation.2.1 hvariation.2.2 ν hν
      exact rough_limit_on_original_clock ht (hf.continuousOn hα) hc hf₀ ν hν k hdiag hJ hsym
        hδ hbound hreg hγ hγ₁ hR1 hR2 hμ hjd chooseFit hvalue hfit

#print axioms rough_visits

end
end GW.LEANFULLC
