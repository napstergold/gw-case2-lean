import GW.LEANINT10.Density
import GW.LEANINT10.Selection

/-! The compact smooth case-two NPMLE limit in original time coordinates. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANINT10

open LEANG1 LEANMIX LEANUNIF LEANINT3

noncomputable section

private def padding : Observation :=
  (⟨fun i => ((i.val : ℝ) + 1) / 3, ⟨by
      intro i j hij
      have h : (i.val : ℝ) < j.val := by exact_mod_cast hij
      linarith, by intro i; fin_cases i <;> norm_num⟩⟩, 0)

/-- Theorem 1 for the compact smooth design. Every maximizing selection
whose target value is measurable has the Chernoff limit on the independent
original marked-sample law. The densities are given by smooth extensions
of their restrictions to the compact interval and the closed triangle. -/
theorem compact_design_limit
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)]
    (hk : ContDiff ℝ 2 k)
    (hk₀ : ∀ p, p.1 ∈ Icc a b → p.2 ∈ Icc a b → p.1 ≤ p.2 → 0 ≤ k p)
    (hkpos : 0 < k (t₀,t₀))
    (chooseFit : (n : ℕ) → OriginalSample n → ℝ → ℝ)
    (hvalue : ∀ n, Measurable (fun s => chooseFit n s t₀))
    (hfit : ∀ n, ∀ᵐ s ∂originalSampleLaw ν (originalDesign a b k) n,
      chooseFit n s ∈ originalFits a b s) :
    let scaled := fun (n : ℕ) s => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) *
      (chooseFit n s t₀ - cdf ν t₀)
    let dilation := fun x : ℝ => (6 * f t₀ ^ 2 / k (t₀,t₀)) ^ (1 / 3 : ℝ) * x
    Tendsto (fun n => ProbabilityMeasure.map
      (⟨originalSampleLaw ν (originalDesign a b k) n, inferInstance⟩ :
        ProbabilityMeasure (OriginalSample n))
      (measurable_const.mul ((hvalue n).sub measurable_const) : Measurable (scaled n)).aemeasurable)
      atTop (𝓝 (chernoffLaw.map
        (measurable_const.mul measurable_id : Measurable dilation).aemeasurable)) := by
  intro scaled dilation
  let y := cdf ν t₀
  let μ := compactScheduleLaw a b k (cdf ν)
  have hfc := hf.continuous.continuousOn (s := Icc a b)
  have hkc := hk.continuous.continuousOn
    (s := {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2})
  letI : IsProbabilityMeasure μ := LEANINT4.compact_schedule_probability ht hfc hpos ν hν k
  obtain ⟨e, g, _, hQ, he, ha, hb, hg, hg₀, hgf⟩ :=
    smooth_compact_clock (ht.1.trans ht.2) hf hpos ν hν
  obtain ⟨J, G, K, hJ, hG, hJG, hK, hJ₀, hcap, hLip, hμ, hdiag, horig, hinv⟩ :=
    transport_inspection_density ht hfc hpos ν hν hk hk₀ e hQ he ha hb hg hg₀ hgf
  have hyt : y = e t₀ := (he (Ioo_subset_Icc_self ht)).symm
  have hy : y ∈ Ioo (0:ℝ) 1 := by
    rw [hyt, ← ha, ← hb]
    exact ⟨e.strictMono ht.1, e.strictMono ht.2⟩
  have hleft : e.symm y = t₀ := by rw [hyt, e.symm_apply_apply]
  have hdiag' : 0 < J (y,y) := by
    rw [hdiag]
    exact div_pos hkpos (pow_pos (hpos _ (Ioo_subset_Icc_self ht)) 2)
  obtain ⟨D, hD, κ, hκ, hlo, hhi, hpositive⟩ :=
    LEANINT9.compact_window_of_positive_diagonal hy hJ.continuousAt hdiag'
  have hpre := LEANPRE2.preliminaryExteriorEvent_of_smooth_density μ hJ.measurable hμ
    hK hJ₀ hcap hLip hG hJG hD hκ hlo hhi hpositive
  have hanchor := LEANANCH2.anchor_event_of_compact_window μ hJ.measurable hJ₀ hμ
    hK hcap hLip hG hJG hD hκ hlo hhi hpositive
  have hmargins := LEANINT9.halving_event_of_preliminary_exterior μ hJ.measurable hμ
    hJ₀ hcap hD hκ hlo hhi hpositive hpre
  have htilt := LEANINT9.fitting_and_tilt_from_compact_sampling μ padding hJ.measurable hμ
    hK hJ₀ hcap hLip hD hκ hlo hhi hpositive hmargins hanchor
  obtain ⟨hR, hL, hslab⟩ := compact_cut_budgets_of_fitting_and_tilt μ hJ.measurable hμ
    hK hD hJ.continuousAt hdiag' hcap (fun p _ => hJ₀ p) hLip (by linarith) (by linarith) htilt
  let fitQ (n : ℕ) (s : Sample n) := chooseFit n (originalRow e s) ∘ e.symm
  have htarget (n : ℕ) (s : Sample n) : fitQ n s y = chooseFit n (originalRow e s) t₀ := by
    simp only [fitQ, Function.comp_apply, hleft]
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
  have hlim := LEANINT8.compact_design_of_crossings_and_slabs ht hfc hpos ν hν k hkc hkpos
    fitQ hvalQ hR hL hslab hfitQ
  convert hlim using 1
  funext n
  apply ProbabilityMeasure.toMeasure_injective
  change (originalSampleLaw ν (originalDesign a b k) n).map (scaled n) =
    (sampleLaw μ id n).map (fun s => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) * (fitQ n s y - y))
  rw [← hraw n, Measure.map_map (measurable_const.mul ((hvalue n).sub measurable_const))
    (measurable_originalRow e)]
  simp only [scaled, Function.comp_def, htarget, y]

#print axioms compact_design_limit
#print axioms LEANPRE2.preliminaryExteriorEvent_of_smooth_density
#print axioms LEANANCH2.anchor_event_of_compact_window
#print axioms LEANINT8.compact_design_of_crossings_and_slabs
#print axioms LEANINT3.chernoffLaw

end
end GW.LEANINT10
