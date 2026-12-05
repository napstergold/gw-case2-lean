import GW.LEANWHIT.Extension
import GW.LEANINT10.Main

/-! The compact design limit with intrinsic closed-support regularity. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANWHIT

open LEANG1 LEANINT3 LEANINT10

private theorem originalDesign_congr {a b : ℝ} {k K : ℝ × ℝ → ℝ}
    (h : EqOn K k (triangle a b)) :
    originalDesign a b K = originalDesign a b k := by
  unfold originalDesign
  apply withDensity_congr_ae
  have hmeas : MeasurableSet (orderedTriangle a b) :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  filter_upwards [ae_restrict_mem hmeas (μ := volume)] with p hp
  have hp' : p ∈ triangle a b :=
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩
  simp only [Function.comp_apply, h hp']

/-- Theorem 1 on the original marked-sample law, with C² hypotheses on
the closed event interval and the closed ordered inspection triangle. -/
theorem compact_design_limit
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)]
    (hk : ContDiffOn ℝ 2 k (triangle a b))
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
  obtain ⟨F, hF, hF_eq⟩ := contDiff_extension_Icc (ht.1.trans ht.2) hf
  obtain ⟨K, hK, hK_eq⟩ := contDiff_extension_triangle (ht.1.trans ht.2) hk
  have hν' : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ F) := by
    rw [hν]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc (μ := volume)] with t ht'
    simp only [Function.comp_apply, hF_eq ht']
  have hdesign := originalDesign_congr hK_eq
  letI : IsProbabilityMeasure (originalDesign a b K) := hdesign.symm ▸ inferInstance
  have hfit' (n : ℕ) : ∀ᵐ s ∂originalSampleLaw ν (originalDesign a b K) n,
      chooseFit n s ∈ originalFits a b s := by
    simpa only [hdesign] using hfit n
  have hF_pos (t : ℝ) (h : t ∈ Icc a b) : 0 < F t := by rw [hF_eq h]; exact hpos t h
  have hK₀ (p : ℝ × ℝ) (h₁ : p.1 ∈ Icc a b) (h₂ : p.2 ∈ Icc a b) (h₃ : p.1 ≤ p.2) :
      0 ≤ K p := by rw [hK_eq ⟨h₁, h₂, h₃⟩]; exact hk₀ p h₁ h₂ h₃
  have ht' := Ioo_subset_Icc_self ht
  have hdiag : K (t₀,t₀) = k (t₀,t₀) := hK_eq ⟨ht', ht', le_rfl⟩
  have hK_pos : 0 < K (t₀,t₀) := hdiag ▸ hkpos
  have hlimit := LEANINT10.compact_design_limit ht hF hF_pos ν hν'
    K hK hK₀ hK_pos chooseFit hvalue hfit'
  simpa only [hdesign, hF_eq ht', hdiag] using hlimit

#print axioms compact_design_limit

end GW.LEANWHIT
