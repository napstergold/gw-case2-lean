import GW.LEANFULLB.MixedClock
import GW.LEANFULLB.Supnorm

/-! Transport local quantile bounds through the event clock and cover the
original interval. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX
open private supError_clock_eq from GW.LEANFULLB.MixedFibre

/-- The mixed upper bound follows from local quantile bounds for the full
maximizing fibre at each point with positive diagonal density. -/
theorem mixed_original_supnorm_upper_of_local {a b l u : ℝ}
    (ν : ProbabilityMeasure ℝ) {f : ℝ → ℝ} (hf : EventDensity a b ν f)
    {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) (hal : a < l) (hlu : l < u) (hub : u < b)
    (hdiag : ∀ t ∈ Icc l u, 0 < J (cdf (ν : Measure ℝ) t, cdf (ν : Measure ℝ) t))
    (hlocal : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < J (y,y) →
      ∃ d > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop,
        mixedSamples μ n {row | ∃ F ∈ maximizingCDFs row, ∃ t ∈ Metric.ball y d,
          C * cubeRate n < |F t - t|} ≤ ENNReal.ofReal ε) :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop,
      mixedSamples μ n {row | ∃ F ∈ mixedOriginalMaximizers a b ν row,
        C * cubeRate n < supError (Icc l u) F (cdf (ν : Measure ℝ))} ≤ ENNReal.ofReal ε := by
  obtain ⟨e, he, ha, hb⟩ := eventDensity_orderIso (hal.trans (hlu.trans hub)) ν hf
  have hK : Icc l u ⊆ Icc a b := fun _ ht => ⟨hal.le.trans ht.1, ht.2.trans hub.le⟩
  have hlocal' (y : ℝ) (hy : y ∈ Icc (e l) (e u)) :
      ∃ d > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop,
        mixedSamples μ n {row | ∃ F ∈ maximizingCDFs row, ∃ t ∈ Metric.ball y d,
          C * cubeRate n < |F t - t|} ≤ ENNReal.ofReal ε := by
    have hyl : 0 < e l := ha ▸ e.strictMono hal
    have hyu : e u < 1 := hb ▸ e.strictMono hub
    obtain ⟨t, ht, rfl⟩ := (e.image_Icc l u).symm ▸ hy
    apply hlocal (e t)
    · exact ⟨hyl.trans_le hy.1, hy.2.trans_lt hyu⟩
    · rw [he (hK ht)]
      exact hdiag t ht
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := supnorm_upper_of_local (mixedSamples μ)
    (fun _ => maximizingCDFs) id isCompact_Icc
    (nonempty_Icc.mpr (e.monotone hlu.le)) hlocal' ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with n hn
  refine (measure_mono_ae ?_).trans hn
  filter_upwards [mixed_ae_maximizers_transport ν e he ha hb μ n hμ.1] with row hrow
  rintro ⟨F, hF, herr⟩
  refine ⟨F ∘ e.symm, (hrow F).mp hF, ?_⟩
  rwa [← e.image_Icc l u, supError_clock_eq ν e he hK]

#print axioms mixed_original_supnorm_upper_of_local

end GW.LEANFULLB
