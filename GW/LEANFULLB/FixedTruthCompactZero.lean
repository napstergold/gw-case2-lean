import GW.LEANFULLB.FixedTruthCompact
import GW.LEANFULLB.FixedTruthCompactBridge
import GW.LEANFULLB.FixedTruthMixed

/-! Transfer the mixed zero-diagonal conclusion to a compact pair sample. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace GW.LEANFULLB

open LEANFULLA (OriginalSchedule SmoothMixedDesign transformDesign)
open private sigmaMk_embedding from GW.LEANFULLA.Experiment
open private originalSamples_ae_interior from GW.LEANFULLB.FixedTruthCompact
open private measurable_compactQuantileCell from GW.LEANFULLB.FixedTruthCompactBridge

/-- The compact zero-diagonal conclusion follows once the two schedule
tail densities have the local second derivatives required in S15.1. -/
theorem fixed_truth_compact_zero_of_tail_smooth {a b t : ℝ} (ν : ProbabilityMeasure ℝ)
    (ι : ProbabilityMeasure (ℝ × ℝ)) {f : ℝ → ℝ} {k : ℝ × ℝ → ℝ}
    (hf : EventDensity a b ν f) (hk : PairDensity a b ι k) (ht : t ∈ Ioo a b)
    (hvisit : VisitsBoundedBelow
      ((ι.toMeasure.map Prod.fst + ι.toMeasure.map Prod.snd).map (cdf (ν : Measure ℝ))))
    (hzero : k (t,t) = 0) (ρ : ProbabilityMeasure (OriginalSchedule a b 1))
    (hpair : ρ.toMeasure.map (fun s => (s.val 0, s.val 1)) = ι.toMeasure)
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hd : SmoothMixedDesign (ρ.toMeasure.map (Sigma.mk 1)) (cdf (ν : Measure ℝ)) s₀ s₁ J)
    (hJzero : J (cdf (ν : Measure ℝ) t, cdf (ν : Measure ℝ) t) = 0)
    (h₀ : ContDiffAt ℝ 2 s₀ (cdf (ν : Measure ℝ) t))
    (h₁ : ContDiffAt ℝ 2 s₁ (cdf (ν : Measure ℝ) t)) :
    FixedTruthConclusion (fun n => ⟨originalSamples ν ι n, inferInstance⟩)
      (fun _ => originalMaximizers) t (cdf (ν : Measure ℝ) t) (k (t,t))
      ((6 * f t ^ 2 / k (t,t)) ^ (1 / 3 : ℝ)) := by
  let H := cdf (ν : Measure ℝ)
  let y := H t
  let η := ρ.toMeasure.map (Sigma.mk 1)
  letI : IsProbabilityMeasure η :=
    isProbabilityMeasure_map ((sigmaMk_embedding (X := OriginalSchedule a b) 1).measurable).aemeasurable
  have hm : Measurable H := (monotone_cdf _).measurable
  obtain ⟨c, hc, hclower⟩ := hf.positive
  have hevent : LEANFULLA.SmoothEventLaw a b ν f :=
    ⟨hf.smooth, fun u hu => hc.trans_le (hclower u hu), hf.law⟩
  obtain ⟨hH, hI⟩ := LEANFULLA.cdf_clock (ht.1.trans ht.2) hevent
  let μ := transformDesign η hH hI
  have hμ : MixedSmooth μ s₀ s₁ J := LEANFULLA.mixed_smooth_for_halving hm hH hI hd
  have hmvisit : VisitsBoundedBelow (LEANMIX.visitMeasure μ) := by
    have hv := (LEANFULLA.intensities_transform η hm hH hI).2.2.2.1
    change LEANMIX.visitMeasure μ = _ at hv
    rw [hv, (fixed_truth_compact_schedule_visits ρ.toMeasure hpair hm).2]
    exact hvisit
  have htail := fixed_truth_compact_schedule_tail_positive ρ.toMeasure hpair hm hd hvisit (hI ht)
  obtain ⟨hescape, C, hC, hrate⟩ :=
    fixed_truth_mixed_zero_diagonal ν hf ht hμ hmvisit hJzero htail h₀ h₁
  obtain ⟨e, he, ha, hb⟩ := eventDensity_orderIso (ht.1.trans ht.2) ν hf
  have hbound (n : ℕ) (bad : Set (Rows LEANMIX.Cell n))
      (A : Set (Rows OriginalRecord n))
      (hA : ∀ᵐ row ∂originalSamples ν ι n, ∀ F : ℝ → ℝ,
        F ∈ originalMaximizers row ↔
          F ∈ mixedOriginalMaximizers a b ν (fun i => compactQuantileCell H (row i)))
      (hsub : ∀ row ∈ A,
        (∀ F : ℝ → ℝ, F ∈ originalMaximizers row ↔
          F ∈ mixedOriginalMaximizers a b ν (fun i => compactQuantileCell H (row i))) →
        (fun i => compactQuantileCell H (row i)) ∈ bad) :
      originalSamples ν ι n A ≤ mixedSamples μ n bad := by
    let reduce (row : Rows OriginalRecord n) (i : Fin n) := compactQuantileCell H (row i)
    have hred : Measurable reduce :=
      measurable_pi_lambda _ fun i => (measurable_compactQuantileCell hm).comp (measurable_pi_apply i)
    rw [← fixed_truth_compact_marked_samples ν ι ρ hpair hH hI n]
    refine (measure_mono_ae ?_).trans (Measure.le_map_apply hred.aemeasurable bad)
    exact hA.mono fun row hrow hr => hsub row hr hrow
  have haefit (n : ℕ) : ∀ᵐ row ∂originalSamples ν ι n, ∀ F : ℝ → ℝ,
      F ∈ originalMaximizers row ↔
      F ∈ mixedOriginalMaximizers a b ν (fun i => compactQuantileCell H (row i)) := by
    filter_upwards [originalSamples_ae_interior ν ι hk.law n] with row hr
    exact fixed_truth_compact_maximizers_transport ν e he ha hb row fun i => ⟨(hr i).1, (hr i).2.1⟩
  have hesc (M : ℝ) : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      originalSamples ν ι n {row | ∃ F ∈ originalMaximizers row, |scaledAt n F t y| ≤ M} ≤
        ENNReal.ofReal ε := by
    intro ε hε
    filter_upwards [hescape M ε hε] with n hn
    refine (hbound n _ _ (haefit n) ?_).trans hn
    rintro row ⟨F, hF, hM⟩ hrow
    exact ⟨F, (hrow F).mp hF, hM⟩
  refine ⟨⟨?_, fun hpos => (hpos.ne' hzero).elim⟩, fun hpos => (hpos.ne' hzero).elim,
    fun _ => ⟨hesc, C, hC, ?_⟩⟩
  · intro h
    exact False.elim (no_tight_selection_of_escape
      (fun n => ⟨originalSamples ν ι n, inferInstance⟩) (fun _ => originalMaximizers) t y hesc h)
  · intro ε hε
    filter_upwards [hrate ε hε] with n hn
    refine (hbound n _ _ (haefit n) ?_).trans hn
    intro row hbad hrow
    exact fun ⟨heq, hrate⟩ => hbad
      ⟨fun F hF G hG => heq F ((hrow F).mp hF) G ((hrow G).mp hG),
        fun F hF => hrate F ((hrow F).mp hF)⟩

end GW.LEANFULLB
