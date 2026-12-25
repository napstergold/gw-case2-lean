import GW.LEANFULLA.MixedLimit
import GW.LEANFULLB.FixedTruthMixedBridge
import GW.LEANFULLB.FixedTruthZeroDiagonal

/-! Theorem 3 in the mixed experiment, for ordinary maximizing CDFs. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace GW.LEANFULLB

open LEANMIX (Cell Design visitMeasure)
open LEANFULLA (ScheduleDraw Sample quantileOccupied sampleLaw)

/-- A measurable selection of ordinary maximizers has the positive
Chernoff limit in the reduced mixed experiment. -/
theorem fixed_truth_mixed_positive_limit {a b t : ℝ} (ν : ProbabilityMeasure ℝ)
    {f : ℝ → ℝ} (hf : EventDensity a b ν f) (ht : t ∈ Ioo a b)
    {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (hpos : 0 < J (cdf (ν : Measure ℝ) t, cdf (ν : Measure ℝ) t))
    {choose : (n : ℕ) → Rows Cell n → ℝ → ℝ}
    (h : IsSelection (mixedSamples μ) (fun _ => mixedOriginalMaximizers a b ν) choose t) :
    letI : Fact ((∑' m, μ m univ) = 1) := ⟨hμ.1⟩
    Tendsto (fun n => ProbabilityMeasure.map
      (⟨mixedSamples μ n, inferInstance⟩ : ProbabilityMeasure (Rows Cell n))
      ((measurable_const.mul ((h.1 n).sub measurable_const) :
        Measurable (fun row => scaledAt n (choose n row) t (cdf (ν : Measure ℝ) t))).aemeasurable))
      atTop (𝓝 (chernoffAt ((6 / J (cdf (ν : Measure ℝ) t, cdf (ν : Measure ℝ) t)) ^ (1 / 3 : ℝ)))) := by
  dsimp only
  letI : Fact ((∑' m, μ m univ) = 1) := ⟨hμ.1⟩
  let y := cdf (ν : Measure ℝ) t
  let H := cdf (ν : Measure ℝ)
  obtain ⟨e, he, ha, hb⟩ := eventDensity_orderIso (ht.1.trans ht.2) ν hf
  obtain ⟨c, hc, hclower⟩ := hf.positive
  have hevent : LEANFULLA.SmoothEventLaw a b ν f :=
    ⟨hf.smooth, fun u hu => hc.trans_le (hclower u hu), hf.law⟩
  obtain ⟨hH, hI⟩ := LEANFULLA.cdf_clock (ht.1.trans ht.2) hevent
  let η : ProbabilityMeasure (ScheduleDraw a b) :=
    ⟨fixedTruthScheduleLaw μ e ha hb, fixed_truth_schedule_probability hμ.1 e ha hb⟩
  have hm : Measurable H := (monotone_cdf _).measurable
  have he' : EqOn e H (Ioo a b) := he.mono Ioo_subset_Icc_self
  have hd := fixed_truth_schedule_smooth hμ e he' ha hb hm hH hI
  let reduce (n : ℕ) (w : Sample a b n) : Rows Cell n := fun i => quantileOccupied hH hI (w i)
  have hred (n : ℕ) : Measurable (reduce n) :=
    measurable_pi_lambda _ fun i =>
      (LEANFULLA.measurable_quantileOccupied hm hH hI).comp (measurable_pi_apply i)
  have hmap (n : ℕ) : (sampleLaw η ν n).map (reduce n) = mixedSamples μ n :=
    fixed_truth_schedule_marked_samples ν hμ.1 e he' ha hb hH hI n
  let lift (n : ℕ) (w : Sample a b n) : ℝ → ℝ := choose n (reduce n w)
  have hmeas (n : ℕ) : Measurable (fun w => lift n w t) := (h.1 n).comp (hred n)
  have hfit (n : ℕ) : ∀ᵐ w ∂sampleLaw η ν n, lift n w ∈
      LEANFULLA.maximizingFits LEANFULLA.likelihood w := by
    have hfit := h.2 n
    have hfibre := mixed_ae_maximizers_transport ν e he ha hb μ n hμ.1
    rw [← hmap n] at hfit hfibre
    filter_upwards [ae_of_ae_map (hred n).aemeasurable hfit,
      ae_of_ae_map (hred n).aemeasurable hfibre] with w hw hfib
    apply (LEANFULLA.maximizingFits_quantile_iff hH hI e he' w (lift n w)).mpr
    change lift n w ∘ e.symm ∈
      LEANFULLA.maximizingFits LEANMIX.reducedLikelihood (reduce n w)
    rw [LEANFULLA.mixed_maximizingCDFs_eq]
    exact (hfib _).mp hw
  have hlimit := LEANFULLA.mixed_inspection_limit ν f η s₀ s₁ J hevent ht hd hpos lift hmeas hfit
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have hstat (n : ℕ) : Measurable (fun row => scaledAt n (choose n row) t y) :=
    measurable_const.mul ((h.1 n).sub measurable_const)
  have hdil : Measurable (fun z : ℝ => LEANFULLA.mixedFactor J y * z) :=
    measurable_const.mul measurable_id
  have htest := hlimit g
  simp only [chernoffAt, ProbabilityMeasure.toMeasure_map]
  change Tendsto (fun n => ∫ x, g x ∂(mixedSamples μ n).map
      (fun row => scaledAt n (choose n row) t y)) atTop
    (𝓝 (∫ x, g x ∂standardChernoff.toMeasure.map (fun z => LEANFULLA.mixedFactor J y * z)))
  have hchange (n : ℕ) :
      (∫ x, g x ∂(mixedSamples μ n).map (fun row => scaledAt n (choose n row) t y)) =
        ∫ row, g (scaledAt n (choose n row) t y) ∂mixedSamples μ n :=
    integral_map (hstat n).aemeasurable g.continuous.measurable.aestronglyMeasurable
  simp_rw [hchange]
  rw [integral_map hdil.aemeasurable g.continuous.measurable.aestronglyMeasurable]
  have hcomp (n : ℕ) :
      (∫ row, g (scaledAt n (choose n row) t y) ∂mixedSamples μ n) =
        ∫ w, g (scaledAt n (lift n w) t y) ∂sampleLaw η ν n := by
    rw [← hmap n]
    exact integral_map (hred n).aemeasurable
      (g.continuous.measurable.comp (hstat n)).aestronglyMeasurable
  exact htest.congr' (Eventually.of_forall fun n => (hcomp n).symm)

/-- Tightness, the positive limit, and the all-interpolation
zero-diagonal bounds of Theorem 3 for mixed schedules. -/
theorem fixed_truth_mixed : FixedTruthMixed := by
  intro a b t ν f μ s₀ s₁ J hμ hf ht hvisit
  dsimp only
  intro h₀ h₁ htail
  letI : Fact ((∑' m, μ m univ) = 1) := ⟨hμ.1⟩
  let y := cdf (ν : Measure ℝ) t
  have hy := (LEANFULLA.cdf_clock (ht.1.trans ht.2)
    (show LEANFULLA.SmoothEventLaw a b ν f from
      ⟨hf.smooth, fun u hu => by
        obtain ⟨c, hc, hclower⟩ := hf.positive
        exact hc.trans_le (hclower u hu), hf.law⟩)).2 ht
  have hy' := Ioo_subset_Icc_self hy
  have hn : 0 ≤ J (y,y) := hμ.2.2.2.2.2.2.1 (y,y) ⟨hy', hy', le_rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_, fun hzero =>
    fixed_truth_mixed_zero_diagonal ν hf ht hμ hvisit hzero htail h₀ h₁⟩
  · intro h
    by_contra hpos
    exact fixed_truth_mixed_not_tight ν hf ht hμ hvisit
      (le_antisymm (le_of_not_gt hpos) hn) htail h₀ h₁ h
  · intro hpos
    obtain ⟨choose, hchoose⟩ := exists_mixed_original_selection (ht.1.trans ht.2) ν hf μ hμ.1 t
    exact ⟨choose, hchoose, eventual_tail_bound_of_weak_limit _
      (fun n => measurable_const.mul ((hchoose.1 n).sub measurable_const))
      (fixed_truth_mixed_positive_limit ν hf ht hμ hpos hchoose)⟩
  · intro hpos choose hchoose
    exact fixed_truth_mixed_positive_limit ν hf ht hμ hpos hchoose

end GW.LEANFULLB
