import GW.LEANI1.Window
import GW.LEANI2.SwitchException

/-! Integrate the retained-oracle and common-exception estimates on the
compact experiment, then state the limit on the actual finite sample laws. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANINT4

open LEANG1 LEANG5 LEANINT2 LEANINT3 LEANH3

noncomputable section

/-- A measurable bounded version of the quantile density suffices for
the oracle array. The bound comes from compactness before transformation. -/
private theorem bounded_quantile_design
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ)
    (hk : ContinuousOn k {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2}) :
    ∃ J : ℝ × ℝ → ℝ, ∃ K : ℝ, Measurable J ∧
      (compactScheduleLaw a b k (cdf ν)).map visitPair = originalDesign 0 1 J ∧
      ∀ p ∈ orderedTriangle 0 1, |J p| ≤ K := by
  obtain ⟨hc, ha, hb, hd⟩ := compact_event_cdf (ht.1.trans ht.2) hf
    (fun t ht => (hpos t ht).le) ν hν
  have hder (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (cdf ν) (f t) t ∧ 0 < f t :=
    ⟨hd t ht, hpos t (Ioo_subset_Icc_self ht)⟩
  obtain ⟨Q, hQc, hQ, hmono, hright, _⟩ := compact_inverse (ht.1.trans ht.2) hc ha hb hder
  let T := {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2}
  let U := orderedTriangle 0 1
  have hT : IsCompact T := by
    have hclosed := isClosed_le (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
      continuous_snd
    have heq : T = (Icc a b ×ˢ Icc a b) ∩ {p : ℝ × ℝ | p.1 ≤ p.2} := by
      ext p
      simp only [T, mem_setOf_eq, mem_inter_iff, mem_prod, and_assoc]
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right hclosed
  have hmaps : MapsTo (Prod.map Q Q) U T := by
    intro p hp
    exact ⟨Ioo_subset_Icc_self (hQ.mapsTo hp.1),
      Ioo_subset_Icc_self (hQ.mapsTo hp.2.1), (hmono hp.1 hp.2.1 hp.2.2).le⟩
  let g := fun p : ℝ × ℝ => k p / (f p.1 * f p.2)
  have hg : ContinuousOn g T := by
    refine hk.div ((hf.comp continuous_fst.continuousOn (fun p hp => hp.1)).mul
      (hf.comp continuous_snd.continuousOn (fun p hp => hp.2.1))) ?_
    exact fun p hp => mul_ne_zero (hpos p.1 hp.1).ne' (hpos p.2 hp.2.1).ne'
  obtain ⟨K, hK⟩ := hT.bddAbove_image hg.abs
  have hU : IsOpen U :=
    (isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_Ioo.preimage continuous_snd).inter (isOpen_lt continuous_fst continuous_snd))
  classical
  let J := U.piecewise (quantileDensity Q f k) (fun _ => 0)
  have hJ : ContinuousOn (quantileDensity Q f k) U :=
    hg.comp ((hQc.comp continuous_fst).prodMk (hQc.comp continuous_snd)).continuousOn hmaps
  refine ⟨J, K, hJ.measurable_piecewise continuous_zero.continuousOn hU.measurableSet, ?_, ?_⟩
  · rw [compactScheduleLaw_pair (monotone_cdf ν).measurable hQ hmono hright
      (fun _ _ => hQc.continuousAt) (fun _ hu => hder _ (hQ.mapsTo hu))]
    apply LEANH1.design_eq_of_eqOn_triangle
    intro p hp
    exact (piecewise_eq_of_mem _ _ _ hp).symm
  · intro p hp
    rw [show J p = quantileDensity Q f k p from piecewise_eq_of_mem _ _ _ hp]
    exact hK (mem_image_of_mem (fun p => |g p|) (hmaps hp))

/-- The compact inspection schedule is normalized by the sampling construction. -/
theorem compact_schedule_probability
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)] :
    IsProbabilityMeasure (compactScheduleLaw a b k (cdf ν)) := by
  obtain ⟨_, _, _, _, _, _, hprob, _⟩ := compact_experiment ht hf hpos ν hν k
  exact hprob

/-- The two round-I handoffs give the compact limit for every measurable
selection on the actual finite sample. The sample estimates still to prove
are the two cell-moment limits, the mesh bound and the analytic budgets. -/
theorem compact_design_of_sample_estimates
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ) [IsProbabilityMeasure (originalDesign a b k)]
    (hk : ContinuousOn k {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2})
    (hkpos : 0 < k (t₀, t₀)) (d : Observation)
    (chooseFit : (n : ℕ) → Sample n → ℝ → ℝ)
    (hvalue : ∀ n, Measurable (fun s => chooseFit n s (cdf ν t₀))) :
    let y := cdf ν t₀
    let μ := compactScheduleLaw a b k (cdf ν)
    let hμ := compact_schedule_probability ht hf hpos ν hν k
    letI : IsProbabilityMeasure μ := hμ
    let P := rowProbability d μ hμ
    let α : ℝ := 5 / 12
    let σ₂ := 2 * (k (t₀, t₀) / f t₀ ^ 2) / 3
    (∀ n, ∀ᵐ s ∂sampleLaw μ id n, chooseFit n s ∈ fits s) →
    (∀ (z : ℝ) (R : ℕ) (s t : ℝ), -(R : ℝ) ≤ s → s ≤ t → t ≤ R →
      Tendsto (fun n : ℕ => (n : ℝ) * ∫ o, LEANI1.cell y α z s t n o ∂observationLaw μ id)
        atTop (𝓝 (σ₂ / 2 * ((t - z) ^ 2 - (s - z) ^ 2)))) →
    (∀ (z : ℝ) (R : ℕ) (s t : ℝ), -(R : ℝ) ≤ s → s ≤ t → t ≤ R →
      Tendsto (fun n : ℕ => (n : ℝ) * ∫ o, LEANI1.cell y α z s t n o ^ 2 ∂observationLaw μ id)
        atTop (𝓝 (σ₂ * (t - s)))) →
    (∀ (z : ℝ) (R : ℕ), 0 < R → ∀ a > 0, ∃ C ≥ (0 : ℝ),
      ∀ r ∈ Ioc (0 : ℝ) 1, ∀ᶠ n in atTop,
        (P n : Measure Outcomes)
          (LEANFCLT3.oscFailure
            (fun ω (s : LEANG4.Window (R : ℝ)) => retainedOracle y α z R n ω s) r a) ≤
          ENNReal.ofReal (C * (r + (Real.log n ^ (-α)) ^ 2))) →
    LEANI2.AnalyticBudgets P y (retainedOracle y α) →
    let scaled := fun (n : ℕ) s => ((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ) *
      (chooseFit n s y - y)
    let dilation := fun x : ℝ => (6 * f t₀ ^ 2 / k (t₀, t₀)) ^ (1 / 3 : ℝ) * x
    Tendsto (fun n => ProbabilityMeasure.map
      (⟨sampleLaw μ id n, sampleLaw_probability μ LEANMIX.validCDF_id n⟩ :
        ProbabilityMeasure (Sample n))
          (measurable_const.mul ((hvalue n).sub measurable_const) :
            Measurable (scaled n)).aemeasurable) atTop
      (𝓝 (chernoffLaw.map (measurable_const.mul measurable_id :
        Measurable dilation).aemeasurable)) := by
  intro y μ hμ P α σ₂ hfit hmean hsecond hmesh hbudgets scaled dilation
  letI : IsProbabilityMeasure μ := hμ
  obtain ⟨J, K, hJ, hdesign, hK⟩ := bounded_quantile_design ht hf hpos ν hν k hk
  obtain ⟨hy, _⟩ := LEANI2.compact_design_density_version ht hf hpos ν hν k hk hkpos
  have hα : 0 < α := by norm_num [α]
  have hσ₂ : 0 < σ₂ := by
    have hf₀ := hpos t₀ (Ioo_subset_Icc_self ht)
    dsimp [σ₂]
    positivity
  have hsq := Real.sq_sqrt hσ₂.le
  have hwindow (z : ℝ) (R : ℕ) (hR : 0 < R) :
      WindowLimit P LEANI1.brownianProbability R
        (LEANG5.oracleScore (B := continuousDyadic) (Real.sqrt σ₂) z)
        (retainedOracle y α z R) :=
    LEANI1.windowLimit_of_cell_moments_and_mesh d μ hJ hdesign hK hy.1 hy.2 hα R
      (by simpa only [hsq] using hmean z R)
      (by simpa only [hsq] using hsecond z R) (hmesh z R hR)
  have hswitch := LEANI2.compact_switch_exception_of_analytic_budgets
    ht hf hpos ν hν k hk hkpos d (retainedOracle y α) hμ hbudgets
  have hpadFit (n : ℕ) :
      ∀ᵐ ω ∂(P n : Measure Outcomes), chooseFit n (samplePrefix n ω) ∈ fits (samplePrefix n ω) := by
    apply ae_of_ae_map (μ := (P n : Measure Outcomes)) (p := fun s => chooseFit n s ∈ fits s)
      (measurable_prefix n).aemeasurable
    change ∀ᵐ s ∂(rowProbability d μ hμ n : Measure Outcomes).map (samplePrefix n),
      chooseFit n s ∈ fits s
    rw [rowProbability_prefix]
    exact hfit n
  have hlim := compact_design_from_sampling ht hf hpos ν hν k hkpos d
    dyadicNoiseMeasure continuousDyadic measurable_continuousDyadic
    continuousDyadic_finiteIndependentIncrements (fun _ _ => continuousDyadic_increment_law)
    ae_continuous_continuousDyadic (Real.sqrt_pos.2 hσ₂) hsq
    (fun n ω => chooseFit n (samplePrefix n ω))
    (fun n => (hvalue n).comp (measurable_prefix n))
    (retainedOracle y α) hμ hpadFit hwindow hswitch
  convert hlim using 2 with n
  apply ProbabilityMeasure.toMeasure_injective
  change (sampleLaw μ id n).map (scaled n) =
    (P n : Measure Outcomes).map (scaled n ∘ samplePrefix n)
  rw [← Measure.map_map (measurable_const.mul ((hvalue n).sub measurable_const))
    (measurable_prefix n), rowProbability_prefix]

#print axioms bounded_quantile_design
#print axioms compact_schedule_probability
#print axioms compact_design_of_sample_estimates

end
end GW.LEANINT4
