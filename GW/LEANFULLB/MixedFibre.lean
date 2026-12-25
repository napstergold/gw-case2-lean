import GW.LEANFULLB.Interpolation
import GW.LEANMIX.Hellinger
import Mathlib.Order.Filter.AtTopBot.Map

/-! The occupied-cell support and deterministic likelihood comparison for
mixed schedules. These steps do not require a local fitting event. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX

private def QuantileCell : Cell → Prop
  | .inl t => t ∈ Ioo 0 1
  | .inr (.inl p) => p ∈ LEANG1.orderedTriangle 0 1
  | .inr (.inr t) => t ∈ Ioo 0 1

private theorem measurableSet_quantileCell : MeasurableSet {c | QuantileCell c} := by
  refine measurableSet_sum_iff.mpr ⟨measurableSet_Ioo, ?_⟩
  refine measurableSet_sum_iff.mpr ⟨?_, measurableSet_Ioo⟩
  exact (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))

private theorem occupied_quantileCell {j : ℕ} (v : Schedule j) (i : Fin (j + 2)) :
    QuantileCell (occupied v i) := by
  induction i using Fin.cases with
  | zero => exact v.property.2 0
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [occupied_last]
      exact v.property.2 _
    | cast k =>
      rw [occupied_middle]
      exact ⟨v.property.2 _, v.property.2 _, v.property.1 (Fin.castSucc_lt_succ k)⟩

private theorem ae_mixed_valid (μ : Design) (n : ℕ)
    (hμ : (∑' j, μ j univ) = 1) :
    ∀ᵐ row ∂mixedSamples μ n, ∀ i, QuantileCell (row i) := by
  let bad : Set Cell := {c | ¬ QuantileCell c}
  have hb : MeasurableSet bad := measurableSet_quantileCell.compl
  have hbase : cellBase μ bad = 0 := by
    rw [cellBase, Measure.sum_apply _ hb]
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    rw [Measure.finset_sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [Measure.map_apply (measurable_occupied i) hb]
    have hempty : (fun v : Schedule j => occupied v i) ⁻¹' bad = ∅ := by
      exact eq_empty_iff_forall_not_mem.mpr fun v hv => hv (occupied_quantileCell v i)
    rw [hempty, measure_empty]
  let law := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
  letI : IsProbabilityMeasure law := ⟨(reduced_mass_univ μ validCDF_id).trans hμ⟩
  have hlaw : law bad = 0 := withDensity_absolutelyContinuous _ _ hbase
  apply eventually_all.mpr
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => law) (i := i)).eventually
    (ae_iff.mpr hlaw)

private theorem endpoints_quantileCell {c : Cell} (hc : QuantileCell c) :
    (cellEndpoints c : Set ℝ) ⊆ Ioo 0 1 := by
  classical
  rcases c with t | ⟨t,u⟩ | u
  · simpa [cellEndpoints, QuantileCell] using hc
  · intro x hx
    simp only [cellEndpoints, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hc.1
    · exact hc.2.1
  · simpa [cellEndpoints, QuantileCell] using hc

private theorem truth_mass_pos {c : Cell} (hc : QuantileCell c) : 0 < cellMass id c := by
  rcases c with t | ⟨t,u⟩ | u
  · exact hc.1
  · exact sub_pos.mpr hc.2.2
  · exact sub_pos.mpr hc.2

/-- Every quantile maximizing CDF assigns positive probability to each
observed cell, almost surely under the mixed experiment. -/
theorem mixed_ae_maximizers_positive (μ : Design) (n : ℕ)
    (hμ : (∑' j, μ j univ) = 1) :
    ∀ᵐ row ∂mixedSamples μ n, ∀ F ∈ maximizingCDFs row, ∀ i, 0 < cellMass F (row i) := by
  filter_upwards [ae_mixed_valid μ n hμ] with row hrow
  intro F hF
  have hendpoint (i : Fin n) : (cellEndpoints (row i) : Set ℝ) ⊆ Ioo 0 1 :=
    endpoints_quantileCell (hrow i)
  have hmax := (maximizingCDFs_iff_monotone_competitors row zero_lt_one hendpoint hF.1).mp hF
  have htruth : 0 < reducedLikelihood row id :=
    Finset.prod_pos fun i _ => truth_mass_pos (hrow i)
  have hprod := htruth.trans_le (hmax id validCDF_id.1 validCDF_id.2)
  obtain ⟨ν, _, rfl⟩ := hF.1
  intro i
  have hnonneg : 0 ≤ cellMass (cdf ν) (row i) := by
    have hi := hrow i
    generalize row i = c at hi ⊢
    rcases c with t | ⟨t,u⟩ | u
    · exact cdf_nonneg ν t
    · exact sub_nonneg.mpr (monotone_cdf ν hi.2.2.le)
    · exact sub_nonneg.mpr (cdf_le_one ν u)
  refine lt_of_le_of_ne hnonneg fun hzero => ?_
  exact hprod.ne' (Finset.prod_eq_zero (Finset.mem_univ i) hzero.symm)

private theorem isCDF_comp_clock {F : ℝ → ℝ} (hF : IsCDF F) (e : ℝ ≃o ℝ) :
    IsCDF (F ∘ e) := by
  obtain ⟨ν, _, rfl⟩ := hF
  let G : StieltjesFunction := ⟨cdf ν ∘ e, (monotone_cdf ν).comp e.monotone,
    fun x => ((cdf ν).right_continuous (e x)).comp e.continuous.continuousWithinAt
      (fun _ ht => e.monotone ht)⟩
  have hbot : Tendsto G atBot (𝓝 0) := (tendsto_cdf_atBot ν).comp e.tendsto_atBot
  have htop : Tendsto G atTop (𝓝 1) := (tendsto_cdf_atTop ν).comp e.tendsto_atTop
  have hprob : IsProbabilityMeasure G.measure :=
    ⟨by rw [G.measure_univ hbot htop, sub_zero, ENNReal.ofReal_one]⟩
  refine ⟨G.measure, hprob, ?_⟩
  exact congrArg (fun H : StieltjesFunction => (H : ℝ → ℝ))
    (cdf_measure_stieltjesFunction G hbot htop).symm

/-- The inverse in the statement is the inverse of any increasing
extension of the event CDF on the closed support. -/
theorem inverseClock_eqOn {a b : ℝ} (ν : ProbabilityMeasure ℝ) (e : ℝ ≃o ℝ)
    (he : EqOn e (cdf (ν : Measure ℝ)) (Icc a b)) (ha : e a = 0) (hb : e b = 1) :
    EqOn (inverseClock a b ν) e.symm (Icc 0 1) := by
  intro y hy
  have hxy : e.symm y ∈ Icc a b := by
    rw [← e.symm_apply_apply a, ← e.symm_apply_apply b, ha, hb]
    exact ⟨e.symm.monotone hy.1, e.symm.monotone hy.2⟩
  refine IsLeast.csInf_eq ⟨⟨hxy, ?_⟩, ?_⟩
  · rw [← he hxy, e.apply_symm_apply]
  · rintro t ⟨ht, hyt⟩
    apply e.symm_apply_le.mpr
    simpa only [he ht] using hyt

private theorem likelihood_clock_eq {a b : ℝ} {n : ℕ} (ν : ProbabilityMeasure ℝ)
    (e : ℝ ≃o ℝ) (he : EqOn e (cdf (ν : Measure ℝ)) (Icc a b))
    (ha : e a = 0) (hb : e b = 1) (row : Rows Cell n)
    (hrow : ∀ i, QuantileCell (row i)) (F : ℝ → ℝ) :
    reducedLikelihood row (F ∘ inverseClock a b ν) = reducedLikelihood row (F ∘ e.symm) := by
  have hsame : EqOn (F ∘ inverseClock a b ν) (F ∘ e.symm) (Ioo 0 1) :=
    fun x hx => congrArg F (inverseClock_eqOn ν e he ha hb (Ioo_subset_Icc_self hx))
  apply Finset.prod_congr rfl
  intro i _
  have hi := hrow i
  generalize row i = c at hi ⊢
  rcases c with t | ⟨t,u⟩ | u
  · exact hsame hi
  · exact congrArg₂ Sub.sub (hsame hi.2.1) (hsame hi.1)
  · exact congrArg (fun x => 1 - x) (hsame hi)

/-- Replacing original time by quantiles preserves the ordinary
maximizing CDFs, almost surely for the mixed schedule law. -/
theorem mixed_ae_maximizers_transport {a b : ℝ} (ν : ProbabilityMeasure ℝ)
    (e : ℝ ≃o ℝ) (he : EqOn e (cdf (ν : Measure ℝ)) (Icc a b))
    (ha : e a = 0) (hb : e b = 1) (μ : Design) (n : ℕ) (hμ : (∑' j, μ j univ) = 1) :
    ∀ᵐ row ∂mixedSamples μ n, ∀ F : ℝ → ℝ,
      F ∈ mixedOriginalMaximizers a b ν row ↔ F ∘ e.symm ∈ maximizingCDFs row := by
  filter_upwards [ae_mixed_valid μ n hμ] with row hrow
  intro F
  have hlik := likelihood_clock_eq ν e he ha hb row hrow
  constructor
  · rintro ⟨hF, hm⟩
    refine ⟨isCDF_comp_clock hF e.symm, fun G hG => ?_⟩
    have h := hm (G ∘ e) (isCDF_comp_clock hG e)
    rw [hlik, hlik] at h
    simpa only [Function.comp_def, e.apply_symm_apply] using h
  · rintro ⟨hF, hm⟩
    refine ⟨?_, fun G hG => ?_⟩
    · simpa only [Function.comp_def, e.symm_apply_apply] using isCDF_comp_clock hF e
    · rw [hlik, hlik]
      exact hm _ (isCDF_comp_clock hG e.symm)

private theorem supError_clock_eq {a b : ℝ} (ν : ProbabilityMeasure ℝ) (e : ℝ ≃o ℝ)
    (he : EqOn e (cdf (ν : Measure ℝ)) (Icc a b)) {K : Set ℝ}
    (hK : K ⊆ Icc a b) (F : ℝ → ℝ) :
    supError (e '' K) (F ∘ e.symm) id = supError K F (cdf (ν : Measure ℝ)) := by
  unfold supError
  rw [image_image]
  congr 1
  apply image_congr
  intro t ht
  simp only [Function.comp_apply, id_eq, e.symm_apply_apply]
  rw [he (hK ht)]

/-- The upper and lower outer-probability statements transfer together.
Only the quantile statistical bound remains to be supplied. -/
theorem mixed_supnorm_of_quantile {a b : ℝ} (ν : ProbabilityMeasure ℝ)
    (e : ℝ ≃o ℝ) (he : EqOn e (cdf (ν : Measure ℝ)) (Icc a b))
    (ha : e a = 0) (hb : e b = 1) (μ : Design) (hμ : (∑' j, μ j univ) = 1)
    {K : Set ℝ} (hK : K ⊆ Icc a b)
    (hquantile : SupnormConclusion (mixedSamples μ) (fun _ => maximizingCDFs) id (e '' K)) :
    SupnormConclusion (mixedSamples μ) (fun _ => mixedOriginalMaximizers a b ν)
      (cdf (ν : Measure ℝ)) K := by
  have hbad (n : ℕ) (P : ℝ → Prop) :
      mixedSamples μ n {row | ∃ F ∈ mixedOriginalMaximizers a b ν row,
        P (supError K F (cdf (ν : Measure ℝ)))} ≤
      mixedSamples μ n {row | ∃ F ∈ maximizingCDFs row, P (supError (e '' K) F id)} := by
    apply measure_mono_ae
    filter_upwards [mixed_ae_maximizers_transport ν e he ha hb μ n hμ] with row hrow
    rintro ⟨F, hF, hP⟩
    exact ⟨F ∘ e.symm, (hrow F).mp hF, by rwa [supError_clock_eq ν e he hK]⟩
  obtain ⟨⟨c, hc, hlower⟩, hupper⟩ := hquantile
  refine ⟨⟨c, hc, fun ε hε => ?_⟩, fun ε hε => ?_⟩
  · filter_upwards [hlower ε hε] with n hn
    exact (hbad n (fun v => v < c * cubeRate n)).trans hn
  · obtain ⟨C, hC, h⟩ := hupper ε hε
    refine ⟨C, hC, ?_⟩
    filter_upwards [h] with n hn
    exact (hbad n (fun v => C * cubeRate n < v)).trans hn

private theorem truncatedVisits_eq (μ : Design) (N : ℕ) :
    truncatedVisits μ N = truncVisitMeasure μ N := by
  unfold truncatedVisits truncVisitMeasure visitMeasure
  congr 1
  funext j
  split_ifs <;> simp [*]

private theorem tail_densities_add {s₀ s₁ : ℝ → ℝ}
    (hcont : ContinuousOn s₀ (Icc 0 1))
    (h₀ : ∀ t ∈ Icc 0 1, 0 ≤ s₀ t) (h₁ : ∀ t ∈ Icc 0 1, 0 ≤ s₁ t) :
    densityOn (Ioo 0 1) (s₀ + s₁) =
      densityOn (Ioo 0 1) s₀ + densityOn (Ioo 0 1) s₁ := by
  let m : Measure ℝ := volume.restrict (Ioo 0 1)
  have hm : ENNReal.ofReal ∘ (s₀ + s₁) =ᵐ[m]
      (ENNReal.ofReal ∘ s₀) + (ENNReal.ofReal ∘ s₁) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))] with t ht
    exact ENNReal.ofReal_add (h₀ t (Ioo_subset_Icc_self ht)) (h₁ t (Ioo_subset_Icc_self ht))
  have hae : AEMeasurable (ENNReal.ofReal ∘ s₀) m :=
    ((hcont.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo).ennreal_ofReal
  change m.withDensity _ = m.withDensity _ + m.withDensity _
  rw [withDensity_congr_ae hm]
  ext s hs
  rw [Measure.add_apply, withDensity_apply _ hs, withDensity_apply _ hs, withDensity_apply _ hs]
  exact lintegral_add_left' (hae.mono_measure Measure.restrict_le_self) _

/-- Either paper domination condition converts reduced Hellinger loss
into the weighted visit error, with a finite constant independent of the fit. -/
theorem mixed_weighted_error_of_hellinger {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (h : MixedSmooth μ s₀ s₁ J) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ F G, ValidCDF F → ValidCDF G →
      (∫⁻ x, sqError F G x ∂rowMeasure μ) ≤ A * reducedHellingerSq μ F G := by
  obtain ⟨_, hs₀, _, h₀, h₁, _, _, hfirst, hlast, _, hdom⟩ := h
  rcases hdom with ⟨C, N, hC⟩ | ⟨C, hC⟩
  · rw [truncatedVisits_eq] at hC
    refine ⟨2 * (C : ℝ≥0∞) * (4 * N), ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top N)), fun _ _ hF hG => ?_⟩
    exact weighted_error_le_truncated μ N C hF hG hC
  · rw [tail_densities_add hs₀.continuousOn h₀ h₁, ← hfirst, ← hlast] at hC
    refine ⟨2 * (C : ℝ≥0∞) * 4, ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top) ENNReal.ofNat_ne_top,
      fun _ _ hF hG => ?_⟩
    exact weighted_error_le_tails μ C hF hG hC

#print axioms mixed_ae_maximizers_positive
#print axioms inverseClock_eqOn
#print axioms mixed_ae_maximizers_transport
#print axioms mixed_supnorm_of_quantile
#print axioms mixed_weighted_error_of_hellinger

end GW.LEANFULLB
