import GW.LEANFULLA.VisitDensity

/-! The weighted fitting error in the norm used by the inverse test. -/

open MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANFBALL (weightedError weightedErrorSq)
open LEANMIX (Design ValidCDF sqError)

open private ae_open_unit from GW.LEANFULLA.InformationPairing
open private tailDensity_congr_unit from GW.LEANFULLA.Marginals
open private halfRowMass_nonneg from GW.LEANFULLA.VisitDensity

private abbrev I := Icc (0 : ℝ) 1
private abbrev V := LEANANC.rowMeasure

/-- The fitting weight is continuous, nonnegative and bounded on the
closed unit interval. -/
theorem mixedVisitWeight_properties {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hc₀ : ContinuousOn s₀ I) (hc₁ : ContinuousOn s₁ I) (hcJ : ContinuousOn J (closedTriangle 0 1))
    (h₀ : ∀ x ∈ I, 0 ≤ s₀ x) (h₁ : ∀ x ∈ I, 0 ≤ s₁ x)
    (hJ : ∀ p ∈ closedTriangle 0 1, 0 ≤ J p) :
    ContinuousOn (mixedVisitWeight s₀ s₁ J) I ∧
    ∃ C ≥ (0 : ℝ), ∀ x ∈ I, mixedVisitWeight s₀ s₁ J x ∈ Icc 0 C := by
  obtain ⟨hup, hlo⟩ := adjacent_rowMass_continuousOn hcJ
  have hc : ContinuousOn (mixedVisitWeight s₀ s₁ J) I := ((hc₀.add hc₁).add hup).add hlo
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨hc, max C 0, le_max_right _ _, ?_⟩
  intro x hx
  have hb : |mixedVisitWeight s₀ s₁ J x| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC x hx
  exact ⟨add_nonneg (add_nonneg (add_nonneg (h₀ x hx) (h₁ x hx)) (halfRowMass_nonneg hJ hx _))
    (halfRowMass_nonneg hJ hx _), (le_abs_self _).trans (hb.trans (le_max_left _ _))⟩

/-- When the endpoint measure has density `m`, the inverse-test energy
is exactly the square root of the squared fit error in this measure. -/
theorem anchor_energy_of_visit_density (μ : Design) {m F : ℝ → ℝ}
    (hμ : LEANMIX.rowMeasure μ = tailDensity m) (hm : ContinuousOn m I)
    {M : ℝ} (hM : ∀ x ∈ I, m x ∈ Icc 0 M) (hF : ValidCDF F) :
    let f := fun x => (F x - x) * Real.sqrt (m x)
    MemLp f 2 V ∧ (weightedErrorSq μ F).toReal = (∫ x, f x ^ 2 ∂V) ∧
      weightedError μ F = Real.sqrt (∫ x, f x ^ 2 ∂V) := by
  let f := fun x => (F x - x) * Real.sqrt (m x)
  let m₀ := I.indicator m
  have hm₀ : Measurable m₀ := by
    rw [show m₀ = I.indicator m from rfl, ← piecewise_eq_indicator]
    exact hm.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) measurableSet_Icc
  have hmEq {x : ℝ} (hx : x ∈ I) : m₀ x = m x := indicator_of_mem hx _
  have hf : AEStronglyMeasurable f V := ((hF.1.measurable.sub measurable_id).mul
    (Real.continuous_sqrt.measurable.comp hm₀)).aestronglyMeasurable.congr
    (LEANANC.ae_mem_interval.mono fun _ hx => by simp only [f, Function.comp_apply, id_eq, hmEq hx])
  have hs (x : ℝ) (hx : x ∈ I) : f x ^ 2 = (F x - x) ^ 2 * m x := by
    dsimp only [f]
    rw [mul_pow, Real.sq_sqrt (hM x hx).1]
  have hi : Integrable (fun x => f x ^ 2) V := by
    refine (integrable_const M).mono' (hf.pow 2) ?_
    filter_upwards [ae_open_unit] with x hx
    obtain ⟨hF₀,hF₁⟩ := hF.2 x hx
    obtain ⟨hn,hcap⟩ := hM x (Ioo_subset_Icc_self hx)
    have habs : |F x-x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have hsquare : (F x-x)^2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hs x (Ioo_subset_Icc_self hx)]
    exact (mul_le_of_le_one_left hn hsquare).trans hcap
  have hsq : Measurable (sqError F id) :=
    ((hF.1.measurable.sub measurable_id).pow_const 2).ennreal_ofReal
  have hd : tailDensity m₀ = tailDensity m := tailDensity_congr_unit
    fun _ hx => hmEq (Ioo_subset_Icc_self hx)
  have hV : volume.restrict (Ioo (0 : ℝ) 1) = V := Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hident : weightedErrorSq μ F = ENNReal.ofReal (∫ x, f x ^ 2 ∂V) := by
    rw [weightedErrorSq, hμ, ← hd, tailDensity, hV]
    have hmDensity : Measurable (ENNReal.ofReal ∘ m₀) := hm₀.ennreal_ofReal
    refine (lintegral_withDensity_eq_lintegral_mul V hmDensity hsq).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [LEANANC.ae_mem_interval] with x hx
    simp only [Pi.mul_apply, Function.comp_apply, hmEq hx, sqError, id_eq, hs x hx]
    rw [mul_comm ((F x - x) ^ 2) (m x), ENNReal.ofReal_mul (hM x hx).1]
  have hreal : (weightedErrorSq μ F).toReal = ∫ x, f x ^ 2 ∂V := by
    rw [hident, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  exact ⟨(memLp_two_iff_integrable_sq hf).mpr hi, hreal, congrArg Real.sqrt hreal⟩

/-- The actual mixed schedule law supplies the inverse-test energy. -/
theorem anchor_energy_of_mixed_design {a b : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a b)} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) {F : ℝ → ℝ} (hF : ValidCDF F) :
    let μ := transformDesign η hH hI
    let f := fun x => (F x - x) * Real.sqrt (mixedVisitWeight s₀ s₁ J x)
    MemLp f 2 V ∧ (weightedErrorSq μ F).toReal = (∫ x, f x ^ 2 ∂V) ∧
      weightedError μ F = Real.sqrt (∫ x, f x ^ 2 ∂V) := by
  obtain ⟨hf, hl, hp, _, _⟩ := intensities_transform η hm hH hI
  obtain ⟨hc₀, hc₁, hcJ, hn₀, hn₁, hnJ, hs₀, hs₁, hJ, _⟩ := hd
  obtain ⟨_, _, hrow⟩ := mixed_visit_density _ (hf.trans hs₀) (hl.trans hs₁) (hp.trans hJ)
    hc₀.continuousOn hc₁.continuousOn hcJ.continuousOn hn₀ hn₁ hnJ
  obtain ⟨hc, M, _, hM⟩ := mixedVisitWeight_properties hc₀.continuousOn hc₁.continuousOn
    hcJ.continuousOn hn₀ hn₁ hnJ
  exact anchor_energy_of_visit_density _ hrow hc hM hF

#print axioms mixedVisitWeight_properties
#print axioms anchor_energy_of_visit_density
#print axioms anchor_energy_of_mixed_design

end GW.LEANFULLA
