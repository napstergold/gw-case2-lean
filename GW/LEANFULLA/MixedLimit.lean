import GW.LEANFULLA.MixedCDFBounds

/-! Theorem 2 for ordinary maximizing CDFs in the original experiment. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANG5 LEANH3
open LEANINT (windowMin wholeMin)

/-- The probabilities of positive Brownian window minima converge to the
CDF of the dilated Chernoff law at the trial threshold. -/
theorem tendsto_mixed_window_sign {J : ℝ × ℝ → ℝ} {y : ℝ} (hJ : 0 < J (y,y)) (z : ℝ) :
    let σ := Real.sqrt (2*J (y,y)/3)
    let Q := LEANI1.brownianProbability.toMeasure
    let ν := LEANINT3.chernoffLaw.toMeasure
    Tendsto (fun R : ℕ => Q.real {ω | 0 < windowMin R (oracleScore (B := continuousDyadic) σ z ω)})
      atTop (𝓝 ((ν.map (fun u => mixedFactor J y * u)).real (Iic z))) := by
  intro σ Q ν
  let score := oracleScore (B := continuousDyadic) σ z
  have hσ : 0 < σ := Real.sqrt_pos.2 (by positivity)
  have hvar : σ ^ 2 = 2*J (y,y)/3 := Real.sq_sqrt (by positivity)
  have hm (q : ℚ) : Measurable (fun ω => score ω q) :=
    oracleScore_measurable measurable_continuousDyadic σ z q
  have hpaths := oracle_paths measurable_continuousDyadic
    continuousDyadic_finiteIndependentIncrements (fun _ _ => continuousDyadic_increment_law)
    ae_continuous_continuousDyadic hJ hσ hvar z
  have hloc : ∀ᵐ ω ∂Q, ∀ᶠ R : ℕ in atTop, windowMin R (score ω) = wholeMin (score ω) := by
    filter_upwards [hpaths] with ω h
    exact LEANBP.eventually_eq_whole_argmin (LEANINT.wholeMin_unique h.1 h.2.1 h.2.2)
      (fun R => (LEANINT.windowMin_spec h.1 R).2)
  have hwin := LEANBP.window_sign_limit Q (LEANINT.measurable_windowMin hm)
    (LEANINT.measurable_wholeMin hm) hloc
  haveI : NoAtoms ν := dyadic_chernoff_noAtoms
  have hsign := LEANBP.chernoff_sign Q ν (z := z) (c := (2 / σ) ^ (2 / 3 : ℝ))
    (Real.rpow_pos_of_pos (by positivity) _) (LEANINT.measurable_wholeMin hm)
    (dyadic_oracle_whole_law hJ hσ hvar z)
  rw [LEANBP.chernoff_scale hσ hJ hvar] at hsign
  rwa [hsign] at hwin

theorem mixed_inspection_limit : MixedInspectionLimit := by
  intro a b t ν f η s₀ s₁ J hν ht hd hJ fit hmeas hfit
  let y := cdf ν.toMeasure t
  let P := sampleLaw η.toMeasure ν.toMeasure
  let stat (n : ℕ) (w : Sample a b n) := scale n * (fit n w t - y)
  let dilation (u : ℝ) := mixedFactor J y * u
  have hstat (n : ℕ) : Measurable (stat n) :=
    measurable_const.mul ((hmeas n).sub measurable_const)
  have hdil : Measurable dilation := measurable_const.mul measurable_id
  let laws := fun n => ProbabilityMeasure.map
    (⟨P n, inferInstance⟩ : ProbabilityMeasure (Sample a b n)) (hstat n).aemeasurable
  let limit := LEANINT3.chernoffLaw.map hdil.aemeasurable
  have hlim : Tendsto laws atTop (𝓝 limit) := by
    apply LEANINT.tendsto_of_cdf
    intro z
    let σ := Real.sqrt (2*J (y,y)/3)
    let p (R : ℕ) := LEANI1.brownianProbability.toMeasure.real
      {ω | 0 < windowMin R (oracleScore (B := continuousDyadic) σ z ω)}
    have hp : Tendsto p atTop (𝓝 (limit.toMeasure.real (Iic z))) :=
      tendsto_mixed_window_sign hJ z
    rw [Metric.tendsto_atTop] at hp ⊢
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
      (eventual_mixed_original_cdf_bounds ht hν hd hJ z (half_pos hε))
    obtain ⟨R₁, hR₁⟩ := hp (ε / 2) (half_pos hε)
    let R := max R₀ R₁
    have hclose : |p R - limit.toMeasure.real (Iic z)| < ε / 2 := by
      simpa only [Real.dist_eq] using hR₁ R (le_max_right _ _)
    have hn := hR₀ R (le_max_left _ _)
    rw [← eventually_atTop]
    filter_upwards [hn, eventually_ge_atTop (2 : ℕ)] with n hb hn
    let x := y + LEANI1.scale n * z
    let A := {w : Sample a b n | ∀ F ∈ maximizingFits likelihood w, F t ≤ x}
    let S := {w : Sample a b n | ∃ F ∈ maximizingFits likelihood w, F t ≤ x}
    have hs : (stat n) ⁻¹' Iic z = {w | fit n w t ≤ x} := by
      ext w
      exact LEANBP.normalized_le_iff hn (fit n w t) y z
    have hprob : (laws n).toMeasure.real (Iic z) = ((P n) {w | fit n w t ≤ x}).toReal := by
      change (((P n).map (stat n)) (Iic z)).toReal = _
      rw [Measure.map_apply (hstat n) measurableSet_Iic, hs]
    have hlo : (P n).real A ≤ (laws n).toMeasure.real (Iic z) := by
      rw [hprob]
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [hfit n] with w hw hA
      exact hA _ hw
    have hhi : (laws n).toMeasure.real (Iic z) ≤ (P n).real S := by
      rw [hprob]
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [hfit n] with w hw hS
      exact ⟨_, hw, hS⟩
    change p R - ε / 2 ≤ (P n).real A ∧ (P n).real S ≤ p R + ε / 2 at hb
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hb.1, hlo, (abs_lt.mp hclose).1],
      by linarith [hb.2, hhi, (abs_lt.mp hclose).2]⟩
  intro g
  have hg := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim g
  simp only [laws, limit, ProbabilityMeasure.toMeasure_map,
    integral_map (hstat _).aemeasurable g.continuous.measurable.aestronglyMeasurable,
    integral_map hdil.aemeasurable g.continuous.measurable.aestronglyMeasurable] at hg
  exact hg

#print axioms tendsto_mixed_window_sign
#print axioms mixed_inspection_limit

end GW.LEANFULLA
