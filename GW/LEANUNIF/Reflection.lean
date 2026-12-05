import GW.LEANUNIF.Slab

/-! Reflection preserves the fitting radii and reverses the sign of the
same population tilt. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace GW.LEANUNIF

open LEANG1 LEANMIX LEANJ4A LEANFBALL LEANJ5B LEANH4 LEANQR
open private reflect_involutive from GW.LEANH4.Reflection
open private measurable_reflect_obs from GW.LEANJ5B.Reflection

noncomputable section

private theorem lintegral_two_visit_rows (μ : Measure (Schedule 1))
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ v, g v ∂rowMeasure (twoVisitDesign μ)) =
      2 * ∫⁻ v, g (v.val 0) + g (v.val 1) ∂μ := by
  rw [rowMeasure_eq, lintegral_smul_measure, smul_eq_mul, lintegral_visitMeasure _ hg]
  have hz (n : ℕ) (hn : n ≠ 1) :
      (∫⁻ v : Schedule n, ∑ i : Fin (n+1), g (v.val i) ∂twoVisitDesign μ n) = 0 := by
    rw [twoVisitDesign_at_other μ hn, lintegral_zero_measure]
  rw [tsum_eq_single 1 hz, twoVisitDesign_at_one]
  change 2 * (∫⁻ v : Schedule 1, ∑ i : Fin 2, g (v.val i) ∂μ) = _
  simp only [Fin.sum_univ_two]

/-- The weighted fitting radius is invariant under marked-sample
reflection, including the normalization factor in the row measure. -/
theorem weightedError_reflect (μ : Measure (Schedule 1)) {F : ℝ → ℝ}
    (hF : Measurable F) :
    weightedError (twoVisitDesign (μ.map reverseVisits)) (reflectFit F) =
      weightedError (twoVisitDesign μ) F := by
  unfold weightedError
  congr 2
  unfold weightedErrorSq
  have hh : Measurable (reflectFit F) :=
    measurable_const.sub (hF.comp (measurable_const.sub measurable_id))
  have hg : Measurable (sqError (reflectFit F) id) :=
    ((hh.sub measurable_id).pow_const 2).ennreal_ofReal
  have hfg : Measurable (sqError F id) :=
    ((hF.sub measurable_id).pow_const 2).ennreal_ofReal
  have hv : Measurable (fun v : Schedule 1 =>
      sqError (reflectFit F) id (v.val 0) + sqError (reflectFit F) id (v.val 1)) :=
    (hg.comp (measurable_visit 0)).add (hg.comp (measurable_visit 1))
  rw [lintegral_two_visit_rows _ hg, lintegral_two_visit_rows _ hfg,
    lintegral_map hv measurable_reverseVisits]
  congr 1
  apply lintegral_congr
  intro v
  have he (u : ℝ) : sqError (reflectFit F) id (1-u) = sqError F id u := by
    unfold sqError reflectFit
    congr 1
    simp only [id_eq, sub_sub_cancel]
    ring
  change sqError (reflectFit F) id (1-v.val 1) + sqError (reflectFit F) id (1-v.val 0) = _
  rw [he,he,add_comm]

/-- Reflection swaps the two radial sides and negates the integrand. -/
theorem radialTilt_reflect (J : ℝ × ℝ → ℝ) (F : ℝ → ℝ) (y D d : ℝ) :
    LEANTILT.radialTilt (LEANTILT.foldedRow
      (symmetricRow (fun p => J (1-p.2,1-p.1))) (reflectFit F) (1-y)) D d =
        -LEANTILT.radialTilt (LEANTILT.foldedRow (symmetricRow J) F y) D d := by
  unfold LEANTILT.radialTilt
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [LEANTILT.foldedRow, symmetricRow, reflectFit, ← neg_div]
  have hr (v : ℝ) : 1-(1-y+v) = y-v := by ring
  have hr' (v : ℝ) : 1-(1-y-v) = y+v := by ring
  have hmax (v w : ℝ) : 1 - max v w = min (1-v) (1-w) := by
    rcases le_total v w with h | h
    · rw [max_eq_right h, min_eq_right (sub_le_sub_left h _)]
    · rw [max_eq_left h, min_eq_left (sub_le_sub_left h _)]
  have hmin (v w : ℝ) : 1 - min v w = max (1-v) (1-w) := by
    rcases le_total v w with h | h
    · rw [min_eq_left h, max_eq_left (sub_le_sub_left h _)]
    · rw [min_eq_right h, max_eq_right (sub_le_sub_left h _)]
  simp only [hmax,hmin,hr,hr',sub_sub_cancel]
  congr 1
  ring

/-- The single original joint event also supplies the reflected joint
event. This keeps the final sampling premise on just the original law. -/
theorem fittingAndTilt_reflect (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} {y D : ℝ} (h : FittingAndTilt μ J y D) :
    FittingAndTilt (μ.map reverseVisits) (fun p => J (1-p.2,1-p.1)) (1-y) D := by
  intro ε hε
  obtain ⟨B,hB,K,hK,τ,hτ,hball⟩ := h ε hε
  refine ⟨B,hB,K,hK,τ,hτ,?_⟩
  filter_upwards [hball] with n hn
  dsimp only at hn ⊢
  rw [← reflect_sample_law μ n]
  obtain ⟨bad,hbad,hgood,hmeasure⟩ := hn
  have hm : Measurable (@reflectSample n) :=
    measurable_pi_lambda _ fun i => measurable_reflect_obs.comp (measurable_pi_apply i)
  have hobs (o : Observation) : reflectObservation (reflectObservation o) = o := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change 1-(1-o.1.val i.rev.rev) = o.1.val i
      rw [Fin.rev_rev,sub_sub_cancel]
    · exact Fin.rev_rev _
  have hsample (s : Sample n) : reflectSample (reflectSample s) = s := by
    funext i
    exact hobs (s i)
  let E := reflectSample ⁻¹' bad
  refine ⟨E,hm hbad,?_ ,?_⟩
  · intro row hrow F hF
    have hF' := reflect_mem_fits hF
    obtain ⟨hballs,htilt⟩ := hgood (reflectSample row) hrow (reflectFit F) hF'
    have hR := weightedError_reflect μ hF'.1.1.measurable
    rw [reflect_involutive] at hR
    refine ⟨⟨hR.le.trans hballs.1,?_⟩,?_⟩
    · intro v hv
      have hv' : 1-v ∈ Icc (y-D) (y+D) := ⟨by linarith [hv.2],by linarith [hv.1]⟩
      have hh := hballs.2 _ hv'
      unfold reflectFit at hh
      rw [sub_sub_cancel, show 1-F v-(1-v) = -(F v-v) by ring, abs_neg] at hh
      exact hh
    · have hR' := radialTilt_reflect J (reflectFit F) y D (LEANI1.scale n*clock n^24)
      rw [reflect_involutive] at hR'
      rw [hR',neg_div,abs_neg]
      exact htilt
  · rw [Measure.map_apply hm (hm hbad)]
    have hEE : reflectSample ⁻¹' E = bad := by ext s; simp [E,hsample]
    rwa [hEE]

#print axioms weightedError_reflect
#print axioms radialTilt_reflect
#print axioms fittingAndTilt_reflect

end
end GW.LEANUNIF
