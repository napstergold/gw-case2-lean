import GW.LEANFULLA.Flow
import GW.LEANFULLA.InformationPairing

/-! The two coordinate marginals of the adjacent-pair intensity and the
resulting density of visit counts. -/

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANANC (upperMass lowerMass ae_mem_interval ae_off_diagonal continuousOn_row_integral)
open LEANG1 (originalDesign orderedTriangle)
open LEANQR (symmetricRow)

open private ae_open_unit measurableSet_triangle triangle_restrict from GW.LEANFULLA.InformationPairing

private abbrev I := Icc (0 : ℝ) 1
private abbrev U := Ioo (0 : ℝ) 1
private abbrev V := LEANANC.rowMeasure
private abbrev T := orderedTriangle 0 1

private theorem pairMarginals_withDensity {K : ℝ × ℝ → ℝ} (hK : Measurable K)
    (hK₀ : ∀ p, 0 ≤ K p) {M : ℝ} (hM : ∀ p, K p ≤ M) :
    let μ := (V.prod V).withDensity (ENNReal.ofReal ∘ K)
    μ.map Prod.fst = tailDensity (fun x => ∫ v, K (x, v) ∂V) ∧
    μ.map Prod.snd = tailDensity (fun x => ∫ v, K (v, x) ∂V) := by
  let f := ENNReal.ofReal ∘ K
  have hf : Measurable f := hK.ennreal_ofReal
  have hV : volume.restrict U = V := Measure.restrict_congr_set Ioo_ae_eq_Icc
  letI : IsFiniteMeasure V := Real.isFiniteMeasure_restrict_Icc 0 1
  have hsection (x : ℝ) : Integrable (fun v => K (x, v)) V :=
    (integrable_const M).mono' (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun v => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hK₀ (x,v))] using hM (x,v))
  have hsection' (x : ℝ) : Integrable (fun v => K (v, x)) V :=
    (integrable_const M).mono' (hK.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun v => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hK₀ (v,x))] using hM (v,x))
  dsimp only
  constructor
  · ext s hs
    have hset : Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) := by ext p; simp
    rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs), hset,
      setLIntegral_prod _ hf.aemeasurable, Measure.restrict_univ, tailDensity, hV, withDensity_apply _ hs]
    apply lintegral_congr
    intro x
    exact (ofReal_integral_eq_lintegral_ofReal (hsection x) (ae_of_all _ fun v => hK₀ (x,v))).symm
  · ext s hs
    have hset : Prod.snd ⁻¹' s = (univ : Set ℝ) ×ˢ s := by ext p; simp
    rw [Measure.map_apply measurable_snd hs, withDensity_apply _ (measurable_snd hs), hset,
      setLIntegral_prod_symm _ hf.aemeasurable, Measure.restrict_univ, tailDensity, hV, withDensity_apply _ hs]
    apply lintegral_congr
    intro x
    exact (ofReal_integral_eq_lintegral_ofReal (hsection' x) (ae_of_all _ fun v => hK₀ (v,x))).symm

private theorem tailDensity_congr_unit {f g : ℝ → ℝ} (h : EqOn f g U) :
    tailDensity f = tailDensity g := by
  apply withDensity_congr_ae
  exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx => congrArg ENNReal.ofReal (h hx)

private theorem isClosed_closedTriangle : IsClosed (closedTriangle 0 1) := by
  have heq : closedTriangle 0 1 = I ×ˢ I ∩ {p : ℝ × ℝ | p.1 ≤ p.2} := by
    ext p
    simp only [closedTriangle, mem_setOf_eq, mem_inter_iff, mem_prod, and_assoc]
  rw [heq]
  exact (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_fst continuous_snd)

private theorem isCompact_closedTriangle : IsCompact (closedTriangle 0 1) :=
  (isCompact_Icc.prod isCompact_Icc : IsCompact (I ×ˢ I)).of_isClosed_subset isClosed_closedTriangle
    (fun _ hp => ⟨hp.1, hp.2.1⟩)

private theorem ordered_subset_closed : T ⊆ closedTriangle 0 1 :=
  fun _ h => ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2.1, h.2.2.le⟩

/-- The first and second marginals count the lower and upper endpoints of
an ordered pair. Their densities are the integrals over the opposite half-rows. -/
theorem adjacent_marginals_of_continuous {J : ℝ × ℝ → ℝ}
    (hJ : ContinuousOn J (closedTriangle 0 1)) (hn : ∀ p ∈ closedTriangle 0 1, 0 ≤ J p) :
    (originalDesign 0 1 J).map Prod.fst = tailDensity (upperMass (symmetricRow J)) ∧
    (originalDesign 0 1 J).map Prod.snd = tailDensity (lowerMass (symmetricRow J)) := by
  let K := T.indicator J
  have hm : Measurable K :=
    (hJ.mono ordered_subset_closed).measurable_piecewise continuousOn_const measurableSet_triangle
  obtain ⟨B, hB⟩ := isCompact_closedTriangle.exists_bound_of_continuousOn hJ
  have hK₀ (p) : 0 ≤ K p := by
    by_cases hp : p ∈ T
    · simpa only [K, indicator_of_mem hp] using hn p (ordered_subset_closed hp)
    · simp [K, hp]
  have hK (p) : K p ≤ max B 0 := by
    by_cases hp : p ∈ T
    · rw [show K p = J p from indicator_of_mem hp _]
      have hbound : |J p| ≤ B := by
        simpa only [Real.norm_eq_abs] using hB p (ordered_subset_closed hp)
      exact (le_abs_self _).trans (hbound.trans (le_max_left _ _))
    · simp [K, hp]
  have hbase : (V.prod V).withDensity (ENNReal.ofReal ∘ K) = originalDesign 0 1 J := by
    have heq : ENNReal.ofReal ∘ K = T.indicator (ENNReal.ofReal ∘ J) := by
      funext p
      by_cases hp : p ∈ T <;> simp [K, hp]
    rw [heq, withDensity_indicator measurableSet_triangle, triangle_restrict, originalDesign]
  obtain ⟨hl, hr⟩ := pairMarginals_withDensity hm hK₀ hK
  rw [hbase] at hl hr
  refine ⟨hl.trans (tailDensity_congr_unit ?_), hr.trans (tailDensity_congr_unit ?_)⟩
  · intro x hx
    apply integral_congr_ae
    filter_upwards [ae_open_unit] with v hv
    by_cases h : x < v
    · have hp : (x,v) ∈ T := ⟨hx, hv, h⟩
      simp [K, hp, symmetricRow, min_eq_left h.le, max_eq_right h.le, h]
    · have hp : (x,v) ∉ T := fun hp => h hp.2.2
      simp [K, hp, h]
  · intro x hx
    apply integral_congr_ae
    filter_upwards [ae_open_unit] with v hv
    by_cases h : v < x
    · have hp : (v,x) ∈ T := ⟨hv, hx, h⟩
      simp [K, hp, symmetricRow, min_eq_right h.le, max_eq_left h.le, h]
    · have hp : (v,x) ∉ T := fun hp => h hp.2.2
      simp [K, hp, h]

#print axioms adjacent_marginals_of_continuous

end GW.LEANFULLA
