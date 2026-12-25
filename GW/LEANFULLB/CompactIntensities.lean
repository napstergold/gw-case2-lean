import GW.LEANFULLB.CompactReduction
import GW.LEANFULLA.Marginals
import GW.LEANFULLA.VisitDensity
import GW.LEANWHIT.Extension

/-! The compact adjacent-pair density gives smooth first and last intensities. -/

open MeasureTheory Set
open scoped Interval NNReal

namespace GW.LEANFULLB

open LEANANC (rowMeasure upperMass lowerMass upperMass_as_intervalIntegral
  lowerMass_as_intervalIntegral)
open LEANQR (symmetricRow)
open LEANJ4A (twoVisitDesign)
open LEANG1 (visitPair originalDesign)
open LEANMIX (Schedule)
open private halfRowMass_nonneg from GW.LEANFULLA.VisitDensity

private abbrev I := LEANANC.unitInterval

private theorem contDiff_row_average {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    ContDiffOn ℝ 1 (fun x => ∫ v, G (x,v) ∂rowMeasure) I := by
  let D (p : ℝ × ℝ) := fderiv ℝ G p (1,0)
  have hd := hG.differentiable le_rfl
  have hdc := hG.continuous_fderiv le_rfl
  have hD : Continuous D := hdc.clm_apply continuous_const
  have hsquare : IsCompact (I ×ˢ I) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hsquare.exists_bound_of_continuousOn hdc.continuousOn
  obtain ⟨M, hM⟩ := hsquare.exists_bound_of_continuousOn hD.continuousOn
  have hlip : LipschitzOnWith (Real.toNNReal C) G (I ×ˢ I) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun p _ => hd p)
      (fun p hp => NNReal.coe_le_coe.mp ((hC p hp).trans (Real.le_coe_toNNReal C)))
      ((convex_Icc ..).prod (convex_Icc ..))
  have hder (x : ℝ) (hx : x ∈ I) :
      HasDerivWithinAt (fun z => ∫ v, G (z,v) ∂rowMeasure) (∫ v, D (x,v) ∂rowMeasure)
        I x := by
    apply LEANANC.hasDerivWithinAt_row_integral (L := Real.toNNReal C) hx
    · intro y _
      exact (hG.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc
    · filter_upwards [LEANANC.ae_mem_interval] with v hv
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using
        hlip.dist_le_mul (x,v) ⟨hx,hv⟩ (y,v) ⟨hy,hv⟩
    · exact Filter.Eventually.of_forall fun v =>
        ((hd (x,v)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk
          (hasDerivAt_const x v))).hasDerivWithinAt
  have hcont : ContinuousOn (fun x => ∫ v, D (x,v) ∂rowMeasure) I :=
    LEANANC.continuousOn_row_integral (M := M)
      (fun x _ => (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun x hx => LEANANC.ae_mem_interval.mono fun v hv => hM (x,v) ⟨hx,hv⟩)
      (fun x _ => Filter.Eventually.of_forall fun v =>
        (hD.comp (continuous_id.prodMk continuous_const)).continuousWithinAt)
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0)
    (uniqueDiffOn_Icc zero_lt_one)).mpr
  refine ⟨by simp, fun x => (1 : ℝ →L[ℝ] ℝ).smulRight (∫ v, D (x,v) ∂rowMeasure), ?_, ?_⟩
  · exact contDiffOn_zero.mpr
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp_continuousOn hcont)
  · exact fun x hx => (hder x hx).hasFDerivWithinAt

/-- A smooth pair kernel gives continuously differentiable marginals
up to both endpoints by rescaling each half-row to a fixed interval. -/
theorem compact_half_rows_contDiff {J : ℝ × ℝ → ℝ} (hJ : ContDiffOn ℝ 2 J (closedTriangle 0 1)) :
    ContDiffOn ℝ 1 (upperMass (symmetricRow J)) I ∧
      ContDiffOn ℝ 1 (lowerMass (symmetricRow J)) I := by
  obtain ⟨G, hG, hEq⟩ := LEANWHIT.contDiff_extension_triangle zero_lt_one hJ
  let up (p : ℝ × ℝ) := G (p.1, p.1+(1-p.1)*p.2)
  let lo (p : ℝ × ℝ) := G (p.1*p.2, p.1)
  have hG₁ : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  have hu : ContDiff ℝ 1 up := hG₁.comp
    (contDiff_fst.prodMk (contDiff_fst.add ((contDiff_const.sub contDiff_fst).mul contDiff_snd)))
  have hl : ContDiff ℝ 1 lo := hG₁.comp ((contDiff_fst.mul contDiff_snd).prodMk contDiff_fst)
  have hrewrite (f : ℝ → ℝ) : (∫ v, f v ∂rowMeasure) = ∫ v in (0 : ℝ)..1, f v := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  constructor
  · apply (((contDiffOn_const.sub contDiffOn_id).mul (contDiff_row_average hu))).congr
    intro x hx
    rw [upperMass_as_intervalIntegral _ hx, hrewrite]
    change (∫ v in x..1, symmetricRow J x v) = (1-x)*(∫ v in (0 : ℝ)..1, G (x,x+(1-x)*v))
    rw [← smul_eq_mul,
      intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) (fun v => G (x,v)) (1-x) x,
      show x + (1-x)*0 = x by ring, show x+(1-x)*1 = 1 by ring]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.2]
    intro v hv
    have hv' : v ∈ I := ⟨hx.1.trans hv.1, hv.2⟩
    simpa only [symmetricRow, min_eq_left hv.1, max_eq_right hv.1] using
      (hEq (show (x,v) ∈ closedTriangle 0 1 from ⟨hx,hv',hv.1⟩)).symm
  · apply (contDiffOn_id.mul (contDiff_row_average hl)).congr
    intro x hx
    rw [lowerMass_as_intervalIntegral _ hx, hrewrite]
    change (∫ v in (0 : ℝ)..x, symmetricRow J x v) = x*(∫ v in (0 : ℝ)..1, G (x*v,x))
    rw [← smul_eq_mul,
      intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun v => G (v,x)) x,
      mul_zero, mul_one]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.1]
    intro v hv
    have hv' : v ∈ I := ⟨hv.1, hv.2.trans hx.2⟩
    simpa only [symmetricRow, min_eq_right hv.2, max_eq_left hv.2] using
      (hEq (show (v,x) ∈ closedTriangle 0 1 from ⟨hv',hx,hv.2⟩)).symm

/-- The compact quantile schedule is a mixed smooth schedule supported
on its two-visit stratum. -/
theorem compact_mixed_smooth (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] {J : ℝ × ℝ → ℝ}
    (hJ : ContDiffOn ℝ 2 J (closedTriangle 0 1)) (hn : ∀ p ∈ closedTriangle 0 1, 0 ≤ J p)
    (hμ : μ.map visitPair = originalDesign 0 1 J) :
    MixedSmooth (twoVisitDesign μ) (upperMass (symmetricRow J)) (lowerMass (symmetricRow J)) J := by
  obtain ⟨hu, hl⟩ := compact_half_rows_contDiff hJ
  obtain ⟨hfirst, hlast, hpair⟩ := compact_visit_intensities μ
  rw [hμ] at hfirst hlast hpair
  obtain ⟨hup, hlo⟩ := LEANFULLA.adjacent_marginals_of_continuous hJ.continuousOn hn
  refine ⟨compact_design_mass μ, hu, hl, fun x hx => halfRowMass_nonneg hn hx _,
    fun x hx => halfRowMass_nonneg hn hx _, hJ, hn, hfirst.trans hup, hlast.trans hlo, hpair, Or.inl ?_⟩
  exact ⟨1, 2, by simp [compact_visit_truncation]⟩

#print axioms compact_half_rows_contDiff
#print axioms compact_mixed_smooth

end GW.LEANFULLB
