import GW.LEANANCH2.RowData
import Mathlib.Analysis.Calculus.MeanValue

open Set MeasureTheory
open scoped NNReal Interval Topology

namespace GW.LEANANCH2

open LEANANC LEANQR

private abbrev I := Icc (0 : ℝ) 1

/-- Closed-square parameter integrals preserve a continuous first derivative. -/
private theorem smooth_rectangle_integral {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    ∃ d : ℝ → ℝ, (∀ x ∈ I, HasDerivWithinAt
      (fun y => ∫ v, G (y,v) ∂rowMeasure) (d x) I x) ∧ ContinuousOn d I := by
  let g (p : ℝ × ℝ) : ℝ := fderiv ℝ G p (1,0)
  have hg : Continuous g :=
    (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (I ×ˢ I)).bddAbove_image
    (f := fun p => ‖g p‖) hg.norm.continuousOn
  let L := Real.toNNReal M
  have hb (x v : ℝ) (hx : x ∈ I) (hv : v ∈ I) : ‖g (x,v)‖ ≤ (L : ℝ) :=
    (hM (mem_image_of_mem _ ⟨hx,hv⟩)).trans (Real.le_coe_toNNReal M)
  have hd (x v : ℝ) : HasDerivAt (fun y => G (y,v)) (g (x,v)) x := by
    have hp := (hasDerivAt_id x).prodMk (hasDerivAt_const x v)
    exact ((hG.differentiable (by norm_num) (x,v)).hasFDerivAt.comp_hasDerivAt x hp)
  refine ⟨fun x => ∫ v, g (x,v) ∂rowMeasure, ?_, ?_⟩
  · intro x hx
    apply hasDerivWithinAt_row_integral (L := L) hx
    · intro y _
      exact (hG.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        isCompact_Icc
    · filter_upwards [ae_mem_interval] with v hv
      apply (convex_Icc (0:ℝ) 1).lipschitzOnWith_of_nnnorm_deriv_le
        (fun y _ => (hd y v).differentiableAt)
      intro y hy
      rw [(hd y v).deriv, ← NNReal.coe_le_coe, coe_nnnorm]
      exact hb y v hy hv
    · exact ae_of_all _ fun v => (hd x v).hasDerivWithinAt
  · apply continuousOn_row_integral (M := L)
    · exact fun y _ => (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact fun y hy => ae_mem_interval.mono (hb y · hy ·)
    · exact fun x _ => ae_of_all _ fun v =>
        (hg.comp (continuous_id.prodMk continuous_const)).continuousWithinAt

/-- Split beta into its two half-rows and fix the domain by affine
substitution. The resulting integrands use the smooth ordered density
and extend through the square without differentiating the row fold. -/
theorem compact_beta_derivative {J : ℝ × ℝ → ℝ} (hJ : ContDiff ℝ 1 J) :
    let S := symmetricRow J
    ∃ d : ℝ → ℝ, ∃ P ≥ (0 : ℝ), ContinuousOn d I ∧
      (∀ x ∈ I, HasDerivWithinAt (anchorBeta S (upperMass S) (lowerMass S)) (d x) I x) ∧
      ∀ x ∈ I, |d x| ≤ P := by
  let S := symmetricRow J
  let G₁ (p : ℝ × ℝ) := J (p.1*p.2,p.1)*(1-p.1*p.2)
  let G₂ (p : ℝ × ℝ) :=
    J (p.1,(1-p.1)*p.2+p.1)*((1-p.1)*p.2+p.1)
  have hG₁ : ContDiff ℝ 1 G₁ := by unfold G₁; fun_prop
  have hG₂ : ContDiff ℝ 1 G₂ := by unfold G₂; fun_prop
  obtain ⟨d₁, hd₁, hc₁⟩ := smooth_rectangle_integral hG₁
  obtain ⟨d₂, hd₂, hc₂⟩ := smooth_rectangle_integral hG₂
  let F₁ (x : ℝ) := ∫ v, G₁ (x,v) ∂rowMeasure
  let F₂ (x : ℝ) := ∫ v, G₂ (x,v) ∂rowMeasure
  have hbeta (x : ℝ) (hx : x ∈ I) :
      anchorBeta S (upperMass S) (lowerMass S) x = x*F₁ x+(1-x)*F₂ x := by
    have hS : Continuous (S x) :=
      hJ.continuous.comp ((continuous_const.min continuous_id).prodMk
        (continuous_const.max continuous_id))
    let f₁ (v : ℝ) := J (v,x)*(1-v)
    let f₂ (v : ℝ) := J (x,v)*v
    have hf₁ : Continuous f₁ := (hJ.continuous.comp
      (continuous_id.prodMk continuous_const)).mul (continuous_const.sub continuous_id)
    have hf₂ : Continuous f₂ := (hJ.continuous.comp
      (continuous_const.prodMk continuous_id)).mul continuous_id
    rw [anchorBeta, upperMass_as_intervalIntegral S hx, lowerMass_as_intervalIntegral S hx]
    have hdist : Continuous (fun v => S x v*|x-v|) :=
      hS.mul (continuous_const.sub continuous_id).abs
    have hsplit : (∫ v, S x v*|x-v| ∂rowMeasure) =
        (∫ v in (0:ℝ)..x, S x v*|x-v|) + ∫ v in x..1, S x v*|x-v| := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hdist.intervalIntegrable ..)
        (hdist.intervalIntegrable ..), intervalIntegral.integral_of_le zero_le_one,
        ← integral_Icc_eq_integral_Ioc]
    rw [hsplit]
    have hsum₁ : (1-x)*(∫ v in (0:ℝ)..x, S x v) +
        (∫ v in (0:ℝ)..x, S x v*|x-v|) = ∫ v in (0:ℝ)..x, f₁ v := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        ((continuous_const.mul hS).intervalIntegrable ..) (hdist.intervalIntegrable ..)]
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hx.1] at hv
      simp [S, symmetricRow, min_eq_right hv.2, max_eq_left hv.2,
        abs_of_nonneg (sub_nonneg.mpr hv.2), f₁]
      ring
    have hsum₂ : x*(∫ v in x..1, S x v) +
        (∫ v in x..1, S x v*|x-v|) = ∫ v in x..1, f₂ v := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        ((continuous_const.mul hS).intervalIntegrable ..) (hdist.intervalIntegrable ..)]
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hx.2] at hv
      simp [S, symmetricRow, min_eq_left hv.1, max_eq_right hv.1,
        abs_of_nonpos (sub_nonpos.mpr hv.1), f₂]
      ring
    have ht₁ : x*F₁ x = ∫ v in (0:ℝ)..x, f₁ v := by
      have h := intervalIntegral.smul_integral_comp_mul_add f₁ (a := 0) (b := 1) x 0
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at h
      simpa [F₁,G₁,f₁,smul_eq_mul] using h
    have ht₂ : (1-x)*F₂ x = ∫ v in x..1, f₂ v := by
      have h := intervalIntegral.smul_integral_comp_mul_add f₂ (a := 0) (b := 1) (1-x) x
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at h
      simpa [F₂,G₂,f₂,smul_eq_mul] using h
    linarith only [hsum₁,hsum₂,ht₁,ht₂]
  let d (x : ℝ) := 1*F₁ x+x*d₁ x + (-1)*F₂ x+(1-x)*d₂ x
  have hd (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt
      (fun x => x*F₁ x+(1-x)*F₂ x) (d x) I x := by
    have h₁ := (hasDerivWithinAt_id x I).mul (hd₁ x hx)
    have h₂ := ((hasDerivWithinAt_id x I).const_sub 1).mul (hd₂ x hx)
    convert h₁.add h₂ using 1
    simp only [d, F₁, F₂, id_eq]
    ring
  have hF₁ : ContinuousOn F₁ I := fun x hx => (hd₁ x hx).continuousWithinAt
  have hF₂ : ContinuousOn F₂ I := fun x hx => (hd₂ x hx).continuousWithinAt
  have hdcont : ContinuousOn d I := by
    unfold d
    fun_prop
  obtain ⟨P,hP⟩ := (isCompact_Icc : IsCompact I).bddAbove_image hdcont.abs
  have hbound (x : ℝ) (hx : x ∈ I) : |d x| ≤ P := hP (mem_image_of_mem _ hx)
  refine ⟨d,P,(abs_nonneg _).trans (hbound 0 (by simp)),hdcont,?_,hbound⟩
  intro x hx
  exact (hd x hx).congr (fun t ht => hbeta t ht) (hbeta x hx)

#print axioms compact_beta_derivative

end GW.LEANANCH2
