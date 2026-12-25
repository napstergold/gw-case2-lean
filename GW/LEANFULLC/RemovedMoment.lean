import GW.LEANFULLC.RemovedMass

/-! The removed law is dominated by the original law at each endpoint.
This keeps the fitting energy in (R9) on the original row weights. -/

open Set MeasureTheory

namespace GW.LEANFULLC

open LEANANC (rowMeasure ae_mem_interval)
private abbrev I := LEANANC.unitInterval
open private removedVisits_bounds from GW.LEANFULLC.RemovedMass

private theorem removedVisits_symm {J : ℝ × ℝ → ℝ} {τ : ℝ}
    (hsym : ∀ x v, J (x,v) = J (v,x)) (x v : ℝ) :
    removedVisits J τ (x,v) = removedVisits J τ (v,x) := by
  unfold removedVisits trimmedVisits
  rw [hsym x v, mul_comm (smallRowCutoff τ (pooledRowMass J x))]

/-- Domination by the original pooled mass, retaining the factor of two. -/
theorem removedVisits_partner_moment_le {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {M τ B : ℝ} {b : ℝ → ℝ} (hb : Measurable b)
    (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) (hbB : ∀ v ∈ I, b v ∈ Icc 0 B) :
    (∫ p, removedVisits J τ p * b p.2 ∂rowMeasure.prod rowMeasure) ≤
      (∫ v, pooledRowMass J v * b v ∂rowMeasure)/2 := by
  let μ := rowMeasure.prod rowMeasure
  let R := removedVisits J τ
  have hfst : Measure.QuasiMeasurePreserving Prod.fst μ rowMeasure := Measure.quasiMeasurePreserving_fst
  have hsnd : Measure.QuasiMeasurePreserving Prod.snd μ rowMeasure := Measure.quasiMeasurePreserving_snd
  have hSq : ∀ᵐ p ∂μ, p ∈ I ×ˢ I := by
    filter_upwards [hfst.ae ae_mem_interval, hsnd.ae ae_mem_interval] with p hp₁ hp₂
    exact ⟨hp₁,hp₂⟩
  have hprod : Integrable (fun p : ℝ × ℝ => J p * b p.2) μ := by
    refine (integrable_const (M*B)).mono' (hJ.mul (hb.comp measurable_snd)).aestronglyMeasurable ?_
    refine hSq.mono fun p hp => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hM p hp).1 (hbB _ hp.2).1)]
    exact mul_le_mul (hM p hp).2 (hbB _ hp.2).2 (hbB _ hp.2).1 ((hM p hp).1.trans (hM p hp).2)
  have hR : (∫ p, R p*b p.2 ∂μ) ≤ ∫ p, J p*b p.2 ∂μ := by
    apply integral_mono_of_nonneg (hSq.mono fun p hp =>
      mul_nonneg (removedVisits_bounds (τ := τ) (hM p hp).1).1 (hbB _ hp.2).1) hprod
    exact hSq.mono fun p hp => mul_le_mul_of_nonneg_right
      (removedVisits_bounds (τ := τ) (hM p hp).1).2 (hbB _ hp.2).1
  refine hR.trans_eq ?_
  rw [integral_prod_symm _ hprod]
  simp_rw [integral_mul_const, pooledRowMass, mul_assoc, integral_const_mul]
  ring

/-- The error difference in (R9) can be bounded by the original weighted
absolute errors at the two endpoints. -/
theorem removedVisits_error_difference_le {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hsym : ∀ x v, J (x,v) = J (v,x)) {M τ E : ℝ} {e : ℝ → ℝ} (he : Measurable e)
    (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) (heB : ∀ v ∈ I, |e v| ≤ E) :
    (∫ p, removedVisits J τ p * |e p.1-e p.2| ∂rowMeasure.prod rowMeasure) ≤
      ∫ v, pooledRowMass J v * |e v| ∂rowMeasure := by
  let μ := rowMeasure.prod rowMeasure
  let R := removedVisits J τ
  let b (p : ℝ × ℝ) := R p*|e p.2|
  have hfst : Measure.QuasiMeasurePreserving Prod.fst μ rowMeasure := Measure.quasiMeasurePreserving_fst
  have hsnd : Measure.QuasiMeasurePreserving Prod.snd μ rowMeasure := Measure.quasiMeasurePreserving_snd
  have hSq : ∀ᵐ p ∂μ, p ∈ I ×ˢ I := by
    filter_upwards [hfst.ae ae_mem_interval, hsnd.ae ae_mem_interval] with p hp₁ hp₂
    exact ⟨hp₁,hp₂⟩
  have hb : Integrable b μ := by
    have hm := (hJ.sub (trimmedVisits_measurable hJ τ)).mul (he.abs.comp measurable_snd)
    refine (integrable_const (M*E)).mono' hm.aestronglyMeasurable ?_
    refine hSq.mono fun p hp => ?_
    have hc := removedVisits_bounds (τ := τ) (hM p hp).1
    change ‖R p*|e p.2|‖ ≤ M*E
    rw [Real.norm_of_nonneg (mul_nonneg hc.1 (abs_nonneg _))]
    exact mul_le_mul (hc.2.trans (hM p hp).2) (heB _ hp.2) (abs_nonneg _) (hc.1.trans (hc.2.trans (hM p hp).2))
  calc
    _ ≤ ∫ p, b p.swap+b p ∂μ := by
      apply integral_mono_of_nonneg (hSq.mono fun p hp =>
        mul_nonneg (removedVisits_bounds (τ := τ) (hM p hp).1).1 (abs_nonneg _)) (hb.swap.add hb)
      refine hSq.mono fun p hp => ?_
      change R p * |e p.1-e p.2| ≤ R p.swap*|e p.1|+R p*|e p.2|
      rw [show R p.swap = R p from removedVisits_symm hsym p.2 p.1, ← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) (removedVisits_bounds (τ := τ) (hM p hp).1).1
    _ = (∫ p, b p ∂μ)+(∫ p, b p ∂μ) := by
      have hswap : Integrable (fun p => b p.swap) μ := hb.swap
      have heq : (∫ p, b p.swap ∂μ) = ∫ p, b p ∂μ := integral_prod_swap b
      exact (integral_add hswap hb).trans (congrArg (fun z => z + ∫ p, b p ∂μ) heq)
    _ ≤ _ := by
      have h := removedVisits_partner_moment_le hJ he.abs hM
        (fun v hv => ⟨abs_nonneg _,heB v hv⟩) (τ := τ)
      change (∫ p, b p ∂μ) ≤ (∫ v, pooledRowMass J v * |e v| ∂rowMeasure)/2 at h
      linarith only [h]

#print axioms removedVisits_partner_moment_le
#print axioms removedVisits_error_difference_le

end GW.LEANFULLC
