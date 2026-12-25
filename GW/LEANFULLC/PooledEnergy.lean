import GW.LEANFULLC.DistantRows
import GW.LEANANC.Anchor

/-! Put the fitting-ball energy on the closed-interval measure used in
(R7)–(R9), with the normalization of the pooled visit mass. -/

open Set MeasureTheory

namespace GW.LEANFULLC

open LEANG1 LEANJ4A LEANMIX LEANUNIF LEANFBALL
open LEANANC (ae_mem_interval)
open private mul_integral_l2 measurable_pooledRowMass from GW.LEANFULLC.DistantRows
private abbrev I := LEANANC.unitInterval

theorem rough_pooled_energy_of_weighted_ball
    (μ : Measure (Schedule 1)) {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hsym : ∀ x v, J (x,v) = J (v,x)) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M E : ℝ} (hM : 0 ≤ M) (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    {F : ℝ → ℝ} (hF : ValidCDF F) (hE : weightedError (twoVisitDesign μ) F ≤ E) :
    MemLp (fun x => (F x-x)*Real.sqrt (pooledRowMass J x)) 2 LEANANC.rowMeasure ∧
      Real.sqrt (∫ x, ((F x-x)*Real.sqrt (pooledRowMass J x))^2 ∂LEANANC.rowMeasure) ≤ Real.sqrt 2 * E := by
  obtain ⟨he,hnorm⟩ := remote_energy_of_weighted_ball μ hJ hμ hM
    (fun p hp => (hcap p ⟨hp.1,hp.2.1⟩).2) hF hE
  have hvol : (volume : Measure ℝ).restrict (Ioo 0 1) = LEANANC.rowMeasure :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  change MemLp (fun x => (F x-x)*Real.sqrt (visitWeight J x)) 2 (volume.restrict (Ioo 0 1)) at he
  change Real.sqrt (∫ x in Ioo (0 : ℝ) 1, ((F x-x)*Real.sqrt (visitWeight J x))^2) ≤ E at hnorm
  rw [hvol] at he hnorm
  have hscale : (fun x => Real.sqrt 2*((F x-x)*Real.sqrt (visitWeight J x))) =ᵐ[LEANANC.rowMeasure]
      fun x => (F x-x)*Real.sqrt (pooledRowMass J x) := by
    refine ae_mem_interval.mono fun x hx => ?_
    change Real.sqrt 2*((F x-x)*Real.sqrt (visitWeight J x)) = (F x-x)*Real.sqrt (pooledRowMass J x)
    rw [pooledRowMass_eq_two_visitWeight hsym (fun p hp => (hcap p hp).1) hx,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  refine ⟨(he.const_mul (Real.sqrt 2)).ae_eq hscale, ?_⟩
  rw [← integral_congr_ae (hscale.mono fun x hx => congrArg (fun z : ℝ => z^2) hx)]
  simp_rw [mul_pow (Real.sqrt 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [integral_const_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)

theorem rough_pooled_abs_error_le {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {M E : ℝ} (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) {e : ℝ → ℝ}
    (he : MemLp (fun x => e x*Real.sqrt (pooledRowMass J x)) 2 LEANANC.rowMeasure)
    (hE : Real.sqrt (∫ x, (e x*Real.sqrt (pooledRowMass J x))^2 ∂LEANANC.rowMeasure) ≤ E) :
    Integrable (fun x => pooledRowMass J x*|e x|) LEANANC.rowMeasure ∧
      (∫ x, pooledRowMass J x*|e x| ∂LEANANC.rowMeasure) ≤ Real.sqrt (2*M)*E := by
  let m := pooledRowMass J
  let a (x : ℝ) := Real.sqrt (m x)
  let b (x : ℝ) := |e x*a x|
  have hm : Measurable m := measurable_pooledRowMass hJ
  have hcap' (x) (hx : x ∈ I) : m x ∈ Icc 0 (2*M) := by
    have hJx : Measurable (fun u : ℝ => J (u,x)) :=
      hJ.comp (measurable_id.prodMk measurable_const)
    have hi : Integrable (fun u => J (u,x)) LEANANC.rowMeasure :=
      (integrable_const M).mono' hJx.aestronglyMeasurable (ae_mem_interval.mono fun u hu =>
        (Real.norm_of_nonneg (hcap (u,x) ⟨hu,hx⟩).1).trans_le (hcap (u,x) ⟨hu,hx⟩).2)
    have h0 := integral_nonneg_of_ae (ae_mem_interval.mono fun u hu => (hcap (u,x) ⟨hu,hx⟩).1)
    have hupper := integral_mono_ae hi (integrable_const M) (ae_mem_interval.mono fun u hu =>
      (hcap (u,x) ⟨hu,hx⟩).2)
    have hunit : (∫ _ : ℝ, M ∂LEANANC.rowMeasure) = M := by
      simp [LEANANC.rowMeasure, LEANANC.unitInterval, Real.volume_Icc]
    rw [hunit] at hupper
    exact ⟨mul_nonneg (by norm_num) h0,mul_le_mul_of_nonneg_left hupper (by norm_num)⟩
  have ha : MemLp a 2 LEANANC.rowMeasure := MemLp.of_bound hm.sqrt.aestronglyMeasurable (Real.sqrt (2*M))
    (ae_mem_interval.mono fun x hx => (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le
      (Real.sqrt_le_sqrt (hcap' x hx).2))
  have hb : MemLp b 2 LEANANC.rowMeasure := he.norm.ae_eq (ae_of_all _ fun _ => Real.norm_eq_abs _)
  obtain ⟨hi,hcs⟩ := mul_integral_l2 ha hb (ae_of_all _ fun _ => Real.sqrt_nonneg _)
    (ae_of_all _ fun _ => abs_nonneg _)
  have heq : (fun x => a x*b x) =ᵐ[LEANANC.rowMeasure] fun x => m x*|e x| :=
    ae_mem_interval.mono fun x hx => by
      dsimp only [a,b]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc
        _ = (Real.sqrt (m x)*Real.sqrt (m x))*|e x| := by ring
        _ = _ := by rw [Real.mul_self_sqrt (hcap' x hx).1]
  refine ⟨hi.congr heq,?_⟩
  rw [← integral_congr_ae heq]
  refine hcs.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · apply Real.sqrt_le_sqrt
    have hunit : (∫ _ : ℝ, 2*M ∂LEANANC.rowMeasure) = 2*M := by
      simp [LEANANC.rowMeasure, LEANANC.unitInterval, Real.volume_Icc]
    rw [← hunit]
    exact integral_mono_ae ((memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mp ha)
      (integrable_const _) (ae_mem_interval.mono fun x hx => by
        simpa only [a, Real.sq_sqrt (hcap' x hx).1] using (hcap' x hx).2)
  · simpa only [b, a, sq_abs] using hE

#print axioms rough_pooled_energy_of_weighted_ball
#print axioms rough_pooled_abs_error_le

end GW.LEANFULLC
