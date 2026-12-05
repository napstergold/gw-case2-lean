import GW.LEANH2.Oracle
import GW.LEANTILT.Population
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Signed population identification for the retained linear term. -/

open MeasureTheory Set
open scoped ENNReal Interval

namespace GW.LEANQR

open LEANMIX LEANG1

/-- Signed companion to `LEANM1.middle_lintegral`. The density used by the
design is its nonnegative part, and the middle likelihood supplies the gap. -/
theorem middle_integral (μ : Measure (Schedule 1)) [IsFiniteMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC₀ : 0 ≤ C) (hC : ∀ v : Schedule 1, |g (visitPair v)| ≤ C) :
    (∫ o : Observation, (if o.2 = 1 then g (visitPair o.1) else 0)
        ∂observationLaw μ id) =
      ∫ p in orderedTriangle 0 1, (Real.toNNReal (J p) : ℝ) *
        ((p.2 - p.1) * g p) := by
  let G (o : Observation) := if o.2 = 1 then g (visitPair o.1) else 0
  have hG : Measurable G :=
    (hg.comp (visitPair_embedding.measurable.comp measurable_fst)).ite
      (measurableSet_eq_fun measurable_snd measurable_const) measurable_const
  change (∫ o, G o ∂observationLaw μ id) = _
  rw [LEANH2.integral_observation μ hG (B := C) (fun o => by
    by_cases h : o.2 = 1 <;> simp [G, h, hC o.1, hC₀])]
  rw [Fin.sum_univ_three]
  simp only [G, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
    if_false, if_true, mul_zero, integral_zero, zero_add, add_zero]
  let f (p : ℝ × ℝ) := (p.2 - p.1) * g p
  have hf : Measurable f := (measurable_snd.sub measurable_fst).mul hg
  have he (v : Schedule 1) : cellMass id (occupied v (1 : Fin 3)) * g (visitPair v) =
      f (visitPair v) := by
    rw [show occupied v (1 : Fin 3) = .inr (.inl (v.val 0, v.val 1)) from
      occupied_middle v (0 : Fin 1)]
    rfl
  simp_rw [he]
  rw [← integral_map visitPair_embedding.measurable.aemeasurable hf.aestronglyMeasurable,
    hμ, originalDesign]
  exact integral_withDensity_eq_integral_smul hJ.real_toNNReal f

private theorem inverse_sq_integral_le {b D : ℝ} (hb : 0 < b) (hD : b ≤ D) :
    (∫ d in Icc b D, (d ^ 2)⁻¹ ∂volume) ≤ b⁻¹ := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hD]
  have hz : (0 : ℝ) ∉ [[b, D]] := by rw [uIcc_of_le hD]; exact fun h => (not_le_of_gt hb) h.1
  have he (d : ℝ) : (d ^ 2)⁻¹ = d ^ (-2 : ℤ) := by
    rw [show (-2 : ℤ) = -(2 : ℤ) by decide, zpow_neg, zpow_ofNat]
  simp_rw [he]
  rw [integral_zpow (Or.inr ⟨by decide, hz⟩)]
  norm_num [zpow_neg]
  linarith [inv_nonneg.mpr (hb.le.trans hD)]

/-- Freeze a signed linear score on one radial half of the retained annulus.
Integrating the density defect against (d^{-2}) costs only (1/b). -/
theorem radial_density_freeze {a c b D δ m K : ℝ} (hac : a ≤ c)
    (hb : 0 < b) (hD : b ≤ D) (hδ : 0 ≤ δ) (hm : 0 ≤ m) (hK : 0 ≤ K)
    {k : ℝ × ℝ → ℝ} {row e : ℝ → ℝ} (hk : Measurable k)
    (hrow : Measurable row) (he : Measurable e)
    (hFrozen : IntegrableOn (fun d => row d * e d / d) (Icc b D))
    (hdefect : ∀ p ∈ Ioc a c ×ˢ Icc b D, |k p - row p.2 * p.2| ≤ K * δ)
    (herr : ∀ d ∈ Icc b D, |e d| ≤ m) :
    |(∫ p in Ioc a c ×ˢ Icc b D, k p * (e p.2 / p.2^2) ∂volume) -
      (c-a) * (∫ d in b..D, row d * e d / d)| ≤ (c-a) * (K * δ * m / b) := by
  let U := Ioc a c
  let V := Icc b D
  let f (p : ℝ × ℝ) := (k p - row p.2 * p.2) * (e p.2 / p.2^2)
  let g (p : ℝ × ℝ) := row p.2 * e p.2 / p.2
  have hf : Measurable f := (hk.sub ((hrow.comp measurable_snd).mul measurable_snd)).mul
    ((he.comp measurable_snd).div (measurable_snd.pow_const 2))
  have hbound (p : ℝ × ℝ) (hp : p ∈ U ×ˢ V) :
      |f p| ≤ (K * δ * m) * (p.2^2)⁻¹ := by
    have hd : 0 < p.2 := hb.trans_le hp.2.1
    dsimp [f]
    rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg p.2), div_eq_mul_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hdefect p hp) (herr _ hp.2) (abs_nonneg _) (mul_nonneg hK hδ))
      (inv_nonneg.mpr (sq_nonneg _))
  have hU : volume U < ⊤ := measure_Ioc_lt_top
  have hV : volume V < ⊤ := measure_Icc_lt_top
  have hfin : volume (U ×ˢ V) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hU hV
  have hfi : IntegrableOn f (U ×ˢ V) := by
    apply ((integrableOn_const (C := K * δ * m * (b^2)⁻¹)).2 (Or.inr hfin)).mono'
      hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)] with p hp
    rw [Real.norm_eq_abs]
    exact (hbound p hp).trans (mul_le_mul_of_nonneg_left
      (inv_le_inv₀ (sq_pos_of_pos (hb.trans_le hp.2.1)) (sq_pos_of_pos hb) |>.2
        (pow_le_pow_left₀ hb.le hp.2.1 2)) (by positivity))
  have hfg : EqOn (fun p => k p * (e p.2 / p.2^2)) (f + g) (U ×ˢ V) := by
    intro p hp
    have hd := hb.trans_le hp.2.1
    simp only [Pi.add_apply, f, g]
    field_simp [hd.ne']
    ring
  have hpow : IntegrableOn (fun d : ℝ => (d ^ 2)⁻¹) V volume := by
    apply ((integrableOn_const (C := (b^2)⁻¹)).2 (Or.inr hV)).mono'
      ((measurable_id.pow_const 2).inv.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := volume) (s := V) measurableSet_Icc] with d hd
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    exact (inv_le_inv₀ (sq_pos_of_pos (hb.trans_le hd.1)) (sq_pos_of_pos hb)).2
      (pow_le_pow_left₀ hb.le hd.1 2)
  have hgi : IntegrableOn g (U ×ˢ V) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict U V]
    simpa only [one_mul] using
      (integrable_const (μ := volume.restrict U) (1 : ℝ)).mul_prod hFrozen
  rw [setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Icc) hfg]
  change |(∫ p in U ×ˢ V, f p + g p ∂volume) - _| ≤ _
  rw [integral_add hfi hgi]
  have hcalc (q : ℝ → ℝ) :
      (∫ p in U ×ˢ V, q p.2 ∂volume) = (c-a) * ∫ d in V, q d ∂volume := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict U V, integral_fun_snd,
      measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hac), smul_eq_mul]
  have hgcalc : (∫ p in U ×ˢ V, g p ∂volume) =
      (c-a) * ∫ d in b..D, row d * e d / d := by
    calc
      _ = (c-a) * ∫ d in V, row d * e d / d := hcalc (fun d => row d * e d / d)
      _ = _ := by rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hD]
  rw [hgcalc, add_sub_cancel_right]
  calc
    _ ≤ ∫ p in U ×ˢ V, |f p| ∂volume := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    _ ≤ ∫ p in U ×ˢ V, (K * δ * m) * (p.2^2)⁻¹ ∂volume := by
      apply setIntegral_mono_on hfi.abs _ (measurableSet_Ioc.prod measurableSet_Icc) hbound
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict U V]
      simpa only [one_mul] using
        (integrable_const (μ := volume.restrict U) (1 : ℝ)).mul_prod (hpow.const_mul (K * δ * m))
    _ ≤ _ := by
      rw [hcalc (fun d => (K * δ * m) * (d^2)⁻¹), integral_const_mul]
      calc
        _ ≤ (c-a) * ((K * δ * m) * b⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (inverse_sq_integral_le hb hD) (by positivity))
            (sub_nonneg.mpr hac)
        _ = _ := by ring

#print axioms middle_integral
#print axioms radial_density_freeze

end GW.LEANQR
