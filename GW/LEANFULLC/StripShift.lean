import GW.LEANFULLC.StripRowShift

/-! Integrate the per-partner displacement bound on the probability square. -/

open Function MeasureTheory Set
open scoped ENNReal NNReal

namespace GW.LEANFULLC

private abbrev unitInterval := Icc (0 : ℝ) 1

private noncomputable def leftVariation (a b width : ℝ) (k : ℝ × ℝ → ℝ) (u : ℝ) : ℝ≥0∞ :=
  eVariationOn (fun z => k (z,u)) (Icc a b ∩ Iio (u-width))

private noncomputable def rightVariation (a b width : ℝ) (k : ℝ × ℝ → ℝ) (u : ℝ) : ℝ≥0∞ :=
  eVariationOn (fun z => k (u,z)) (Icc a b ∩ Ioi (u+width))

set_option maxHeartbeats 1200000 in
/-- Integrated shift control for the reflected pair density before the
Jacobian is included. The variation hypothesis uses the original sections. -/
theorem reflected_physical_integrated_shift {a b width : ℝ} (hwidth : 0 < width)
    {Q : ℝ ≃o ℝ} {L C β γ : ℝ≥0} (hQ : LipschitzWith L Q)
    (ha : Q 0 = a) (hb : Q 1 = b) (hmap : MapsTo Q unitInterval (Icc a b))
    {w : ℝ → ℝ} (hw : Continuous w) (hQ' : ∀ x ∈ unitInterval, HasDerivAt Q (w x) x)
    {d : ℝ} (hd : 0 < d) (hwFloor : ∀ x, d ≤ w x)
    {k k' : ℝ × ℝ → ℝ} (hk : HolderOnWith C β k (orderedStrip a b width)) (hk' : Measurable k')
    (hstrip : EqOn k' k (orderedStrip a b width))
    (hver : k' =ᵐ[volume.restrict (LEANG1.orderedTriangle a b)] k)
    {B : ℝ} (hB : 0 ≤ B) (hcap : ∀ p, |k' p| ≤ B)
    (hm₁ : AEMeasurable (fun v => eVariationOn (fun z => k (z,v)) (Icc a b ∩ Iio (v-width)))
      (volume.restrict (Icc a b)))
    (hm₂ : AEMeasurable (fun v => eVariationOn (fun z => k (v,z)) (Icc a b ∩ Ioi (v+width)))
      (volume.restrict (Icc a b)))
    (hfinite : (∫⁻ v in Icc a b, eVariationOn (fun z => k (z,v)) (Icc a b ∩ Iio (v-width))) +
      (∫⁻ v in Icc a b, eVariationOn (fun z => k (v,z)) (Icc a b ∩ Ioi (v+width))) < ⊤)
    (hγ : γ ≤ 1) (hγβ : γ ≤ β) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → t < 1 →
      (∫ x in Icc (0 : ℝ) (1-t), ∫ v in unitInterval,
        |k' (sortVisits (Q (x+t),Q v)) - k' (sortVisits (Q x,Q v))|) ≤ A * t ^ (γ : ℝ) := by
  let V₁ (v : ℝ) := (leftVariation a b width k v).toReal
  let V₂ (v : ℝ) := (rightVariation a b width k v).toReal
  have hn₁ := ((self_le_add_right _ _).trans_lt hfinite).ne
  have hn₂ := ((self_le_add_left _ _).trans_lt hfinite).ne
  have hi₁ : IntegrableOn V₁ (Icc a b) := integrable_toReal_of_lintegral_ne_top hm₁ hn₁
  have hi₂ : IntegrableOn V₂ (Icc a b) := integrable_toReal_of_lintegral_ne_top hm₂ hn₂
  have hnon₁ (v : ℝ) : 0 ≤ V₁ v := ENNReal.toReal_nonneg
  have hnon₂ (v : ℝ) : 0 ≤ V₂ v := ENNReal.toReal_nonneg
  obtain ⟨hvi₁, hvi₁B⟩ := nonnegative_integral_comp_clock ha hb hw hQ' hd hwFloor hi₁ hnon₁
  obtain ⟨hvi₂, hvi₂B⟩ := nonnegative_integral_comp_clock ha hb hw hQ' hd hwFloor hi₂ hnon₂
  let A : ℝ := (C : ℝ) * (L : ℝ) ^ (β : ℝ) + 4 * B +
    d⁻¹ * ((∫ v in Icc a b, V₁ v) + ∫ v in Icc a b, V₂ v)
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity)
      (add_nonneg (integral_nonneg hnon₁) (integral_nonneg hnon₂)))
  refine ⟨A, hA, ?_⟩
  intro t ht ht'
  let S := Icc (0 : ℝ) (1-t)
  let q (p : ℝ × ℝ) := |k' (sortVisits (Q (p.1+t),Q p.2)) - k' (sortVisits (Q p.1,Q p.2))|
  let M := (C : ℝ) * ((L : ℝ) * t) ^ (β : ℝ) + 4 * B * t
  let W (v : ℝ) := M + t * (V₁ (Q v) + V₂ (Q v))
  have hm : Measurable q := by
    have hp : Measurable (k' ∘ sortVisits ∘ Prod.map Q Q) :=
      hk'.comp (lipschitzWith_sorted_clock hQ).continuous.measurable
    exact continuous_abs.measurable.comp
      ((hp.comp ((measurable_fst.add_const t).prodMk measurable_snd)).sub hp)
  have hrect : (volume.prod volume) (S ×ˢ unitInterval) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hqi : Integrable q ((volume.restrict S).prod (volume.restrict unitInterval)) := by
    rw [Measure.prod_restrict]
    have hi : IntegrableOn (fun _ : ℝ × ℝ => 2 * B) (S ×ˢ unitInterval) (volume.prod volume) :=
      integrableOn_const.2 (Or.inr hrect)
    apply hi.mono' hm.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun p => ?_
    let r₁ := k' (sortVisits (Q (p.1+t),Q p.2))
    let r₀ := k' (sortVisits (Q p.1,Q p.2))
    change ‖|r₁ - r₀|‖ ≤ 2 * B
    rw [Real.norm_eq_abs, abs_abs, two_mul]
    exact (abs_sub r₁ r₀).trans (add_le_add (hcap _) (hcap _))
  have hv₁i : IntegrableOn (fun v => V₁ (Q v)) unitInterval := hvi₁
  have hv₂i : IntegrableOn (fun v => V₂ (Q v)) unitInterval := hvi₂
  have hW : IntegrableOn (fun v => t * (V₁ (Q v) + V₂ (Q v))) unitInterval :=
    (hv₁i.add hv₂i).const_mul t
  have hM : IntegrableOn (fun _ : ℝ => M) unitInterval :=
    integrableOn_const.2 (Or.inr (measure_Icc_lt_top (μ := volume)))
  have hWi : IntegrableOn W unitInterval := hM.add hW
  have hVer := ae_ordered_sections_clock ha hb hw (fun x hx => hQ' x (Ioo_subset_Icc_self hx))
    (fun v => hd.trans_le (hwFloor v)) hver
  have hfiniteClock (V : ℝ → ℝ≥0∞) (hV : ∀ᵐ v ∂volume.restrict (Icc a b), V v < ⊤) :
      ∀ᵐ v ∂volume.restrict unitInterval, V (Q v) < ⊤ := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := 1))]
    have hV' : ∀ᵐ v ∂volume.restrict (Ioo a b), V v < ⊤ := by
      rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := a) (b := b))]
      exact hV
    exact ae_comp_clock ha hb hw (fun x hx => hQ' x (Ioo_subset_Icc_self hx))
      (fun v => hd.trans_le (hwFloor v)) (P := fun v => V v < ⊤) hV'
  have hrow : ∀ᵐ v ∂volume.restrict unitInterval, (∫ x in S, q (x,v)) ≤ W v := by
    filter_upwards [hVer, hfiniteClock _ (ae_lt_top' hm₁ hn₁),
      hfiniteClock _ (ae_lt_top' hm₂ hn₂), ae_restrict_mem measurableSet_Icc] with v hver h₁ h₂ hv
    exact reflected_physical_row_shift hwidth hQ hmap hk hk' hstrip hB hcap hv h₁.ne h₂.ne
      hver.1 hver.2 ht ht'
  have hMval : (∫ _ in unitInterval, M) = M := by simp [setIntegral_const, unitInterval, measureReal_def]
  have hWV : (∫ v in unitInterval, W v) = M + t *
      ((∫ v in unitInterval, V₁ (Q v)) + ∫ v in unitInterval, V₂ (Q v)) := by
    change (∫ v in unitInterval, M + t * (V₁ (Q v) + V₂ (Q v))) = _
    rw [integral_add hM hW, hMval, integral_const_mul, integral_add hv₁i hv₂i]
  have htPow : t ≤ t ^ (γ : ℝ) := by
    conv_lhs => rw [← Real.rpow_one t]
    exact Real.rpow_le_rpow_of_exponent_ge' ht.le ht'.le γ.coe_nonneg (NNReal.coe_le_coe.mpr hγ)
  have hswap : (∫ x in S, ∫ v in unitInterval, q (x,v)) =
      ∫ v in unitInterval, ∫ x in S, q (x,v) :=
    integral_integral_swap (f := fun x v => q (x,v)) hqi
  calc
    _ = ∫ v in unitInterval, ∫ x in S, q (x,v) := hswap
    _ ≤ ∫ v in unitInterval, W v := integral_mono_ae hqi.integral_prod_right hWi hrow
    _ = M + t * ((∫ v in unitInterval, V₁ (Q v)) + ∫ v in unitInterval, V₂ (Q v)) := hWV
    _ ≤ M + t * (d⁻¹ * ((∫ v in Icc a b, V₁ v) + ∫ v in Icc a b, V₂ v)) := by
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ ht.le
      rw [mul_add]
      exact add_le_add hvi₁B hvi₂B
    _ ≤ A * t ^ (γ : ℝ) := by
      dsimp only [A, M]
      rw [Real.mul_rpow L.coe_nonneg ht.le, add_mul, add_mul, ← mul_assoc,
        mul_comm t (d⁻¹ * _)]
      have htPowβ := Real.rpow_le_rpow_of_exponent_ge' ht.le ht'.le γ.coe_nonneg
        (NNReal.coe_le_coe.mpr hγβ)
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left htPowβ (by positivity))
        (mul_le_mul_of_nonneg_left htPow (by positivity)))
        (mul_le_mul_of_nonneg_left htPow (mul_nonneg (by positivity)
          (add_nonneg (integral_nonneg hnon₁) (integral_nonneg hnon₂))))

#print axioms reflected_physical_integrated_shift

end GW.LEANFULLC
