import GW.LEANFULLC.CoefficientTranslation

/-! Away from the diagonal, use the whole partner-row increment. -/

open Set MeasureTheory

namespace GW.LEANFULLC

open LEANANC (rowMeasure ae_mem_interval)
private abbrev I := LEANANC.unitInterval
open private rowIntegral_const overlap_points from GW.LEANFULLC.CoefficientTranslation
open private continuous_reflectUnit from GW.LEANFULLC.ReflectedSmoothing
open private rough_density_row_integrable from GW.LEANFULLC.RoughCoefficients

private theorem visitRowIncrement_integrable_overlap {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {M t : ℝ} (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) (ht : 0 ≤ t) :
    IntegrableOn (fun x => visitRowIncrement J (x+t,x)) (Icc 0 (1-t)) := by
  have hc : IntegrableOn (fun _ : ℝ => M) (Icc 0 (1-t)) :=
    integrableOn_const.mpr (Or.inr measure_Icc_lt_top)
  apply hc.mono' ((visitRowIncrement_measurable hJ).comp
    ((measurable_id.add_const t).prodMk measurable_id)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  obtain ⟨h₁,h₂⟩ := overlap_points ht hx
  have h := visitRowIncrement_bounds hJ hM (show (x+t,x) ∈ I ×ˢ I from ⟨h₂,h₁⟩)
  exact (Real.norm_of_nonneg h.1).trans_le h.2

theorem trimmedVisits_integrated_shift {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {M τ A γ t : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hsym : ∀ x v, J (x,v) = J (v,x)) (ht : 0 ≤ t) (hτ : 0 < τ)
    (hshift : (∫ x in Icc 0 (1-t), visitRowIncrement J (x+t,x)) ≤ A*t^γ) :
    (∫ x in Icc 0 (1-t), visitRowIncrement (trimmedVisits J τ) (x+t,x)) ≤
      ((1+2*M/τ)*A)*t^γ := by
  let K := trimmedVisits J τ
  let L := Icc (0 : ℝ) (1-t)
  let c := 1+2*M/τ
  have hKm := trimmedVisits_measurable hJ τ
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hK (p) (hp : p ∈ I ×ˢ I) : K p ∈ Icc 0 M :=
    let h := trimmedVisits_bounds τ (hM p hp).1
    ⟨h.1,h.2.trans (hM p hp).2⟩
  have hpoint (x : ℝ) (hx : x ∈ L) : visitRowIncrement K (x+t,x) ≤
      c*visitRowIncrement J (x+t,x) := by
    obtain ⟨h₁,h₂⟩ := overlap_points ht hx
    let extra := (M/τ)*|pooledRowMass J (x+t)-pooledRowMass J x|
    have hint : Integrable (fun v => |J (x+t,v)-J (x,v)|) rowMeasure :=
      ((rough_density_row_integrable hJ h₂ hM).sub
      (rough_density_row_integrable hJ h₁ hM)).abs
    calc
      _ ≤ ∫ v, |J (x+t,v)-J (x,v)| + extra ∂rowMeasure :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hint.add (integrable_const extra))
          (ae_mem_interval.mono fun v hv => trimmedVisits_row_shift hτ (hM (x,v) ⟨h₁,hv⟩))
      _ = visitRowIncrement J (x+t,x) + extra := by
        rw [integral_add hint (integrable_const extra), rowIntegral_const, visitRowIncrement]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (pooledRowMass_abs_shift hJ hM hsym h₁ h₂)
          (div_nonneg hM₀ hτ.le)
        dsimp [extra] at h ⊢
        calc
          _ ≤ _ := add_le_add_left h _
          _ = _ := by dsimp [c]; ring
  calc
    _ ≤ ∫ x in L, c*visitRowIncrement J (x+t,x) :=
      setIntegral_mono_on (visitRowIncrement_integrable_overlap hKm hK ht)
        ((visitRowIncrement_integrable_overlap hJ hM ht).const_mul c) measurableSet_Icc hpoint
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hshift hc

/-- Integrating over partners commutes with averaging the absolute row
increment. Taking the absolute value after smoothing only lowers the result. -/
theorem reflectedSmooth_row_difference_le {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {M δ x : ℝ} (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) (hδ : 0 < δ) (hx : x ∈ I) :
    (∫ v, |reflectedSmooth δ (fun z => J (z,v)) x - J (x,v)| ∂rowMeasure) ≤
      reflectedDisplacement δ (visitRowIncrement J) x := by
  let k := roughMollifier δ
  let G (p : ℝ × ℝ) := k p.2 * |J (reflectUnit (x-p.2),p.1) - J (x,p.1)|
  have hG : Measurable G :=
    ((roughMollifier_smooth (δ := δ) (n := 0)).continuous.measurable.comp measurable_snd).mul
      ((hJ.comp ((continuous_reflectUnit.measurable.comp
        (measurable_const.sub measurable_snd)).prodMk measurable_fst)).sub
        (hJ.comp (measurable_const.prodMk measurable_fst))).abs
  have hk : Integrable k volume :=
    (roughMollifier_smooth (δ := δ) (n := 0)).continuous.integrable_of_hasCompactSupport
      (roughMollifier_compact hδ)
  have hfst : Measure.QuasiMeasurePreserving Prod.fst (rowMeasure.prod (volume : Measure ℝ)) rowMeasure :=
    Measure.quasiMeasurePreserving_fst
  have hGi : Integrable G (rowMeasure.prod volume) := by
    apply ((integrable_const M : Integrable (fun _ : ℝ => M) rowMeasure).mul_prod hk).mono'
      hG.aestronglyMeasurable
    filter_upwards [hfst.ae ae_mem_interval] with p hp
    have h₁ := hM (reflectUnit (x-p.2),p.1) ⟨reflectUnit_mem _,hp⟩
    have h₂ := hM (x,p.1) ⟨hx,hp⟩
    have hle : |J (reflectUnit (x-p.2),p.1)-J (x,p.1)| ≤ M :=
      abs_le.mpr ⟨by linarith [h₁.1,h₂.2], by linarith [h₁.2,h₂.1]⟩
    have hkn := roughMollifier_nonneg hδ p.2
    change ‖k p.2 * |J (reflectUnit (x-p.2),p.1)-J (x,p.1)|‖ ≤ M*k p.2
    rw [Real.norm_of_nonneg (mul_nonneg hkn (abs_nonneg _)), mul_comm M]
    exact mul_le_mul_of_nonneg_left hle hkn
  calc
    _ ≤ ∫ v, (∫ z, G (v,z)) ∂rowMeasure :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hGi.integral_prod_left
        (ae_mem_interval.mono fun v hv =>
          reflectedSmooth_abs_difference_le (hJ.comp (measurable_id.prodMk measurable_const)) hδ
            (fun z hz => (abs_of_nonneg (hM (z,v) ⟨hz,hv⟩).1).trans_le (hM (z,v) ⟨hz,hv⟩).2))
    _ = _ := by rw [integral_integral_swap hGi]; simp_rw [G, integral_const_mul]; rfl

theorem trimmedVisits_reflected_l1 {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {M A γ δ τ : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hsym : ∀ x v, J (x,v) = J (v,x)) (hA : 0 ≤ A)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hτ : 0 < τ)
    (hshift : ∀ t : ℝ, 0 < t → t < 1 →
      (∫ x in Icc 0 (1-t), visitRowIncrement J (x+t,x)) ≤ A*t^γ) :
    (∫ x, (∫ v, |reflectedSmooth δ (fun z => trimmedVisits J τ (z,v)) x -
      trimmedVisits J τ (x,v)| ∂rowMeasure) ∂rowMeasure) ≤ (((1+2*M/τ)*A)+M)*δ^γ := by
  let K := trimmedVisits J τ
  have hKm := trimmedVisits_measurable hJ τ
  have hK (p) (hp : p ∈ I ×ˢ I) : K p ∈ Icc 0 M :=
    let h := trimmedVisits_bounds τ (hM p hp).1
    ⟨h.1,h.2.trans (hM p hp).2⟩
  obtain ⟨hi, hu⟩ := reflectedDisplacement_bound (visitRowIncrement_measurable hKm)
    hδ hδ₁ (show 0 ≤ (1+2*M/τ)*A by positivity) hM₀ hγ₀ hγ₁
    (fun _ hp => visitRowIncrement_bounds hKm hK hp)
    (fun x _ => by simp [visitRowIncrement])
    (fun x _ y _ => by
      unfold visitRowIncrement
      exact integral_congr_ae (ae_of_all _ fun _ => abs_sub_comm _ _))
    (fun t ht ht' => trimmedVisits_integrated_shift hJ hM₀ hM hsym ht.le hτ (hshift t ht ht'))
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => abs_nonneg _)
    hi (ae_mem_interval.mono fun _ hx => reflectedSmooth_row_difference_le hKm hK hδ hx)).trans hu

#print axioms trimmedVisits_integrated_shift
#print axioms reflectedSmooth_row_difference_le
#print axioms trimmedVisits_reflected_l1

end GW.LEANFULLC
