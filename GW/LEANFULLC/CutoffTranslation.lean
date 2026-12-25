import GW.LEANFULLC.CoefficientTranslation

/-! Control the rough cutoff before applying the short-distance
reciprocal. Its averaged increment lies between zero and one. -/

open Set MeasureTheory
open scoped NNReal

namespace GW.LEANFULLC

open LEANANC (rowMeasure ae_mem_interval)
private abbrev I := LEANANC.unitInterval
open private overlap_points from GW.LEANFULLC.CoefficientTranslation
open private continuous_reflectUnit reflectedSmooth_integrable
  from GW.LEANFULLC.ReflectedSmoothing

private noncomputable def visitCutoff (J : ℝ × ℝ → ℝ) (τ : ℝ) (x : ℝ) : ℝ :=
  smallRowCutoff τ (pooledRowMass J x)

private theorem visitCutoff_measurable {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (τ : ℝ) :
    Measurable (visitCutoff J τ) := by
  have hm : Measurable (pooledRowMass J) :=
    measurable_const.mul (hJ.stronglyMeasurable.integral_prod_left' (μ := rowMeasure)).measurable
  exact measurable_const.min (measurable_const.max ((hm.div_const _).sub_const _))

/-- This is the averaged cutoff increment in (R7), with the same reflection
and kernel as the trimmed jump. -/
noncomputable def cutoffDisplacement (δ τ : ℝ) (J : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  reflectedDisplacement δ (fun p => |visitCutoff J τ p.1 - visitCutoff J τ p.2|) x

private theorem cutoffDisplacement_bounds {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {δ τ : ℝ} (hδ : 0 < δ) (x : ℝ) : cutoffDisplacement δ τ J x ∈ I := by
  let b (z : ℝ) := |visitCutoff J τ (reflectUnit (x-z)) - visitCutoff J τ x|
  have hm : Measurable (fun z : ℝ => visitCutoff J τ (reflectUnit (x-z))) :=
    (visitCutoff_measurable hJ τ).comp
      (continuous_reflectUnit.measurable.comp (measurable_const.sub measurable_id))
  have hb (z) : b z ∈ I := by
    have h₁ : visitCutoff J τ (reflectUnit (x-z)) ∈ I := smallRowCutoff_mem _ _
    have h₂ : visitCutoff J τ x ∈ I := smallRowCutoff_mem _ _
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [h₁.1,h₂.2], by linarith [h₁.2,h₂.1]⟩⟩
  have hk (z) := roughMollifier_nonneg hδ z
  have hki : Integrable (roughMollifier δ) volume :=
    (roughMollifier_smooth (δ := δ) (n := 0)).continuous.integrable_of_hasCompactSupport
      (roughMollifier_compact hδ)
  have hmb : Measurable b := (hm.sub_const (visitCutoff J τ x)).abs
  have hbi : Integrable (fun z => roughMollifier δ z * b z) volume := by
    apply hki.mono' (((roughMollifier_smooth (δ := δ) (n := 0)).continuous.measurable.mul
      hmb).aestronglyMeasurable)
    exact ae_of_all _ fun z => by
      change ‖roughMollifier δ z * b z‖ ≤ roughMollifier δ z
      rw [Real.norm_of_nonneg (mul_nonneg (hk z) (hb z).1)]
      exact mul_le_of_le_one_right (hk z) (hb z).2
  change (∫ z, roughMollifier δ z * b z) ∈ I
  exact ⟨integral_nonneg fun z => mul_nonneg (hk z) (hb z).1,
    (integral_mono hbi hki fun z => mul_le_of_le_one_right (hk z) (hb z).2).trans_eq
      (roughMollifier_integral hδ)⟩

theorem cutoffDisplacement_integral_sq {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {M A γ δ τ : ℝ} (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hsym : ∀ x v, J (x,v) = J (v,x)) (hA : 0 ≤ A)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hτ : 0 < τ)
    (hshift : ∀ t : ℝ, 0 < t → t < 1 →
      (∫ x in Icc 0 (1-t), visitRowIncrement J (x+t,x)) ≤ A*t^γ) :
    Integrable (cutoffDisplacement δ τ J) rowMeasure ∧
    (∫ x, cutoffDisplacement δ τ J x ^ 2 ∂rowMeasure) ≤ (2*A/τ+1)*δ^γ := by
  let a := visitCutoff J τ
  let D (p : ℝ × ℝ) := |a p.1-a p.2|
  have ha (x : ℝ) : a x ∈ I := smallRowCutoff_mem _ _
  have hm := visitCutoff_measurable hJ τ
  have hD : Measurable D := ((hm.comp measurable_fst).sub (hm.comp measurable_snd)).abs
  have hb (p : ℝ × ℝ) (_ : p ∈ I ×ˢ I) : D p ∈ Icc 0 1 :=
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(ha p.1).1,(ha p.2).2],
      by linarith [(ha p.1).2,(ha p.2).1]⟩⟩
  have hinc (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
      (∫ x in Icc 0 (1-t), D (x+t,x)) ≤ (2*A/τ)*t^γ := by
    let L := Icc (0 : ℝ) (1-t)
    have hint : IntegrableOn (fun x => visitRowIncrement J (x+t,x)) L := by
      have hc : IntegrableOn (fun _ : ℝ => M) L :=
        integrableOn_const.mpr (Or.inr measure_Icc_lt_top)
      apply hc.mono' ((visitRowIncrement_measurable hJ).comp
        ((measurable_id.add_const t).prodMk measurable_id)).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      obtain ⟨h₁,h₂⟩ := overlap_points ht.le hx
      have h := visitRowIncrement_bounds hJ hM (show (x+t,x) ∈ I ×ˢ I from ⟨h₂,h₁⟩)
      change ‖visitRowIncrement J (x+t,x)‖ ≤ M
      rw [Real.norm_of_nonneg h.1]
      exact h.2
    have hpoint (x : ℝ) (hx : x ∈ L) : D (x+t,x) ≤ (2/τ)*visitRowIncrement J (x+t,x) := by
      obtain ⟨h₁,h₂⟩ := overlap_points ht.le hx
      have h := (smallRowCutoff_lipschitz hτ).dist_le_mul (pooledRowMass J (x+t)) (pooledRowMass J x)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_mk] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (pooledRowMass_abs_shift hJ hM hsym h₁ h₂)
        (inv_nonneg.mpr hτ.le)).trans_eq (by ring))
    calc
      _ ≤ ∫ x in L, (2/τ)*visitRowIncrement J (x+t,x) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hint.const_mul _)
          ((ae_restrict_mem measurableSet_Icc).mono hpoint)
      _ ≤ _ := by
        rw [integral_const_mul, show 2*A/τ*t^γ = (2/τ)*(A*t^γ) by ring]
        exact mul_le_mul_of_nonneg_left (hshift t ht ht') (by positivity)
  obtain ⟨hi,hu⟩ := reflectedDisplacement_bound hD hδ hδ₁
    (div_nonneg (mul_nonneg (by norm_num) hA) hτ.le) zero_le_one hγ₀ hγ₁ hb
    (fun x _ => by simp [D]) (fun x _ y _ => abs_sub_comm _ _) hinc
  refine ⟨hi, ?_⟩
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi (ae_of_all _ fun x => by
    have h := cutoffDisplacement_bounds hJ (τ := τ) hδ x
    exact (pow_two _).trans_le (mul_le_of_le_one_right h.1 h.2))).trans hu

/-- The strip estimate keeps the cutoff increment inside its own average. -/
theorem trimmedVisits_reflected_near {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {M γ C d δ τ x v : ℝ} (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hreg : ∀ s ∈ I, ∀ t ∈ I, ∀ u ∈ I, |s-u| ≤ d → |t-u| ≤ d →
      |J (s,u)-J (t,u)| ≤ C*|s-t|^γ)
    (hx : x ∈ I) (hv : v ∈ I) (hnear : |x-v|+δ ≤ d) :
    |reflectedSmooth δ (fun z => trimmedVisits J τ (z,v)) x - trimmedVisits J τ (x,v)| ≤
      C*δ^γ + M*cutoffDisplacement δ τ J x := by
  let b (z : ℝ) := trimmedVisits J τ (z,v)
  let a := visitCutoff J τ
  let b' (z : ℝ) := |a (reflectUnit (x-z))-a x|
  let k := roughMollifier δ
  have hm := (trimmedVisits_measurable hJ τ).comp (measurable_id.prodMk (measurable_const (a := v)))
  have hb (z) (hz : z ∈ I) : |b z| ≤ M := by
    have h := hM (z,v) ⟨hz,hv⟩
    have ht := trimmedVisits_bounds τ h.1
    exact (abs_of_nonneg ht.1).trans_le (ht.2.trans h.2)
  have hk : Integrable k volume :=
    (roughMollifier_smooth (δ := δ) (n := 0)).continuous.integrable_of_hasCompactSupport
      (roughMollifier_compact hδ)
  have hk_b : Integrable (fun z => k z * b (reflectUnit (x-z))) volume :=
    reflectedSmooth_integrable hδ hm hb x
  have hk_diff : Integrable (fun z => k z * |b (reflectUnit (x-z))-b x|) volume := by
    have hi : Integrable (fun z => |k z*b (reflectUnit (x-z))-k z*b x|) volume :=
      (hk_b.sub (hk.mul_const (b x))).abs
    refine hi.congr (ae_of_all _ fun z => ?_)
    change |k z*b (reflectUnit (x-z))-k z*b x| = k z * |b (reflectUnit (x-z))-b x|
    rw [← mul_sub, abs_mul, abs_of_nonneg (roughMollifier_nonneg hδ z)]
  have hka_diff : Integrable (fun z => k z * b' z) volume := by
    have ha' (z) (_ : z ∈ I) : |a z - a x| ≤ 1 := by
      have h₁ : a z ∈ I := smallRowCutoff_mem τ (pooledRowMass J z)
      have h₂ : a x ∈ I := smallRowCutoff_mem τ (pooledRowMass J x)
      exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2],by linarith [h₁.2,h₂.1]⟩
    exact reflectedSmooth_integrable hδ ((visitCutoff_measurable hJ τ).sub_const (a x)).abs
      (B := 1) (fun z hz => (abs_abs _).trans_le (ha' z hz)) x
  have hpoint (z : ℝ) : k z * |b (reflectUnit (x-z))-b x| ≤
      k z * (C*δ^γ) + M*(k z*b' z) := by
    by_cases hz : |z| < δ
    · have hdist := (reflectUnit_displacement hx (hz.le.trans hδ₁)).trans hz.le
      have hv' : |reflectUnit (x-z)-v| ≤ d :=
        (abs_sub_le _ x _).trans ((add_le_add_right hdist _).trans (by simpa [add_comm] using hnear))
      have hJ' := hreg _ (reflectUnit_mem _) x hx v hv hv'
        ((le_add_of_nonneg_right hδ.le).trans hnear)
      have h := (trimmedVisits_abs_row_shift (τ := τ) (hM (x,v) ⟨hx,hv⟩)).trans
        (add_le_add_right (hJ'.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) hdist hγ) hC)) _)
      exact (mul_le_mul_of_nonneg_left h (roughMollifier_nonneg hδ z)).trans_eq (by
        change k z * (C*δ^γ + M*b' z) = _
        ring)
    · simp [k, roughMollifier_zero hδ (le_of_not_gt hz)]
  refine (reflectedSmooth_abs_difference_le hm hδ hb).trans ?_
  refine (integral_mono hk_diff ((hk.mul_const _).add (hka_diff.const_mul _)) hpoint).trans_eq ?_
  change (∫ z, k z*(C*δ^γ) + M*(k z*b' z)) = C*δ^γ + M*(∫ z, k z*b' z)
  have hc : Integrable (fun z => k z*(C*δ^γ)) := hk.mul_const _
  have hc' : Integrable (fun z => M*(k z*b' z)) := hka_diff.const_mul _
  rw [integral_add hc hc', integral_const_mul, integral_mul_const]
  simp only [k, roughMollifier_integral hδ, one_mul]

#print axioms cutoffDisplacement_integral_sq
#print axioms trimmedVisits_reflected_near

end GW.LEANFULLC
