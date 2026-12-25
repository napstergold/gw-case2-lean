import GW.LEANFULLC.ReflectedShift

/-! Integrating a reflected shift against the smoothing kernel preserves
the integrated modulus of continuity on its support. -/

open Set MeasureTheory

namespace GW.LEANFULLC

open LEANANC (rowMeasure ae_mem_interval)
private abbrev I := LEANANC.unitInterval
open private continuous_reflectUnit reflectedSmooth_integrable from GW.LEANFULLC.ReflectedSmoothing

noncomputable def reflectedDisplacement (δ : ℝ) (D : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, roughMollifier δ z * D (reflectUnit (x-z), x)

theorem reflectedDisplacement_bound {D : ℝ × ℝ → ℝ} (hD : Measurable D)
    {δ A B γ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hcap : ∀ p ∈ I ×ˢ I, D p ∈ Icc 0 B)
    (hdiag : ∀ x ∈ I, D (x,x) = 0) (hsym : ∀ x ∈ I, ∀ y ∈ I, D (x,y) = D (y,x))
    (hshift : ∀ t : ℝ, 0 < t → t < 1 → (∫ x in Icc 0 (1-t), D (x+t,x)) ≤ A * t ^ γ) :
    Integrable (reflectedDisplacement δ D) rowMeasure ∧
      (∫ x, reflectedDisplacement δ D x ∂rowMeasure) ≤ (A+B) * δ ^ γ := by
  let k := roughMollifier δ
  let d (p : ℝ × ℝ) := D (reflectUnit (p.1-p.2),p.1)
  have hk : Integrable k volume :=
    (roughMollifier_smooth (δ := δ) (n := 0)).continuous.integrable_of_hasCompactSupport (roughMollifier_compact hδ)
  have hm : Measurable d := hD.comp
    ((continuous_reflectUnit.measurable.comp (measurable_fst.sub measurable_snd)).prodMk measurable_fst)
  have hfst : Measure.QuasiMeasurePreserving Prod.fst (rowMeasure.prod (volume : Measure ℝ)) rowMeasure :=
    Measure.quasiMeasurePreserving_fst
  have hmeasure : ∀ᵐ p ∂rowMeasure.prod (volume : Measure ℝ), p.1 ∈ I :=
    hfst.ae ae_mem_interval
  have hint : Integrable (fun p : ℝ × ℝ => k p.2 * d p) (rowMeasure.prod volume) := by
    apply ((integrable_const B : Integrable (fun _ : ℝ => B) rowMeasure).mul_prod hk).mono'
      ((((roughMollifier_smooth (δ := δ) (n := 0)).continuous.measurable.comp measurable_snd).mul hm).aestronglyMeasurable)
    filter_upwards [hmeasure] with p hp
    have h := hcap (reflectUnit (p.1-p.2),p.1) ⟨reflectUnit_mem _,hp⟩
    change ‖k p.2 * d p‖ ≤ B * k p.2
    rw [Real.norm_of_nonneg (mul_nonneg (roughMollifier_nonneg hδ _) h.1), mul_comm B]
    exact mul_le_mul_of_nonneg_left h.2 (roughMollifier_nonneg hδ _)
  refine ⟨hint.integral_prod_left, ?_⟩
  have hrow : Integrable (fun z => k z * ∫ x, d (x,z) ∂rowMeasure) := by
    simpa only [integral_const_mul] using hint.integral_prod_right
  change (∫ x, (∫ z, k z * d (x,z)) ∂rowMeasure) ≤ _
  rw [integral_integral_swap hint]
  simp_rw [integral_const_mul]
  calc
    _ ≤ ∫ z, k z * ((A+B) * δ ^ γ) := by
      apply integral_mono hrow (hk.mul_const _)
      intro z
      by_cases hz : |z| < δ
      · apply mul_le_mul_of_nonneg_left _ (roughMollifier_nonneg hδ _)
        exact (reflected_shift_integral hD hB hA hγ₁ hcap hdiag hsym hshift
          (hz.trans_le hδ₁)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg z) hz.le hγ₀)
            (add_nonneg hA hB))
      · simp only [k, roughMollifier_zero hδ (le_of_not_gt hz), zero_mul, le_refl]
    _ = _ := by rw [integral_mul_const, roughMollifier_integral hδ, one_mul]

theorem reflectedSmooth_abs_difference_le {b : ℝ → ℝ} (hb : Measurable b) {δ B x : ℝ}
    (hδ : 0 < δ) (hB : ∀ x ∈ I, |b x| ≤ B) :
    |reflectedSmooth δ b x - b x| ≤
      reflectedDisplacement δ (fun p => |b p.1 - b p.2|) x := by
  have h₁ := reflectedSmooth_integrable hδ hb hB x
  have hk : Integrable (roughMollifier δ) volume :=
    (roughMollifier_smooth (δ := δ) (n := 0)).continuous.integrable_of_hasCompactSupport
      (roughMollifier_compact hδ)
  have h₂ : Integrable (fun z => roughMollifier δ z * b x) volume := hk.mul_const _
  rw [← reflectedSmooth_const hδ (b x) x]
  rw [reflectedSmooth, reflectedSmooth, ← integral_sub h₁ h₂]
  refine abs_integral_le_integral_abs.trans_eq ?_
  unfold reflectedDisplacement
  congr 1
  funext z
  rw [← mul_sub, abs_mul, abs_of_nonneg (roughMollifier_nonneg hδ _)]

theorem reflectedSmooth_l1_shift {b : ℝ → ℝ} (hb : Measurable b) {δ A B γ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hcap : ∀ x ∈ I, b x ∈ Icc 0 B)
    (hshift : ∀ t : ℝ, 0 < t → t < 1 → (∫ x in Icc 0 (1-t), |b (x+t)-b x|) ≤ A * t ^ γ) :
    (∫ x, |reflectedSmooth δ b x - b x| ∂rowMeasure) ≤ (A+B) * δ ^ γ := by
  let D (p : ℝ × ℝ) := |b p.1 - b p.2|
  have hD : Measurable D := ((hb.comp measurable_fst).sub (hb.comp measurable_snd)).abs
  have hDb (p : ℝ × ℝ) (hp : p ∈ I ×ˢ I) : D p ∈ Icc 0 B := by
    obtain ⟨h₁,h₂⟩ := hcap p.1 hp.1
    obtain ⟨h₃,h₄⟩ := hcap p.2 hp.2
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hdiag (x : ℝ) (_ : x ∈ I) : D (x,x) = 0 := by simp [D]
  have hsym (x : ℝ) (_ : x ∈ I) (y : ℝ) (_ : y ∈ I) : D (x,y) = D (y,x) :=
    abs_sub_comm _ _
  obtain ⟨hi,hbound⟩ := reflectedDisplacement_bound hD hδ hδ₁ hA hB hγ₀ hγ₁
    hDb hdiag hsym hshift
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hi ?_).trans hbound
  exact ae_of_all _ fun x => reflectedSmooth_abs_difference_le hb hδ
    (fun y hy => by rw [abs_of_nonneg (hcap y hy).1]; exact (hcap y hy).2)

#print axioms reflectedDisplacement_bound
#print axioms reflectedSmooth_abs_difference_le
#print axioms reflectedSmooth_l1_shift

end GW.LEANFULLC
