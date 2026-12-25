import GW.LEANFULLC.RidgeSlope

/-! The logarithmic slope bound in (R6) for a measurable partner row. -/

open Set MeasureTheory Filter
open scoped NNReal Topology

namespace GW.LEANFULLC

open LEANANC
private abbrev I := LEANANC.unitInterval

open private ridge_apply_derivative from GW.LEANFULLC.RidgeSlope
open private applyKernel_one from GW.LEANANC.Anchor

set_option maxHeartbeats 700000 in
/-- The ridge slope maximum principle applies with a measurable partner.
The coefficient derivative is the only term that pays the logarithmic factor. -/
theorem measurable_ridge_lipschitz
    {w dw : ℝ → ℝ → ℝ} {β β' g g' f b : ℝ → ℝ} {ε τ F P G : ℝ} {A B L : ℝ≥0}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hτ : 0 < τ) (hF : 0 ≤ F)
    (hβ : ∀ x ∈ I, 0 ≤ β x)
    (hf : ∀ x ∈ I, HasDerivWithinAt f (b x) I x) (hbc : ContinuousOn b I)
    (hfb : ∀ x ∈ I, |f x| ≤ F)
    (hβ' : ∀ x ∈ I, HasDerivWithinAt β (β' x) I x)
    (hg' : ∀ x ∈ I, HasDerivWithinAt g (g' x) I x)
    (hP : ∀ x ∈ I, |β' x| ≤ P) (hG : ∀ x ∈ I, |g' x| ≤ G)
    (hm : ∀ x ∈ I, AEMeasurable (w x) rowMeasure)
    (hdm : ∀ x ∈ I, AEMeasurable (dw x) rowMeasure)
    (hw : ∀ x ∈ I, ∀ v ∈ I, w x v ∈ Icc (0 : ℝ) A)
    (hdb : ∀ x ∈ I, ∀ v ∈ I, |dw x v| ≤ (B : ℝ))
    (hl : ∀ v ∈ I, LipschitzOnWith L (fun x => w x v) I)
    (hd : ∀ x ∈ I, ∀ v ∈ I, HasDerivWithinAt (fun y => w y v) (dw x v) I x)
    (hdc : ∀ v ∈ I, ContinuousOn (fun x => dw x v) I)
    (heq : ∀ x ∈ I, g x = (τ + β x) * f x +
      ∫ v, w x v * ((f x-f v)/(|x-v|+ε)) ∂rowMeasure) :
    ∀ x ∈ I, ∀ y ∈ I,
      |f y-f x| ≤ ((G + P*F + 4*(B : ℝ)*F*Real.log (2/ε))/τ)*|y-x| := by
  let K := ridgeKernel ε w
  let D := ridgeKernelSlope ε w dw
  let a (x v : ℝ) := dw x v * ((f x-f v)/(|x-v|+ε))
  have hfc : ContinuousOn f I := fun x hx => (hf x hx).continuousWithinAt
  have hwb (x) (hx : x ∈ I) (v) (hv : v ∈ I) : |w x v| ≤ (A : ℝ) := by
    rw [abs_of_nonneg (hw x hx v hv).1]
    exact (hw x hx v hv).2
  obtain ⟨_,hDf,hKfi,hDfi⟩ := ridge_apply_derivative hε hfc hm hdm hwb hdb hl hd hdc
  obtain ⟨_,hD₁,hK₁i,hD₁i⟩ := ridge_apply_derivative hε
    (continuousOn_const (c := (1 : ℝ))) hm hdm hwb hdb hl hd hdc
  simp only [applyKernel_one] at hD₁
  simp only [mul_one] at hK₁i hD₁i
  have hpos (x v : ℝ) : 0 < |x-v|+ε := add_pos_of_nonneg_of_pos (abs_nonneg _) hε
  have hinv (x : ℝ) : Continuous (fun v : ℝ => (|x-v|+ε)⁻¹) :=
    ((continuous_const.sub continuous_id).abs.add continuous_const).inv₀
      (fun v => (hpos x v).ne')
  have habs_sub (p q : ℝ) : |p-q| ≤ |p|+|q| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le p 0 q
  have habsb (x v : ℝ) (hx : x ∈ I) (hv : v ∈ I) : |f x - f v| ≤ 2*F := by
    calc
      _ ≤ |f x|+|f v| := habs_sub _ _
      _ ≤ 2*F := by linarith [hfb x hx, hfb v hv]
  have hmajor (x) (hx : x ∈ I) : ∀ᵐ v ∂rowMeasure,
      ‖a x v‖ ≤ (2*(B : ℝ)*F) * (|x-v|+ε)⁻¹ := ae_mem_interval.mono fun v hv => by
    change ‖dw x v * ((f x-f v)/(|x-v|+ε))‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (hpos x v), div_eq_mul_inv, ← mul_assoc]
    have hh := mul_le_mul (hdb x hx v hv) (habsb x v hx hv) (abs_nonneg _) B.coe_nonneg
    exact mul_le_mul_of_nonneg_right (hh.trans_eq (by ring)) (inv_nonneg.mpr (hpos x v).le)
  have hai (x) (hx : x ∈ I) : Integrable (a x) rowMeasure := by
    have hh : Integrable (fun v => (2*(B : ℝ)*F) * (|x-v|+ε)⁻¹) rowMeasure :=
      (hinv x).continuousOn.integrableOn_Icc.const_mul _
    have hf' := ((continuousOn_const (c := f x)).sub hfc).mul (hinv x).continuousOn
    refine hh.mono' ?_ (hmajor x hx)
    simpa only [a, div_eq_mul_inv] using
      (hdm x hx).aestronglyMeasurable.mul hf'.integrableOn_Icc.aestronglyMeasurable
  have hlog (x) (hx : x ∈ I) :
      |∫ v, a x v ∂rowMeasure| ≤ 4*(B : ℝ)*F*Real.log (2/ε) := by
    calc
      _ ≤ ∫ v, (2*(B : ℝ)*F) * (|x-v|+ε)⁻¹ ∂rowMeasure := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le
          ((hinv x).continuousOn.integrableOn_Icc.const_mul _) (hmajor x hx)
      _ ≤ _ := by
        rw [integral_const_mul]
        calc
          _ ≤ (2*(B : ℝ)*F)*(2*Real.log (2/ε)) :=
            mul_le_mul_of_nonneg_left (integral_inv_distance_le hε hε₁ hx) (by positivity)
          _ = _ := by ring
  have hrow (x) (hx : x ∈ I) : HasDerivWithinAt
      (fun y => ∫ v in I, w y v * ((f y-f v)/(|y-v|+ε)))
      ((∫ v, a x v ∂rowMeasure) + ∫ v, w x v * GW.jumpSlope ε b x v ∂rowMeasure) I x := by
    have hraw := (((hD₁ x hx).mul (hf x hx))).sub (hDf x hx)
    have hraw' := hraw.congr_of_mem (fun y hy => show
        (∫ v in I, w y v * ((f y-f v)/(|y-v|+ε))) = mass K y * f y - applyKernel K f y from by
      change (∫ v, w y v * ((f y-f v)/(|y-v|+ε)) ∂rowMeasure) = _
      calc
        _ = ∫ v, K y v * f y - K y v * f v ∂rowMeasure := by
          apply integral_congr_ae
          exact ae_of_all _ fun v => by simp only [K, ridgeKernel, div_eq_mul_inv]; ring
        _ = _ := by rw [integral_sub ((hK₁i y hy).mul_const _) (hKfi y hy), integral_mul_const]; rfl) hx
    let k (v : ℝ) := D x v * f x + K x v * b x - D x v * f v
    have hki : Integrable k rowMeasure :=
      (((hD₁i x hx).mul_const _).add ((hK₁i x hx).mul_const _)).sub (hDfi x hx)
    have hnew : ∀ᵐ v ∂rowMeasure, k v = a x v + w x v * GW.jumpSlope ε b x v := by
      filter_upwards [ae_mem_interval, ae_off_diagonal x] with v hv hn
      have h₁ := (hd x hx v hv).mul
        (hasDerivWithinAt_regularized_increment hε hx hv hn.symm hbc hf)
      have h₂ : HasDerivWithinAt (fun y => w y v * ((f y-f v)/(|y-v|+ε)))
          (D x v * (f x-f v) + K x v * b x) I x :=
        ((hasDerivWithinAt_ridgeKernel hε hn.symm (hd x hx v hv)).mul
          ((hf x hx).sub_const (f v))).congr_of_mem (fun y _ => by
            simp only [ridgeKernel, div_eq_mul_inv]
            ring) hx
      have hu := uniqueDiffOn_Icc_zero_one x hx
      have huniq := (h₂.derivWithin hu).symm.trans (h₁.derivWithin hu)
      change k v = dw x v * ((f x-f v)/(|x-v|+ε)) + w x v * GW.jumpSlope ε b x v
      rw [← huniq]
      simp only [k, D, K]
      ring
    have hji : Integrable (fun v => w x v * GW.jumpSlope ε b x v) rowMeasure :=
      (hki.sub (hai x hx)).congr (hnew.mono fun v hv => by
        change k v - a x v = w x v * GW.jumpSlope ε b x v
        rw [hv, add_sub_cancel_left])
    have hsplit : (∫ v, k v ∂rowMeasure) =
        (∫ v, a x v ∂rowMeasure) + ∫ v, w x v * GW.jumpSlope ε b x v ∂rowMeasure := by
      rw [← integral_add (hai x hx) hji]
      exact integral_congr_ae hnew
    have hind :
        mass D x * f x + mass K x * b x - applyKernel D f x =
          ∫ v, k v ∂rowMeasure := by
      have hID : Integrable (fun v => D x v * f x) rowMeasure := (hD₁i x hx).mul_const _
      have hIK : Integrable (fun v => K x v * b x) rowMeasure := (hK₁i x hx).mul_const _
      have hIDf : Integrable (fun v => D x v * f v) rowMeasure := hDfi x hx
      change _ = ∫ v, ((D x v * f x) + (K x v * b x)) - (D x v * f v) ∂rowMeasure
      have hsub : (∫ v, (D x v * f x + K x v * b x) - D x v * f v ∂rowMeasure) =
          (∫ v, D x v * f x + K x v * b x ∂rowMeasure) -
            ∫ v, D x v * f v ∂rowMeasure := integral_sub (hID.add hIK) hIDf
      have hadd : (∫ v, D x v * f x + K x v * b x ∂rowMeasure) =
          (∫ v, D x v * f x ∂rowMeasure) + ∫ v, K x v * b x ∂rowMeasure := integral_add hID hIK
      rw [hsub, hadd, integral_mul_const, integral_mul_const]
      rfl
    rwa [← hsplit, ← hind]
  have hR (x) (hx : x ∈ I) : |g' x - β' x * f x - ∫ v, a x v ∂rowMeasure| ≤
      G + P*F + 4*(B : ℝ)*F*Real.log (2/ε) := by
    have hpf : |β' x*f x| ≤ P*F := by
      rw [abs_mul]
      exact mul_le_mul (hP x hx) (hfb x hx) (abs_nonneg _) ((abs_nonneg _).trans (hP x hx))
    exact (habs_sub _ _).trans
      (add_le_add ((habs_sub _ _).trans (add_le_add (hG x hx) hpf)) (hlog x hx))
  exact GW.regularized_inverse_lipschitz_of_equation hε hτ hbc hf hβ hβ' hg'
    (fun x hx v hv => (hw x hx v hv).1) hrow
    (fun x hx => by simpa only [add_comm (β x) τ] using heq x hx) hR

#print axioms measurable_ridge_lipschitz

end GW.LEANFULLC
