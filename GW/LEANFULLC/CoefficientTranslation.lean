import GW.LEANFULLC.TrimmedResidual
import GW.LEANFULLC.ReflectedAverage

/-! The multiplier, row cutoff and trimmed density inherit the integrated
translation bound (R1). The diagonal cut contributes only its displacement. -/

open Set MeasureTheory
open scoped NNReal

namespace GW.LEANFULLC

open LEANANC (rowMeasure ae_mem_interval anchorBeta upperMass lowerMass)
open private rough_density_row_integrable from GW.LEANFULLC.RoughCoefficients
private abbrev I := LEANANC.unitInterval

private theorem rowIntegral_const (c : ℝ) : (∫ _ : ℝ, c ∂rowMeasure) = c := by
  simp [rowMeasure, LEANANC.unitInterval, Real.volume_Icc]

private theorem bounded_row_integrable {b : ℝ → ℝ} (hb : Measurable b) {B : ℝ}
    (hB : ∀ x ∈ I, |b x| ≤ B) : Integrable b rowMeasure :=
  (integrable_const B).mono' hb.aestronglyMeasurable
    (ae_mem_interval.mono fun x hx => by simpa only [Real.norm_eq_abs] using hB x hx)

/-- Integrated absolute increment of two bounded rows. -/
noncomputable def visitRowIncrement (J : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ v, |J (p.1,v)-J (p.2,v)| ∂rowMeasure

theorem visitRowIncrement_measurable {J : ℝ × ℝ → ℝ} (hJ : Measurable J) :
    Measurable (visitRowIncrement J) := by
  have h (pr : ℝ × ℝ → ℝ) (hp : Measurable pr) :
      Measurable (fun p : (ℝ × ℝ) × ℝ => J (pr p.1,p.2)) :=
    hJ.comp ((hp.comp measurable_fst).prodMk measurable_snd)
  have hm := ((h Prod.fst measurable_fst).sub (h Prod.snd measurable_snd)).abs
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := rowMeasure)).measurable

private theorem abs_sub_le_cap {a b M : ℝ} (ha : a ∈ Icc 0 M) (hb : b ∈ Icc 0 M) :
    |a-b| ≤ M :=
  abs_le.mpr ⟨by linarith [ha.1,hb.2], by linarith [ha.2,hb.1]⟩

theorem visitRowIncrement_bounds {J : ℝ × ℝ → ℝ} (hJ : Measurable J) {M : ℝ}
    (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) {p : ℝ × ℝ} (hp : p ∈ I ×ˢ I) :
    visitRowIncrement J p ∈ Icc 0 M := by
  have h₁ := rough_density_row_integrable hJ hp.1 hM
  have h₂ := rough_density_row_integrable hJ hp.2 hM
  refine ⟨integral_nonneg fun _ => abs_nonneg _, ?_⟩
  rw [visitRowIncrement, ← rowIntegral_const M]
  exact integral_mono_ae (h₁.sub h₂).abs (integrable_const M)
    (ae_mem_interval.mono fun v hv => abs_sub_le_cap (hM _ ⟨hp.1,hv⟩) (hM _ ⟨hp.2,hv⟩))

theorem pooledRowMass_abs_shift {J : ℝ × ℝ → ℝ} (hJ : Measurable J) {M : ℝ}
    (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hsym : ∀ x v, J (x,v) = J (v,x)) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |pooledRowMass J y - pooledRowMass J x| ≤ 2 * visitRowIncrement J (y,x) := by
  unfold pooledRowMass visitRowIncrement
  simp_rw [hsym _ y, hsym _ x]
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    ← integral_sub (rough_density_row_integrable hJ hy hM) (rough_density_row_integrable hJ hx hM)]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)

private noncomputable def betaWeight (x v : ℝ) : ℝ := if x ≤ v then v else 1-v

private theorem betaWeight_measurable (x : ℝ) : Measurable (betaWeight x) :=
  measurable_id.ite measurableSet_Ici (measurable_const.sub measurable_id)

private theorem betaWeight_bounds (x : ℝ) {v : ℝ} (hv : v ∈ I) : betaWeight x v ∈ I := by
  have hv' : 1-v ∈ I := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  unfold betaWeight
  split <;> assumption

private theorem roughBeta_eq_weight_integral {J : ℝ × ℝ → ℝ} (hJ : Measurable J) {M x : ℝ}
    (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) (hx : x ∈ I) :
    roughBeta J x = ∫ v, betaWeight x v * J (x,v) ∂rowMeasure := by
  have hrow := rough_density_row_integrable hJ hx hM
  have hu := (hrow.indicator (measurableSet_Ioi (a := x))).const_mul x
  have hl := (hrow.indicator (measurableSet_Iio (a := x))).const_mul (1-x)
  have hd : Integrable (fun v => J (x,v) * |x-v|) rowMeasure := by
    apply bounded_row_integrable
      ((hJ.comp (measurable_const.prodMk measurable_id)).mul (measurable_const.sub measurable_id).abs)
    intro v hv
    have hdist : |x-v| ≤ 1 := abs_sub_le_cap hx hv
    have hb := hM (x,v) ⟨hx,hv⟩
    change |J (x,v) * (|x-v|)| ≤ M
    rw [abs_mul, abs_abs, abs_of_nonneg hb.1]
    exact (mul_le_of_le_one_right hb.1 hdist).trans hb.2
  unfold roughBeta anchorBeta upperMass lowerMass
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hu hl]
  change (∫ v, x*(Ioi x).indicator (fun v => J (x,v)) v +
    (1-x)*(Iio x).indicator (fun v => J (x,v)) v ∂rowMeasure) +
    (∫ v, J (x,v) * |x-v| ∂rowMeasure) = _
  have hadd : Integrable (fun v => x*(Ioi x).indicator (fun v => J (x,v)) v +
    (1-x)*(Iio x).indicator (fun v => J (x,v)) v) rowMeasure := hu.add hl
  rw [← integral_add hadd hd]
  have hne := LEANANC.ae_off_diagonal x
  apply integral_congr_ae
  filter_upwards [hne] with v hv
  rcases lt_or_gt_of_ne hv with ht | ht
  · simp only [betaWeight, if_neg (not_le.mpr ht), indicator_of_not_mem (show v ∉ Ioi x from
      not_lt.mpr ht.le), indicator_of_mem (show v ∈ Iio x from ht), abs_of_pos (sub_pos.mpr ht)]
    ring
  · simp only [betaWeight, if_pos ht.le, indicator_of_mem (show v ∈ Ioi x from ht),
      indicator_of_not_mem (show v ∉ Iio x from not_lt.mpr ht.le), abs_of_neg (sub_neg.mpr ht)]
    ring

/-- The change in the weights lies between the two row coordinates. -/
theorem roughBeta_abs_shift {J : ℝ × ℝ → ℝ} (hJ : Measurable J) {M x y : ℝ}
    (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≤ y) :
    |roughBeta J y - roughBeta J x| ≤ visitRowIncrement J (y,x) + M*(y-x) := by
  let w (t v : ℝ) := betaWeight t v
  have hrow (t : ℝ) (ht : t ∈ I) : Integrable (fun v => w t v * J (t,v)) rowMeasure := by
    apply bounded_row_integrable ((betaWeight_measurable t).mul
      (hJ.comp (measurable_const.prodMk measurable_id)))
    intro v hv
    have hw := betaWeight_bounds t hv
    have h := hM (t,v) ⟨ht,hv⟩
    change |betaWeight t v * J (t,v)| ≤ M
    rw [abs_of_nonneg (mul_nonneg hw.1 h.1)]
    exact (mul_le_of_le_one_left h.1 hw.2).trans h.2
  let excess := (Ico x y).indicator (fun _ => M)
  have hEx : Integrable excess rowMeasure := (integrable_const M).indicator measurableSet_Ico
  have hD : Integrable (fun v => |J (y,v)-J (x,v)|) rowMeasure :=
    ((rough_density_row_integrable hJ hy hM).sub
    (rough_density_row_integrable hJ hx hM)).abs
  have hineq (v : ℝ) (hv : v ∈ I) :
      |w y v * J (y,v) - w x v * J (x,v)| ≤ |J (y,v)-J (x,v)| + excess v := by
    rw [show w y v * J (y,v) - w x v * J (x,v) =
      w y v * (J (y,v)-J (x,v)) + (w y v-w x v)*J (x,v) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (betaWeight_bounds _ hv).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (betaWeight_bounds _ hv).2
    · by_cases hb : v ∈ Ico x y
      · rw [abs_mul, abs_of_nonneg (hM _ ⟨hx,hv⟩).1, show excess v = M from indicator_of_mem hb _]
        exact (mul_le_of_le_one_left (hM _ ⟨hx,hv⟩).1
          (abs_sub_le_cap (betaWeight_bounds y hv) (betaWeight_bounds x hv))).trans
          (hM _ ⟨hx,hv⟩).2
      · have hw : w y v = w x v := by
          by_cases h : y ≤ v
          · simp [w,betaWeight,h,hxy.trans h]
          · have h' : ¬ x ≤ v := fun hv' => hb ⟨hv',lt_of_not_ge h⟩
            simp [w,betaWeight,h,h']
        simp [hw, excess, hb]
  have hmass : (∫ v, excess v ∂rowMeasure) = M*(y-x) := by
    have hincl : Ico x y ⊆ I := fun _ hv => ⟨hx.1.trans hv.1, hv.2.le.trans hy.2⟩
    rw [integral_indicator measurableSet_Ico, rowMeasure,
      Measure.restrict_restrict measurableSet_Ico, inter_eq_left.mpr hincl,
      setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hxy, mul_comm]
  rw [roughBeta_eq_weight_integral hJ hM hy, roughBeta_eq_weight_integral hJ hM hx,
    ← integral_sub (hrow y hy) (hrow x hx)]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ v, |J (y,v)-J (x,v)| + excess v ∂rowMeasure :=
      integral_mono_ae ((hrow y hy).sub (hrow x hx)).abs (hD.add hEx)
        (ae_mem_interval.mono hineq)
    _ = _ := by rw [integral_add hD hEx, hmass, visitRowIncrement]

private theorem overlap_points {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ Icc 0 (1-t)) :
    x ∈ I ∧ x+t ∈ I := by
  exact ⟨⟨hx.1, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

theorem roughBeta_reflected_l1 {J : ℝ × ℝ → ℝ} (hJ : Measurable J) {M A γ δ : ℝ}
    (hM₀ : 0 ≤ M) (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) (hA : 0 ≤ A)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hshift : ∀ t : ℝ, 0 < t → t < 1 →
      (∫ x in Icc 0 (1-t), visitRowIncrement J (x+t,x)) ≤ A*t^γ) :
    (∫ x, |reflectedSmooth δ (roughBeta J) x - roughBeta J x| ∂rowMeasure) ≤
      (A+2*M)*δ^γ := by
  have hb := roughBeta_measurable hJ
  have hDb := visitRowIncrement_measurable hJ
  have hshiftβ (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
      (∫ x in Icc 0 (1-t), |roughBeta J (x+t)-roughBeta J x|) ≤ (A+M)*t^γ := by
    let L := Icc (0 : ℝ) (1-t)
    have hint {b : ℝ → ℝ} (hm : Measurable b) (hcap : ∀ x ∈ L, |b x| ≤ M) :
        IntegrableOn b L := by
      apply (integrableOn_const (C := M) |>.mpr (Or.inr measure_Icc_lt_top)).mono'
        hm.aestronglyMeasurable
      exact (ae_restrict_mem measurableSet_Icc).mono fun x hx => by
        simpa only [Real.norm_eq_abs] using hcap x hx
    have hβ := hint ((hb.comp (measurable_id.add_const t)).sub hb).abs fun x hx => by
      obtain ⟨h₁,h₂⟩ := overlap_points ht.le hx
      rw [abs_abs]
      exact abs_sub_le_cap (roughBeta_bounds hJ hM h₂) (roughBeta_bounds hJ hM h₁)
    have hD : IntegrableOn (fun x => visitRowIncrement J (x+t,x)) L :=
      hint (hDb.comp ((measurable_id.add_const t).prodMk measurable_id)) fun x hx => by
        obtain ⟨h₁,h₂⟩ := overlap_points ht.le hx
        obtain ⟨hl,hu⟩ := visitRowIncrement_bounds hJ hM (show (x+t,x) ∈ I ×ˢ I from ⟨h₂,h₁⟩)
        exact (abs_of_nonneg hl).trans_le hu
    have hc : IntegrableOn (fun _ : ℝ => M*t) L :=
      integrableOn_const.mpr (Or.inr measure_Icc_lt_top)
    have hpoint (x : ℝ) (hx : x ∈ L) :
        |roughBeta J (x+t)-roughBeta J x| ≤ visitRowIncrement J (x+t,x) + M*t := by
      obtain ⟨h₁,h₂⟩ := overlap_points ht.le hx
      simpa only [add_sub_cancel_left] using
        roughBeta_abs_shift hJ hM h₁ h₂ (le_add_of_nonneg_right ht.le)
    have hc' : (∫ _ in L, M*t) ≤ M*t := by
      change (∫ _ in Icc (0 : ℝ) (1-t), M*t) ≤ M*t
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (sub_nonneg.mpr ht'.le)]
      exact mul_le_of_le_one_left (mul_nonneg hM₀ ht.le) (by linarith)
    have htγ : t ≤ t^γ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' ht.le ht'.le hγ₀ hγ₁
    calc
      _ ≤ ∫ x in L, visitRowIncrement J (x+t,x) + M*t :=
        setIntegral_mono_on hβ (hD.add hc) measurableSet_Icc hpoint
      _ ≤ A*t^γ + M*t := by
        rw [integral_add hD hc]
        exact add_le_add (hshift t ht ht') hc'
      _ ≤ (A+M)*t^γ := by
        rw [add_mul]
        exact add_le_add_left (mul_le_mul_of_nonneg_left htγ hM₀) _
  have h := reflectedSmooth_l1_shift hb hδ hδ₁ (add_nonneg hA hM₀) hM₀ hγ₀ hγ₁
    (fun _ => roughBeta_bounds hJ hM) hshiftβ
  simpa only [show A+M+M = A+2*M by ring] using h

theorem roughBeta_reflected_integral_sq {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {M A γ δ : ℝ}
    (hM₀ : 0 ≤ M) (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) (hA : 0 ≤ A)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hshift : ∀ t : ℝ, 0 < t → t < 1 →
      (∫ x in Icc 0 (1-t), visitRowIncrement J (x+t,x)) ≤ A*t^γ) :
    (∫ x, (reflectedSmooth δ (roughBeta J) x - roughBeta J x)^2 ∂rowMeasure) ≤
      M*((A+2*M)*δ^γ) := by
  let b := roughBeta J
  let d (x : ℝ) := reflectedSmooth δ b x - b x
  have hm := roughBeta_measurable hJ
  have hb (x) (hx : x ∈ I) := roughBeta_bounds hJ hM hx
  have hab (x) (hx : x ∈ I) : |b x| ≤ M := (abs_of_nonneg (hb x hx).1).trans_le (hb x hx).2
  have hcap (x : ℝ) : reflectedSmooth δ b x ∈ Icc 0 M := by
    have hlo := reflectedSmooth_mono hδ (x := x) (b := fun _ => 0) (c := b)
      measurable_const hm (B := 0) (fun _ _ => abs_zero.le) hab
      (fun _ _ => (hb _ (reflectUnit_mem _)).1)
    have hhi := reflectedSmooth_mono hδ (x := x) (b := b) (c := fun _ => M)
      hm measurable_const hab (C := |M|) (fun _ _ => le_rfl)
      (fun _ _ => (hb _ (reflectUnit_mem _)).2)
    simpa only [reflectedSmooth_const hδ] using And.intro hlo hhi
  have hd (x) (hx : x ∈ I) : |d x| ≤ M := abs_sub_le_cap (hcap x) (hb x hx)
  have hdm : Measurable d :=
    (reflectedSmooth_contDiff (n := 0) hδ hm hab).continuous.measurable.sub hm
  have hi := bounded_row_integrable hdm hd
  calc
    _ ≤ ∫ x, M*|d x| ∂rowMeasure :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hi.abs.const_mul M)
        (ae_mem_interval.mono fun x hx => by
          change d x ^ 2 ≤ M * |d x|
          rw [← sq_abs, pow_two]
          exact mul_le_mul_of_nonneg_right (hd x hx) (abs_nonneg _))
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (roughBeta_reflected_l1 hJ hM₀ hM hA hγ₀ hγ₁ hδ hδ₁ hshift) hM₀

#print axioms visitRowIncrement_measurable
#print axioms visitRowIncrement_bounds
#print axioms pooledRowMass_abs_shift
#print axioms roughBeta_abs_shift
#print axioms roughBeta_reflected_l1
#print axioms roughBeta_reflected_integral_sq

end GW.LEANFULLC
