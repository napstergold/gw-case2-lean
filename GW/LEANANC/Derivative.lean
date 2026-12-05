import GW.LEANANC.Anchor

open Set Filter MeasureTheory
open scoped Interval Topology NNReal

namespace GW.LEANANC

/-- The differentiated increment on the closed interval, including one-sided
derivatives at its two endpoints. The diagonal is excluded. -/
theorem hasDerivWithinAt_regularized_increment {ε x v : ℝ} {f b : ℝ → ℝ}
    (he : 0 < ε) (hx : x ∈ Icc 0 1) (hv : v ∈ Icc 0 1) (hxv : x ≠ v)
    (hb : ContinuousOn b (Icc 0 1))
    (hf : ∀ z ∈ Icc 0 1, HasDerivWithinAt f (b z) (Icc 0 1) z) :
    HasDerivWithinAt (fun y => (f y - f v) / (|y - v| + ε))
      (jumpSlope ε b x v) (Icc 0 1) x := by
  have hFTC {l r : ℝ} (hl : l ∈ Icc 0 1) (hr : r ∈ Icc 0 1) (hlr : l ≤ r) :
      (∫ z in l..r, b z) = f r - f l := by
    have hsub : Icc l r ⊆ Icc 0 1 := Icc_subset_Icc hl.1 hr.2
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr
      (fun z hz => (hf z (hsub hz)).continuousWithinAt.mono hsub) ?_
      ((hb.mono hsub).intervalIntegrable_of_Icc hlr)
    intro z hz
    have hz' : z ∈ Ioo (0 : ℝ) 1 := ⟨hl.1.trans_lt hz.1, hz.2.trans_le hr.2⟩
    exact (hf z (Ioo_subset_Icc_self hz')).hasDerivAt (Icc_mem_nhds hz'.1 hz'.2)
  have hfx := (hf x hx).sub_const (f v)
  have hn : |x - v| + ε ≠ 0 := (add_pos_of_nonneg_of_pos (abs_nonneg _) he).ne'
  rcases lt_or_gt_of_ne hxv with h | h
  · have hden := ((hasDerivAt_abs_neg (sub_neg.mpr h)).comp x
        ((hasDerivAt_id x).sub_const v)).add_const ε
    convert hfx.div hden.hasDerivWithinAt hn using 1
    simp [jumpSlope, min_eq_left h.le, max_eq_right h.le, hFTC hx hv h.le, Function.comp_def]
    ring
  · have hden := ((hasDerivAt_abs_pos (sub_pos.mpr h)).comp x
        ((hasDerivAt_id x).sub_const v)).add_const ε
    convert hfx.div hden.hasDerivWithinAt hn using 1
    simp [jumpSlope, min_eq_right h.le, max_eq_left h.le, hFTC hv hx h.le, Function.comp_def]
    ring

/-- The log bound for the regularized derivative of the coefficient row.
The split at x also works when either interval has length zero. -/
theorem integral_inv_distance_le {ε x : ℝ} (he : 0 < ε) (he1 : ε ≤ 1)
    (hx : x ∈ Icc 0 1) :
    (∫ v in Icc (0 : ℝ) 1, (|x - v| + ε)⁻¹) ≤ 2 * Real.log (2 / ε) := by
  have hcont : Continuous (fun v : ℝ => (|x - v| + ε)⁻¹) :=
    (((continuous_const.sub continuous_id).abs).add continuous_const).inv₀
      (fun v => (add_pos_of_nonneg_of_pos (abs_nonneg (x - v)) he).ne')
  have hleft : (∫ v in (0 : ℝ)..x, (|x - v| + ε)⁻¹) =
      Real.log (x + ε) - Real.log ε := by
    have hd (v : ℝ) (hv : v ∈ Icc 0 x) :
        HasDerivAt (fun y : ℝ => -Real.log (x - y + ε)) (|x - v| + ε)⁻¹ v := by
      have hp := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hv.2) he
      have hin := ((hasDerivAt_const v x).sub (hasDerivAt_id v)).add_const ε
      simpa [Function.comp_def, abs_of_nonneg (sub_nonneg.mpr hv.2)] using
        ((Real.hasDerivAt_log hp.ne').comp v hin).neg
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v hv => hd v (by rwa [uIcc_of_le hx.1] at hv)) (hcont.intervalIntegrable 0 x)
    simpa [sub_zero, sub_eq_add_neg, add_comm] using hFTC
  have hright : (∫ v in x..(1 : ℝ), (|x - v| + ε)⁻¹) =
      Real.log (1 - x + ε) - Real.log ε := by
    have hd (v : ℝ) (hv : v ∈ Icc x 1) :
        HasDerivAt (fun y : ℝ => Real.log (y - x + ε)) (|x - v| + ε)⁻¹ v := by
      have hp := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hv.1) he
      have hin := ((hasDerivAt_id v).sub_const x).add_const ε
      simpa [Function.comp_def, abs_sub_comm x v, abs_of_nonneg (sub_nonneg.mpr hv.1)] using
        (Real.hasDerivAt_log hp.ne').comp v hin
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v hv => hd v (by rwa [uIcc_of_le hx.2] at hv)) (hcont.intervalIntegrable x 1)
    simpa using hFTC
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 x)
      (hcont.intervalIntegrable x 1), hleft, hright,
    Real.log_div (by norm_num) he.ne']
  have h₀ : Real.log (x + ε) ≤ Real.log 2 :=
    (Real.log_le_log_iff (by linarith [hx.1]) (by norm_num)).2 (by linarith [hx.2])
  have h₁ : Real.log (1 - x + ε) ≤ Real.log 2 :=
    (Real.log_le_log_iff (by linarith [hx.2]) (by norm_num)).2 (by linarith [hx.1])
  linarith

set_option maxHeartbeats 500000 in
/-- Differentiation under the integral, including at the two endpoints. -/
theorem hasDerivWithinAt_ridge_jump
    {w dw : ℝ → ℝ → ℝ} {f b : ℝ → ℝ} {ε x : ℝ} {A L : ℝ≥0}
    (he : 0 < ε) (hx : x ∈ unitInterval)
    (hb : ContinuousOn b unitInterval)
    (hf : ∀ y ∈ unitInterval, HasDerivWithinAt f (b y) unitInterval y)
    (hwv : ∀ y ∈ unitInterval, ContinuousOn (w y) unitInterval)
    (hw : ∀ y ∈ unitInterval, ∀ v ∈ unitInterval, |w y v| ≤ (A : ℝ))
    (hl : ∀ v ∈ unitInterval, LipschitzOnWith L (fun y => w y v) unitInterval)
    (hd : ∀ v ∈ unitInterval, v ≠ x → HasDerivWithinAt (fun y => w y v)
      (dw x v) unitInterval x)
    (hi : Integrable (fun v => dw x v * ((f x - f v) / (|x - v| + ε))) rowMeasure) :
    HasDerivWithinAt
      (fun y => ∫ v in unitInterval, w y v * ((f y - f v) / (|y - v| + ε)))
      ((∫ v in unitInterval, dw x v * ((f x - f v) / (|x - v| + ε))) +
        ∫ v in unitInterval, w x v * jumpSlope ε b x v) unitInterval x := by
  have hc : ContinuousOn f unitInterval := fun y hy => (hf y hy).continuousWithinAt
  obtain ⟨p, hp, hfp⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hc.abs
  obtain ⟨r, hr, hbr⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hb.abs
  have hLipF {y z : ℝ} (hy : y ∈ unitInterval) (hz : z ∈ unitInterval) :
      |f y - f z| ≤ |b r| * |y - z| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hf
        (fun t ht => by simpa only [Real.norm_eq_abs] using hbr ht) hz hy
  have hpos y v : 0 < |y - v| + ε := add_pos_of_nonneg_of_pos (abs_nonneg _) he
  have hcont (y : ℝ) : ContinuousOn (fun v => (f y - f v) / (|y - v| + ε)) unitInterval :=
    (continuousOn_const.sub hc).div
      (((continuous_const.sub continuous_id).abs.add continuous_const).continuousOn)
      (fun v _ => (hpos y v).ne')
  have hpr : ContinuousOn (fun y => ∫ z in (0 : ℝ)..y, b z) unitInterval := by
    have hbi : IntegrableOn b (uIcc (0 : ℝ) 1) volume := by
      rw [uIcc_of_le zero_le_one]
      exact hb.integrableOn_Icc
    unfold unitInterval
    rw [← uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    exact intervalIntegral.continuousOn_primitive_interval hbi
  have hmin : MapsTo (min x) unitInterval unitInterval :=
    fun v hv => ⟨le_min hx.1 hv.1, (min_le_left x v).trans hx.2⟩
  have hmax : MapsTo (max x) unitInterval unitInterval :=
    fun v hv => ⟨hx.1.trans (le_max_left x v), max_le hx.2 hv.2⟩
  have hj : ContinuousOn (jumpSlope ε b x) unitInterval := by
    have hh := (hpr.comp ((continuous_const.max continuous_id).continuousOn) hmax).sub
      (hpr.comp ((continuous_const.min continuous_id).continuousOn) hmin)
    have hd : ContinuousOn (fun v : ℝ => |x - v| + ε) unitInterval :=
      ((continuous_const.sub continuous_id).abs.add continuous_const).continuousOn
    refine (((hd.mul (continuousOn_const (c := b x))).sub hh).div (hd.pow 2)
      (fun v _ => pow_ne_zero _ (hpos x v).ne')).congr ?_
    intro v hv
    simp only [Function.comp_apply, Pi.div_apply, id_eq, jumpSlope]
    have hbi {y : ℝ} (hy : y ∈ unitInterval) : IntervalIntegrable b volume 0 y :=
      (hb.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1
    rw [intervalIntegral.integral_interval_sub_left (hbi (hmax hv)) (hbi (hmin hv))]
  have hjint : Integrable (fun v => w x v * jumpSlope ε b x v) rowMeasure :=
    ((hwv x hx).mul hj).integrableOn_Icc
  rw [← integral_add hi hjint]
  let B := Real.nnabs ((L : ℝ) / ε + A / ε ^ 2)
  refine hasDerivWithinAt_row_integral (L := B * Real.nnabs (2 * |f p|) +
    ⟨(A : ℝ) / ε, by positivity⟩ * Real.nnabs (b r)) hx
    (fun y hy => ((hwv y hy).mul (hcont y)).integrableOn_Icc) ?_ ?_
  · filter_upwards [ae_mem_interval] with v hv
    have hk := lipschitzOnWith_ridgeKernel he (A := A) (fun y hy => hw y hy v hv) (hl v hv)
    have hbK (y : ℝ) (hy : y ∈ unitInterval) : |ridgeKernel ε w y v| ≤ (A : ℝ) / ε := by
      rw [ridgeKernel, abs_div, abs_of_pos (hpos y v)]
      exact (div_le_div_of_nonneg_right (hw y hy v hv) (hpos y v).le).trans
        (div_le_div_of_nonneg_left A.coe_nonneg he (le_add_of_nonneg_left (abs_nonneg _)))
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have hk' := hk.dist_le_mul y hy z hz
    rw [Real.dist_eq, Real.dist_eq] at hk'
    have hf' : |f y - f v| ≤ 2 * |f p| := by
      have ht := abs_sub_le (f y) 0 (f v)
      simp only [sub_zero, zero_sub, abs_neg] at ht
      have hy' : |f y| ≤ |f p| := hfp hy
      have hv' : |f v| ≤ |f p| := hfp hv
      exact ht.trans (by linarith)
    have hd' : |(f y - f v) - (f z - f v)| ≤ |b r| * |y - z| := by
      simpa only [sub_sub_sub_cancel_right] using hLipF hy hz
    have hid :
        w y v * ((f y - f v) / (|y - v| + ε)) -
          w z v * ((f z - f v) / (|z - v| + ε)) =
        (ridgeKernel ε w y v - ridgeKernel ε w z v) * (f y - f v) +
          ridgeKernel ε w z v * ((f y - f v) - (f z - f v)) := by
      simp only [ridgeKernel, div_eq_mul_inv]
      ring
    rw [Real.dist_eq, hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
      Real.coe_nnabs, Real.coe_nnabs, abs_of_nonneg (by positivity : 0 ≤ 2 * |f p|),
      Real.dist_eq]
    calc
      _ ≤ (↑B * |y - z|) * (2 * |f p|) + ((A : ℝ) / ε) * (|b r| * |y - z|) :=
        add_le_add (mul_le_mul hk' hf' (abs_nonneg _) (by positivity))
          (mul_le_mul (hbK z hz) hd' (abs_nonneg _) (by positivity))
      _ = _ := by
        change _ = ((B : ℝ) * (2 * |f p|) + ((A : ℝ) / ε) * |b r|) * |y - z|
        ring
  · filter_upwards [ae_mem_interval, ae_off_diagonal x] with v hv hn
    exact (hd v hv hn).mul (hasDerivWithinAt_regularized_increment he hx hv hn.symm hb hf)

/-- The derivative maximum principle with the explicit logarithmic row
bound. Absolute norm bounds F, P and G are for f, β' and g', respectively. -/
theorem ridge_derivative_maximum
    {w dw : ℝ → ℝ → ℝ} {f b β β' g g' : ℝ → ℝ} {ε ridge F P G B : ℝ}
    {A L : ℝ≥0} (he : 0 < ε) (he1 : ε ≤ 1) (hridge : 0 < ridge)
    (hb : ContinuousOn b unitInterval)
    (hf : ∀ x ∈ unitInterval, HasDerivWithinAt f (b x) unitInterval x)
    (hβ : ∀ x ∈ unitInterval, 0 ≤ β x)
    (hβ' : ∀ x ∈ unitInterval, HasDerivWithinAt β (β' x) unitInterval x)
    (hg' : ∀ x ∈ unitInterval, HasDerivWithinAt g (g' x) unitInterval x)
    (hwv : ∀ x ∈ unitInterval, ContinuousOn (w x) unitInterval)
    (hw : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, w x v ∈ Icc (0 : ℝ) A)
    (hl : ∀ v ∈ unitInterval, LipschitzOnWith L (fun x => w x v) unitInterval)
    (hd : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, v ≠ x →
      HasDerivWithinAt (fun y => w y v) (dw x v) unitInterval x)
    (hdm : ∀ x ∈ unitInterval, AEStronglyMeasurable (dw x) rowMeasure)
    (hdb : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, v ≠ x → |dw x v| ≤ B)
    (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hfb : ∀ x ∈ unitInterval, |f x| ≤ F)
    (hPb : ∀ x ∈ unitInterval, |β' x| ≤ P)
    (hGb : ∀ x ∈ unitInterval, |g' x| ≤ G)
    (heq : ∀ x ∈ unitInterval, g x = (β x + ridge) * f x +
      ∫ v in unitInterval, w x v * ((f x - f v) / (|x - v| + ε))) :
    (∀ x ∈ unitInterval, ridge * |b x| ≤ G + P * F + 4 * B * F * Real.log (2 / ε)) ∧
    (∀ x ∈ unitInterval, ∀ y ∈ unitInterval,
      |f y - f x| ≤ ((G + P * F + 4 * B * F * Real.log (2 / ε)) / ridge) * |y - x|) := by
  let c (x v : ℝ) := dw x v * ((f x - f v) / (|x - v| + ε))
  let C (x : ℝ) := ∫ v, c x v ∂rowMeasure
  have hc : ContinuousOn f unitInterval := fun x hx => (hf x hx).continuousWithinAt
  have hI x : Continuous (fun v : ℝ => (|x - v| + ε)⁻¹) :=
    ((continuous_const.sub continuous_id).abs.add continuous_const).inv₀
      (fun v => (add_pos_of_nonneg_of_pos (abs_nonneg _) he).ne')
  have hmajor x (hx : x ∈ unitInterval) :
      ∀ᵐ v ∂rowMeasure, ‖c x v‖ ≤ (2 * B * F) * (|x - v| + ε)⁻¹ := by
    filter_upwards [ae_mem_interval, ae_off_diagonal x] with v hv hn
    have hdiff : |f x - f v| ≤ 2 * F := by
      have ht := abs_sub_le (f x) 0 (f v)
      simp only [sub_zero, zero_sub, abs_neg] at ht
      linarith [hfb x hx, hfb v hv]
    have hp : 0 < |x - v| + ε := add_pos_of_nonneg_of_pos (abs_nonneg _) he
    dsimp only [c]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hp, div_eq_mul_inv, ← mul_assoc]
    have hp' := mul_le_mul (hdb x hx v hv hn) hdiff (abs_nonneg _) hB
    exact mul_le_mul_of_nonneg_right (hp'.trans_eq (by ring)) (inv_nonneg.mpr hp.le)
  have hi x (hx : x ∈ unitInterval) : Integrable (c x) rowMeasure := by
    have hm : ContinuousOn (fun v => (f x - f v) * (|x - v| + ε)⁻¹) unitInterval :=
      (continuousOn_const.sub hc).mul (hI x).continuousOn
    exact (((hI x).continuousOn.integrableOn_Icc.const_mul (2 * B * F)).mono'
      (by simpa only [c, div_eq_mul_inv] using
        (hdm x hx).mul hm.integrableOn_Icc.aestronglyMeasurable) (hmajor x hx))
  have hCb x (hx : x ∈ unitInterval) : |C x| ≤ 4 * B * F * Real.log (2 / ε) := by
    calc
      _ ≤ ∫ v, (2 * B * F) * (|x - v| + ε)⁻¹ ∂rowMeasure := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le
          ((hI x).continuousOn.integrableOn_Icc.const_mul _) (hmajor x hx)
      _ ≤ _ := by
        rw [integral_const_mul]
        calc
          _ ≤ (2 * B * F) * (2 * Real.log (2 / ε)) :=
            mul_le_mul_of_nonneg_left (integral_inv_distance_le he he1 hx) (by positivity)
          _ = _ := by ring
  have hrow x (hx : x ∈ unitInterval) := hasDerivWithinAt_ridge_jump he hx hb hf hwv
    (fun y hy v hv => by rw [abs_of_nonneg (hw y hy v hv).1]; exact (hw y hy v hv).2)
    hl (hd x hx) (hi x hx)
  have hR x (hx : x ∈ unitInterval) : |g' x - β' x * f x - C x| ≤
      G + P * F + 4 * B * F * Real.log (2 / ε) := by
    have hP : 0 ≤ P := (abs_nonneg _).trans (hPb x hx)
    have hp : |β' x * f x| ≤ P * F := by
      rw [abs_mul]
      exact mul_le_mul (hPb x hx) (hfb x hx) (abs_nonneg _) hP
    have ht (u v : ℝ) : |u - v| ≤ |u| + |v| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le u (-v)
    exact (ht _ _).trans (add_le_add ((ht _ _).trans (add_le_add (hGb x hx) hp)) (hCb x hx))
  have hLip := regularized_inverse_lipschitz_of_equation he hridge hb hf hβ hβ' hg'
    (fun x hx v hv => (hw x hx v hv).1) hrow heq hR
  refine ⟨?_, hLip⟩
  intro x hx
  haveI : (𝓝[unitInterval \ {x}] x).NeBot :=
    accPt_principal_iff_nhdsWithin.mp (uniqueDiffOn_Icc_zero_one x hx).accPt
  have ht := (hasDerivWithinAt_iff_tendsto_slope.mp (hf x hx)).abs
  have hle : |b x| ≤ (G + P * F + 4 * B * F * Real.log (2 / ε)) / ridge := by
    apply le_of_tendsto ht
    have hy : ∀ᶠ y in 𝓝[unitInterval \ {x}] x, y ∈ unitInterval \ {x} := self_mem_nhdsWithin
    filter_upwards [hy] with y hy
    rw [slope_def_field, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (by simpa using hy.2)))).mpr
      (hLip x hx y hy.1)
  simpa only [mul_comm ridge] using (le_div_iff₀ hridge).mp hle

/-- Removing the kernel regularization costs ε log(2/ε) times the
Lipschitz constant and the pointwise row bound. The bound remains valid
for zero rows and can be used with a row bound proportional to √m(x). -/
theorem regularized_jump_error_le
    {w f : ℝ → ℝ} {x ε W : ℝ} {L : ℝ≥0}
    (hx : x ∈ unitInterval) (he : 0 < ε) (he1 : ε ≤ 1) (hW : 0 ≤ W)
    (hw : ∀ v ∈ unitInterval, |w v| ≤ W)
    (hf : LipschitzOnWith L f unitInterval)
    (hi₀ : Integrable (fun v => w v * ((f x - f v) / |x - v|)) rowMeasure)
    (hiε : Integrable (fun v => w v * ((f x - f v) / (|x - v| + ε))) rowMeasure) :
    |(∫ v in unitInterval, w v * ((f x - f v) / |x - v|)) -
      ∫ v in unitInterval, w v * ((f x - f v) / (|x - v| + ε))| ≤
      2 * W * L * ε * Real.log (2 / ε) := by
  have hI : Continuous (fun v : ℝ => (|x - v| + ε)⁻¹) :=
    ((continuous_const.sub continuous_id).abs.add continuous_const).inv₀
      (fun v => (add_pos_of_nonneg_of_pos (abs_nonneg _) he).ne')
  rw [← integral_sub hi₀ hiε, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ v in unitInterval, (W * L * ε) * (|x - v| + ε)⁻¹ := by
      apply norm_integral_le_of_norm_le (hI.continuousOn.integrableOn_Icc.const_mul _)
      filter_upwards [ae_mem_interval, ae_off_diagonal x] with v hv hn
      let d := |x - v|
      have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hn.symm)
      have hp : 0 < d + ε := add_pos hd he
      have hLip : |f x - f v| ≤ (L : ℝ) * d := by
        simpa only [Real.dist_eq, d] using hf.dist_le_mul x hx v hv
      have heq : w v * ((f x - f v) / d) - w v * ((f x - f v) / (d + ε)) =
          w v * ((f x - f v) / d) * ε * (d + ε)⁻¹ := by
        field_simp [hd.ne', hp.ne']
        ring
      change ‖w v * ((f x - f v) / d) - w v * ((f x - f v) / (d + ε))‖ ≤
        (W * L * ε) * (d + ε)⁻¹
      rw [heq, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hd,
        abs_of_pos he, abs_of_pos (inv_pos.mpr hp)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (hw v hv) ((div_le_iff₀ hd).mpr hLip) (by positivity) hW) he.le)
        (inv_nonneg.mpr hp.le)
    _ ≤ _ := by
      rw [integral_const_mul]
      calc
        _ ≤ (W * L * ε) * (2 * Real.log (2 / ε)) :=
          mul_le_mul_of_nonneg_left (integral_inv_distance_le he he1 hx) (by positivity)
        _ = _ := by ring

#print axioms hasDerivWithinAt_regularized_increment
#print axioms integral_inv_distance_le
#print axioms hasDerivWithinAt_ridge_jump
#print axioms ridge_derivative_maximum
#print axioms regularized_jump_error_le

end GW.LEANANC
