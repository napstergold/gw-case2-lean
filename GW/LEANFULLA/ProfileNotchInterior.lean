import GW.LEANFULLA.ProfileNotch
import GW.LEANC3.Smoothing

/-! Bounds for the part removed from the inverse test, in the neighborhood
where the design weight is bounded below. -/

open Filter MeasureTheory Set
open scoped Interval NNReal

namespace GW.LEANFULLA

open LEANANC (ae_mem_interval infoOnProduct regularized_jump_error_le rowMeasure)
open private regularized_jump_le from GW.LEANC3.Smoothing

private abbrev I := Icc (0 : ℝ) 1

set_option maxHeartbeats 1000000 in
/-- First bound the jump uniformly. Regularizing at `s^200` costs at
most `s^7` times the logarithmic factor, even with the worst allowed
Lipschitz constant of the notch. -/
theorem pinned_notch_local_row {J : ℝ → ℝ → ℝ} {s₀ s₁ u : ℝ → ℝ}
    {s x C H T L : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hx : x ∈ I)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hJc : ContinuousOn (J x) I) (hJ : ∀ v ∈ I, |J x v| ≤ H)
    (hTails : |(1-x)*s₀ x + x*s₁ x| ≤ T)
    (hu : |u x| ≤ C/s) (hg : ∀ v ∈ I, |q v*u v| ≤ C/s)
    (hLip : LipschitzOnWith ⟨L/s^193, div_nonneg hL (pow_nonneg hs.le _)⟩
      (fun v => q v*u v) I) :
    |infoOnProduct J s₀ s₁ u x| ≤
      (T*C + 4*H*C + 2*H*L) * (1 + Real.log (2/s^200)) / s := by
  let g (v : ℝ) := q v*u v
  let ε := s^200
  let j (d : ℝ) := ∫ v in I, J x v * ((g x-g v)/(|x-v|+d))
  have hε : 0 < ε := pow_pos hs _
  have hε₁ : ε ≤ 1 := pow_le_one₀ hs.le hs₁
  have hlog : 0 ≤ Real.log (2/ε) :=
    Real.log_nonneg ((le_div_iff₀ hε).2 (by linarith))
  have hi (d : ℝ) (hd : 0 ≤ d) :
      Integrable (fun v => J x v * ((g x-g v)/(|x-v|+d))) rowMeasure := by
    have restricted {f : ℝ → ℝ} (hf : ContinuousOn f I) :
        AEStronglyMeasurable f rowMeasure := by
      have hm := hf.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) measurableSet_Icc
      exact hm.aestronglyMeasurable.congr
        (ae_mem_interval.mono fun _ hv => piecewise_eq_of_mem I f _ hv)
    have hden : Continuous (fun v : ℝ => |x-v|+d) :=
      (continuous_const.sub continuous_id).abs.add continuous_const
    have hm : AEStronglyMeasurable g rowMeasure := restricted hLip.continuousOn
    have hnum : AEStronglyMeasurable (fun v => g x-g v) rowMeasure :=
      aestronglyMeasurable_const.sub hm
    have hdm : AEStronglyMeasurable (fun v : ℝ => |x-v|+d) rowMeasure :=
      hden.aestronglyMeasurable
    have hquo : AEMeasurable (fun v => (g x-g v)/(|x-v|+d)) rowMeasure :=
      hnum.aemeasurable.div hdm.aemeasurable
    have hrow := restricted hJc
    refine (integrable_const (H*(L/s^193))).mono' (hrow.mul hquo.aestronglyMeasurable) ?_
    filter_upwards [ae_mem_interval] with v hv
    have hdiff : |g x-g v| ≤ (L/s^193)*|x-v| := by
      simpa only [Real.dist_eq, NNReal.coe_mk] using hLip.dist_le_mul x hx v hv
    rw [Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_nonneg (add_nonneg (abs_nonneg _) hd)]
    apply mul_le_mul (hJ v hv) _ (by positivity) hH
    rcases eq_or_lt_of_le (add_nonneg (abs_nonneg (x-v)) hd) with hzero | hpos
    · rw [← hzero, div_zero]
      positivity
    · exact (div_le_iff₀ hpos).2 (hdiff.trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd) (by positivity)))
  have hreg : |j 0-j ε| ≤ 2*H*(L/s^193)*ε*Real.log (2/ε) := by
    simpa only [j, add_zero, NNReal.coe_mk] using
      regularized_jump_error_le hx hε hε₁ hH hJ hLip
        (by simpa only [add_zero] using hi 0 le_rfl) (hi ε hε.le)
  have hshort : 2*H*(L/s^193)*ε*Real.log (2/ε) ≤
      (2*H*L)*Real.log (2/ε)/s := by
    rw [show 2*H*(L/s^193)*ε*Real.log (2/ε) =
      ((2*H*L)*Real.log (2/ε)/s)*s^8 by dsimp [ε]; field_simp [hs.ne']; ring]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs.le hs₁)
  have hj := regularized_jump_le hx hε hε₁ hH (div_nonneg hC hs.le) hJ hg
  have htail : |((1-x)*s₀ x+x*s₁ x)*u x| ≤ T*(C/s) := by
    rw [abs_mul]
    exact mul_le_mul hTails hu (abs_nonneg _) hT
  have hinfo : infoOnProduct J s₀ s₁ u x =
      ((1-x)*s₀ x+x*s₁ x)*u x + (j 0-j ε) + j ε := by
    have hj₀ : j 0 = ∫ v in I, J x v * ((g x-g v)/|x-v|) := by simp [j]
    rw [infoOnProduct, hj₀]
    change _ + (∫ v in I, J x v * ((g x-g v)/|x-v|)) = _
    ring
  rw [hinfo]
  calc
    _ ≤ (|((1-x)*s₀ x+x*s₁ x)*u x| + |j 0-j ε|) + |j ε| :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ (T*(C/s) + (2*H*L)*Real.log (2/ε)/s) + 4*H*(C/s)*Real.log (2/ε) :=
      add_le_add (add_le_add htail (hreg.trans hshort)) hj
    _ ≤ _ := by
      change _ ≤ (T*C+4*H*C+2*H*L)*(1+Real.log (2/ε))/s
      apply (le_div_iff₀ hs).2
      rw [show ((T*(C/s)+(2*H*L)*Real.log (2/ε)/s)+4*H*(C/s)*Real.log (2/ε))*s =
        T*C+(2*H*L+4*H*C)*Real.log (2/ε) by field_simp [hs.ne']; ring]
      nlinarith only [mul_nonneg hT hC, mul_nonneg (mul_nonneg hT hC) hlog, hH, hL, hC,
        mul_nonneg hH hL, mul_nonneg hH hC]

private theorem squared_distance_kernel {w y : ℝ} (hw : 0 < w) (hy : y ∈ I) :
    (∫ x, ((|y-x|+w)⁻¹)^2 ∂rowMeasure) ≤ 2/w := by
  let K (x : ℝ) := ((|y-x|+w)⁻¹)^2
  have hK : Continuous K :=
    ((((continuous_const.sub continuous_id).abs).add continuous_const).inv₀
      (fun x => (add_pos_of_nonneg_of_pos (abs_nonneg (y-x)) hw).ne')).pow 2
  have hleft : (∫ x in (0 : ℝ)..y, K x) = w⁻¹-(y+w)⁻¹ := by
    have hd (x : ℝ) (hx : x ∈ Icc 0 y) :
        HasDerivAt (fun z : ℝ => (y-z+w)⁻¹) (K x) x := by
      have hp := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hx.2) hw
      convert (((hasDerivAt_const x y).sub (hasDerivAt_id x)).add_const w).inv hp.ne' using 1
      simp [K, abs_of_nonneg (sub_nonneg.mpr hx.2), inv_pow, div_eq_mul_inv]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hd x (by rwa [uIcc_of_le hy.1] at hx)) (hK.intervalIntegrable 0 y)
    simpa using hFTC
  have hright : (∫ x in y..(1 : ℝ), K x) = w⁻¹-(1-y+w)⁻¹ := by
    have hd (x : ℝ) (hx : x ∈ Icc y 1) :
        HasDerivAt (fun z : ℝ => -(z-y+w)⁻¹) (K x) x := by
      have hp := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hx.1) hw
      convert ((((hasDerivAt_id x).sub_const y).add_const w).inv hp.ne').neg using 1
      simp [K, abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hx.1), inv_pow, div_eq_mul_inv]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hd x (by rwa [uIcc_of_le hy.2] at hx)) (hK.intervalIntegrable y 1)
    refine hFTC.trans ?_
    rw [sub_self, zero_add, sub_neg_eq_add]
    ring
  change (∫ x in I, K x) ≤ _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hK.intervalIntegrable 0 y)
      (hK.intervalIntegrable y 1), hleft, hright]
  have h₁ : 0 ≤ (y+w)⁻¹ := by have := hy.1; positivity
  have h₂ : 0 ≤ (1-y+w)⁻¹ := inv_nonneg.mpr (by linarith [hy.2])
  rw [div_eq_mul_inv]
  linarith

/-- The notch has a bounded core and an inverse-distance tail. The
regularized inverse-distance envelope controls the weighted pairing on
the whole interval, with the fixed-neighborhood estimate supplying the
weight where the notch can be nonzero. -/
theorem pinned_notch_interior_pairing
    {J : ℝ → ℝ → ℝ} {s₀ s₁ u m e : ℝ → ℝ} {s y D C H G T L k E : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hD : 0 < D) (hsD : 2*s^4 ≤ D)
    (hl : 0 ≤ y-s^4) (hr : y+s^4 ≤ 1)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hG : 0 ≤ G) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hk : 0 < k) (hE : 0 ≤ E)
    (hweight : ∀ x ∈ I, |x-y| ≤ D → k ≤ Real.sqrt (m x))
    (hJc : ∀ x ∈ I, ContinuousOn (J x) I)
    (hJ : ∀ x ∈ I, ∀ v ∈ I, |J x v| ≤ H)
    (hJfar : ∀ x ∈ I, D ≤ |x-y| → ∀ v ∈ Icc (y-s^4) (y+s^4),
      |J x v| ≤ G*Real.sqrt (m x))
    (hTails : ∀ x ∈ I, |(1-x)*s₀ x+x*s₁ x| ≤ T)
    (hzero : ∀ v ∉ Icc (y-s^4) (y+s^4), u v = 0)
    (hu : ∀ x ∈ I, |u x| ≤ C/s) (hg : ∀ x ∈ I, |q x*u x| ≤ C/s)
    (hLip : LipschitzOnWith ⟨L/s^193, div_nonneg hL (pow_nonneg hs.le _)⟩
      (fun v => q v*u v) I)
    (hMeas : AEStronglyMeasurable (fun x => e x * infoOnProduct J s₀ s₁ u x) rowMeasure)
    (hW : MemLp (fun x => e x * Real.sqrt (m x)) 2 rowMeasure)
    (hEn : Real.sqrt (∫ x, (e x * Real.sqrt (m x))^2 ∂rowMeasure) ≤ E) :
    let A := (3*(T*C+4*H*C+2*H*L)+6*H*C)/k + 8*G*C/D
    Integrable (fun x => e x * infoOnProduct J s₀ s₁ u x) rowMeasure ∧
      |∫ x, e x * infoOnProduct J s₀ s₁ u x ∂rowMeasure| ≤
        A * Real.sqrt 2 * E * s * (1+Real.log (2/s^200)) := by
  let w := s^4
  let B := 1+Real.log (2/s^200)
  let A₀ := T*C+4*H*C+2*H*L
  let A := (3*A₀+6*H*C)/k+8*G*C/D
  have hw : 0 < w := pow_pos hs _
  have hw₁ : w ≤ 1 := pow_le_one₀ hs.le hs₁
  have hw₀ : 0 ≤ s^4 := hw.le
  have hY : y ∈ I := ⟨by linarith, by linarith⟩
  have hB : 1 ≤ B := le_add_of_nonneg_right
    (Real.log_nonneg ((le_div_iff₀ (pow_pos hs 200)).2 (by linarith [pow_le_one₀ hs.le hs₁ (n := 200)])))
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hNear : 3*A₀ ≤ A*k := by
    dsimp only [A]
    rw [add_mul, div_mul_cancel₀ _ hk.ne']
    nlinarith only [mul_nonneg hH hC, mul_nonneg (show 0 ≤ 8*G*C/D by positivity) hk.le]
  have hMid : 6*H*C ≤ A*k := by
    dsimp only [A]
    rw [add_mul, div_mul_cancel₀ _ hk.ne']
    exact (le_add_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hA₀)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) hk.le))
  have hFar : 8*G*C/D ≤ A := le_add_of_nonneg_left (by positivity)
  have hA : 0 ≤ A := (by positivity : 0 ≤ 8*G*C/D).trans hFar
  let K (x : ℝ) := (|y-x|+w)⁻¹
  have hK : Continuous K :=
    ((continuous_const.sub continuous_id).abs.add continuous_const).inv₀
      (fun x => (add_pos_of_nonneg_of_pos (abs_nonneg _) hw).ne')
  have hpoint (x : ℝ) (hx : x ∈ I) :
      |infoOnProduct J s₀ s₁ u x| ≤ Real.sqrt (m x) * (A*s^3*B) * K x := by
    let d := |x-y|
    have hd : 0 ≤ d := abs_nonneg _
    have hden : 0 < d+w := add_pos_of_nonneg_of_pos hd hw
    simp only [K, abs_sub_comm y x, ← div_eq_mul_inv]
    change _ ≤ Real.sqrt (m x)*(A*s^3*B)/(d+w)
    apply (le_div_iff₀ hden).2
    by_cases hxd : d ≤ D
    · have hweight' := hweight x hx hxd
      have hmass (c : ℝ) (hc : c ≤ A*k) : c ≤ Real.sqrt (m x)*A := by
        exact hc.trans (by simpa only [mul_comm A (Real.sqrt (m x))] using
          mul_le_mul_of_nonneg_left hweight' hA)
      by_cases hclose : d ≤ 2*w
      · have hrow : |infoOnProduct J s₀ s₁ u x| ≤ A₀*B/s :=
          pinned_notch_local_row hs hs₁ hx hC hH hT hL (hJc x hx) (hJ x hx)
            (hTails x hx) (hu x hx) hg hLip
        calc
          _ ≤ (A₀*B/s)*(3*w) :=
            mul_le_mul hrow (by linarith) (by positivity) (div_nonneg (mul_nonneg hA₀ (by linarith)) hs.le)
          _ = (3*A₀)*s^3*B := by dsimp [w]; field_simp [hs.ne']; ring
          _ ≤ _ := by
            rw [show Real.sqrt (m x)*(A*s^3*B) = (Real.sqrt (m x)*A)*s^3*B by ring]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hmass _ hNear) (by positivity)) (by linarith)
      · have hdp : 0 < d := hw.trans (by linarith [lt_of_not_ge hclose])
        have hrow : |infoOnProduct J s₀ s₁ u x| ≤ (4*H*C/d)*s^3 := by
          simpa only [Real.sqrt_one, mul_one] using
            pinned_notch_far_row (m := fun _ => 1) hs hdp (le_of_not_ge hclose) le_rfl hl hr hC hH
              hzero (fun v hv => hg v (Icc_subset_Icc hl hr hv))
              (fun v hv => by simpa using hJ x hx v (Icc_subset_Icc hl hr hv))
        calc
          _ ≤ ((4*H*C/d)*s^3)*(3*d/2) :=
            mul_le_mul hrow (by linarith [lt_of_not_ge hclose]) (by positivity) (by positivity)
          _ = (6*H*C)*s^3 := by field_simp [hdp.ne']; ring
          _ ≤ (Real.sqrt (m x)*A)*s^3 := mul_le_mul_of_nonneg_right (hmass _ hMid) (by positivity)
          _ ≤ _ := by
            rw [show Real.sqrt (m x)*(A*s^3*B) = ((Real.sqrt (m x)*A)*s^3)*B by ring]
            exact le_mul_of_one_le_right (by positivity) hB
    · have hrow := pinned_notch_far_row (s₀ := s₀) (s₁ := s₁) hs hD hsD (le_of_not_ge hxd) hl hr hC hG hzero
        (fun v hv => hg v (Icc_subset_Icc hl hr hv)) (hJfar x hx (le_of_not_ge hxd))
      have hd₁ : d ≤ 1 := abs_le.2 ⟨by linarith [hx.1, hY.2], by linarith [hx.2, hY.1]⟩
      calc
        _ ≤ ((4*G*C/D)*Real.sqrt (m x)*s^3)*2 :=
          mul_le_mul hrow (by linarith) (by positivity) (by positivity)
        _ = (8*G*C/D)*(Real.sqrt (m x)*s^3) := by ring
        _ ≤ A*(Real.sqrt (m x)*s^3) := mul_le_mul_of_nonneg_right hFar (by positivity)
        _ ≤ _ := by
          rw [show Real.sqrt (m x)*(A*s^3*B) = (A*(Real.sqrt (m x)*s^3))*B by ring]
          exact le_mul_of_one_le_right (by positivity) hB
  let W (x : ℝ) := e x * Real.sqrt (m x)
  have hKp : MemLp K 2 rowMeasure :=
    (memLp_two_iff_integrable_sq hK.aestronglyMeasurable).2 (hK.pow 2).continuousOn.integrableOn_Icc
  have hP : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hcauchy := integral_mul_norm_le_Lp_mul_Lq hP
    (show MemLp W (ENNReal.ofReal (2 : ℝ)) rowMeasure by simpa using hW)
    (show MemLp K (ENNReal.ofReal (2 : ℝ)) rowMeasure by simpa using hKp)
  have hnK (x : ℝ) : 0 ≤ K x := inv_nonneg.mpr (add_nonneg (abs_nonneg _) hw.le)
  have hcs : (∫ x, ‖W x‖*‖K x‖ ∂rowMeasure) ≤
      Real.sqrt (∫ x, W x^2 ∂rowMeasure) * Real.sqrt (∫ x, K x^2 ∂rowMeasure) := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow] using hcauchy
  have hki : Real.sqrt (∫ x, K x^2 ∂rowMeasure) ≤ Real.sqrt 2 / s^2 := by
    refine (Real.sqrt_le_sqrt (squared_distance_kernel hw hY)).trans_eq ?_
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), show w = (s^2)^2 by dsimp [w]; ring,
      Real.sqrt_sq (by positivity)]
  have hIntK : Integrable (fun x => ‖W x‖*‖K x‖) rowMeasure :=
    hW.norm.integrable_mul hKp.norm
  have hAB : 0 ≤ A*s^3*B := by positivity
  have hbound : ∀ᵐ x ∂rowMeasure,
      ‖e x * infoOnProduct J s₀ s₁ u x‖ ≤ (A*s^3*B)*(‖W x‖*‖K x‖) := by
    filter_upwards [ae_mem_interval] with x hx
    have hWabs : |W x| = |e x| * Real.sqrt (m x) := by
      rw [show W x = e x*Real.sqrt (m x) by rfl, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, hWabs, Real.norm_of_nonneg (hnK x)]
    exact (mul_le_mul_of_nonneg_left (hpoint x hx) (abs_nonneg _)).trans_eq (by ring)
  have hmajor := hIntK.const_mul (A*s^3*B)
  refine ⟨hmajor.mono' hMeas hbound, ?_⟩
  change _ ≤ A*Real.sqrt 2*E*s*B
  calc
    _ ≤ ∫ x, (A*s^3*B)*(‖W x‖*‖K x‖) ∂rowMeasure := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le hmajor hbound
    _ ≤ (A*s^3*B)*(E*(Real.sqrt 2/s^2)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (hcs.trans (mul_le_mul hEn hki (Real.sqrt_nonneg _) hE)) hAB
    _ = _ := by field_simp [hs.ne']; ring

#print axioms pinned_notch_local_row
#print axioms pinned_notch_interior_pairing

end GW.LEANFULLA
