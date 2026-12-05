import GW.LEANTILT2.Anchor
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Set MeasureTheory Metric ContinuousLinearMap
open scoped NNReal Convolution ContDiff

namespace GW.LEANC3

open LEANANC LEANTILT2

private theorem finite_lt_smooth (j : ℕ) : (j : WithTop ℕ∞) < ∞ :=
  WithTop.coe_lt_coe.mpr (ENat.coe_lt_top j)

private theorem compactSupport_iteratedDeriv {k : ℝ → ℝ}
    (hk : HasCompactSupport k) (j : ℕ) : HasCompactSupport (iteratedDeriv j k) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hk
  | succ j ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv

private theorem iteratedDeriv_convolution {k g : ℝ → ℝ}
    (hk : HasCompactSupport k) (hkc : ContDiff ℝ ∞ k)
    (hg : LocallyIntegrable g volume) (j : ℕ) :
    iteratedDeriv j (k ⋆[lsmul ℝ ℝ, volume] g) =
      iteratedDeriv j k ⋆[lsmul ℝ ℝ, volume] g := by
  induction j with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
      rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
      funext x
      apply HasDerivAt.deriv
      exact (compactSupport_iteratedDeriv hk j).hasDerivAt_convolution_left _
        (by rw [contDiff_one_iff_deriv]; exact
          ⟨hkc.differentiable_iteratedDeriv j (finite_lt_smooth j),
           by rw [← iteratedDeriv_succ]; exact hkc.continuous_iteratedDeriv _ (finite_lt_smooth _).le⟩) hg x

/-- Use one unit-scale kernel on the dilated input, then undo the dilation.
The kernel derivative costs are independent of the smoothing scale. -/
theorem exists_quantitative_smoothing :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : ℝ → ℝ} {K : ℝ≥0} {F ε : ℝ},
      0 < ε → ε ≤ 1 → 0 ≤ F → LipschitzWith K f → (∀ x, |f x| ≤ F) →
      ∃ u : ℝ → ℝ, ContDiff ℝ 3 u ∧ LipschitzWith K u ∧
        (∀ x, dist (u x) (f x) ≤ (K : ℝ) * ε) ∧
        ∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ A * F * (ε⁻¹)^3 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let k : ℝ → ℝ := b.normed volume
  have hkc : ContDiff ℝ ∞ k := b.contDiff_normed
  have hk := b.hasCompactSupport_normed (μ := (volume : Measure ℝ))
  let cost (j : ℕ) := ∫ t, |iteratedDeriv j k t|
  let A := ∑ j ∈ Finset.range 4, cost j
  have hcost₀ (j : ℕ) : 0 ≤ cost j := integral_nonneg fun _ => abs_nonneg _
  have hcost (j : ℕ) (hj : j ≤ 3) : cost j ≤ A :=
    Finset.single_le_sum (fun i _ => hcost₀ i) (Finset.mem_range.mpr (by omega))
  refine ⟨A, Finset.sum_nonneg (fun j _ => hcost₀ j), ?_⟩
  intro f K F ε hε hε1 hF hf hfb
  let g (x : ℝ) := f (ε * x)
  let v := k ⋆[lsmul ℝ ℝ, volume] g
  let u (x : ℝ) := v (ε⁻¹ * x)
  have hg : Continuous g := hf.continuous.comp (continuous_const.mul continuous_id)
  have hvc : ContDiff ℝ 3 v :=
    hk.contDiff_convolution_left _ (hkc.of_le (finite_lt_smooth 3).le) hg.locallyIntegrable
  have hki (x : ℝ) : Integrable (fun t => k t * g (x - t)) :=
    (hkc.continuous.mul (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hk.mul_right
  have hd (x y t : ℝ) :
      ‖k t * g (ε⁻¹ * x - t) - k t * g (ε⁻¹ * y - t)‖ ≤ k t * ((K : ℝ) * dist x y) := by
    rw [← mul_sub, norm_mul, show ‖k t‖ = k t from Real.norm_of_nonneg (b.nonneg_normed t), ← dist_eq_norm]
    apply mul_le_mul_of_nonneg_left _ (b.nonneg_normed t)
    dsimp [g]
    convert hf.dist_le_mul (ε * (ε⁻¹ * x - t)) (ε * (ε⁻¹ * y - t)) using 2
    simp only [Real.dist_eq]
    congr 1
    field_simp
  refine ⟨u, hvc.comp (contDiff_const.mul contDiff_id), LipschitzWith.of_dist_le_mul ?_, ?_, ?_⟩
  · intro x y
    rw [dist_eq_norm, show u x - u y = ∫ t, k t * g (ε⁻¹ * x - t) - k t * g (ε⁻¹ * y - t) by
      simp only [u, v, convolution_lsmul, smul_eq_mul, integral_sub (hki _) (hki _)]]
    exact (norm_integral_le_of_norm_le ((hkc.continuous.integrable_of_hasCompactSupport hk).mul_const _)
      (ae_of_all _ (hd x y))).trans_eq (by rw [integral_mul_const, show (∫ t, k t) = 1 from
        b.integral_normed, one_mul])
  · intro x
    have hx : g (ε⁻¹ * x) = f x := by simp [g, ← mul_assoc, hε.ne']
    rw [← hx]
    apply b.dist_normed_convolution_le hg.aestronglyMeasurable
    intro z hz
    apply (hf.dist_le_mul _ _).trans
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    rw [mem_ball, Real.dist_eq] at hz
    simpa only [g, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hε, mul_one] using
      (mul_le_mul_of_nonneg_left hz.le hε.le : _ ≤ ε * 1)
  · intro j hj x
    have hkv : Continuous (iteratedDeriv j k) := hkc.continuous_iteratedDeriv j (finite_lt_smooth j).le
    have hi : Integrable (fun t => |iteratedDeriv j k t| * F) :=
      (hkv.integrable_of_hasCompactSupport (compactSupport_iteratedDeriv hk j)).abs.mul_const _
    have hv (z : ℝ) : |iteratedDeriv j v z| ≤ cost j * F := by
      dsimp only [v, cost]
      rw [iteratedDeriv_convolution hk hkc hg.locallyIntegrable, convolution_lsmul,
        ← Real.norm_eq_abs, ← integral_mul_const]
      apply norm_integral_le_of_norm_le hi
      filter_upwards with t
      rw [smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hfb _) (abs_nonneg _)
    have hεinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
    change |iteratedDeriv j (fun y => v (ε⁻¹ * y)) x| ≤ _
    rw [iteratedDeriv_comp_const_mul (n := j) (hvc.of_le (by exact_mod_cast hj)) ε⁻¹]
    change |(ε⁻¹)^j * iteratedDeriv j v (ε⁻¹ * x)| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (ε⁻¹)^j * (cost j * F) := mul_le_mul_of_nonneg_left (hv _) (by positivity)
      _ ≤ (ε⁻¹)^3 * (A * F) :=
        mul_le_mul (pow_le_pow_right₀ hεinv hj)
          (mul_le_mul_of_nonneg_right (hcost j hj) hF)
          (mul_nonneg (hcost₀ j) hF) (by positivity)
      _ = _ := by ring

/-- Multiplication by the fixed endpoint-vanishing quadratic preserves the
three-derivative budget on the design interval. -/
theorem quantitative_endpoint_product :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ {u : ℝ → ℝ} {H : ℝ}, 0 ≤ H → ContDiff ℝ 3 u →
      (∀ j ≤ 3, ∀ x ∈ GW.LEANANC.unitInterval, |iteratedDeriv j u x| ≤ H) →
      ∀ j ≤ 3, ∀ x ∈ GW.LEANANC.unitInterval,
        |iteratedDeriv j (fun x => GW.q x * u x) x| ≤ Q * H := by
  have hq : ContDiff ℝ ∞ GW.q :=
    contDiff_id.mul (contDiff_const.sub contDiff_id)
  have hb (j : ℕ) : ∃ M : ℝ, ∀ x ∈ GW.LEANANC.unitInterval,
      ‖iteratedFDeriv ℝ j GW.q x‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
      ((hq.continuous_iteratedFDeriv (finite_lt_smooth j).le).norm.continuousOn)
    exact ⟨M, fun x hx => hM (mem_image_of_mem _ hx)⟩
  choose M hM using hb
  let C := ∑ j ∈ Finset.range 4, max 0 (M j)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => le_max_left 0 (M j))
  refine ⟨8 * C, by positivity, ?_⟩
  intro u H hH hu hbound j hj x hx
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hj' : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  have hq' : ContDiff ℝ 3 GW.q := hq.of_le (finite_lt_smooth 3).le
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i GW.q x‖ * ‖iteratedFDeriv ℝ (j - i) u x‖ :=
      norm_iteratedFDeriv_mul_le hq' hu x hj'
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C * H := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hi4 : i ∈ Finset.range 4 := Finset.mem_range.mpr (by omega)
      have hqbound : ‖iteratedFDeriv ℝ i q x‖ ≤ C :=
        (hM i x hx).trans ((le_max_right 0 (M i)).trans
          (Finset.single_le_sum (fun k _ => le_max_left 0 (M k)) hi4))
      have hubound : ‖iteratedFDeriv ℝ (j - i) u x‖ ≤ H := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
        exact hbound (j - i) (by omega) x hx
      exact mul_le_mul (mul_le_mul_of_nonneg_left hqbound (Nat.cast_nonneg _)) hubound
        (norm_nonneg _) (by positivity)
    _ = (2 : ℝ)^j * C * H := by
      simp_rw [← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj).trans_eq (by norm_num))
        (mul_nonneg hC hH)

/-- The quantitative C³ part of the GW anchor scales. It applies to the
bounded, globally Lipschitz extension of the ridge solution. -/
theorem exists_anchor_smoothing_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : ℝ → ℝ} {K : ℝ≥0} {C s : ℝ},
      0 < s → s ≤ 1 → 0 ≤ C → LipschitzWith K f →
      (∀ x, |f x| ≤ C / s) →
      ∃ u : ℝ → ℝ, ContDiff ℝ 3 u ∧ LipschitzWith K u ∧
        (∀ x, dist (u x) (f x) ≤ (K : ℝ) * s^60) ∧
        (∀ j ≤ 3, ∀ x ∈ GW.LEANANC.unitInterval,
          |iteratedDeriv j (fun x => GW.q x * u x) x| ≤ A * C / s^181) := by
  obtain ⟨L, hL, hsmooth⟩ := exists_quantitative_smoothing
  obtain ⟨Q, hQ, hprod⟩ := quantitative_endpoint_product
  refine ⟨Q * L, by positivity, ?_⟩
  intro f K C s hs hs1 hC hf hfb
  obtain ⟨u, hu, hlu, hdist, hderiv⟩ :=
    hsmooth (pow_pos hs 60) (pow_le_one₀ hs.le hs1) (div_nonneg hC hs.le) hf hfb
  refine ⟨u, hu, hlu, hdist, fun j hj x hx => ?_⟩
  refine (hprod (by positivity : 0 ≤ L * (C / s) * ((s^60)⁻¹)^3) hu
    (fun i hi y _ => hderiv i hi y) j hj x hx).trans_eq ?_
  field_simp; ring

private theorem regularized_jump_le {w z : ℝ → ℝ} {x ε W U : ℝ}
    (hx : x ∈ LEANANC.unitInterval) (he : 0 < ε) (he1 : ε ≤ 1)
    (hW : 0 ≤ W) (hU : 0 ≤ U)
    (hwb : ∀ v ∈ LEANANC.unitInterval, |w v| ≤ W)
    (hzb : ∀ v ∈ LEANANC.unitInterval, |z v| ≤ U) :
    |∫ v in LEANANC.unitInterval, w v * ((z x - z v) / (|x - v| + ε))| ≤
      4 * W * U * Real.log (2 / ε) := by
  have hc : Continuous (fun v : ℝ => (|x - v| + ε)⁻¹) :=
    ((continuous_const.sub continuous_id).abs.add continuous_const).inv₀
      (fun v => (add_pos_of_nonneg_of_pos (abs_nonneg _) he).ne')
  have hbound (v : ℝ) (hv : v ∈ LEANANC.unitInterval) :
      ‖w v * ((z x - z v) / (|x - v| + ε))‖ ≤ (2 * W * U) * (|x - v| + ε)⁻¹ := by
    have hdiff : |z x - z v| ≤ 2 * U := by
      have htri := abs_sub_le (z x) 0 (z v)
      simp only [sub_zero, zero_sub, abs_neg] at htri
      linarith only [htri, hzb x hx, hzb v hv]
    have hgap : 0 < |x - v| + ε := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hgap, div_eq_mul_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul (hwb v hv) hdiff (abs_nonneg _) hW).trans_eq (by ring))
      (inv_nonneg.mpr hgap.le)
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ v in LEANANC.unitInterval, (2 * W * U) * (|x - v| + ε)⁻¹ :=
      norm_integral_le_of_norm_le (hc.continuousOn.integrableOn_Icc.const_mul _)
        (ae_mem_interval.mono hbound)
    _ ≤ _ := by
      rw [integral_const_mul]
      calc
        _ ≤ (2 * W * U) * (2 * Real.log (2 / ε)) :=
          mul_le_mul_of_nonneg_left (integral_inv_distance_le he he1 hx) (by positivity)
        _ = _ := by ring

/-- The same regularized solution and smoothed witness give both the weighted
residual and the quantitative derivative budget. Taking `F = C₀/s` gives
the manuscript's `s⁻¹⁸¹` norm. -/
theorem exists_quantitative_weighted_anchor_test :
    ∃ A : ℝ, 0 ≤ A ∧ ∀
    {J : ℝ → ℝ → ℝ} {s₀ s₁ m f g : ℝ → ℝ} {K : ℝ≥0}
    {s ridge F C B : ℝ},
    0 < s → s ≤ 1 → 0 < ridge → 0 ≤ F → 0 ≤ C → 0 ≤ B →
    LipschitzWith K f →
    (∀ x ∈ LEANANC.unitInterval, 0 ≤ m x) →
    (∀ x, |f x| ≤ F) →
    (∀ x ∈ LEANANC.unitInterval, ContinuousOn (J x) LEANANC.unitInterval) →
    (∀ x ∈ LEANANC.unitInterval, s₀ x + lowerMass J x = s₁ x + upperMass J x) →
    (∀ x ∈ LEANANC.unitInterval, |anchorBeta J s₀ s₁ x| ≤ m x) →
    (∀ x ∈ LEANANC.unitInterval, |anchorBeta J s₀ s₁ x| ≤ B * Real.sqrt (m x)) →
    (∀ x ∈ LEANANC.unitInterval, ∀ v ∈ LEANANC.unitInterval, |J x v * q v| ≤ C * Real.sqrt (m x)) →
    (∀ x ∈ LEANANC.unitInterval, ∀ v ∈ LEANANC.unitInterval, |J x v * q v| ≤ C * (m x) ^ (2 / 3 : ℝ)) →
    (∀ x ∈ LEANANC.unitInterval, m x < ridge → g x = 0) →
    (∀ x ∈ LEANANC.unitInterval, g x = anchorOperator J s₀ s₁ (s^60) f x + ridge * f x) →
    ∃ u : ℝ → ℝ, ContDiff ℝ 3 (fun x => q x * u x) ∧
      q 0 * u 0 = 0 ∧ q 1 * u 1 = 0 ∧
      (∀ j ≤ 3, ∀ x ∈ LEANANC.unitInterval,
        |iteratedDeriv j (fun x => q x * u x) x| ≤ A * F / s^180) ∧
      ∀ x ∈ LEANANC.unitInterval, |infoOnProduct J s₀ s₁ u x - g x| ≤
        (F * Real.sqrt ridge + (4 * C * F * Real.log (2 / s^60)) * ridge ^ (1 / 6 : ℝ) +
          (K : ℝ) * s^60 * (B + 6 * C * Real.log (2 / s^60))) * Real.sqrt (m x) := by
  obtain ⟨A, hA, hsmooth⟩ := exists_anchor_smoothing_bound
  refine ⟨A, hA, ?_⟩
  intro J s₀ s₁ m f g K s ridge F C B hs hs1 hr hF hC hB hf hm hfb hJ hflow hβ hβw
    hw hwsmall hg heq
  let ε : ℝ := s^60
  have he : 0 < ε := pow_pos hs 60
  have he1 : ε ≤ 1 := pow_le_one₀ hs.le hs1
  obtain ⟨u, huc, hu, huf, hub⟩ := hsmooth hs hs1
    (mul_nonneg hF hs.le) hf (fun x => (hfb x).trans_eq (by field_simp))
  have hqc : ContDiff ℝ 3 q := contDiff_id.mul (contDiff_const.sub contDiff_id)
  refine ⟨u, hqc.mul huc, by simp [q], by simp [q], ?_, ?_⟩
  · intro j hj x hx
    exact (hub j hj x hx).trans_eq (by field_simp [hs.ne']; ring)
  · intro x hx
    let w := fun v => J x v * q v
    let β := anchorBeta J s₀ s₁ x
    let jump (z : ℝ → ℝ) (δ : ℝ) :=
      ∫ v in LEANANC.unitInterval, w v * ((z x - z v) / (|x - v| + δ))
    have hwc : ContinuousOn w LEANANC.unitInterval := (hJ x hx).mul hqc.continuous.continuousOn
    have hlog : 0 ≤ Real.log (2 / ε) := Real.log_nonneg ((le_div_iff₀ he).mpr (by linarith))
    have hjump := regularized_jump_le hx he he1
      (mul_nonneg hC (Real.rpow_nonneg (hm x hx) _)) hF (hwsmall x hx) (fun v _ => hfb v)
    have hridge := weighted_ridge_bound (hm x hx) hr hF (by norm_num : (0 : ℝ) ≤ 1)
      (show 0 ≤ 4 * C * F * Real.log (2 / ε) by positivity)
      (hfb x) (by simpa only [one_mul] using hβ x hx)
      (show |jump f ε| ≤ (4 * C * F * Real.log (2 / ε)) * (m x) ^ (2 / 3 : ℝ) by
        exact hjump.trans_eq (by ring))
      (hg x hx) (show g x = (β + ridge) * f x + jump f ε by
        rw [heq x hx]
        unfold anchorOperator β jump w
        ring)
    simp only [max_self, one_mul] at hridge
    have hi (z : ℝ → ℝ) (hz : ContinuousOn z LEANANC.unitInterval) :
        Integrable (fun v => w v * ((z x - z v) / (|x - v| + ε))) rowMeasure :=
      (hwc.mul ((continuousOn_const.sub hz).div
        (((continuous_const.sub continuous_id).abs.add continuous_const).continuousOn)
        (fun v _ => (show 0 < |x - v| + ε by positivity).ne'))).integrableOn_Icc
    have hreg := regularized_jump_error_le hx he he1 (by positivity : 0 ≤ C * Real.sqrt (m x))
      (hw x hx) hu.lipschitzOnWith
      (unregularized_jump_integrableOn hx (hJ x hx).integrableOn_Icc hu.lipschitzOnWith)
      (hi u hu.continuous.continuousOn)
    have hsm := regularized_jump_le hx he he1
      (show 0 ≤ C * Real.sqrt (m x) by positivity) (show 0 ≤ (K : ℝ) * ε by positivity)
      (hw x hx) (fun v _ => by simpa only [Pi.sub_apply, Real.dist_eq] using huf v)
    have hdiff : jump u ε - jump f ε = jump (u - f) ε := by
      unfold jump
      rw [← integral_sub (hi u hu.continuous.continuousOn) (hi f hf.continuous.continuousOn)]
      congr 1
      funext v
      simp only [Pi.sub_apply, div_eq_mul_inv]
      ring
    have hmultiplication : |β * (u x - f x)| ≤ (B * Real.sqrt (m x)) * ((K : ℝ) * ε) := by
      rw [abs_mul]
      exact mul_le_mul (hβw x hx) (by simpa only [Real.dist_eq] using huf x)
        (abs_nonneg _) (by positivity)
    rw [← anchorOperator_zero_eq_infoOnProduct_of_lipschitz hx (hJ x hx).integrableOn_Icc
      (hflow x hx) hu.lipschitzOnWith]
    have heval : anchorOperator J s₀ s₁ 0 u x - g x =
        ((jump u 0 - jump u ε) + jump (u - f) ε) + (β * (u x - f x) - ridge * f x) := by
      rw [show g x = anchorOperator J s₀ s₁ ε f x + ridge * f x from heq x hx, ← hdiff]
      simp only [anchorOperator, β, jump, w, add_zero]
      ring
    rw [heval]
    have h₁ := abs_add_le (jump u 0 - jump u ε) (jump (u - f) ε)
    have h₂ : |β * (u x - f x) - ridge * f x| ≤ |β * (u x - f x)| + |ridge * f x| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (β * (u x - f x)) (-(ridge * f x))
    calc
      _ ≤ (|jump u 0 - jump u ε| + |jump (u - f) ε|) + (|β * (u x - f x)| + |ridge * f x|) :=
        (abs_add_le _ _).trans (add_le_add h₁ h₂)
      _ ≤ (2 * (C * Real.sqrt (m x)) * K * ε * Real.log (2 / ε) +
          4 * (C * Real.sqrt (m x)) * ((K : ℝ) * ε) * Real.log (2 / ε)) +
          ((B * Real.sqrt (m x)) * ((K : ℝ) * ε) +
            (F * Real.sqrt ridge + 4 * C * F * Real.log (2 / ε) * ridge ^ (1 / 6 : ℝ)) *
              Real.sqrt (m x)) :=
        add_le_add (add_le_add (by simpa only [jump, w, add_zero] using hreg) hsm)
          (add_le_add hmultiplication hridge)
      _ = _ := by ring

#print axioms exists_quantitative_weighted_anchor_test
#print axioms exists_quantitative_smoothing
#print axioms quantitative_endpoint_product
#print axioms exists_anchor_smoothing_bound

end GW.LEANC3
