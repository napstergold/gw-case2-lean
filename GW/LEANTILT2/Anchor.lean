import GW.LEANANC.Derivative
import GW.LEANANC.Identities
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

open Set MeasureTheory Metric ContinuousLinearMap
open scoped NNReal Convolution Interval

namespace GW.LEANTILT2

open LEANANC

/-- A smooth approximation with the same Lipschitz constant, obtained by
averaging translates with a nonnegative, unit-mass kernel. -/
theorem exists_smooth_lipschitz_approximation {f : ℝ → ℝ} {K : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) (hf : LipschitzWith K f) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 3 u ∧ LipschitzWith K u ∧
      ∀ x, dist (u x) (f x) ≤ (K : ℝ) * ε := by
  let b : ContDiffBump (0 : ℝ) :=
    ⟨ε / 2, ε, by positivity, by linarith⟩
  let k : ℝ → ℝ := b.normed volume
  let u : ℝ → ℝ := k ⋆[lsmul ℝ ℝ, volume] f
  have hk := b.hasCompactSupport_normed (μ := (volume : Measure ℝ))
  have hc : Continuous k := b.continuous_normed
  have hki x : Integrable (fun t : ℝ => k t * f (x - t)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hc.mul (hf.continuous.comp (continuous_const.sub continuous_id))
    · exact hk.mul_right
  refine ⟨u, hk.contDiff_convolution_left _ b.contDiff_normed
    hf.continuous.locallyIntegrable, LipschitzWith.of_dist_le_mul ?_, ?_⟩
  · intro x y
    have hbound : ∀ t : ℝ, ‖k t * f (x - t) - k t * f (y - t)‖ ≤
        k t * ((K : ℝ) * dist x y) := by
      intro t
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (b.nonneg_normed t),
        ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [dist_sub_right] using hf.dist_le_mul (x - t) (y - t))
        (b.nonneg_normed t)
    rw [dist_eq_norm, show u x - u y = ∫ t, k t * f (x - t) - k t * f (y - t) by
      simp only [u, convolution_lsmul, smul_eq_mul, integral_sub (hki x) (hki y)] ]
    calc
      _ ≤ ∫ t, k t * ((K : ℝ) * dist x y) :=
        norm_integral_le_of_norm_le ((hc.integrable_of_hasCompactSupport hk).mul_const _)
          (ae_of_all _ hbound)
      _ = _ := by rw [integral_mul_const, show (∫ t, k t) = 1 from b.integral_normed, one_mul]
  · intro x
    apply b.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
    intro z hz
    exact (hf.dist_le_mul z x).trans
      (mul_le_mul_of_nonneg_left (mem_ball.mp hz).le K.coe_nonneg)

/-- Split the ridge error at m = ridge. The small-row estimate uses separate
bounds for the multiplication and jump terms and remains valid at m = 0. -/
theorem weighted_ridge_bound {m ridge F B H f g β jump : ℝ}
    (hm : 0 ≤ m) (hridge : 0 < ridge) (hF : 0 ≤ F) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hf : |f| ≤ F) (hβ : |β| ≤ B * m)
    (hj : |jump| ≤ H * m ^ (2 / 3 : ℝ))
    (hg : m < ridge → g = 0) (heq : g = (β + ridge) * f + jump) :
    |ridge * f| ≤ (max 1 B * F * Real.sqrt ridge + H * ridge ^ (1 / 6 : ℝ)) * Real.sqrt m := by
  have hmax : 0 ≤ max 1 B := zero_le_one.trans (le_max_left ..)
  have hridgePow : 0 ≤ ridge ^ (1 / 6 : ℝ) := Real.rpow_nonneg hridge.le _
  have hbig : 0 ≤ max 1 B * F * Real.sqrt ridge := by positivity
  by_cases h : ridge ≤ m
  · have hs := Real.sqrt_le_sqrt h
    rw [abs_mul, abs_of_pos hridge]
    calc
      _ ≤ ridge * F := mul_le_mul_of_nonneg_left hf hridge.le
      _ = (F * Real.sqrt ridge) * Real.sqrt ridge := by
        rw [mul_assoc, Real.mul_self_sqrt hridge.le, mul_comm]
      _ ≤ _ := mul_le_mul
        (by simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) B) hF)
            (Real.sqrt_nonneg ridge)).trans (le_add_of_nonneg_right (mul_nonneg hH hridgePow)))
        hs (Real.sqrt_nonneg ridge) (add_nonneg hbig (mul_nonneg hH hridgePow))
  · have hlt := lt_of_not_ge h
    have hs := Real.sqrt_le_sqrt hlt.le
    have hp := Real.rpow_le_rpow hm hlt.le (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have hm₂ : m ^ (2 / 3 : ℝ) = m ^ (1 / 6 : ℝ) * Real.sqrt m := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add' hm (by norm_num : (1 / 6 : ℝ) + 1 / 2 ≠ 0)]
      norm_num
    have hmove : ridge * f = -(β * f) - jump := by rw [hg hlt] at heq; linarith
    rw [hmove, sub_eq_add_neg]
    calc
      _ ≤ |β * f| + |jump| := by simpa using abs_add_le (-(β * f)) (-jump)
      _ ≤ B * m * F + H * (m ^ (1 / 6 : ℝ) * Real.sqrt m) := by
        rw [abs_mul, ← hm₂]
        exact add_le_add (mul_le_mul hβ hf (abs_nonneg _) (mul_nonneg hB hm)) hj
      _ = (B * F * Real.sqrt m + H * m ^ (1 / 6 : ℝ)) * Real.sqrt m := by
        rw [add_mul, mul_assoc (B * F), Real.mul_self_sqrt hm]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hF) hs
            (Real.sqrt_nonneg _) (mul_nonneg hmax hF))
          (mul_le_mul_of_nonneg_left hp hH)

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

/-- Assemble Banach existence, the supremum maximum principle and the
derivative maximum principle. Clamping the argument outside [0,1]
gives the global Lipschitz extension needed for convolution. -/
theorem exists_bounded_lipschitz_ridge_solution
    {w dw : ℝ → ℝ → ℝ} {β β' g g' : ℝ → ℝ} {ε ridge F P G : ℝ}
    {A L B K : ℝ≥0}
    (he : 0 < ε) (he1 : ε ≤ 1) (hr : 0 < ridge) (hF : 0 ≤ F)
    (hβ : ∀ x ∈ LEANANC.unitInterval, 0 ≤ β x)
    (hβ' : ∀ x ∈ LEANANC.unitInterval, HasDerivWithinAt β (β' x) LEANANC.unitInterval x)
    (hg' : ∀ x ∈ LEANANC.unitInterval, HasDerivWithinAt g (g' x) LEANANC.unitInterval x)
    (hcβ' : ContinuousOn β' LEANANC.unitInterval) (hcg' : ContinuousOn g' LEANANC.unitInterval)
    (hwv : ∀ x ∈ LEANANC.unitInterval, ContinuousOn (w x) LEANANC.unitInterval)
    (hw : ∀ x ∈ LEANANC.unitInterval, ∀ v ∈ LEANANC.unitInterval, w x v ∈ Icc (0 : ℝ) A)
    (hl : ∀ v ∈ LEANANC.unitInterval, LipschitzOnWith L (fun x => w x v) LEANANC.unitInterval)
    (hd : ∀ x ∈ LEANANC.unitInterval, ∀ v ∈ LEANANC.unitInterval, v ≠ x →
      HasDerivWithinAt (fun y => w y v) (dw x v) LEANANC.unitInterval x)
    (hdm : ∀ x ∈ LEANANC.unitInterval, AEStronglyMeasurable (dw x) rowMeasure)
    (hdb : ∀ x ∈ LEANANC.unitInterval, ∀ v ∈ LEANANC.unitInterval, v ≠ x → |dw x v| ≤ (B : ℝ))
    (hdc : ∀ x ∈ LEANANC.unitInterval, ∀ v ∈ LEANANC.unitInterval, v ≠ x →
      ContinuousWithinAt (fun y => dw y v) LEANANC.unitInterval x)
    (hg : ∀ x ∈ LEANANC.unitInterval, |g x| ≤ F * β x)
    (hP : ∀ x ∈ LEANANC.unitInterval, |β' x| ≤ P)
    (hG : ∀ x ∈ LEANANC.unitInterval, |g' x| ≤ G)
    (hK : (G + P * F + 4 * B * F * Real.log (2 / ε)) / ridge ≤ K) :
    ∃ f : ℝ → ℝ, LipschitzWith K f ∧ (∀ x, |f x| ≤ F) ∧
      ∀ x ∈ LEANANC.unitInterval, g x = (β x + ridge) * f x +
        ∫ v in LEANANC.unitInterval, w x v * ((f x - f v) / (|x - v| + ε)) := by
  obtain ⟨f, b, hb, hf, heq⟩ := exists_ridge_resolvent_C1 he hr hβ hβ' hg' hcβ' hcg'
    hwv hw hl hd hdm hdb hdc
  have hc : ContinuousOn (LEANANC.extend f) LEANANC.unitInterval :=
    fun x hx => (hf x hx).continuousWithinAt
  have hmax := resolvent_maximum (K := ridgeKernel ε w) hr hF hc hβ
    (fun x hx => ((hwv x hx).div
      ((continuous_const.sub continuous_id).abs.add continuous_const).continuousOn
      (fun v _ => (show 0 < |x - v| + ε by positivity).ne')).integrableOn_Icc)
    (fun x hx v hv => div_nonneg (hw x hx v hv).1 (by positivity))
    hg (fun x hx => (ridge_equation_iff he (hwv x hx) hc).mpr (heq x hx))
  have hLip := (ridge_derivative_maximum he he1 hr hb hf hβ hβ' hg' hwv hw hl hd hdm
    hdb B.coe_nonneg hF hmax hP hG heq).2
  let clamp := projIcc (0 : ℝ) 1 zero_le_one
  have hclamp : LipschitzWith 1 clamp := LipschitzWith.projIcc zero_le_one
  have hvalue (x : ℝ) : LEANANC.extend f (clamp x) = LEANANC.extend f x := by
    unfold LEANANC.extend
    rw [projIcc_of_mem zero_le_one (clamp x).property]
  refine ⟨LEANANC.extend f, LipschitzWith.of_dist_le_mul ?_, fun x => ?_, heq⟩
  · intro x y
    rw [← hvalue x, ← hvalue y, Real.dist_eq]
    have hdist : |(clamp x : ℝ) - (clamp y : ℝ)| ≤ dist x y := by
      simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] using hclamp.dist_le_mul x y
    exact (hLip _ (clamp y).property _ (clamp x).property).trans
      (mul_le_mul hK hdist (abs_nonneg _) K.coe_nonneg)
  · rw [← hvalue x]
    exact hmax _ (clamp x).property

/-- The weighted anchor test obtained from a bounded Lipschitz ridge solution.
Smooth first, remove regularization on the smoothed test, and estimate the
difference of the tests with the regularized operator. The latter has only
logarithmic row mass. This avoids splitting the singular smoothing error
into a near and a far integral. -/
theorem exists_weighted_anchor_test
    {J : ℝ → ℝ → ℝ} {s₀ s₁ m f g : ℝ → ℝ} {K : ℝ≥0}
    {ε ridge F C B : ℝ}
    (he : 0 < ε) (he1 : ε ≤ 1) (hr : 0 < ridge)
    (hF : 0 ≤ F) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hf : LipschitzWith K f)
    (hm : ∀ x ∈ LEANANC.unitInterval, 0 ≤ m x)
    (hfb : ∀ x ∈ LEANANC.unitInterval, |f x| ≤ F)
    (hJ : ∀ x ∈ LEANANC.unitInterval, ContinuousOn (J x) LEANANC.unitInterval)
    (hflow : ∀ x ∈ LEANANC.unitInterval, s₀ x + lowerMass J x = s₁ x + upperMass J x)
    (hβ : ∀ x ∈ LEANANC.unitInterval, |anchorBeta J s₀ s₁ x| ≤ m x)
    (hβw : ∀ x ∈ LEANANC.unitInterval, |anchorBeta J s₀ s₁ x| ≤ B * Real.sqrt (m x))
    (hw : ∀ x ∈ LEANANC.unitInterval, ∀ v ∈ LEANANC.unitInterval, |J x v * q v| ≤ C * Real.sqrt (m x))
    (hwsmall : ∀ x ∈ LEANANC.unitInterval, ∀ v ∈ LEANANC.unitInterval,
      |J x v * q v| ≤ C * (m x) ^ (2 / 3 : ℝ))
    (hg : ∀ x ∈ LEANANC.unitInterval, m x < ridge → g x = 0)
    (heq : ∀ x ∈ LEANANC.unitInterval, g x = anchorOperator J s₀ s₁ ε f x + ridge * f x) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 3 (fun x => q x * u x) ∧
      q 0 * u 0 = 0 ∧ q 1 * u 1 = 0 ∧
      ∀ x ∈ LEANANC.unitInterval, |infoOnProduct J s₀ s₁ u x - g x| ≤
        (F * Real.sqrt ridge + (4 * C * F * Real.log (2 / ε)) * ridge ^ (1 / 6 : ℝ) +
          (K : ℝ) * ε * (B + 6 * C * Real.log (2 / ε))) * Real.sqrt (m x) := by
  obtain ⟨u, huc, hu, huf⟩ := exists_smooth_lipschitz_approximation he hf
  have hqc : ContDiff ℝ 3 q := contDiff_id.mul (contDiff_const.sub contDiff_id)
  refine ⟨u, hqc.mul huc, by simp [q], by simp [q], ?_⟩
  intro x hx
  let w := fun v => J x v * q v
  let β := anchorBeta J s₀ s₁ x
  let jump (z : ℝ → ℝ) (δ : ℝ) :=
    ∫ v in LEANANC.unitInterval, w v * ((z x - z v) / (|x - v| + δ))
  have hwc : ContinuousOn w LEANANC.unitInterval := (hJ x hx).mul hqc.continuous.continuousOn
  have hlog : 0 ≤ Real.log (2 / ε) := Real.log_nonneg ((le_div_iff₀ he).mpr (by linarith))
  have hjump := regularized_jump_le hx he he1
    (mul_nonneg hC (Real.rpow_nonneg (hm x hx) _)) hF (hwsmall x hx) hfb
  have hridge := weighted_ridge_bound (hm x hx) hr hF (by norm_num : (0 : ℝ) ≤ 1)
    (show 0 ≤ 4 * C * F * Real.log (2 / ε) by positivity)
    (hfb x hx) (by simpa only [one_mul] using hβ x hx)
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
    rw [heq x hx, ← hdiff]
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

/-- Comparing the transported radial test with the sharp anchor costs only
the two cutoff bands. The upper-band input is an ordinary L¹ row bound,
which can be supplied by the weighted fitting ball. -/
theorem anchor_cutoff_error {r χ ω : ℝ → ℝ} {s D M : ℝ}
    (hs : 0 < s) (hD : 2 * s ≤ D)
    (hχ : ∀ d, χ d ∈ Icc (0 : ℝ) 1) (hω : ∀ d, ω d ∈ Icc (0 : ℝ) 1)
    (hχ1 : ∀ d, 2 * s ≤ d → χ d = 1)
    (hω1 : ∀ d, d ≤ D → ω d = 1)
    (hr : IntervalIntegrable (fun d => r d / d) volume s D)
    (hcut : IntervalIntegrable (fun d => (r d / d) * χ d * ω d) volume s (2 * D))
    (hrFar : IntervalIntegrable (fun d => |r d|) volume D (2 * D))
    (hnear : ∀ d ∈ Icc s (2 * s), |r d| ≤ M) :
    |(∫ d in s..D, r d / d) - (∫ d in s..(2 * D), (r d / d) * χ d * ω d)| ≤
      M * Real.log 2 + (∫ d in D..(2 * D), |r d|) / D := by
  have hss : s ≤ 2 * s := by linarith
  have hD₀ : 0 < D := (by positivity : 0 < 2 * s).trans_le hD
  have hDD : D ≤ 2 * D := by linarith
  have hsD := hss.trans hD
  have hSharpNear : IntervalIntegrable (fun d => r d / d) volume s (2 * s) := hr.mono_set (by
    rw [uIcc_of_le hss, uIcc_of_le hsD]
    exact Icc_subset_Icc_right hD)
  have hSmoothNear : IntervalIntegrable (fun d => r d / d * χ d * ω d) volume s (2 * s) :=
    hcut.mono_set (by
      rw [uIcc_of_le hss, uIcc_of_le (hsD.trans hDD)]
      exact Icc_subset_Icc_right (hD.trans hDD))
  have hSharpMid : IntervalIntegrable (fun d => r d / d) volume (2 * s) D :=
    hr.mono_set (by
      rw [uIcc_of_le hD, uIcc_of_le hsD]
      exact Icc_subset_Icc_left hss)
  have hSmoothMid : IntervalIntegrable (fun d => r d / d * χ d * ω d) volume (2 * s) D :=
    hcut.mono_set (by
      rw [uIcc_of_le hD, uIcc_of_le (hsD.trans hDD)]
      exact Icc_subset_Icc hss hDD)
  have hSmoothFar : IntervalIntegrable (fun d => r d / d * χ d * ω d) volume D (2 * D) :=
    hcut.mono_set (by
      rw [uIcc_of_le hDD, uIcc_of_le (hsD.trans hDD)]
      exact Icc_subset_Icc_left hsD)
  have hmid : (∫ d in (2 * s)..D, r d / d * χ d * ω d) = ∫ d in (2 * s)..D, r d / d := by
    apply intervalIntegral.integral_congr
    intro d hd
    rw [uIcc_of_le hD] at hd
    change r d / d * χ d * ω d = r d / d
    rw [hχ1 d hd.1, hω1 d hd.2, mul_one, mul_one]
  have hsum :
      (∫ d in s..D, r d / d) - (∫ d in s..(2 * D), r d / d * χ d * ω d) =
        (∫ d in s..(2 * s), r d / d - r d / d * χ d * ω d) -
        (∫ d in D..(2 * D), r d / d * χ d * ω d) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hSharpNear hSharpMid,
      ← intervalIntegral.integral_add_adjacent_intervals (hSmoothNear.trans hSmoothMid) hSmoothFar,
      ← intervalIntegral.integral_add_adjacent_intervals hSmoothNear hSmoothMid, hmid,
      intervalIntegral.integral_sub hSharpNear hSmoothNear]
    ring
  have hc : ContinuousOn (fun d : ℝ => d⁻¹) [[s, 2 * s]] := by
    apply continuousOn_id.inv₀
    intro d hd
    rw [uIcc_of_le hss] at hd
    exact (hs.trans_le hd.1).ne'
  have hlow : |∫ d in s..(2 * s), r d / d - r d / d * χ d * ω d| ≤ M * Real.log 2 := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun d => r d / d - r d / d * χ d * ω d) (g := fun d => M * d⁻¹)
      (a := s) (b := 2 * s) (by
        rw [uIoc_of_le hss]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with d hd
        have hd₀ := hs.trans hd.1
        rw [hω1 d (hd.2.trans hD), mul_one, show r d / d - r d / d * χ d = (r d / d) * (1 - χ d) by ring,
          Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hd₀, abs_of_nonneg (sub_nonneg.mpr (hχ d).2)]
        calc
          _ ≤ |r d| / d := mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hd₀.le) (by linarith [(hχ d).1])
          _ ≤ _ := by rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_right (hnear d ⟨hd.1.le, hd.2⟩) hd₀.le)
      ((hc.intervalIntegrable (μ := volume)).const_mul M)
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hs (by positivity),
      show 2 * s / s = 2 by field_simp [hs.ne'], Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ((abs_nonneg _).trans (hnear s ⟨le_rfl, hss⟩))
        (Real.log_nonneg (by norm_num)))] at hb
    exact hb
  have hhigh : |∫ d in D..(2 * D), r d / d * χ d * ω d| ≤
      (∫ d in D..(2 * D), |r d|) / D := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun d => r d / d * χ d * ω d) (g := fun d => |r d| / D)
      (a := D) (b := 2 * D) (by
        rw [uIoc_of_le hDD]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with d hd
        have hd₀ := hD₀.trans hd.1
        rw [hχ1 d (hD.trans hd.1.le), mul_one, Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_pos hd₀, abs_of_nonneg (hω d).1]
        exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hd₀.le) (hω d).2).trans
          (div_le_div_of_nonneg_left (abs_nonneg _) hD₀ hd.1.le)) (hrFar.div_const D)
    have hn : 0 ≤ ∫ d in D..(2 * D), |r d| :=
      intervalIntegral.integral_nonneg hDD (fun _ _ => abs_nonneg _)
    rw [intervalIntegral.integral_div, abs_of_nonneg (div_nonneg hn hD₀.le), Real.norm_eq_abs] at hb
    exact hb
  rw [hsum, sub_eq_add_neg]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add hlow hhigh)

#print axioms exists_smooth_lipschitz_approximation
#print axioms weighted_ridge_bound
#print axioms exists_bounded_lipschitz_ridge_solution
#print axioms exists_weighted_anchor_test
#print axioms anchor_cutoff_error

end GW.LEANTILT2
