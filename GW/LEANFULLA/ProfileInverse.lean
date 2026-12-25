import GW.LEANANCH.Witness

/-! Return the sup norm of the inverse witness along with its residual and
derivative bounds. The pinned score needs all three bounds on the same test. -/

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace GW.LEANFULLA

open LEANANC LEANTILT2
open LEANANCH (AnchorRows anchor_ridge_powers)
open private regularized_jump_le from GW.LEANC3.Smoothing

private abbrev I := Icc (0 : ℝ) 1

-- The residual argument is the weighted smoothing argument of LEANC3.
-- Here the approximation estimate also records the order-zero bound.
private theorem weighted_anchor_test_with_sup :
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
    ∃ u : ℝ → ℝ, ContDiff ℝ 3 u ∧ ContDiff ℝ 3 (fun x => q x * u x) ∧
      q 0 * u 0 = 0 ∧ q 1 * u 1 = 0 ∧
      (∀ j ≤ 3, ∀ x ∈ LEANANC.unitInterval,
        |iteratedDeriv j (fun x => q x * u x) x| ≤ A * F / s^180) ∧
      (∀ x, |u x| ≤ F + (K : ℝ) * s^60) ∧
      ∀ x ∈ LEANANC.unitInterval, |infoOnProduct J s₀ s₁ u x - g x| ≤
        (F * Real.sqrt ridge + (4 * C * F * Real.log (2 / s^60)) * ridge ^ (1 / 6 : ℝ) +
          (K : ℝ) * s^60 * (B + 6 * C * Real.log (2 / s^60))) * Real.sqrt (m x) := by
  obtain ⟨A, hA, hsmooth⟩ := LEANC3.exists_anchor_smoothing_bound
  refine ⟨A, hA, ?_⟩
  intro J s₀ s₁ m f g K s ridge F C B hs hs1 hr hF hC hB hf hm hfb hJ hflow hβ hβw
    hw hwsmall hg heq
  let ε : ℝ := s^60
  have he : 0 < ε := pow_pos hs 60
  have he1 : ε ≤ 1 := pow_le_one₀ hs.le hs1
  obtain ⟨u, huc, hu, huf, hub⟩ := hsmooth hs hs1
    (mul_nonneg hF hs.le) hf (fun x => (hfb x).trans_eq (by field_simp))
  have hqc : ContDiff ℝ 3 q := contDiff_id.mul (contDiff_const.sub contDiff_id)
  refine ⟨u, huc, hqc.mul huc, by simp [q], by simp [q], ?_, ?_, ?_⟩
  · intro j hj x hx
    exact (hub j hj x hx).trans_eq (by field_simp [hs.ne']; ring)
  · intro x
    have hclose : |u x - f x| ≤ (K : ℝ) * s^60 := by
      simpa only [Real.dist_eq] using huf x
    calc
      |u x| = |f x + (u x - f x)| := by ring_nf
      _ ≤ |f x| + |u x - f x| := abs_add_le _ _
      _ ≤ _ := add_le_add (hfb x) hclose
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


/-- The regularized test used by the pinned inverse comparison. -/
theorem quantitative_pinned_anchor_witness :
    ∃ H : ℝ, 0 ≤ H ∧ ∀
    {J dw : ℝ → ℝ → ℝ} {s₀ s₁ m β' g g' : ℝ → ℝ} {A L B : ℝ≥0}
    {P C W G F s : ℝ},
    AnchorRows J s₀ s₁ m dw β' A L B P C W →
    0 ≤ P → 0 ≤ C → 0 ≤ W → 0 ≤ G → 0 ≤ F →
    0 < s → s ≤ 1 → s * Real.log (2 / s ^ 60) ≤ 1 →
    (∀ x ∈ I, HasDerivWithinAt g (g' x) I x) →
    ContinuousOn g' I →
    (∀ x ∈ I, |g' x| ≤ G / s ^ 2) →
    (∀ x ∈ I, |g x| ≤ (F / s) * anchorBeta J s₀ s₁ x) →
    (∀ x ∈ I, m x < s ^ 24 → g x = 0) →
    ∃ u : ℝ → ℝ, ContDiff ℝ 3 u ∧ ContDiff ℝ 3 (fun x => q x * u x) ∧
      q 0 * u 0 = 0 ∧ q 1 * u 1 = 0 ∧
      (∀ j ≤ 3, ∀ x ∈ I, |iteratedDeriv j (fun x => q x * u x) x| ≤ H * F / s ^ 181) ∧
      (∀ x, |u x| ≤ (F + (G + P * F + 4 * B * F)) / s) ∧
      (∀ x ∈ I, |q x * u x| ≤ (F + (G + P * F + 4 * B * F)) / s) ∧
      ∀ x ∈ I, |infoOnProduct J s₀ s₁ u x - g x| ≤
        (F * s ^ 11 + 4 * C * F * s ^ 3 * Real.log (2 / s ^ 60) +
          (G + P * F + 4 * B * F) * s ^ 34 * (W + 6 * C * Real.log (2 / s ^ 60))) *
        Real.sqrt (m x) := by
  obtain ⟨H, hH, hsmooth⟩ := weighted_anchor_test_with_sup
  refine ⟨H, hH, ?_⟩
  intro J dw s₀ s₁ m β' g g' A L B P C W G F s rows hP hC hW hG hF hs hs1 hlog
    hg' hgc hgb hg hsmall
  let K : ℝ≥0 := ⟨(G + P * F + 4 * B * F) / s ^ 26, by positivity⟩
  have hlip : (G / s ^ 2 + P * (F / s) + 4 * B * (F / s) * Real.log (2 / s ^ 60)) /
      s ^ 24 ≤ K := by
    change _ ≤ (G + P * F + 4 * B * F) / s ^ 26
    rw [show s ^ 26 = s ^ 2 * s ^ 24 by ring, ← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (le_div_iff₀ (by positivity : 0 < s ^ 2)).mpr
    have hsplit : (G / s ^ 2 + P * (F / s) + 4 * B * (F / s) * Real.log (2 / s ^ 60)) * s ^ 2 =
        G + P * F * s + (4 * B * F) * (s * Real.log (2 / s ^ 60)) := by
      field_simp [hs.ne']
      ring
    rw [hsplit]
    exact add_le_add
      (add_le_add_left (mul_le_of_le_one_right (mul_nonneg hP hF) hs1) G)
      (mul_le_of_le_one_right (by positivity) hlog)
  have hj (x : ℝ) (hx : x ∈ I) :
      ContinuousOn (fun v => J x v * q v) I :=
    (rows.row_cont x hx).mul (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  obtain ⟨f, hf, hfb, heq⟩ := LEANTILT2.exists_bounded_lipschitz_ridge_solution
    (pow_pos hs 60) (pow_le_one₀ hs.le hs1) (pow_pos hs 24) (div_nonneg hF hs.le)
    rows.beta_nonneg rows.beta_deriv hg' rows.beta_deriv_cont hgc hj rows.jump_range
    rows.jump_lipschitz rows.jump_deriv rows.jump_deriv_measurable rows.jump_deriv_bound
    rows.jump_deriv_cont hg rows.beta_deriv_bound hgb hlip
  obtain ⟨u, hu, huc, hu0, hu1, hub, hsup, hur⟩ := hsmooth hs hs1 (pow_pos hs 24)
    (div_nonneg hF hs.le) hC hW hf rows.mass_nonneg hfb rows.row_cont rows.balance
    rows.beta_mass rows.beta_weighted rows.jump_weighted rows.jump_small_row hsmall
    (fun x hx => by rw [heq x hx]; unfold anchorOperator; ring)
  let M := G + P * F + 4 * B * F
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hsup' (x : ℝ) : |u x| ≤ (F + M) / s := by
    refine (hsup x).trans ?_
    rw [add_div]
    apply add_le_add_left
    change M / s ^ 26 * s ^ 60 ≤ M / s
    rw [show M / s ^ 26 * s ^ 60 = (M / s) * s ^ 35 by field_simp [hs.ne']; ring]
    exact mul_le_of_le_one_right (div_nonneg hM hs.le) (pow_le_one₀ hs.le hs1)
  refine ⟨u, hu, huc, hu0, hu1, ?_, hsup', ?_, ?_⟩
  · intro j hj x hx
    exact (hub j hj x hx).trans_eq (by rw [← mul_div_assoc, div_div, show s ^ 181 = s * s ^ 180 by ring])
  · intro x hx
    have hq : 0 ≤ q x := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    have hq' : q x ≤ 1 := by
      calc
        q x ≤ x := mul_le_of_le_one_right hx.1 (by linarith [hx.1])
        _ ≤ 1 := hx.2
    rw [abs_mul, abs_of_nonneg hq]
    exact (mul_le_of_le_one_left (abs_nonneg _) hq').trans (hsup' x)
  · intro x hx
    refine (hur x hx).trans_eq ?_
    rw [(anchor_ridge_powers hs).1, (anchor_ridge_powers hs).2]
    dsimp [K]
    field_simp [hs.ne']
    ring


#print axioms quantitative_pinned_anchor_witness

end GW.LEANFULLA
