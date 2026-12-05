import Mathlib

open Set MeasureTheory
open scoped Interval

namespace GW

noncomputable def q (x : ℝ) : ℝ := x * (1 - x)

noncomputable def tail (x v : ℝ) : ℝ :=
  if x < v then 1 - x else if v < x then x else 0

noncomputable def endpoint (x v : ℝ) : ℝ :=
  if x < v then v else if v < x then 1 - v else 0

noncomputable def pair (ε x v : ℝ) : ℝ :=
  tail x v + (q x - q v) / (|x - v| + ε)

/-- Formula (5), with both diagonal values set to zero. -/
theorem pair_zero (x v : ℝ) : pair 0 x v = endpoint x v := by
  rcases lt_trichotomy x v with h | rfl | h
  · rw [pair, endpoint, tail, if_pos h, if_pos h, add_zero,
      abs_sub_comm x v, abs_of_pos (sub_pos.mpr h)]
    have hn : v - x ≠ 0 := (sub_pos.mpr h).ne'
    unfold q
    field_simp [hn]
    ring
  · simp [pair, endpoint, tail]
  · rw [pair, endpoint, tail, if_neg (not_lt.mpr h.le), if_neg (not_lt.mpr h.le),
      if_pos h, if_pos h, add_zero, abs_of_pos (sub_pos.mpr h)]
    unfold q
    field_simp [sub_ne_zero.mpr h.ne']
    ring

theorem pair_regularized {ε : ℝ} (he : 0 < ε) (x v : ℝ) :
    pair ε x v = (ε * tail x v + |x - v| * endpoint x v) / (|x - v| + ε) := by
  have hmul : q x - q v = |x - v| * (endpoint x v - tail x v) := by
    by_cases h : x = v
    · subst v
      simp
    · have hd : 0 < |x - v| := abs_pos.mpr (sub_ne_zero.mpr h)
      have hz := pair_zero x v
      simp only [pair, add_zero] at hz
      have hdiv : (q x - q v) / |x - v| = endpoint x v - tail x v := by linarith
      exact (eq_div_iff hd.ne').mp hdiv.symm |>.symm.trans (mul_comm _ _)
  have hd : 0 < |x - v| + ε := add_pos_of_nonneg_of_pos (abs_nonneg _) he
  unfold pair
  rw [hmul]
  field_simp [hd.ne']
  ring

theorem pair_mem_Icc {ε x v : ℝ} (he : 0 ≤ ε) (hx : x ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : pair ε x v ∈ Icc (0 : ℝ) 1 := by
  have htail : tail x v ∈ Icc (0 : ℝ) 1 := by
    unfold tail
    split_ifs <;> constructor <;> linarith [hx.1, hx.2]
  have hend : endpoint x v ∈ Icc (0 : ℝ) 1 := by
    unfold endpoint
    split_ifs <;> constructor <;> linarith [hv.1, hv.2]
  rcases he.eq_or_lt with h | hε
  · subst ε
    rwa [pair_zero]
  · rw [pair_regularized hε]
    have hd := abs_nonneg (x - v)
    have hsum := add_pos_of_nonneg_of_pos hd hε
    refine ⟨div_nonneg (add_nonneg (mul_nonneg he htail.1) (mul_nonneg hd hend.1)) hsum.le, ?_⟩
    apply (div_le_iff₀ hsum).mpr
    simpa [add_comm] using
      add_le_add (mul_le_mul_of_nonneg_left htail.2 he) (mul_le_mul_of_nonneg_left hend.2 hd)

noncomputable def B (J : ℝ → ℝ → ℝ) (ε x : ℝ) : ℝ :=
  ∫ v in Icc (0 : ℝ) 1, J x v * pair ε x v

theorem B_nonneg {J : ℝ → ℝ → ℝ} {ε x : ℝ}
    (he : 0 ≤ ε) (hx : x ∈ Icc (0 : ℝ) 1)
    (hJ : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ J x v) : 0 ≤ B J ε x :=
  setIntegral_nonneg measurableSet_Icc fun v hv =>
    mul_nonneg (hJ v hv) (pair_mem_Icc he hx hv).1

theorem B_le_mass {J : ℝ → ℝ → ℝ} {ε x : ℝ}
    (he : 0 ≤ ε) (hx : x ∈ Icc (0 : ℝ) 1)
    (hJ : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ J x v)
    (hB : IntegrableOn (fun v => J x v * pair ε x v) (Icc (0 : ℝ) 1))
    (hI : IntegrableOn (J x) (Icc (0 : ℝ) 1)) :
    B J ε x ≤ ∫ v in Icc (0 : ℝ) 1, J x v := by
  apply setIntegral_mono_on hB hI measurableSet_Icc
  intro v hv
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (pair_mem_Icc he hx hv).2 (hJ v hv)

/-- Formula (6) at the continuum row level, with the tail and jump terms
grouped under one integral. -/
theorem conjugation (J : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (ε x : ℝ)
    (hB : IntegrableOn (fun v => J x v * pair ε x v) (Icc (0 : ℝ) 1))
    (hjump : IntegrableOn
      (fun v => J x v * q v * ((f x - f v) / (|x - v| + ε))) (Icc (0 : ℝ) 1)) :
    (∫ v in Icc (0 : ℝ) 1, J x v *
        (tail x v * f x + (q x * f x - q v * f v) / (|x - v| + ε))) =
      B J ε x * f x +
        ∫ v in Icc (0 : ℝ) 1, J x v * q v * ((f x - f v) / (|x - v| + ε)) := by
  rw [B, ← integral_mul_const, ← integral_add (hB.mul_const _) hjump]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v _
  unfold pair
  simp only [div_eq_mul_inv]
  ring

/-- The signed derivative of a regularized increment after applying the
fundamental theorem of calculus on the interval between the two nodes. -/
noncomputable def jumpSlope (ε : ℝ) (b : ℝ → ℝ) (x v : ℝ) : ℝ :=
  ((|x - v| + ε) * b x - (∫ z in min x v..max x v, b z)) /
    (|x - v| + ε) ^ 2

/-- Off the diagonal, the derivative of the actual regularized increment
equals the kernel appearing in the continuum maximum principle. -/
theorem hasDerivAt_regularized_increment {ε x v : ℝ} {f b : ℝ → ℝ}
    (he : 0 < ε) (hxv : x ≠ v)
    (hf : ∀ z ∈ uIcc x v, HasDerivAt f (b z) z)
    (hi : IntervalIntegrable b volume (min x v) (max x v)) :
    HasDerivAt (fun y => (f y - f v) / (|y - v| + ε)) (jumpSlope ε b x v) x := by
  have hfx := (hf x left_mem_uIcc).sub_const (f v)
  have hn : |x - v| + ε ≠ 0 := (add_pos_of_nonneg_of_pos (abs_nonneg _) he).ne'
  rcases lt_or_gt_of_ne hxv with h | h
  · have hint : (∫ z in min x v..max x v, b z) = f v - f x := by
      rw [min_eq_left h.le, max_eq_right h.le]
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt hf
      simpa [min_eq_left h.le, max_eq_right h.le] using hi
    have hd := ((hasDerivAt_abs_neg (sub_neg.mpr h)).comp x
      ((hasDerivAt_id x).sub_const v)).add_const ε
    convert hfx.div hd hn using 1
    simp [jumpSlope, hint, Function.comp_def]
    ring
  · have hint : (∫ z in min x v..max x v, b z) = f x - f v := by
      rw [min_eq_right h.le, max_eq_left h.le]
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · simpa [uIcc_comm v x] using hf
      · simpa [min_eq_right h.le, max_eq_left h.le] using hi
    have hd := ((hasDerivAt_abs_pos (sub_pos.mpr h)).comp x
      ((hasDerivAt_id x).sub_const v)).add_const ε
    convert hfx.div hd hn using 1
    simp [jumpSlope, hint, Function.comp_def]
    ring

theorem jumpSlope_sign {ε σ x v : ℝ} {b : ℝ → ℝ}
    (he : 0 < ε)
    (hi : IntervalIntegrable b volume (min x v) (max x v))
    (hx : 0 ≤ σ * b x)
    (hmax : ∀ z ∈ Icc (min x v) (max x v), σ * b z ≤ σ * b x) :
    0 ≤ σ * jumpSlope ε b x v := by
  have huv : min x v ≤ max x v := (min_le_left _ _).trans (le_max_left _ _)
  have hmono := intervalIntegral.integral_mono_on huv (hi.const_mul σ)
    (intervalIntegrable_const (c := σ * b x)) hmax
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    max_sub_min_eq_abs, abs_sub_comm v x] at hmono
  unfold jumpSlope
  rw [← mul_div_assoc]
  apply div_nonneg _ (sq_nonneg _)
  calc
    0 ≤ ε * (σ * b x) := mul_nonneg he.le hx
    _ ≤ σ * ((|x - v| + ε) * b x - ∫ z in min x v..max x v, b z) := by
      nlinarith only [hmono]

/-- Differentiate a weighted jump row under an integrable local Lipschitz
majorant. The diagonal is excluded by the almost-everywhere hypothesis. -/
theorem hasDerivAt_regularized_row
    {μ : Measure ℝ} {x ε δ : ℝ} {f b bound : ℝ → ℝ} {w dw : ℝ → ℝ → ℝ}
    (he : 0 < ε) (hδ : 0 < δ)
    (hf : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivAt f (b z) z)
    (hx : x ∈ Icc (0 : ℝ) 1) (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    (hw : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1 ∧ v ≠ x ∧
      HasDerivAt (fun y => w y v) (dw x v) x)
    (hbound : Integrable bound μ)
    (hmeas : ∀ᶠ y in nhds x, AEStronglyMeasurable
      (fun v => w y v * ((f y - f v) / (|y - v| + ε))) μ)
    (hint : Integrable (fun v => w x v * ((f x - f v) / (|x - v| + ε))) μ)
    (hdmeas : AEStronglyMeasurable (fun v =>
      dw x v * ((f x - f v) / (|x - v| + ε)) + w x v * jumpSlope ε b x v) μ)
    (hlip : ∀ᵐ v ∂μ, LipschitzOnWith (Real.nnabs (bound v))
      (fun y => w y v * ((f y - f v) / (|y - v| + ε))) (Metric.ball x δ)) :
    HasDerivAt (fun y => ∫ v, w y v * ((f y - f v) / (|y - v| + ε)) ∂μ)
      (∫ v, dw x v * ((f x - f v) / (|x - v| + ε)) + w x v * jumpSlope ε b x v ∂μ) x := by
  refine (hasDerivAt_integral_of_dominated_loc_of_lip hδ hmeas hint hdmeas hlip hbound ?_).2
  filter_upwards [hw] with v ⟨hv, hne, hdw⟩
  have hsub : Icc (min x v) (max x v) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (le_min hx.1 hv.1) (max_le hx.2 hv.2)
  have hseg : ∀ z ∈ uIcc x v, HasDerivAt f (b z) z := by
    intro z hz
    exact hf z (hsub hz)
  have hi : IntervalIntegrable b volume (min x v) (max x v) :=
    (hb.mono hsub).intervalIntegrable_of_Icc ((min_le_left x v).trans (le_max_left x v))
  have hj := hasDerivAt_regularized_increment he hne.symm hseg hi
  exact hdw.mul hj

/-- The continuum derivative maximum principle. R is the differentiated
forcing after moving the terms where a derivative lands on the coefficients. -/
theorem regularized_inverse_lipschitz
    {ε ridge M : ℝ} {f b B₀ R : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (he : 0 < ε) (hridge : 0 < ridge)
    (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (b x) (Icc 0 1) x)
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ B₀ x)
    (hw : ∀ x ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ w x v)
    (hR : ∀ x ∈ Icc (0 : ℝ) 1, |R x| ≤ M)
    (hEq : ∀ x ∈ Icc (0 : ℝ) 1, R x =
      (B₀ x + ridge) * b x + ∫ v in Icc (0 : ℝ) 1, w x v * jumpSlope ε b x v) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f y - f x| ≤ (M / ridge) * |y - x| := by
  obtain ⟨p, hp, hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hb.abs
  have hmax : ∀ z ∈ Icc (0 : ℝ) 1, |b z| ≤ |b p| := fun z hz => hm hz
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ, σ * b p = |b p| ∧ ∀ r : ℝ, σ * r ≤ |r| := by
    by_cases hs : 0 ≤ b p
    · exact ⟨1, by simp [abs_of_nonneg hs], fun r => by simpa using le_abs_self r⟩
    · exact ⟨-1, by simp [abs_of_neg (lt_of_not_ge hs)], fun r => by
        simpa using neg_le_abs r⟩
  have hrow : 0 ≤ σ * (∫ v in Icc (0 : ℝ) 1, w p v * jumpSlope ε b p v) := by
    rw [← integral_const_mul]
    apply setIntegral_nonneg measurableSet_Icc
    intro v hv
    have hsub : Icc (min p v) (max p v) ⊆ Icc (0 : ℝ) 1 := by
      intro z hz
      exact ⟨(le_min hp.1 hv.1).trans hz.1, hz.2.trans (max_le hp.2 hv.2)⟩
    have hi : IntervalIntegrable b volume (min p v) (max p v) :=
      (hb.mono hsub).intervalIntegrable_of_Icc ((min_le_left p v).trans (le_max_left p v))
    have hs := jumpSlope_sign (σ := σ) he hi (by rw [hσ]; exact abs_nonneg _)
      (fun z hz => (hσ' _).trans (by rw [hσ]; exact hmax _ (hsub hz)))
    calc
      0 ≤ w p v * (σ * jumpSlope ε b p v) := mul_nonneg (hw p hp v hv) hs
      _ = σ * (w p v * jumpSlope ε b p v) := by ring
  have hbound : |b p| ≤ M / ridge := by
    apply (le_div_iff₀ hridge).mpr
    have hr := (hσ' (R p)).trans (hR p hp)
    rw [hEq p hp, mul_add, mul_left_comm σ (B₀ p + ridge), hσ] at hr
    have hbpos := mul_nonneg (hB p hp) (abs_nonneg (b p))
    linarith [show (B₀ p + ridge) * |b p| = B₀ p * |b p| + |b p| * ridge by ring]
  intro x hx y hy
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hf
      (fun z hz => by simpa only [Real.norm_eq_abs] using (hmax z hz).trans hbound) hx hy

/-- Apply the maximum principle to a solution of the undifferentiated
regularized equation. The derivative of the jump row is split into the
coefficient term C₀ and the increment term from the preceding theorem. -/
theorem regularized_inverse_lipschitz_of_equation
    {ε ridge M : ℝ} {f b B₀ B₁ g g₁ C₀ : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (he : 0 < ε) (hr : 0 < ridge)
    (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (b x) (Icc 0 1) x)
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ B₀ x)
    (hBd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt B₀ (B₁ x) (Icc 0 1) x)
    (hgd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g₁ x) (Icc 0 1) x)
    (hw : ∀ x ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ w x v)
    (hrow : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt
        (fun y => ∫ v in Icc (0 : ℝ) 1, w y v * ((f y - f v) / (|y - v| + ε)))
        (C₀ x + ∫ v in Icc (0 : ℝ) 1, w x v * jumpSlope ε b x v) (Icc 0 1) x)
    (hEq : ∀ x ∈ Icc (0 : ℝ) 1, g x = (B₀ x + ridge) * f x +
      ∫ v in Icc (0 : ℝ) 1, w x v * ((f x - f v) / (|x - v| + ε)))
    (hR : ∀ x ∈ Icc (0 : ℝ) 1, |g₁ x - B₁ x * f x - C₀ x| ≤ M) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f y - f x| ≤ (M / ridge) * |y - x| := by
  apply regularized_inverse_lipschitz he hr hb hf hB hw hR
  intro x hx
  have hd := (((hBd x hx).add_const ridge).mul (hf x hx)).add (hrow x hx)
  have heq := ((hd.congr_of_mem hEq hx).derivWithin (uniqueDiffOn_Icc_zero_one x hx)).symm.trans
    ((hgd x hx).derivWithin (uniqueDiffOn_Icc_zero_one x hx))
  linarith

#print axioms pair_zero
#print axioms pair_regularized
#print axioms pair_mem_Icc
#print axioms B_nonneg
#print axioms B_le_mass
#print axioms conjugation
#print axioms hasDerivAt_regularized_increment
#print axioms jumpSlope_sign
#print axioms hasDerivAt_regularized_row
#print axioms regularized_inverse_lipschitz
#print axioms regularized_inverse_lipschitz_of_equation

end GW
