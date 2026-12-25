import GW.LEANFULLB.FixedTruthLocalCut

/-! Pointwise comparisons for the near and remote middle rows in ESM S15.3. -/

open Set

namespace GW.LEANFULLB

private theorem reciprocal_increase {f d A m : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hf : m ≤ f) (hA : 0 ≤ A) (hnumer : d-f ≤ A) :
    1/f - 1/d ≤ A/(m*d) := by
  have hfp : 0 < f := hm.trans_le hf
  rw [show 1/f - 1/d = (d-f)/(f*d) by field_simp]
  exact (div_le_div_of_nonneg_right hnumer (mul_nonneg hfp.le hd.le)).trans
    (div_le_div_of_nonneg_left hA (mul_pos hm hd) (mul_le_mul_of_nonneg_right hf hd.le))

private theorem reciprocal_decrease {f d A m : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hf : m ≤ f) (hA : 0 ≤ A) (hnumer : f-d ≤ A) :
    1/d - 1/f ≤ A/(m*d) := by
  have hfp : 0 < f := hm.trans_le hf
  rw [show 1/d - 1/f = (f-d)/(f*d) by rw [mul_comm f d, div_sub_div 1 1 hd.ne' hfp.ne']; simp]
  exact (div_le_div_of_nonneg_right hnumer (mul_nonneg hfp.le hd.le)).trans
    (div_le_div_of_nonneg_left hA (mul_pos hm hd) (mul_le_mul_of_nonneg_right hf hd.le))

/-- If the upper coordinate lies in the block, the penalized cut gives
a fixed positive fraction of the true gap in the fitted denominator. -/
theorem fixed_truth_local_upper_partner {F : ℝ → ℝ} (hF : Monotone F)
    {a ℓ x v q : ℝ} (hx : x ∈ Ico a (a+ℓ)) (hv : v < a)
    (hq : q ∈ Icc 0 (1/2)) (hℓ : 2*ℓ ≤ x-v)
    (hpartner : F v-v ≤ F a-a + q*|v-a|) :
    blockRowScore (Ico a (a+ℓ)) F (.inr (.inl (v,x))) -
      blockRowScore (Ico a (a+ℓ)) id (.inr (.inl (v,x))) ≤
      4*(ℓ/(x-v)^2+q/(x-v)) := by
  have hd : 0 < x-v := sub_pos.mpr (hv.trans_le hx.1)
  have hv' : v ∉ Ico a (a+ℓ) := fun h => (not_le.mpr hv) h.1
  have hℓ₀ : 0 ≤ ℓ := by linarith [hx.1, hx.2]
  rw [abs_of_neg (sub_neg.mpr hv)] at hpartner
  have hmono := hF hx.1
  have hmul := mul_le_mul_of_nonneg_right hq.2 (sub_nonneg.mpr hv.le)
  have hden : (x-v)/4 ≤ F x-F v := by linarith [hx.2]
  have hmul' := mul_le_mul_of_nonneg_left (sub_le_sub_right hx.1 v) hq.1
  have hnum : (x-v)-(F x-F v) ≤ ℓ+q*(x-v) := by linarith [hx.2]
  have h := reciprocal_increase hd (show 0 < (x-v)/4 by positivity) hden
    (add_nonneg hℓ₀ (mul_nonneg hq.1 hd.le)) hnum
  simp only [blockRowScore, cellSlope, blockDirection, indicator_of_mem hx, indicator_of_not_mem hv',
    sub_zero, LEANMIX.cellMass, id_eq]
  refine h.trans_eq ?_
  field_simp
  ring

/-- When the lower coordinate lies in the block, a positive score
increase is possible only if the fitted gap exceeds the true gap. -/
theorem fixed_truth_local_lower_partner {F : ℝ → ℝ}
    {a ℓ x v q : ℝ} (hx : x ∈ Ico a (a+ℓ)) (hv : a+ℓ ≤ v)
    (hq : q ∈ Icc 0 (1/2)) (hgap : x < v)
    (hfit : F a-a-ℓ ≤ F x-x)
    (hpartner : F v-v ≤ F a-a + q*|v-a|)
    (hpos : 0 < F v-F x) :
    blockRowScore (Ico a (a+ℓ)) F (.inr (.inl (x,v))) -
      blockRowScore (Ico a (a+ℓ)) id (.inr (.inl (x,v))) ≤
      4*(ℓ/(v-x)^2+q/(v-x)) := by
  have hd : 0 < v-x := sub_pos.mpr hgap
  have hv' : v ∉ Ico a (a+ℓ) := fun h => (not_lt.mpr hv) h.2
  have hℓ₀ : 0 ≤ ℓ := by linarith [hx.1, hx.2]
  rw [abs_of_nonneg (show 0 ≤ v-a by linarith)] at hpartner
  have hmul := mul_le_mul_of_nonneg_left (show v-a ≤ v-x+ℓ by linarith [hx.2]) hq.1
  have hmul' := mul_le_mul_of_nonneg_right hq.2 hℓ₀
  have hnum : (F v-F x)-(v-x) ≤ 4*(ℓ+q*(v-x)) := by
    rw [mul_add] at hmul
    nlinarith only [hpartner, hfit, hmul, hmul', hℓ₀, mul_nonneg hq.1 hd.le]
  have heq : 4*(ℓ+q*(v-x))/((v-x)*(v-x)) = 4*(ℓ/(v-x)^2+q/(v-x)) := by
    field_simp
    ring
  have hrew : blockRowScore (Ico a (a+ℓ)) F (.inr (.inl (x,v))) -
      blockRowScore (Ico a (a+ℓ)) id (.inr (.inl (x,v))) = 1/(v-x) - 1/(F v-F x) := by
    simp [blockRowScore, cellSlope, blockDirection, LEANMIX.cellMass, hx, hv', div_eq_mul_inv]
    ring
  rw [hrew, ← heq]
  have hA : 0 ≤ 4*(ℓ+q*(v-x)) :=
    mul_nonneg (by norm_num) (add_nonneg hℓ₀ (mul_nonneg hq.1 hd.le))
  by_cases h : v-x ≤ F v-F x
  · exact reciprocal_decrease hd hd h hA hnum
  · have hneg : 1/(v-x) ≤ 1/(F v-F x) := one_div_le_one_div_of_le hpos (le_of_not_ge h)
    exact (sub_nonpos.mpr hneg).trans (div_nonneg hA (mul_nonneg hd.le hd.le))

/-- Outside the comparison window, the local endpoint has nonnegative
error. Only the error at the remote partner enters the one-sided bound. -/
theorem fixed_truth_far_partner {F : ℝ → ℝ} {x v E : ℝ}
    (hE : |F x-x| ≤ E) (hV : |F v-v| ≤ E) (hx : 0 ≤ F x-x)
    (hgap : 4*E ≤ |x-v|) (hsep : x ≠ v) :
    if v < x then
      1/(F x-F v) - 1/(x-v) ≤ 2*|F v-v|/(x-v)^2
    else
      1/(v-x) - 1/(F v-F x) ≤ 2*|F v-v|/(v-x)^2 := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hE
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hV
  have hvabs := le_abs_self (F v-v)
  split
  · rename_i h
    have hd := sub_pos.mpr h
    rw [abs_of_nonneg hd.le] at hgap
    have hden : (x-v)/2 ≤ F x-F v := by linarith
    have hnum : (x-v)-(F x-F v) ≤ |F v-v| := by linarith
    refine (reciprocal_increase hd (half_pos hd) hden (abs_nonneg _) hnum).trans_eq ?_
    field_simp [hd.ne']
    ring
  · rename_i h
    have hd : 0 < v-x := sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hsep)
    rw [abs_of_neg (by linarith : x-v < 0)] at hgap
    have hden : (v-x)/2 ≤ F v-F x := by linarith
    have hnum : (F v-F x)-(v-x) ≤ |F v-v| := by linarith
    refine (reciprocal_decrease hd (half_pos hd) hden (abs_nonneg _) hnum).trans_eq ?_
    field_simp [hd.ne']
    ring

#print axioms fixed_truth_local_upper_partner
#print axioms fixed_truth_local_lower_partner
#print axioms fixed_truth_far_partner

end GW.LEANFULLB
