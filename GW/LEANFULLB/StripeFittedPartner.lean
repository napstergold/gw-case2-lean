import GW.LEANFULLB.StripeBaseOracle
import GW.LEANFULLB.LowerWindow

/-! Reciprocal replacement bounds for the retained S9 middle marks. -/

open Set

namespace GW.LEANFULLB

private theorem stripe_reciprocal_replacement {d q q' E : ℝ}
    (hd : 0 < d) (hq : d/2 ≤ q) (hq' : d/2 ≤ q') (he : |q'-q| ≤ E) :
    |q'⁻¹-q⁻¹| ≤ 4*E/d^2 := by
  have hq₀ := (half_pos hd).trans_le hq
  have hq'₀ := (half_pos hd).trans_le hq'
  have hprod : d^2/4 ≤ q'*q := by
    have h := mul_le_mul hq' hq (le_of_lt (half_pos hd)) hq'₀.le
    nlinarith only [h]
  rw [← one_div, ← one_div, reciprocal_score_error hq₀ hq'₀, abs_one, one_mul]
  calc
    _ ≤ E/(q'*q) := div_le_div_of_nonneg_right he (by positivity)
    _ ≤ E/(d^2/4) :=
      div_le_div_of_nonneg_left ((abs_nonneg _).trans he) (by positivity) hprod
    _ = _ := by ring

/-- Either retained baseline middle score pays an inverse-square cost in
the true inspection gap. The sign of the score is fixed by the local visit. -/
theorem stripe_base_fitted_partner_error {t v w f b E : ℝ}
    (hb : 0 < b) (hlocal : |t-1/2| ≤ b/4) (hremote : b ≤ |v-1/2|)
    (ht : |w-t| ≤ b/4) (hf : |f-v| ≤ E) (hE : E ≤ b/8) :
    let d := |v-t|
    let s := if t ≤ v then -1 else (1 : ℝ)
    0 < d ∧ d/2 ≤ s*(w-v) ∧ d/2 ≤ s*(w-f) ∧
      |s*(s*(w-f))⁻¹-s*(s*(w-v))⁻¹| ≤ 4*E/d^2 := by
  dsimp only
  have hdist := stripe_retained_gap hlocal hremote
  have hd : 0 < |v-t| := by linarith
  have hsize : b/4+E ≤ |v-t|/2 := by linarith
  have he (s : ℝ) (hs : |s| = 1) : |s*(w-f)-s*(w-v)| ≤ E := by
    rw [← mul_sub, show w-f-(w-v) = -(f-v) by ring, abs_mul, hs, one_mul, abs_neg]
    exact hf
  have hsgn : ∀ s : ℝ, |s| = 1 → s*(v-t) = -|v-t| →
      |v-t|/2 ≤ s*(w-v) ∧ |v-t|/2 ≤ s*(w-f) := by
    intro s hs hsgn
    have h₁ : |s*(w-t)| ≤ b/4 := by simpa [abs_mul, hs] using ht
    have h₂ : |s*(f-v)| ≤ E := by simpa [abs_mul, hs] using hf
    have h₃ : s*(w-v) = s*(w-t)+|v-t| := by linarith only [hsgn, mul_sub s w v, mul_sub s w t, mul_sub s v t]
    have h₄ : s*(w-f) = s*(w-v)-s*(f-v) := by ring
    exact ⟨by linarith only [h₃, (abs_le.mp h₁).1, hsize, (abs_nonneg (f-v)).trans hf],
      by linarith only [h₃, h₄, (abs_le.mp h₁).1, (abs_le.mp h₂).2, hsize]⟩
  let s := if t ≤ v then (-1 : ℝ) else 1
  have hs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hsdir : s*(v-t) = -|v-t| := by
    dsimp [s]
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), neg_one_mul]
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)), one_mul, neg_neg]
  obtain ⟨hq, hq'⟩ := hsgn s hs hsdir
  refine ⟨hd, hq, hq', ?_⟩
  rw [← mul_sub, abs_mul, hs, one_mul]
  exact stripe_reciprocal_replacement hd hq hq' (he s hs)

/-- A remote stripe visit in the terminal band keeps both denominators
at least one eighth after the partner has been replaced. -/
theorem stripe_local_fitted_partner_error {v w f E : ℝ}
    (hv : 7/8 ≤ v) (hw : w ≤ 5/8) (hf : |f-v| ≤ E) (hE : E ≤ 1/8) :
    1/8 ≤ f-w ∧ |-(f-w)⁻¹- (-(v-w)⁻¹)| ≤ 32*E := by
  have hq : 1/4 ≤ v-w := by linarith
  have hq' : 1/8 ≤ f-w := by linarith [(abs_le.mp hf).1]
  have hprod : (1 : ℝ)/32 ≤ (f-w)*(v-w) := by
    have h := mul_le_mul hq' hq (by norm_num : (0 : ℝ) ≤ 1/4)
      (show 0 ≤ f-w by linarith)
    norm_num at h
    exact h
  refine ⟨hq', ?_⟩
  rw [show -(f-w)⁻¹- (-(v-w)⁻¹) = -((f-w)⁻¹-(v-w)⁻¹) by ring, abs_neg,
    ← one_div, ← one_div, reciprocal_score_error (by linarith : 0 < v-w)
      (by linarith : 0 < f-w), abs_one, one_mul,
    show f-w-(v-w) = f-v by ring]
  calc
    _ ≤ E/((f-w)*(v-w)) := div_le_div_of_nonneg_right hf (by positivity)
    _ ≤ E/(1/32) :=
      div_le_div_of_nonneg_left ((abs_nonneg _).trans hf) (by norm_num) hprod
    _ = _ := by ring

#print axioms stripe_base_fitted_partner_error
#print axioms stripe_local_fitted_partner_error

end GW.LEANFULLB
