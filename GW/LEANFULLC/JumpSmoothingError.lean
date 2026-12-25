import GW.LEANC3.Smoothing

/-! Restoring the singular denominator and changing the test in (R7)
can both be bounded using the regularized reciprocal integral. -/

open Set MeasureTheory
open scoped NNReal

namespace GW.LEANFULLC

open LEANANC (rowMeasure ae_mem_interval regularized_jump_error_le)
private abbrev I := LEANANC.unitInterval
open private regularized_jump_le from GW.LEANC3.Smoothing

private theorem jump_row_integrable {w f : ℝ → ℝ} {x ε W : ℝ} {L : ℝ≥0}
    (hw : Measurable w) (hb : ∀ y ∈ I, |w y| ≤ W)
    (hf : LipschitzWith L f) (hε : 0 ≤ ε) :
    Integrable (fun y => w y * ((f x - f y) / (|x-y|+ε))) rowMeasure := by
  apply (integrable_const (W * (L : ℝ))).mono'
    ((hw.mul ((measurable_const.sub hf.continuous.measurable).div
      (((measurable_const.sub measurable_id).abs).add measurable_const))).aestronglyMeasurable)
  filter_upwards [ae_mem_interval] with y hy
  have hL : |f x - f y| ≤ (L : ℝ) * |x-y| := by
    simpa only [Real.dist_eq] using hf.dist_le_mul x y
  have hD : 0 ≤ |x-y|+ε := by positivity
  have hle : |f x - f y| / (|x-y|+ε) ≤ (L : ℝ) := by
    rcases hD.eq_or_lt with h | h
    · rw [← h, div_zero]
      exact L.coe_nonneg
    · exact (div_le_iff₀ h).mpr (hL.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε) L.coe_nonneg))
  change ‖w y * ((f x - f y) / (|x-y|+ε))‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hD]
  exact mul_le_mul (hb y hy) hle (by positivity) ((abs_nonneg _).trans (hb y hy))

theorem rough_jump_smoothing_error {w f u : ℝ → ℝ} {x ε W : ℝ} {L : ℝ≥0}
    (hx : x ∈ I) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hW : 0 ≤ W)
    (hw : Measurable w) (hb : ∀ y ∈ I, |w y| ≤ W)
    (hf : LipschitzWith L f) (hu : LipschitzWith L u)
    (hclose : ∀ y ∈ I, |u y - f y| ≤ (L : ℝ) * ε) :
    |(∫ y, w y * ((u x - u y) / |x-y|) ∂rowMeasure) -
      (∫ y, w y * ((f x - f y) / (|x-y|+ε)) ∂rowMeasure)| ≤
      6 * W * L * ε * Real.log (2/ε) := by
  let jump (v : ℝ → ℝ) (s : ℝ) :=
    ∫ y, w y * ((v x - v y) / (|x-y|+s)) ∂rowMeasure
  have hir := jump_row_integrable (x := x) hw hb hu hε.le
  have hiz := jump_row_integrable (ε := 0) (x := x) hw hb hu le_rfl
  have hrestore : |jump u 0 - jump u ε| ≤ 2 * W * L * ε * Real.log (2/ε) := by
    simpa only [jump, add_zero] using
      regularized_jump_error_le hx hε hε₁ hW hb hu.lipschitzOnWith
        (by simpa only [add_zero] using hiz) hir
  have hdiff : jump u ε - jump f ε = jump (fun z => u z - f z) ε := by
    unfold jump
    rw [← integral_sub hir (jump_row_integrable (x := x) hw hb hf hε.le)]
    congr 1
    funext y
    simp only [div_eq_mul_inv]
    ring
  have hsm : |jump u ε - jump f ε| ≤ 4 * W * ((L : ℝ) * ε) * Real.log (2/ε) := by
    rw [hdiff]
    exact regularized_jump_le hx hε hε₁ hW (by positivity) hb hclose
  simpa only [jump, add_zero] using calc
    |jump u 0 - jump f ε| ≤ |jump u 0 - jump u ε| + |jump u ε - jump f ε| :=
      abs_sub_le _ _ _
    _ ≤ _ := (add_le_add hrestore hsm).trans_eq (by ring)

#print axioms rough_jump_smoothing_error

end GW.LEANFULLC
